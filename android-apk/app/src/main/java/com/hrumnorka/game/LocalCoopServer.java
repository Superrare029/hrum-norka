package com.hrumnorka.game;

import android.content.res.AssetManager;

import java.io.ByteArrayOutputStream;
import java.io.IOException;
import java.io.InputStream;
import java.io.OutputStream;
import java.net.DatagramPacket;
import java.net.DatagramSocket;
import java.net.HttpURLConnection;
import java.net.Inet4Address;
import java.net.InetAddress;
import java.net.InetSocketAddress;
import java.net.InterfaceAddress;
import java.net.NetworkInterface;
import java.net.ServerSocket;
import java.net.Socket;
import java.net.URL;
import java.net.URLDecoder;
import java.nio.charset.StandardCharsets;
import java.util.ArrayList;
import java.util.Collections;
import java.util.Enumeration;
import java.util.HashMap;
import java.util.HashSet;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Locale;
import java.util.Map;
import java.util.Random;
import java.util.Set;
import java.util.concurrent.ConcurrentHashMap;
import java.util.concurrent.CountDownLatch;
import java.util.concurrent.ExecutorService;
import java.util.concurrent.Executors;
import java.util.concurrent.TimeUnit;
import java.util.concurrent.atomic.AtomicBoolean;
import java.util.regex.Pattern;

/**
 * Lightweight built-in HTTP + LAN Wi-Fi Co-op + UDP Discovery + P2P Signal Proxy server for Android APK.
 * Uses pure JDK classes with zero third-party dependencies (Java 17 / Android minSdk 23 / compileSdk 34).
 */
public class LocalCoopServer {
    private static final int MAX_HEADER_BYTES = 16 * 1024;
    private static final int MAX_BODY_BYTES = 4 * 1024 * 1024;
    private static final int SOCKET_TIMEOUT_MS = 2000;
    private static final long ROOM_TIMEOUT_MS = 30_000L;
    private static final long GUEST_STALE_MS = 10_000L;
    private static final long HOST_ALIVE_MS = 12_000L;

    private static final int DISCOVERY_PORT = 5174;
    private static final long DISCOVERED_TTL_MS = 7000L;
    private static final long SCAN_COOLDOWN_MS = 2200L;
    private static final Pattern SAFE_TOPIC_PATTERN = Pattern.compile("^[A-Za-z0-9_-]{3,80}$");
    private static final String NTFY_BASE_V2 = "https://ntfy.sh/hrumnorka-p2p-v2-";

    private final AssetManager assetManager;
    private final int port;
    private final ConcurrentHashMap<String, Room> rooms = new ConcurrentHashMap<>();
    private final ConcurrentHashMap<String, DiscoveredRoom> discoveredRooms = new ConcurrentHashMap<>();
    private final Random rng = new Random();
    private final Object scanLock = new Object();

    private volatile boolean running = false;
    private volatile ServerSocket serverSocket;
    private volatile DatagramSocket udpSocket;
    private Thread acceptThread;
    private Thread udpRecvThread;
    private Thread udpSendThread;
    private ExecutorService workerPool;
    private boolean scanInProgress = false;
    private long lastScanEndMs = 0L;

    private static final class Room {
        final String code;
        String hostName;
        String guestName = "";
        boolean guestConnected = false;
        String guestInputJson = "null";
        boolean started = false;
        int wave = 1;
        int mapVersion = 0;
        String mapDataJson = null;
        String snapshotJson = "null";
        long hostLastSeen;
        long guestLastSeen = 0L;

        Room(String code, String hostName, long now) {
            this.code = code;
            this.hostName = hostName;
            this.hostLastSeen = now;
        }
    }

    private static final class DiscoveredRoom {
        final String code;
        final String ip;
        final int port;
        final String hostName;
        final int players;
        final boolean started;
        final int wave;
        final long lastSeenMs;

        DiscoveredRoom(String code, String ip, int port, String hostName, int players, boolean started, int wave, long lastSeenMs) {
            this.code = code;
            this.ip = ip;
            this.port = port;
            this.hostName = hostName;
            this.players = players;
            this.started = started;
            this.wave = wave;
            this.lastSeenMs = lastSeenMs;
        }
    }

    public LocalCoopServer(AssetManager assetManager, int port) {
        this.assetManager = assetManager;
        this.port = port;
    }

    public boolean start() {
        if (running) {
            return true;
        }
        final CountDownLatch readyLatch = new CountDownLatch(1);
        final AtomicBoolean boundOk = new AtomicBoolean(false);

        workerPool = Executors.newCachedThreadPool(r -> {
            Thread t = new Thread(r, "HrumCoopWorker");
            t.setDaemon(true);
            return t;
        });

        acceptThread = new Thread(() -> {
            try {
                ServerSocket ss = new ServerSocket();
                ss.setReuseAddress(true);
                ss.bind(new InetSocketAddress(port));
                serverSocket = ss;
                running = true;
                boundOk.set(true);
                readyLatch.countDown();

                while (running) {
                    Socket client = ss.accept();
                    ExecutorService pool = workerPool;
                    if (pool != null && !pool.isShutdown()) {
                        pool.execute(() -> handleClient(client));
                    } else {
                        closeQuietly(client);
                    }
                }
            } catch (IOException ignored) {
                readyLatch.countDown();
            } finally {
                running = false;
                closeQuietly(serverSocket);
            }
        }, "HrumCoopAccept");
        acceptThread.setDaemon(true);
        acceptThread.start();

        try {
            readyLatch.await(500, TimeUnit.MILLISECONDS);
        } catch (InterruptedException ignored) {
            Thread.currentThread().interrupt();
        }

        if (boundOk.get()) {
            startUdpDiscovery();
        }
        return boundOk.get();
    }

    public void stop() {
        running = false;
        closeQuietly(serverSocket);
        serverSocket = null;
        closeQuietly(udpSocket);
        udpSocket = null;
        if (udpRecvThread != null) {
            udpRecvThread.interrupt();
            udpRecvThread = null;
        }
        if (udpSendThread != null) {
            udpSendThread.interrupt();
            udpSendThread = null;
        }
        if (workerPool != null) {
            workerPool.shutdownNow();
            workerPool = null;
        }
        if (acceptThread != null) {
            acceptThread.interrupt();
            acceptThread = null;
        }
        rooms.clear();
        discoveredRooms.clear();
    }

    // === UDP Discovery Beacon (Port 5174) ===

    private void startUdpDiscovery() {
        try {
            DatagramSocket ds = new DatagramSocket(null);
            ds.setReuseAddress(true);
            ds.setBroadcast(true);
            ds.bind(new InetSocketAddress(DISCOVERY_PORT));
            udpSocket = ds;
        } catch (Exception ignored) {
            // UDP failure must never break the HTTP server on port 5173
            closeQuietly(udpSocket);
            udpSocket = null;
            return;
        }

        udpRecvThread = new Thread(() -> {
            byte[] buf = new byte[1024];
            while (running) {
                DatagramSocket ds = udpSocket;
                if (ds == null || ds.isClosed()) {
                    break;
                }
                try {
                    DatagramPacket packet = new DatagramPacket(buf, buf.length);
                    ds.receive(packet);
                    int len = packet.getLength();
                    if (len <= 0) continue;
                    String msg = new String(packet.getData(), packet.getOffset(), len, StandardCharsets.UTF_8).trim();
                    InetAddress senderAddr = packet.getAddress();
                    String senderIp = senderAddr != null ? senderAddr.getHostAddress() : null;

                    if ("HRUM_WHOIS".equals(msg)) {
                        if (senderAddr != null && packet.getPort() > 0) {
                            respondRoomsUnicast(ds, senderAddr, packet.getPort());
                        }
                    } else if (msg.startsWith("HRUM_ROOM|")) {
                        if (senderIp != null && !getLocalIpSet().contains(senderIp)) {
                            parseAndRecordUdpRoom(msg, senderIp);
                        }
                    }
                } catch (IOException ignored) {
                    if (!running) break;
                } catch (Exception ignored) {
                    // Keep receiver alive on malformed packets
                }
            }
        }, "HrumCoopUdpRecv");
        udpRecvThread.setDaemon(true);
        udpRecvThread.start();

        udpSendThread = new Thread(() -> {
            while (running) {
                try {
                    Thread.sleep(1000L);
                } catch (InterruptedException ignored) {
                    break;
                }
                if (!running) break;
                cleanupRooms();
                if (!rooms.isEmpty()) {
                    broadcastLocalRooms();
                }
            }
        }, "HrumCoopUdpSend");
        udpSendThread.setDaemon(true);
        udpSendThread.start();
    }

    private String formatRoomBeacon(Room rm) {
        synchronized (rm) {
            String safeName = rm.hostName == null ? "Хост" : rm.hostName;
            safeName = safeName.replace('|', ' ').replace('\r', ' ').replace('\n', ' ').trim();
            if (safeName.isEmpty()) safeName = "Хост";
            int players = rm.guestConnected ? 2 : 1;
            return "HRUM_ROOM|" + rm.code + "|" + port + "|" + safeName + "|" + players + "|" + rm.started + "|" + rm.wave;
        }
    }

    private void respondRoomsUnicast(DatagramSocket ds, InetAddress addr, int targetPort) {
        cleanupRooms();
        for (Room rm : rooms.values()) {
            try {
                byte[] data = formatRoomBeacon(rm).getBytes(StandardCharsets.UTF_8);
                DatagramPacket resp = new DatagramPacket(data, data.length, addr, targetPort);
                ds.send(resp);
            } catch (IOException ignored) {
                // Ignore transient UDP send failure
            }
        }
    }

    private void broadcastLocalRooms() {
        for (Room rm : rooms.values()) {
            sendUdpBroadcast(formatRoomBeacon(rm));
        }
    }

    private void sendUdpBroadcast(String message) {
        DatagramSocket ds = udpSocket;
        if (ds == null || ds.isClosed() || message == null) return;
        byte[] data = message.getBytes(StandardCharsets.UTF_8);
        Set<InetAddress> targets = new LinkedHashSet<>();

        try {
            Enumeration<NetworkInterface> nics = NetworkInterface.getNetworkInterfaces();
            if (nics != null) {
                while (nics.hasMoreElements()) {
                    NetworkInterface nic = nics.nextElement();
                    if (!nic.isUp() || nic.isLoopback()) continue;
                    for (InterfaceAddress ia : nic.getInterfaceAddresses()) {
                        InetAddress bcast = ia.getBroadcast();
                        if (bcast instanceof Inet4Address) {
                            targets.add(bcast);
                        }
                    }
                }
            }
        } catch (Exception ignored) {
            // Fallback to global broadcast below
        }

        try {
            targets.add(InetAddress.getByName("255.255.255.255"));
        } catch (Exception ignored) {
            // Ignore
        }

        for (InetAddress target : targets) {
            try {
                DatagramPacket pkt = new DatagramPacket(data, data.length, target, DISCOVERY_PORT);
                ds.send(pkt);
            } catch (IOException ignored) {
                // Ignore per-interface broadcast failure
            }
        }
    }

    private void parseAndRecordUdpRoom(String msg, String senderIp) {
        String[] parts = msg.split("\\|", -1);
        if (parts.length < 7) return;
        String code = parts[1].trim();
        int rmPort = parseIntSafe(parts[2].trim(), port);
        String hostName = parts[3].trim();
        int players = parseIntSafe(parts[4].trim(), 1);
        boolean started = "true".equalsIgnoreCase(parts[5].trim()) || "1".equals(parts[5].trim());
        int wave = parseIntSafe(parts[6].trim(), 1);

        if (code.isEmpty() || rmPort <= 0 || rmPort > 65535) return;
        if (hostName.isEmpty()) hostName = "Хост";
        if (players < 1) players = 1;
        if (wave < 1) wave = 1;

        long now = System.currentTimeMillis();
        String key = senderIp + ":" + rmPort + ":" + code;
        discoveredRooms.put(key, new DiscoveredRoom(code, senderIp, rmPort, hostName, players, started, wave, now));
    }

    // === Active Discovery (UDP WHOIS + Fast LAN /24 Sweep) ===

    private void runActiveDiscovery() {
        synchronized (scanLock) {
            long now = System.currentTimeMillis();
            if (scanInProgress || (now - lastScanEndMs) < SCAN_COOLDOWN_MS) {
                return;
            }
            scanInProgress = true;
        }

        ExecutorService scanPool = null;
        try {
            // 1. Instant UDP WHOIS broadcast
            sendUdpBroadcast("HRUM_WHOIS");

            // 2. Collect up to 2 LAN /24 subnets (skipping cellular/VPN/tunnel interfaces)
            List<String> subnets = getScanSubnetPrefixes();
            if (subnets.isEmpty()) {
                try {
                    Thread.sleep(220L);
                } catch (InterruptedException ignored) {
                    Thread.currentThread().interrupt();
                }
                return;
            }

            Set<String> localIps = getLocalIpSet();
            List<String> targets = new ArrayList<>(subnets.size() * 254);

            // Scan .1 (gateway / mobile hotspot host) FIRST for near-instant hotspot discovery
            for (String prefix : subnets) {
                String gw = prefix + "1";
                if (!localIps.contains(gw)) {
                    targets.add(gw);
                }
            }
            for (String prefix : subnets) {
                for (int host = 2; host <= 254; host++) {
                    String ip = prefix + host;
                    if (!localIps.contains(ip)) {
                        targets.add(ip);
                    }
                }
            }

            final long deadline = System.currentTimeMillis() + 1800L;
            scanPool = Executors.newFixedThreadPool(32, r -> {
                Thread t = new Thread(r, "HrumCoopScan");
                t.setDaemon(true);
                return t;
            });

            for (final String targetIp : targets) {
                scanPool.execute(() -> {
                    if (!running || System.currentTimeMillis() > deadline) {
                        return;
                    }
                    boolean open = false;
                    try (Socket s = new Socket()) {
                        s.connect(new InetSocketAddress(targetIp, port), 220);
                        open = true;
                    } catch (IOException ignored) {
                        // Host unreachable or port closed
                    }
                    if (open && running && System.currentTimeMillis() <= deadline + 400L) {
                        probePeerInfo(targetIp, port);
                    }
                });
            }

            scanPool.shutdown();
            long waitMs = Math.max(100L, deadline - System.currentTimeMillis());
            try {
                scanPool.awaitTermination(waitMs, TimeUnit.MILLISECONDS);
            } catch (InterruptedException ignored) {
                Thread.currentThread().interrupt();
            }
        } finally {
            if (scanPool != null) {
                scanPool.shutdownNow();
            }
            synchronized (scanLock) {
                scanInProgress = false;
                lastScanEndMs = System.currentTimeMillis();
            }
        }
    }

    private void probePeerInfo(String ip, int targetPort) {
        HttpURLConnection conn = null;
        try {
            URL url = new URL("http://" + ip + ":" + targetPort + "/api/coop/info?localOnly=1");
            conn = (HttpURLConnection) url.openConnection();
            conn.setRequestMethod("GET");
            conn.setConnectTimeout(350);
            conn.setReadTimeout(650);
            conn.setUseCaches(false);
            int status = conn.getResponseCode();
            if (status < 200 || status >= 300) {
                return;
            }
            String json = readStreamToString(conn.getInputStream(), 65536);
            String roomsRaw = extractJsonFieldRaw(json, "rooms");
            if (roomsRaw != null) {
                parseRoomsArray(roomsRaw, ip, targetPort);
            }
        } catch (Exception ignored) {
            // Ignore unreachable or non-HrumNorka peer
        } finally {
            if (conn != null) {
                conn.disconnect();
            }
        }
    }

    private void parseRoomsArray(String roomsRaw, String peerIp, int peerPort) {
        if (roomsRaw == null || roomsRaw.isEmpty()) return;
        int len = roomsRaw.length();
        int i = skipWs(roomsRaw, 0, len);
        if (i >= len || roomsRaw.charAt(i) != '[') return;
        i++;

        long now = System.currentTimeMillis();
        while (i < len) {
            i = skipWs(roomsRaw, i, len);
            if (i >= len || roomsRaw.charAt(i) == ']') break;
            if (roomsRaw.charAt(i) == ',') {
                i++;
                continue;
            }
            int elemEnd = findValueEnd(roomsRaw, i, len);
            if (elemEnd < 0) break;

            String elem = roomsRaw.substring(i, elemEnd).trim();
            i = elemEnd;

            if (!elem.startsWith("{")) continue;
            // Skip remote/relayed rooms to prevent discovery feedback loops
            String isLocalRaw = extractJsonFieldRaw(elem, "isLocal");
            if ("false".equals(isLocalRaw)) continue;

            String code = extractString(elem, "code", "").trim();
            if (code.isEmpty()) continue;
            String hostName = extractString(elem, "hostName", "Хост").trim();
            if (hostName.isEmpty()) hostName = "Хост";
            int players = Math.max(1, extractInt(elem, "players", 1));
            boolean started = "true".equals(extractJsonFieldRaw(elem, "started"));
            int wave = Math.max(1, extractInt(elem, "wave", 1));

            String key = peerIp + ":" + peerPort + ":" + code;
            discoveredRooms.put(key, new DiscoveredRoom(code, peerIp, peerPort, hostName, players, started, wave, now));
        }
    }

    private static boolean isExcludedInterfaceName(String name) {
        if (name == null) return false;
        String lower = name.toLowerCase(Locale.US);
        return lower.startsWith("rmnet")
            || lower.startsWith("ccmni")
            || lower.startsWith("pdp")
            || lower.startsWith("tun")
            || lower.startsWith("tap")
            || lower.startsWith("ppp")
            || lower.startsWith("dummy")
            || lower.startsWith("lo")
            || lower.startsWith("v4-");
    }

    private static boolean isPreferredLanInterfaceName(String name) {
        if (name == null) return false;
        String lower = name.toLowerCase(Locale.US);
        return lower.startsWith("wlan")
            || lower.startsWith("ap")
            || lower.startsWith("swlan")
            || lower.startsWith("eth");
    }

    private static boolean isPrivate172(String ip) {
        if (ip == null || !ip.startsWith("172.")) return false;
        int dot2 = ip.indexOf('.', 4);
        if (dot2 < 0) return false;
        int second = parseIntSafe(ip.substring(4, dot2), -1);
        return second >= 16 && second <= 31;
    }

    private static int lanPriority(String nicName, String ip) {
        int score = 0;
        if (isPreferredLanInterfaceName(nicName)) score += 100;
        if (ip.startsWith("192.168.")) score += 40;
        else if (isPrivate172(ip)) score += 25;
        else if (ip.startsWith("10.")) score += 15;
        return score;
    }

    private static final class ScoredStr {
        final int score;
        final String value;

        ScoredStr(int score, String value) {
            this.score = score;
            this.value = value;
        }
    }

    private static List<String> getScanSubnetPrefixes() {
        List<ScoredStr> candidates = new ArrayList<>();
        try {
            Enumeration<NetworkInterface> nics = NetworkInterface.getNetworkInterfaces();
            if (nics != null) {
                while (nics.hasMoreElements()) {
                    NetworkInterface nic = nics.nextElement();
                    if (!nic.isUp() || nic.isLoopback()) continue;
                    String nicName = nic.getName();
                    if (isExcludedInterfaceName(nicName)) continue;

                    Enumeration<InetAddress> addrs = nic.getInetAddresses();
                    while (addrs.hasMoreElements()) {
                        InetAddress addr = addrs.nextElement();
                        if (!(addr instanceof Inet4Address) || addr.isLoopbackAddress()) continue;
                        String ip = addr.getHostAddress();
                        if (ip == null || ip.startsWith("127.") || ip.startsWith("169.254.")) continue;
                        if (!(ip.startsWith("192.168.") || isPrivate172(ip) || ip.startsWith("10."))) continue;
                        int lastDot = ip.lastIndexOf('.');
                        if (lastDot < 0) continue;
                        String prefix = ip.substring(0, lastDot + 1);
                        candidates.add(new ScoredStr(lanPriority(nicName, ip), prefix));
                    }
                }
            }
        } catch (Exception ignored) {
            // Ignore network enumeration issues
        }

        Collections.sort(candidates, (a, b) -> Integer.compare(b.score, a.score));
        List<String> result = new ArrayList<>(2);
        for (ScoredStr entry : candidates) {
            String prefix = entry.value;
            if (!result.contains(prefix)) {
                result.add(prefix);
                if (result.size() >= 2) break;
            }
        }
        return result;
    }

    // === HTTP Client Handler ===

    private void handleClient(Socket socket) {
        try {
            socket.setTcpNoDelay(true);
            socket.setSoTimeout(SOCKET_TIMEOUT_MS);

            InputStream in = socket.getInputStream();
            OutputStream out = socket.getOutputStream();

            ByteArrayOutputStream mem = new ByteArrayOutputStream(4096);
            byte[] chunk = new byte[4096];
            int headerEnd = -1;

            while (headerEnd < 0 && mem.size() < MAX_HEADER_BYTES) {
                int n = in.read(chunk);
                if (n <= 0) {
                    break;
                }
                mem.write(chunk, 0, n);
                byte[] cur = mem.toByteArray();
                headerEnd = findHeaderEnd(cur, cur.length);
            }

            if (headerEnd < 0) {
                return;
            }

            byte[] initial = mem.toByteArray();
            String headerText = new String(initial, 0, headerEnd, StandardCharsets.ISO_8859_1);
            String[] lines = headerText.split("\r\n");
            if (lines.length == 0) {
                return;
            }

            String[] reqParts = lines[0].split(" ");
            if (reqParts.length < 2) {
                return;
            }
            String method = reqParts[0].toUpperCase(Locale.US);
            String rawTarget = reqParts[1];

            Map<String, String> headers = new HashMap<>();
            for (int i = 1; i < lines.length; i++) {
                int colon = lines[i].indexOf(':');
                if (colon > 0) {
                    String k = lines[i].substring(0, colon).trim().toLowerCase(Locale.US);
                    String v = lines[i].substring(colon + 1).trim();
                    headers.put(k, v);
                }
            }

            int contentLength = 0;
            String clVal = headers.get("content-length");
            if (clVal != null) {
                try {
                    contentLength = Math.max(0, Integer.parseInt(clVal));
                } catch (NumberFormatException ignored) {
                    contentLength = 0;
                }
            }
            if (contentLength > MAX_BODY_BYTES) {
                sendJson(out, 413, "Payload Too Large", "{\"ok\":false,\"error\":\"Payload too large\"}");
                return;
            }

            int bodyStart = headerEnd + 4;
            int totalNeeded = bodyStart + contentLength;
            String expectHdr = headers.get("expect");
            if (contentLength > 0 && mem.size() < totalNeeded && expectHdr != null
                    && expectHdr.toLowerCase(Locale.US).contains("100-continue")) {
                out.write("HTTP/1.1 100 Continue\r\n\r\n".getBytes(StandardCharsets.ISO_8859_1));
                out.flush();
            }
            while (mem.size() < totalNeeded) {
                int remaining = totalNeeded - mem.size();
                int toRead = Math.min(chunk.length, remaining);
                int n = in.read(chunk, 0, toRead);
                if (n <= 0) {
                    break;
                }
                mem.write(chunk, 0, n);
            }

            String bodyText = "";
            if (contentLength > 0) {
                byte[] allBytes = mem.toByteArray();
                int avail = Math.min(contentLength, Math.max(0, allBytes.length - bodyStart));
                if (avail > 0) {
                    bodyText = new String(allBytes, bodyStart, avail, StandardCharsets.UTF_8);
                }
            }

            if ("OPTIONS".equals(method)) {
                sendResponse(out, 204, "No Content", null, new byte[0]);
                return;
            }

            String cleanPath = rawTarget;
            String queryString = "";
            int qPos = cleanPath.indexOf('?');
            if (qPos >= 0) {
                queryString = cleanPath.substring(qPos + 1);
                cleanPath = cleanPath.substring(0, qPos);
            }

            if (cleanPath.startsWith("/api/coop/")) {
                handleApi(out, method, cleanPath, queryString, bodyText);
            } else if ("GET".equals(method)) {
                handleStaticAsset(out, cleanPath);
            } else {
                sendResponse(
                    out,
                    405,
                    "Method Not Allowed",
                    "text/plain; charset=utf-8",
                    "Method Not Allowed".getBytes(StandardCharsets.UTF_8)
                );
            }
        } catch (Exception ignored) {
            // Ignore transient client timeouts or disconnects
        } finally {
            closeQuietly(socket);
        }
    }

    private String buildInfoResponseJson(boolean localOnly) {
        cleanupRooms();
        List<String> ips = getLanIPv4Addresses();
        String primaryLanIp = ips.isEmpty() ? "" : ips.get(0);
        String localServerBase = primaryLanIp.isEmpty() ? "" : ("http://" + primaryLanIp + ":" + port);

        StringBuilder sb = new StringBuilder(512);
        sb.append("{\"ok\":true,\"port\":").append(port).append(",\"lanIps\":[");
        for (int i = 0; i < ips.size(); i++) {
            if (i > 0) sb.append(',');
            sb.append(jsonQuote(ips.get(i)));
        }
        sb.append("],\"rooms\":[");

        Set<String> seen = new HashSet<>();
        boolean first = true;
        for (Room rm : rooms.values()) {
            synchronized (rm) {
                String dedupKey = localServerBase + ":" + rm.code;
                seen.add(dedupKey);
                if (!first) sb.append(',');
                first = false;
                sb.append("{\"code\":").append(jsonQuote(rm.code))
                  .append(",\"hostName\":").append(jsonQuote(rm.hostName))
                  .append(",\"players\":").append(rm.guestConnected ? 2 : 1)
                  .append(",\"started\":").append(rm.started)
                  .append(",\"wave\":").append(rm.wave)
                  .append(",\"isLocal\":true")
                  .append(",\"ip\":").append(jsonQuote(primaryLanIp))
                  .append(",\"serverBase\":").append(jsonQuote(localServerBase))
                  .append('}');
            }
        }

        if (!localOnly) {
            long now = System.currentTimeMillis();
            for (Map.Entry<String, DiscoveredRoom> entry : discoveredRooms.entrySet()) {
                DiscoveredRoom dr = entry.getValue();
                if ((now - dr.lastSeenMs) > DISCOVERED_TTL_MS) {
                    discoveredRooms.remove(entry.getKey(), dr);
                    continue;
                }
                String remoteBase = "http://" + dr.ip + ":" + dr.port;
                String dedupKey = remoteBase + ":" + dr.code;
                if (!seen.add(dedupKey)) {
                    continue;
                }
                if (!first) sb.append(',');
                first = false;
                sb.append("{\"code\":").append(jsonQuote(dr.code))
                  .append(",\"hostName\":").append(jsonQuote(dr.hostName))
                  .append(",\"players\":").append(dr.players)
                  .append(",\"started\":").append(dr.started)
                  .append(",\"wave\":").append(dr.wave)
                  .append(",\"isLocal\":false")
                  .append(",\"ip\":").append(jsonQuote(dr.ip))
                  .append(",\"serverBase\":").append(jsonQuote(remoteBase))
                  .append('}');
            }
        }

        sb.append("]}");
        return sb.toString();
    }

    private void handleApi(OutputStream out, String method, String path, String queryString, String body) throws IOException {
        cleanupRooms();
        long now = System.currentTimeMillis();

        // 1. GET /api/coop/info
        if ("GET".equals(method) && "/api/coop/info".equals(path)) {
            boolean localOnly = "1".equals(extractQueryParam(queryString, "localOnly"));
            sendJson(out, 200, "OK", buildInfoResponseJson(localOnly));
            return;
        }

        // 1b. GET /api/coop/discover
        if ("GET".equals(method) && "/api/coop/discover".equals(path)) {
            runActiveDiscovery();
            sendJson(out, 200, "OK", buildInfoResponseJson(false));
            return;
        }

        // 1c. POST /api/coop/signal (Server-side ntfy.sh proxy without browser Origin header)
        if ("POST".equals(method) && "/api/coop/signal".equals(path)) {
            String topic = extractString(body, "topic", "").trim();
            String signalBody = extractString(body, "body", null);
            if (!SAFE_TOPIC_PATTERN.matcher(topic).matches() || signalBody == null || signalBody.length() > 65536) {
                sendJson(out, 400, "Bad Request", "{\"ok\":false,\"status\":400,\"error\":\"Некорректные параметры сигналинга\"}");
                return;
            }
            HttpURLConnection conn = null;
            try {
                URL url = new URL(NTFY_BASE_V2 + topic);
                conn = (HttpURLConnection) url.openConnection();
                conn.setRequestMethod("POST");
                conn.setConnectTimeout(3500);
                conn.setReadTimeout(4500);
                conn.setDoOutput(true);
                conn.setUseCaches(false);
                conn.setRequestProperty("Content-Type", "text/plain; charset=utf-8");
                conn.setRequestProperty("User-Agent", "HrumNorka/1.3");

                byte[] payloadBytes = signalBody.getBytes(StandardCharsets.UTF_8);
                conn.setFixedLengthStreamingMode(payloadBytes.length);
                try (OutputStream os = conn.getOutputStream()) {
                    os.write(payloadBytes);
                    os.flush();
                }

                int status = conn.getResponseCode();
                InputStream respStream = status >= 400 ? conn.getErrorStream() : conn.getInputStream();
                if (respStream != null) {
                    readStreamToString(respStream, 4096);
                }

                if (status >= 200 && status < 300) {
                    sendJson(out, 200, "OK", "{\"ok\":true,\"status\":" + status + "}");
                } else {
                    sendJson(out, 200, "OK", "{\"ok\":false,\"status\":" + status + ",\"error\":\"Ошибка сигналинга (" + status + ")\"}");
                }
            } catch (Exception e) {
                sendJson(out, 200, "OK", "{\"ok\":false,\"status\":0,\"error\":\"Нет связи с сервером сигналинга\"}");
            } finally {
                if (conn != null) conn.disconnect();
            }
            return;
        }

        // 1d. GET /api/coop/signal?topic=<topic>
        if ("GET".equals(method) && "/api/coop/signal".equals(path)) {
            String topic = extractQueryParam(queryString, "topic");
            if (topic == null || !SAFE_TOPIC_PATTERN.matcher(topic.trim()).matches()) {
                sendJson(out, 400, "Bad Request", "{\"ok\":false,\"status\":400,\"error\":\"Некорректный topic\"}");
                return;
            }
            topic = topic.trim();
            HttpURLConnection conn = null;
            try {
                URL url = new URL(NTFY_BASE_V2 + topic + "/raw?poll=1&since=10m");
                conn = (HttpURLConnection) url.openConnection();
                conn.setRequestMethod("GET");
                conn.setConnectTimeout(3500);
                conn.setReadTimeout(4500);
                conn.setUseCaches(false);
                conn.setRequestProperty("User-Agent", "HrumNorka/1.3");

                int status = conn.getResponseCode();
                if (status >= 200 && status < 300) {
                    String text = readStreamToString(conn.getInputStream(), 262144);
                    sendJson(out, 200, "OK", "{\"ok\":true,\"text\":" + jsonQuote(text) + "}");
                } else {
                    InputStream errStream = conn.getErrorStream();
                    if (errStream != null) readStreamToString(errStream, 4096);
                    sendJson(out, 200, "OK", "{\"ok\":false,\"status\":" + status + ",\"error\":\"Ошибка сигналинга (" + status + ")\"}");
                }
            } catch (Exception e) {
                sendJson(out, 200, "OK", "{\"ok\":false,\"status\":0,\"error\":\"Нет связи с сервером сигналинга\"}");
            } finally {
                if (conn != null) conn.disconnect();
            }
            return;
        }

        // 2. POST /api/coop/create
        if ("POST".equals(method) && "/api/coop/create".equals(path)) {
            String hostName = extractString(body, "hostName", "Хост").trim();
            if (hostName.isEmpty()) hostName = "Хост";
            if (hostName.length() > 24) hostName = hostName.substring(0, 24);

            String code = null;
            Room createdRoom = null;
            for (int attempt = 0; attempt < 50; attempt++) {
                String candidate = String.valueOf(1000 + rng.nextInt(9000));
                Room fresh = new Room(candidate, hostName, now);
                if (rooms.putIfAbsent(candidate, fresh) == null) {
                    code = candidate;
                    createdRoom = fresh;
                    break;
                }
            }
            if (code == null) {
                sendJson(out, 503, "Service Unavailable", "{\"ok\":false,\"error\":\"Нет свободных кодов комнат\"}");
                return;
            }
            if (createdRoom != null) {
                sendUdpBroadcast(formatRoomBeacon(createdRoom));
            }
            String resp = "{\"ok\":true,\"code\":" + jsonQuote(code) + ",\"role\":\"host\",\"playerId\":\"p1\"}";
            sendJson(out, 200, "OK", resp);
            return;
        }

        // 3. POST /api/coop/join
        if ("POST".equals(method) && "/api/coop/join".equals(path)) {
            String code = extractString(body, "code", "").trim();
            Room rm = rooms.get(code);
            if (rm == null) {
                sendJson(out, 404, "Not Found", "{\"ok\":false,\"error\":\"Комната не найдена\"}");
                return;
            }

            String guestName = extractString(body, "guestName", "Гость").trim();
            if (guestName.isEmpty()) guestName = "Гость";
            if (guestName.length() > 24) guestName = guestName.substring(0, 24);

            String hostName;
            synchronized (rm) {
                if (rm.guestConnected && (now - rm.guestLastSeen) > GUEST_STALE_MS) {
                    rm.guestConnected = false;
                    rm.guestName = "";
                    rm.guestInputJson = "null";
                }
                if (rm.guestConnected) {
                    sendJson(out, 409, "Conflict", "{\"ok\":false,\"error\":\"Комната уже заполнена (2/2)\"}");
                    return;
                }
                rm.guestConnected = true;
                rm.guestName = guestName;
                rm.guestLastSeen = now;
                rm.guestInputJson = "null";
                hostName = rm.hostName;
            }

            String resp = "{\"ok\":true,\"code\":" + jsonQuote(code)
                + ",\"role\":\"guest\",\"playerId\":\"p2\",\"hostName\":" + jsonQuote(hostName) + "}";
            sendJson(out, 200, "OK", resp);
            return;
        }

        // 4. POST /api/coop/host-sync
        if ("POST".equals(method) && "/api/coop/host-sync".equals(path)) {
            String code = extractString(body, "code", "").trim();
            Room rm = rooms.get(code);
            if (rm == null) {
                sendJson(out, 404, "Not Found", "{\"ok\":false,\"error\":\"room_not_found\"}");
                return;
            }

            String startedRaw = extractJsonFieldRaw(body, "started");
            String waveRaw = extractJsonFieldRaw(body, "wave");
            String mapVersionRaw = extractJsonFieldRaw(body, "mapVersion");
            String mapDataRaw = extractJsonFieldRaw(body, "mapData");
            String snapshotRaw = extractJsonFieldRaw(body, "snapshot");

            boolean guestConnected;
            String guestName;
            String guestInputJson;

            synchronized (rm) {
                rm.hostLastSeen = now;
                if (startedRaw != null) {
                    rm.started = "true".equals(startedRaw);
                }
                if (waveRaw != null) {
                    rm.wave = parseIntSafe(waveRaw, rm.wave);
                }
                if (mapDataRaw != null && !"null".equals(mapDataRaw)) {
                    rm.mapDataJson = mapDataRaw;
                    if (mapVersionRaw != null) {
                        rm.mapVersion = parseIntSafe(mapVersionRaw, rm.mapVersion);
                    }
                }
                if (snapshotRaw != null && !"null".equals(snapshotRaw)) {
                    rm.snapshotJson = snapshotRaw;
                }
                if (rm.guestConnected && (now - rm.guestLastSeen) > GUEST_STALE_MS) {
                    rm.guestConnected = false;
                    rm.guestName = "";
                    rm.guestInputJson = "null";
                }
                guestConnected = rm.guestConnected;
                guestName = rm.guestName;
                guestInputJson = rm.guestInputJson != null ? rm.guestInputJson : "null";
            }

            String resp = "{\"ok\":true,\"guestConnected\":" + guestConnected
                + ",\"guestName\":" + jsonQuote(guestName)
                + ",\"guestInput\":" + guestInputJson + "}";
            sendJson(out, 200, "OK", resp);
            return;
        }

        // 5. POST /api/coop/guest-sync
        if ("POST".equals(method) && "/api/coop/guest-sync".equals(path)) {
            String code = extractString(body, "code", "").trim();
            Room rm = rooms.get(code);
            if (rm == null) {
                sendJson(out, 200, "OK", "{\"ok\":true,\"hostAlive\":false,\"error\":\"room_closed\"}");
                return;
            }

            String inputRaw = extractJsonFieldRaw(body, "input");
            int lastMapVersion = extractInt(body, "lastMapVersion", -1);

            boolean hostAlive;
            boolean started;
            int mapVersion;
            String sendMapData = null;
            String snapshotJson;

            synchronized (rm) {
                rm.guestLastSeen = now;
                rm.guestConnected = true;
                if (inputRaw != null) {
                    rm.guestInputJson = inputRaw;
                }
                hostAlive = (now - rm.hostLastSeen) <= HOST_ALIVE_MS;
                started = rm.started;
                mapVersion = rm.mapVersion;
                if (rm.mapDataJson != null && rm.mapVersion != lastMapVersion) {
                    sendMapData = rm.mapDataJson;
                }
                snapshotJson = rm.snapshotJson != null ? rm.snapshotJson : "null";
            }

            StringBuilder sb = new StringBuilder(snapshotJson.length() + (sendMapData != null ? sendMapData.length() : 0) + 128);
            sb.append("{\"ok\":true,\"hostAlive\":").append(hostAlive)
              .append(",\"started\":").append(started)
              .append(",\"mapVersion\":").append(mapVersion);
            if (sendMapData != null) {
                sb.append(",\"mapData\":").append(sendMapData);
            }
            sb.append(",\"snapshot\":").append(snapshotJson).append('}');
            sendJson(out, 200, "OK", sb.toString());
            return;
        }

        // 6. POST /api/coop/leave
        if ("POST".equals(method) && "/api/coop/leave".equals(path)) {
            String code = extractString(body, "code", "").trim();
            String role = extractString(body, "role", "").trim();
            Room rm = rooms.get(code);
            if (rm != null) {
                if ("host".equals(role)) {
                    rooms.remove(code);
                } else {
                    synchronized (rm) {
                        rm.guestConnected = false;
                        rm.guestName = "";
                        rm.guestInputJson = "null";
                    }
                }
            }
            sendJson(out, 200, "OK", "{\"ok\":true}");
            return;
        }

        sendJson(out, 404, "Not Found", "{\"ok\":false,\"error\":\"API endpoint not found\"}");
    }

    private void handleStaticAsset(OutputStream out, String cleanPath) throws IOException {
        String decoded;
        try {
            decoded = URLDecoder.decode(cleanPath, "UTF-8");
        } catch (Exception e) {
            sendResponse(out, 400, "Bad Request", "text/plain; charset=utf-8", "Bad Request".getBytes(StandardCharsets.UTF_8));
            return;
        }

        String rel = decoded;
        while (rel.startsWith("/")) {
            rel = rel.substring(1);
        }
        if (rel.isEmpty() || "index.html".equals(rel) || "play.html".equals(rel)) {
            rel = "index.html";
        }
        if (rel.contains("..") || rel.contains("\\")) {
            sendResponse(out, 403, "Forbidden", "text/plain; charset=utf-8", "Forbidden".getBytes(StandardCharsets.UTF_8));
            return;
        }

        String assetPath = "www/" + rel;
        try (InputStream is = assetManager.open(assetPath)) {
            ByteArrayOutputStream buf = new ByteArrayOutputStream(16384);
            byte[] tmp = new byte[8192];
            int n;
            while ((n = is.read(tmp)) > 0) {
                buf.write(tmp, 0, n);
            }
            sendResponse(out, 200, "OK", guessMimeType(rel), buf.toByteArray());
        } catch (IOException e) {
            sendResponse(out, 404, "Not Found", "text/plain; charset=utf-8", "404 Not Found".getBytes(StandardCharsets.UTF_8));
        }
    }

    private void cleanupRooms() {
        long now = System.currentTimeMillis();
        for (Map.Entry<String, Room> entry : rooms.entrySet()) {
            Room rm = entry.getValue();
            boolean expired = false;
            synchronized (rm) {
                if ((now - rm.hostLastSeen) > ROOM_TIMEOUT_MS) {
                    expired = true;
                } else if (rm.guestConnected && (now - rm.guestLastSeen) > GUEST_STALE_MS) {
                    rm.guestConnected = false;
                    rm.guestName = "";
                    rm.guestInputJson = "null";
                }
            }
            if (expired) {
                rooms.remove(entry.getKey(), rm);
            }
        }
        for (Map.Entry<String, DiscoveredRoom> entry : discoveredRooms.entrySet()) {
            DiscoveredRoom dr = entry.getValue();
            if ((now - dr.lastSeenMs) > DISCOVERED_TTL_MS) {
                discoveredRooms.remove(entry.getKey(), dr);
            }
        }
    }

    private static List<String> getLanIPv4Addresses() {
        List<ScoredStr> scored = new ArrayList<>();
        try {
            Enumeration<NetworkInterface> nics = NetworkInterface.getNetworkInterfaces();
            if (nics != null) {
                while (nics.hasMoreElements()) {
                    NetworkInterface nic = nics.nextElement();
                    if (!nic.isUp() || nic.isLoopback()) continue;
                    String nicName = nic.getName();
                    if (isExcludedInterfaceName(nicName)) continue;
                    Enumeration<InetAddress> addrs = nic.getInetAddresses();
                    while (addrs.hasMoreElements()) {
                        InetAddress addr = addrs.nextElement();
                        if (!(addr instanceof Inet4Address) || addr.isLoopbackAddress()) continue;
                        String ip = addr.getHostAddress();
                        if (ip == null || ip.startsWith("127.") || ip.startsWith("169.254.")) continue;
                        scored.add(new ScoredStr(lanPriority(nicName, ip), ip));
                    }
                }
            }
        } catch (Exception ignored) {
            // Ignore network interface enumeration issues
        }
        Collections.sort(scored, (a, b) -> Integer.compare(b.score, a.score));
        List<String> result = new ArrayList<>(scored.size());
        for (ScoredStr entry : scored) {
            if (!result.contains(entry.value)) {
                result.add(entry.value);
            }
        }
        return result;
    }

    private static Set<String> getLocalIpSet() {
        Set<String> set = new HashSet<>();
        set.add("127.0.0.1");
        try {
            Enumeration<NetworkInterface> nics = NetworkInterface.getNetworkInterfaces();
            if (nics != null) {
                while (nics.hasMoreElements()) {
                    NetworkInterface nic = nics.nextElement();
                    Enumeration<InetAddress> addrs = nic.getInetAddresses();
                    while (addrs.hasMoreElements()) {
                        InetAddress addr = addrs.nextElement();
                        if (addr instanceof Inet4Address) {
                            String ip = addr.getHostAddress();
                            if (ip != null) set.add(ip);
                        }
                    }
                }
            }
        } catch (Exception ignored) {
            // Ignore
        }
        return set;
    }

    private static String extractQueryParam(String query, String key) {
        if (query == null || query.isEmpty() || key == null) return null;
        String[] pairs = query.split("&");
        for (String pair : pairs) {
            int eq = pair.indexOf('=');
            String k = eq >= 0 ? pair.substring(0, eq) : pair;
            String v = eq >= 0 ? pair.substring(eq + 1) : "";
            try {
                k = URLDecoder.decode(k, "UTF-8");
                if (key.equals(k)) {
                    return URLDecoder.decode(v, "UTF-8");
                }
            } catch (Exception ignored) {
                if (key.equals(k)) {
                    return v;
                }
            }
        }
        return null;
    }

    private static String readStreamToString(InputStream is, int maxBytes) throws IOException {
        if (is == null) return "";
        try (InputStream in = is) {
            ByteArrayOutputStream buf = new ByteArrayOutputStream(1024);
            byte[] tmp = new byte[4096];
            int total = 0;
            int n;
            while (total < maxBytes && (n = in.read(tmp, 0, Math.min(tmp.length, maxBytes - total))) > 0) {
                buf.write(tmp, 0, n);
                total += n;
            }
            return new String(buf.toByteArray(), StandardCharsets.UTF_8);
        }
    }

    private static String guessMimeType(String path) {
        String lower = path.toLowerCase(Locale.US);
        if (lower.endsWith(".html")) return "text/html; charset=utf-8";
        if (lower.endsWith(".js")) return "application/javascript; charset=utf-8";
        if (lower.endsWith(".css")) return "text/css; charset=utf-8";
        if (lower.endsWith(".json")) return "application/json; charset=utf-8";
        if (lower.endsWith(".png")) return "image/png";
        if (lower.endsWith(".svg")) return "image/svg+xml";
        if (lower.endsWith(".ico")) return "image/x-icon";
        return "application/octet-stream";
    }

    private static int findHeaderEnd(byte[] buf, int len) {
        for (int i = 0; i <= len - 4; i++) {
            if (buf[i] == 13 && buf[i + 1] == 10 && buf[i + 2] == 13 && buf[i + 3] == 10) {
                return i;
            }
        }
        return -1;
    }

    private static void sendJson(OutputStream out, int code, String status, String json) throws IOException {
        sendResponse(out, code, status, "application/json; charset=utf-8", json.getBytes(StandardCharsets.UTF_8));
    }

    private static void sendResponse(OutputStream out, int code, String status, String contentType, byte[] body) throws IOException {
        StringBuilder sb = new StringBuilder(256);
        sb.append("HTTP/1.1 ").append(code).append(' ').append(status).append("\r\n");
        sb.append("Access-Control-Allow-Origin: *\r\n");
        sb.append("Access-Control-Allow-Methods: GET, POST, OPTIONS\r\n");
        sb.append("Access-Control-Allow-Headers: Content-Type\r\n");
        sb.append("Cache-Control: no-store\r\n");
        if (contentType != null && !contentType.isEmpty()) {
            sb.append("Content-Type: ").append(contentType).append("\r\n");
        }
        sb.append("Content-Length: ").append(body.length).append("\r\n");
        sb.append("Connection: close\r\n\r\n");

        out.write(sb.toString().getBytes(StandardCharsets.ISO_8859_1));
        if (body.length > 0) {
            out.write(body);
        }
        out.flush();
    }

    // === Lightweight Self-Contained Top-Level JSON Field Extractor ===

    private static String extractJsonFieldRaw(String json, String targetKey) {
        if (json == null || json.isEmpty()) return null;
        int len = json.length();
        int i = skipWs(json, 0, len);
        if (i >= len || json.charAt(i) != '{') return null;
        i++;

        while (i < len) {
            i = skipWs(json, i, len);
            if (i >= len || json.charAt(i) == '}') return null;
            if (json.charAt(i) == ',') {
                i++;
                continue;
            }
            if (json.charAt(i) != '"') return null;

            int keyEnd = findStringEnd(json, i, len);
            if (keyEnd < 0) return null;
            String key = unescapeJsonString(json.substring(i + 1, keyEnd));
            i = skipWs(json, keyEnd + 1, len);
            if (i >= len || json.charAt(i) != ':') return null;
            i = skipWs(json, i + 1, len);
            if (i >= len) return null;

            int valStart = i;
            int valEnd = findValueEnd(json, valStart, len);
            if (valEnd < 0) return null;

            if (targetKey.equals(key)) {
                return json.substring(valStart, valEnd).trim();
            }
            i = valEnd;
        }
        return null;
    }

    private static int skipWs(String s, int i, int len) {
        while (i < len) {
            char c = s.charAt(i);
            if (c != ' ' && c != '\t' && c != '\r' && c != '\n') break;
            i++;
        }
        return i;
    }

    private static int findStringEnd(String s, int quoteStart, int len) {
        int i = quoteStart + 1;
        while (i < len) {
            char c = s.charAt(i);
            if (c == '\\') {
                i += 2;
                continue;
            }
            if (c == '"') {
                return i;
            }
            i++;
        }
        return -1;
    }

    private static int findValueEnd(String s, int start, int len) {
        char first = s.charAt(start);
        if (first == '"') {
            int end = findStringEnd(s, start, len);
            return end < 0 ? -1 : end + 1;
        }
        if (first == '{' || first == '[') {
            int depth = 0;
            boolean inStr = false;
            for (int i = start; i < len; i++) {
                char c = s.charAt(i);
                if (inStr) {
                    if (c == '\\') {
                        i++;
                    } else if (c == '"') {
                        inStr = false;
                    }
                } else {
                    if (c == '"') {
                        inStr = true;
                    } else if (c == '{' || c == '[') {
                        depth++;
                    } else if (c == '}' || c == ']') {
                        depth--;
                        if (depth == 0) {
                            return i + 1;
                        }
                    }
                }
            }
            return -1;
        }
        // Primitive token: number, true, false, null
        int i = start;
        while (i < len) {
            char c = s.charAt(i);
            if (c == ',' || c == '}' || c == ']' || c == ' ' || c == '\t' || c == '\r' || c == '\n') {
                break;
            }
            i++;
        }
        return i;
    }

    private static String extractString(String json, String key, String defVal) {
        String raw = extractJsonFieldRaw(json, key);
        if (raw == null || raw.length() < 2 || raw.charAt(0) != '"' || raw.charAt(raw.length() - 1) != '"') {
            return defVal;
        }
        return unescapeJsonString(raw.substring(1, raw.length() - 1));
    }

    private static int extractInt(String json, String key, int defVal) {
        String raw = extractJsonFieldRaw(json, key);
        return raw == null ? defVal : parseIntSafe(raw, defVal);
    }

    private static int parseIntSafe(String raw, int defVal) {
        try {
            return (int) Math.round(Double.parseDouble(raw));
        } catch (NumberFormatException ignored) {
            return defVal;
        }
    }

    private static String unescapeJsonString(String raw) {
        if (raw.indexOf('\\') < 0) return raw;
        StringBuilder sb = new StringBuilder(raw.length());
        int len = raw.length();
        for (int i = 0; i < len; i++) {
            char c = raw.charAt(i);
            if (c == '\\' && i + 1 < len) {
                char next = raw.charAt(++i);
                switch (next) {
                    case '"': sb.append('"'); break;
                    case '\\': sb.append('\\'); break;
                    case '/': sb.append('/'); break;
                    case 'b': sb.append('\b'); break;
                    case 'f': sb.append('\f'); break;
                    case 'n': sb.append('\n'); break;
                    case 'r': sb.append('\r'); break;
                    case 't': sb.append('\t'); break;
                    case 'u':
                        if (i + 4 < len) {
                            String hex = raw.substring(i + 1, i + 5);
                            try {
                                sb.append((char) Integer.parseInt(hex, 16));
                                i += 4;
                            } catch (NumberFormatException ignored) {
                                sb.append('u');
                            }
                        } else {
                            sb.append('u');
                        }
                        break;
                    default:
                        sb.append(next);
                        break;
                }
            } else {
                sb.append(c);
            }
        }
        return sb.toString();
    }

    private static String jsonQuote(String s) {
        if (s == null) return "null";
        StringBuilder sb = new StringBuilder(s.length() + 2);
        sb.append('"');
        for (int i = 0; i < s.length(); i++) {
            char c = s.charAt(i);
            switch (c) {
                case '"': sb.append("\\\""); break;
                case '\\': sb.append("\\\\"); break;
                case '\b': sb.append("\\b"); break;
                case '\f': sb.append("\\f"); break;
                case '\n': sb.append("\\n"); break;
                case '\r': sb.append("\\r"); break;
                case '\t': sb.append("\\t"); break;
                default:
                    if (c < 0x20) {
                        sb.append(String.format(Locale.US, "\\u%04x", (int) c));
                    } else {
                        sb.append(c);
                    }
                    break;
            }
        }
        sb.append('"');
        return sb.toString();
    }

    private static void closeQuietly(Socket s) {
        if (s != null) {
            try { s.close(); } catch (IOException ignored) {}
        }
    }

    private static void closeQuietly(ServerSocket ss) {
        if (ss != null) {
            try { ss.close(); } catch (IOException ignored) {}
        }
    }

    private static void closeQuietly(DatagramSocket ds) {
        if (ds != null) {
            try { ds.close(); } catch (Exception ignored) {}
        }
    }
}
