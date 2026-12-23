package com.hrumnorka.game;

import android.content.res.AssetManager;

import java.io.BufferedInputStream;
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
import java.net.SocketTimeoutException;
import java.net.URL;
import java.net.URLDecoder;
import java.nio.charset.StandardCharsets;
import java.util.ArrayList;
import java.util.Collections;
import java.util.Enumeration;
import java.util.HashMap;
import java.util.HashSet;
import java.util.Iterator;
import java.util.LinkedHashMap;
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
import java.util.concurrent.LinkedBlockingQueue;
import java.util.concurrent.ThreadFactory;
import java.util.concurrent.ThreadPoolExecutor;
import java.util.concurrent.TimeUnit;
import java.util.concurrent.atomic.AtomicBoolean;
import java.util.concurrent.atomic.AtomicReference;
import java.util.regex.Pattern;

/**
 * High-performance built-in HTTP/1.1 Keep-Alive + 4-Player LAN Co-op + UDP Discovery + P2P Signal Proxy server.
 * Pure JDK classes only, compatible with Java 17 / Android minSdk 23 / compileSdk 34.
 */
public class LocalCoopServer {
    private static final int MAX_HEADER_BYTES = 16 * 1024;
    private static final int MAX_BODY_BYTES = 4 * 1024 * 1024;
    private static final int SOCKET_TIMEOUT_MS = 15000;
    private static final int MAX_KEEPALIVE_REQUESTS = 500;
    private static final long ROOM_TIMEOUT_MS = 20_000L;
    private static final long GUEST_RECONNECTING_MS = 4_500L;
    private static final long GUEST_STALE_MS = 9_000L;
    private static final long HOST_ALIVE_MS = 9_500L;
    private static final long EVENT_TTL_MS = 8_000L;

    private static final int MAX_PLAYERS = 4;
    private static final String[] GUEST_SLOTS = new String[]{"p2", "p3", "p4"};

    private static final int DISCOVERY_PORT = 5174;
    private static final long DISCOVERED_TTL_MS = 7000L;
    private static final long SCAN_COOLDOWN_MS = 2200L;
    private static final long DIR_REFRESH_INTERVAL_MS = 45_000L;
    private static final Pattern SAFE_TOPIC_PATTERN = Pattern.compile("^[A-Za-z0-9_-]{3,80}$");
    private static final Pattern SAFE_CODE_PATTERN = Pattern.compile("^[0-9]{3,8}$");
    private static final Pattern IPV4_PATTERN = Pattern.compile("^(?:[0-9]{1,3}\\.){3}[0-9]{1,3}$");
    private static final String NTFY_BASE_V2 = "https://ntfy.sh/hrumnorka-p2p-v2-";
    private static final String NTFY_LAN_DIR_BASE = "https://ntfy.sh/hrumnorka-lan-v1-";
    private static final String USER_AGENT = "HrumNorka/1.7";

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
    private ExecutorService dirExecutor;
    private boolean scanInProgress = false;
    private long lastScanEndMs = 0L;

    private static final class RoomEvent {
        final long seq;
        final String type;
        final String playerId;
        final String name;
        final long ts;

        RoomEvent(long seq, String type, String playerId, String name, long ts) {
            this.seq = seq;
            this.type = type;
            this.playerId = playerId;
            this.name = name != null ? name : "";
            this.ts = ts;
        }
    }

    private static final class GuestSlot {
        final String playerId;
        String name;
        String skinId;
        String clientId;
        String sessionToken;
        String inputJson;
        long lastInputSeq = 0L;
        boolean reconnecting = false;
        long lastSeen;

        GuestSlot(String playerId, String name, String skinId, String clientId, String sessionToken, long now) {
            this.playerId = playerId;
            this.name = name;
            this.skinId = skinId != null ? skinId : "";
            this.clientId = clientId != null ? clientId : "";
            this.sessionToken = sessionToken != null ? sessionToken : "";
            this.inputJson = "null";
            this.lastSeen = now;
        }
    }

    private static final class Room {
        final String code;
        String hostName;
        String hostToken;
        final LinkedHashMap<String, GuestSlot> guests = new LinkedHashMap<>();
        final List<RoomEvent> recentEvents = new ArrayList<>();
        boolean started = false;
        int wave = 1;
        int mapVersion = 0;
        String mapDataJson = null;
        String snapshotJson = "null";
        long lastSnapshotSeq = 0L;
        long nextEventSeq = 0L;
        long hostLastSeen;
        long lastDirPublishMs = 0L;

        Room(String code, String hostName, String hostToken, long now) {
            this.code = code;
            this.hostName = hostName;
            this.hostToken = hostToken != null ? hostToken : "";
            this.hostLastSeen = now;
        }
    }

    private static final class DiscoveredRoom {
        final String code;
        final String ip;
        final int port;
        final String hostName;
        final int players;
        final int maxPlayers;
        final boolean started;
        final int wave;
        final long lastSeenMs;

        DiscoveredRoom(String code, String ip, int port, String hostName, int players, int maxPlayers, boolean started, int wave, long lastSeenMs) {
            this.code = code;
            this.ip = ip;
            this.port = port;
            this.hostName = hostName;
            this.players = players;
            this.maxPlayers = maxPlayers;
            this.started = started;
            this.wave = wave;
            this.lastSeenMs = lastSeenMs;
        }
    }

    private static final class ScoredStr {
        final int score;
        final String value;

        ScoredStr(int score, String value) {
            this.score = score;
            this.value = value;
        }
    }

    private static final class SubnetInfo {
        final int score;
        final String prefix;
        final int ownOctet;

        SubnetInfo(int score, String prefix, int ownOctet) {
            this.score = score;
            this.prefix = prefix;
            this.ownOctet = ownOctet;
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

        ThreadFactory workerFactory = new ThreadFactory() {
            @Override
            public Thread newThread(Runnable r) {
                Thread t = new Thread(r, "HrumCoopWorker");
                t.setDaemon(true);
                return t;
            }
        };
        workerPool = new ThreadPoolExecutor(
            8,
            48,
            30L,
            TimeUnit.SECONDS,
            new LinkedBlockingQueue<Runnable>(128),
            workerFactory,
            new ThreadPoolExecutor.CallerRunsPolicy()
        );
        dirExecutor = Executors.newSingleThreadExecutor(new ThreadFactory() {
            @Override
            public Thread newThread(Runnable r) {
                Thread t = new Thread(r, "HrumCoopDirPub");
                t.setDaemon(true);
                return t;
            }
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
        if (dirExecutor != null) {
            dirExecutor.shutdownNow();
            dirExecutor = null;
        }
        if (acceptThread != null) {
            acceptThread.interrupt();
            acceptThread = null;
        }
        rooms.clear();
        discoveredRooms.clear();
    }

    // === 4-Player Guest Slot & Event Helpers ===

    private String generateSessionToken() {
        long a = Math.abs(rng.nextLong());
        long b = System.nanoTime() ^ rng.nextLong();
        return Long.toHexString(a) + Long.toHexString(Math.abs(b));
    }

    private static void pushRoomEvent(Room rm, String type, String playerId, String name, long now) {
        if (rm == null || type == null) return;
        rm.nextEventSeq++;
        rm.recentEvents.add(new RoomEvent(rm.nextEventSeq, type, playerId != null ? playerId : "", name != null ? name : "", now));
        while (rm.recentEvents.size() > 24) {
            rm.recentEvents.remove(0);
        }
    }

    private static void pruneRoomEvents(Room rm, long now) {
        Iterator<RoomEvent> it = rm.recentEvents.iterator();
        while (it.hasNext()) {
            RoomEvent ev = it.next();
            if ((now - ev.ts) > EVENT_TTL_MS) {
                it.remove();
            }
        }
    }

    private static void appendEventsJson(StringBuilder sb, Room rm, long now) {
        pruneRoomEvents(rm, now);
        sb.append('[');
        for (int i = 0; i < rm.recentEvents.size(); i++) {
            RoomEvent ev = rm.recentEvents.get(i);
            if (i > 0) sb.append(',');
            sb.append("{\"seq\":").append(ev.seq)
              .append(",\"type\":").append(jsonQuote(ev.type))
              .append(",\"playerId\":").append(jsonQuote(ev.playerId))
              .append(",\"name\":").append(jsonQuote(ev.name))
              .append(",\"ts\":").append(ev.ts)
              .append('}');
        }
        sb.append(']');
    }

    private static void pruneStaleGuests(Room rm, long now) {
        Iterator<Map.Entry<String, GuestSlot>> it = rm.guests.entrySet().iterator();
        while (it.hasNext()) {
            GuestSlot slot = it.next().getValue();
            long age = now - slot.lastSeen;
            if (age > GUEST_STALE_MS) {
                it.remove();
                pushRoomEvent(rm, "left", slot.playerId, slot.name, now);
            } else if (age > GUEST_RECONNECTING_MS && !slot.reconnecting) {
                slot.reconnecting = true;
                pushRoomEvent(rm, "reconnecting", slot.playerId, slot.name, now);
            }
        }
        pruneRoomEvents(rm, now);
    }

    private static GuestSlot findGuestSlot(Room rm, String sessionToken, String clientId, String playerId) {
        if (sessionToken != null && !sessionToken.isEmpty()) {
            for (GuestSlot candidate : rm.guests.values()) {
                if (sessionToken.equals(candidate.sessionToken)) {
                    return candidate;
                }
            }
        }
        if (clientId != null && !clientId.isEmpty()) {
            for (GuestSlot candidate : rm.guests.values()) {
                if (clientId.equals(candidate.clientId)) {
                    return candidate;
                }
            }
        }
        if (playerId != null && !playerId.isEmpty()) {
            GuestSlot byPid = rm.guests.get(playerId);
            if (byPid != null) {
                boolean tokOk = (byPid.sessionToken == null || byPid.sessionToken.isEmpty())
                    || (sessionToken == null || sessionToken.isEmpty())
                    || sessionToken.equals(byPid.sessionToken);
                boolean cidOk = (byPid.clientId == null || byPid.clientId.isEmpty())
                    || (clientId == null || clientId.isEmpty())
                    || clientId.equals(byPid.clientId);
                if (tokOk && cidOk) {
                    if ((byPid.clientId == null || byPid.clientId.isEmpty()) && clientId != null && !clientId.isEmpty()) {
                        byPid.clientId = clientId;
                    }
                    if ((byPid.sessionToken == null || byPid.sessionToken.isEmpty()) && sessionToken != null && !sessionToken.isEmpty()) {
                        byPid.sessionToken = sessionToken;
                    }
                    return byPid;
                }
            }
        }
        return null;
    }

    private static boolean isValidGuestSlot(String playerId) {
        return "p2".equals(playerId) || "p3".equals(playerId) || "p4".equals(playerId);
    }

    private static String defaultNameForSlot(String playerId) {
        if ("p3".equals(playerId)) return "Игрок 3";
        if ("p4".equals(playerId)) return "Игрок 4";
        return "Игрок 2";
    }

    private static String normalizeGuestName(String rawName, String slotId) {
        String name = rawName == null ? "" : rawName.trim();
        if (name.isEmpty() || "Гость".equalsIgnoreCase(name) || "Друг".equalsIgnoreCase(name)) {
            return defaultNameForSlot(slotId);
        }
        if (name.length() > 24) {
            return name.substring(0, 24);
        }
        return name;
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
                    long now = System.currentTimeMillis();
                    for (Room rm : rooms.values()) {
                        boolean needRefresh;
                        synchronized (rm) {
                            needRefresh = (now - rm.lastDirPublishMs) >= DIR_REFRESH_INTERVAL_MS;
                        }
                        if (needRefresh) {
                            publishRoomToDirectoryAsync(rm);
                        }
                    }
                }
            }
        }, "HrumCoopUdpSend");
        udpSendThread.setDaemon(true);
        udpSendThread.start();
    }

    private String formatRoomBeacon(Room rm) {
        long now = System.currentTimeMillis();
        synchronized (rm) {
            pruneStaleGuests(rm, now);
            String safeName = rm.hostName == null ? "Хост" : rm.hostName;
            safeName = safeName.replace('|', ' ').replace('\r', ' ').replace('\n', ' ').trim();
            if (safeName.isEmpty()) safeName = "Хост";
            int players = 1 + rm.guests.size();
            return "HRUM_ROOM|" + rm.code + "|" + port + "|" + safeName + "|" + players + "|" + rm.started + "|" + rm.wave + "|" + MAX_PLAYERS;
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
        int maxPlayers = parts.length >= 8 ? parseIntSafe(parts[7].trim(), MAX_PLAYERS) : MAX_PLAYERS;

        if (code.isEmpty() || rmPort <= 0 || rmPort > 65535) return;
        if (hostName.isEmpty()) hostName = "Хост";
        if (players < 1) players = 1;
        if (maxPlayers < 2) maxPlayers = MAX_PLAYERS;
        if (wave < 1) wave = 1;

        long now = System.currentTimeMillis();
        String key = senderIp + ":" + rmPort + ":" + code;
        discoveredRooms.put(key, new DiscoveredRoom(code, senderIp, rmPort, hostName, players, maxPlayers, started, wave, now));
    }

    // === Instant Server-Side LAN Directory (by 4-digit code) ===

    private void publishRoomToDirectoryAsync(final Room rm) {
        if (rm == null) return;
        final List<String> ips = getLanIPv4Addresses();
        if (ips.isEmpty()) return;

        final String code;
        final String safeName;
        synchronized (rm) {
            rm.lastDirPublishMs = System.currentTimeMillis();
            code = rm.code;
            String raw = rm.hostName == null ? "Хост" : rm.hostName;
            raw = raw.replace('|', ' ').replace('\r', ' ').replace('\n', ' ').trim();
            safeName = raw.isEmpty() ? "Хост" : raw;
        }

        StringBuilder ipCsv = new StringBuilder();
        int limit = Math.min(ips.size(), 6);
        for (int i = 0; i < limit; i++) {
            if (i > 0) ipCsv.append(',');
            ipCsv.append(ips.get(i));
        }
        final String payload = "HRUM_LAN|" + code + "|" + port + "|" + safeName + "|" + ipCsv.toString();

        ExecutorService exec = dirExecutor;
        if (exec == null || exec.isShutdown()) return;
        exec.execute(new Runnable() {
            @Override
            public void run() {
                HttpURLConnection conn = null;
                try {
                    URL url = new URL(NTFY_LAN_DIR_BASE + code);
                    conn = (HttpURLConnection) url.openConnection();
                    conn.setRequestMethod("POST");
                    conn.setConnectTimeout(2500);
                    conn.setReadTimeout(3000);
                    conn.setDoOutput(true);
                    conn.setUseCaches(false);
                    conn.setRequestProperty("Content-Type", "text/plain; charset=utf-8");
                    conn.setRequestProperty("User-Agent", USER_AGENT);

                    byte[] payloadBytes = payload.getBytes(StandardCharsets.UTF_8);
                    conn.setFixedLengthStreamingMode(payloadBytes.length);
                    try (OutputStream os = conn.getOutputStream()) {
                        os.write(payloadBytes);
                        os.flush();
                    }

                    int status = conn.getResponseCode();
                    InputStream respStream = status >= 400 ? conn.getErrorStream() : conn.getInputStream();
                    if (respStream != null) {
                        readStreamToString(respStream, 2048);
                    }
                } catch (Exception ignored) {
                    // Offline hotspot or blocked internet: silently ignore
                } finally {
                    if (conn != null) conn.disconnect();
                }
            }
        });
    }

    private DiscoveredRoom findFreshDiscoveredByCode(String code, long now) {
        for (Map.Entry<String, DiscoveredRoom> entry : discoveredRooms.entrySet()) {
            DiscoveredRoom dr = entry.getValue();
            if ((now - dr.lastSeenMs) > DISCOVERED_TTL_MS) {
                discoveredRooms.remove(entry.getKey(), dr);
                continue;
            }
            if (code.equals(dr.code)) {
                return dr;
            }
        }
        return null;
    }

    private DiscoveredRoom probePeerForCode(String ip, int targetPort, String targetCode, int connectMs, int readMs) {
        HttpURLConnection conn = null;
        try {
            URL url = new URL("http://" + ip + ":" + targetPort + "/api/coop/info?localOnly=1");
            conn = (HttpURLConnection) url.openConnection();
            conn.setRequestMethod("GET");
            conn.setConnectTimeout(connectMs);
            conn.setReadTimeout(readMs);
            conn.setUseCaches(false);
            int status = conn.getResponseCode();
            if (status < 200 || status >= 300) {
                return null;
            }
            String json = readStreamToString(conn.getInputStream(), 65536);
            String roomsRaw = extractJsonFieldRaw(json, "rooms");
            if (roomsRaw != null) {
                parseRoomsArray(roomsRaw, ip, targetPort);
                return discoveredRooms.get(ip + ":" + targetPort + ":" + targetCode);
            }
        } catch (Exception ignored) {
            // Peer unreachable or blocked by AP Isolation
        } finally {
            if (conn != null) {
                conn.disconnect();
            }
        }
        return null;
    }

    private String resolveRoomByCodeJson(String code) {
        long now = System.currentTimeMillis();

        // 1. Check local rooms first
        Room localRoom = rooms.get(code);
        if (localRoom != null) {
            List<String> ips = getLanIPv4Addresses();
            String primaryIp = ips.isEmpty() ? "127.0.0.1" : ips.get(0);
            String base = "http://" + primaryIp + ":" + port;
            String hostName;
            synchronized (localRoom) {
                hostName = localRoom.hostName;
            }
            return "{\"ok\":true,\"found\":true,\"reachable\":true,\"code\":" + jsonQuote(code)
                + ",\"ip\":" + jsonQuote(primaryIp)
                + ",\"port\":" + port
                + ",\"serverBase\":" + jsonQuote(base)
                + ",\"hostName\":" + jsonQuote(hostName) + "}";
        }

        // 2. Check fresh discoveredRooms cache
        DiscoveredRoom cached = findFreshDiscoveredByCode(code, now);
        if (cached != null) {
            String base = "http://" + cached.ip + ":" + cached.port;
            return "{\"ok\":true,\"found\":true,\"reachable\":true,\"code\":" + jsonQuote(cached.code)
                + ",\"ip\":" + jsonQuote(cached.ip)
                + ",\"port\":" + cached.port
                + ",\"serverBase\":" + jsonQuote(base)
                + ",\"hostName\":" + jsonQuote(cached.hostName) + "}";
        }

        // 3. Fire UDP WHOIS and query server-side LAN directory (up to 2 attempts)
        sendUdpBroadcast("HRUM_WHOIS");

        String dirEntryLine = null;
        for (int attempt = 0; attempt < 2; attempt++) {
            HttpURLConnection conn = null;
            try {
                URL url = new URL(NTFY_LAN_DIR_BASE + code + "/raw?poll=1&since=10m");
                conn = (HttpURLConnection) url.openConnection();
                conn.setRequestMethod("GET");
                conn.setConnectTimeout(2500);
                conn.setReadTimeout(3000);
                conn.setUseCaches(false);
                conn.setRequestProperty("User-Agent", USER_AGENT);

                int status = conn.getResponseCode();
                if (status >= 200 && status < 300) {
                    String rawText = readStreamToString(conn.getInputStream(), 65536);
                    String[] lines = rawText.split("\\r?\\n");
                    for (String line : lines) {
                        String trimmed = line.trim();
                        if (trimmed.startsWith("HRUM_LAN|" + code + "|")) {
                            dirEntryLine = trimmed;
                        }
                    }
                } else {
                    InputStream errStream = conn.getErrorStream();
                    if (errStream != null) readStreamToString(errStream, 2048);
                }
            } catch (Exception ignored) {
                // Offline / unreachable directory
            } finally {
                if (conn != null) conn.disconnect();
            }

            if (dirEntryLine != null) break;
            if (attempt == 0) {
                try {
                    Thread.sleep(600L);
                } catch (InterruptedException ie) {
                    Thread.currentThread().interrupt();
                    break;
                }
            }
        }

        if (dirEntryLine != null) {
            String[] parts = dirEntryLine.split("\\|", -1);
            if (parts.length >= 5) {
                final int rmPort = parseIntSafe(parts[2].trim(), port);
                String dirHostName = parts[3].trim();
                if (dirHostName.isEmpty()) dirHostName = "Хост";
                String[] rawIps = parts[4].split(",");
                List<String> hostIps = new ArrayList<>();
                for (String rawIp : rawIps) {
                    String ip = rawIp.trim();
                    if (!IPV4_PATTERN.matcher(ip).matches()) continue;
                    if (ip.startsWith("127.") || ip.startsWith("169.254.")) continue;
                    if (!hostIps.contains(ip)) {
                        hostIps.add(ip);
                        if (hostIps.size() >= 6) break;
                    }
                }

                if (!hostIps.isEmpty() && rmPort > 0 && rmPort <= 65535) {
                    final AtomicReference<DiscoveredRoom> foundRef = new AtomicReference<>(null);
                    final CountDownLatch probeLatch = new CountDownLatch(hostIps.size());
                    ExecutorService probePool = Executors.newFixedThreadPool(hostIps.size(), r -> {
                        Thread t = new Thread(r, "HrumCoopResolve");
                        t.setDaemon(true);
                        return t;
                    });
                    try {
                        for (final String ip : hostIps) {
                            probePool.execute(() -> {
                                try {
                                    if (foundRef.get() != null) return;
                                    DiscoveredRoom hit = probePeerForCode(ip, rmPort, code, 1100, 1100);
                                    if (hit != null) {
                                        foundRef.compareAndSet(null, hit);
                                    }
                                } finally {
                                    probeLatch.countDown();
                                }
                            });
                        }
                        long waitDeadline = System.currentTimeMillis() + 1500L;
                        while (foundRef.get() == null) {
                            long rem = waitDeadline - System.currentTimeMillis();
                            if (rem <= 0) break;
                            try {
                                if (probeLatch.await(Math.min(rem, 100L), TimeUnit.MILLISECONDS)) {
                                    break;
                                }
                            } catch (InterruptedException ie) {
                                Thread.currentThread().interrupt();
                                break;
                            }
                        }
                    } finally {
                        probePool.shutdownNow();
                    }

                    DiscoveredRoom hit = foundRef.get();
                    if (hit != null) {
                        String base = "http://" + hit.ip + ":" + hit.port;
                        return "{\"ok\":true,\"found\":true,\"reachable\":true,\"code\":" + jsonQuote(hit.code)
                            + ",\"ip\":" + jsonQuote(hit.ip)
                            + ",\"port\":" + hit.port
                            + ",\"serverBase\":" + jsonQuote(base)
                            + ",\"hostName\":" + jsonQuote(hit.hostName) + "}";
                    }

                    // Found in LAN directory, but all host IPs blocked by router AP Isolation!
                    StringBuilder sb = new StringBuilder(256);
                    sb.append("{\"ok\":true,\"found\":true,\"reachable\":false,\"apIsolated\":true,\"code\":")
                      .append(jsonQuote(code))
                      .append(",\"hostIps\":[");
                    for (int i = 0; i < hostIps.size(); i++) {
                        if (i > 0) sb.append(',');
                        sb.append(jsonQuote(hostIps.get(i)));
                    }
                    sb.append("],\"port\":").append(rmPort)
                      .append(",\"hostName\":").append(jsonQuote(dirHostName))
                      .append('}');
                    return sb.toString();
                }
            }
        }

        // 4. Final check in case UDP WHOIS response arrived during directory query
        DiscoveredRoom udpHit = findFreshDiscoveredByCode(code, System.currentTimeMillis());
        if (udpHit != null) {
            String base = "http://" + udpHit.ip + ":" + udpHit.port;
            return "{\"ok\":true,\"found\":true,\"reachable\":true,\"code\":" + jsonQuote(udpHit.code)
                + ",\"ip\":" + jsonQuote(udpHit.ip)
                + ",\"port\":" + udpHit.port
                + ",\"serverBase\":" + jsonQuote(base)
                + ",\"hostName\":" + jsonQuote(udpHit.hostName) + "}";
        }

        return "{\"ok\":true,\"found\":false,\"reachable\":false,\"code\":" + jsonQuote(code) + "}";
    }

    // === Active Discovery (UDP WHOIS + Fast 64-Thread LAN /24 Sweep) ===

    private void runActiveDiscovery(boolean forceWait) {
        synchronized (scanLock) {
            if (scanInProgress) {
                long waitDeadline = System.currentTimeMillis() + 2800L;
                while (scanInProgress) {
                    long rem = waitDeadline - System.currentTimeMillis();
                    if (rem <= 0) break;
                    try {
                        scanLock.wait(rem);
                    } catch (InterruptedException ie) {
                        Thread.currentThread().interrupt();
                        break;
                    }
                }
                return;
            }
            long now = System.currentTimeMillis();
            if (!forceWait && (now - lastScanEndMs) < SCAN_COOLDOWN_MS) {
                return;
            }
            scanInProgress = true;
        }

        ExecutorService scanPool = null;
        try {
            sendUdpBroadcast("HRUM_WHOIS");

            List<SubnetInfo> subnets = getScanSubnets();
            if (subnets.isEmpty()) {
                try {
                    Thread.sleep(220L);
                } catch (InterruptedException ignored) {
                    Thread.currentThread().interrupt();
                }
                return;
            }

            Set<String> localIps = getLocalIpSet();
            Set<String> orderedTargets = new LinkedHashSet<>(subnets.size() * 254);

            // 1. Gateway / hotspot host (.1) first
            for (SubnetInfo sub : subnets) {
                String gw = sub.prefix + "1";
                if (!localIps.contains(gw)) {
                    orderedTargets.add(gw);
                }
            }
            // 2. Closest DHCP neighbors around our own last octet (own +- 1..30)
            for (int delta = 1; delta <= 30; delta++) {
                for (SubnetInfo sub : subnets) {
                    int lo = sub.ownOctet - delta;
                    if (lo >= 2 && lo <= 254) {
                        String ipLo = sub.prefix + lo;
                        if (!localIps.contains(ipLo)) orderedTargets.add(ipLo);
                    }
                    int hi = sub.ownOctet + delta;
                    if (hi >= 2 && hi <= 254) {
                        String ipHi = sub.prefix + hi;
                        if (!localIps.contains(ipHi)) orderedTargets.add(ipHi);
                    }
                }
            }
            // 3. Remaining hosts in 2..254
            for (SubnetInfo sub : subnets) {
                for (int host = 2; host <= 254; host++) {
                    String ip = sub.prefix + host;
                    if (!localIps.contains(ip)) {
                        orderedTargets.add(ip);
                    }
                }
            }

            final long deadline = System.currentTimeMillis() + 2800L;
            scanPool = Executors.newFixedThreadPool(64, r -> {
                Thread t = new Thread(r, "HrumCoopScan");
                t.setDaemon(true);
                return t;
            });

            for (final String targetIp : orderedTargets) {
                scanPool.execute(() -> {
                    if (!running || System.currentTimeMillis() > deadline) {
                        return;
                    }
                    boolean open = false;
                    try (Socket s = new Socket()) {
                        s.connect(new InetSocketAddress(targetIp, port), 160);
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
                scanLock.notifyAll();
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
            Map<String, String> fields = extractTopLevelFields(elem);
            if ("false".equals(fields.get("isLocal"))) continue;

            String code = unquoteRaw(fields.get("code"), "").trim();
            if (code.isEmpty()) continue;
            String hostName = unquoteRaw(fields.get("hostName"), "Хост").trim();
            if (hostName.isEmpty()) hostName = "Хост";
            int players = Math.max(1, parseIntSafe(fields.get("players"), 1));
            int maxPlayers = Math.max(2, parseIntSafe(fields.get("maxPlayers"), MAX_PLAYERS));
            boolean started = "true".equals(fields.get("started"));
            int wave = Math.max(1, parseIntSafe(fields.get("wave"), 1));

            String key = peerIp + ":" + peerPort + ":" + code;
            discoveredRooms.put(key, new DiscoveredRoom(code, peerIp, peerPort, hostName, players, maxPlayers, started, wave, now));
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
            || lower.startsWith("v4-")
            || lower.startsWith("wwan")
            || lower.startsWith("epdg")
            || lower.startsWith("clat")
            || lower.startsWith("ipsec")
            || lower.startsWith("radio")
            || lower.startsWith("wg")
            || lower.startsWith("tailscale")
            || lower.startsWith("zt")
            || lower.startsWith("utun")
            || lower.startsWith("oem_ipc");
    }

    private static boolean isPreferredLanInterfaceName(String name) {
        if (name == null) return false;
        String lower = name.toLowerCase(Locale.US);
        return lower.startsWith("wlan")
            || lower.startsWith("ap")
            || lower.startsWith("swlan")
            || lower.startsWith("eth")
            || lower.startsWith("softap")
            || lower.startsWith("wifi")
            || lower.startsWith("rndis")
            || lower.startsWith("usb");
    }

    private static boolean isPrivate172(String ip) {
        if (ip == null || !ip.startsWith("172.")) return false;
        int dot2 = ip.indexOf('.', 4);
        if (dot2 < 0) return false;
        int second = parseIntSafe(ip.substring(4, dot2), -1);
        return second >= 16 && second <= 31;
    }

    private static boolean isPrivateLanIpv4(String ip) {
        if (ip == null || ip.startsWith("127.") || ip.startsWith("169.254.")) return false;
        return ip.startsWith("192.168.") || isPrivate172(ip) || ip.startsWith("10.");
    }

    private static int lanPriority(String nicName, String ip) {
        int score = 0;
        if (isPreferredLanInterfaceName(nicName)) score += 100;
        if (ip.startsWith("192.168.")) score += 40;
        else if (isPrivate172(ip)) score += 25;
        else if (ip.startsWith("10.")) score += 15;
        return score;
    }

    private static List<SubnetInfo> getScanSubnets() {
        List<SubnetInfo> candidates = new ArrayList<>();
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
                        if (!isPrivateLanIpv4(ip)) continue;
                        int lastDot = ip.lastIndexOf('.');
                        if (lastDot < 0) continue;
                        String prefix = ip.substring(0, lastDot + 1);
                        int ownOctet = parseIntSafe(ip.substring(lastDot + 1), 1);
                        candidates.add(new SubnetInfo(lanPriority(nicName, ip), prefix, ownOctet));
                    }
                }
            }
        } catch (Exception ignored) {
            // Ignore network enumeration issues
        }

        Collections.sort(candidates, (a, b) -> Integer.compare(b.score, a.score));
        List<SubnetInfo> result = new ArrayList<>(2);
        Set<String> seenPrefixes = new HashSet<>();
        for (SubnetInfo entry : candidates) {
            if (seenPrefixes.add(entry.prefix)) {
                result.add(entry);
                if (result.size() >= 2) break;
            }
        }
        return result;
    }

    // === HTTP/1.1 Keep-Alive Client Handler ===

    private static byte[] readHttpHeaderExact(BufferedInputStream in) throws IOException {
        ByteArrayOutputStream hdr = new ByteArrayOutputStream(512);
        int state = 0; // tracks \r\n\r\n
        while (hdr.size() < MAX_HEADER_BYTES) {
            int b = in.read();
            if (b < 0) {
                return null;
            }
            hdr.write(b);
            if (state == 0) {
                state = (b == '\r') ? 1 : 0;
            } else if (state == 1) {
                state = (b == '\n') ? 2 : (b == '\r' ? 1 : 0);
            } else if (state == 2) {
                state = (b == '\r') ? 3 : 0;
            } else if (state == 3) {
                if (b == '\n') {
                    return hdr.toByteArray();
                }
                state = (b == '\r') ? 1 : 0;
            }
        }
        return null;
    }

    private void handleClient(Socket socket) {
        try {
            socket.setTcpNoDelay(true);
            socket.setSoTimeout(SOCKET_TIMEOUT_MS);

            BufferedInputStream in = new BufferedInputStream(socket.getInputStream(), 8192);
            OutputStream out = socket.getOutputStream();

            for (int reqCount = 0; reqCount < MAX_KEEPALIVE_REQUESTS && running; reqCount++) {
                byte[] headerBytes;
                try {
                    headerBytes = readHttpHeaderExact(in);
                } catch (SocketTimeoutException timeout) {
                    break;
                }
                if (headerBytes == null || headerBytes.length < 4) {
                    break;
                }

                String headerText = new String(headerBytes, 0, headerBytes.length - 4, StandardCharsets.ISO_8859_1);
                String[] lines = headerText.split("\r\n");
                if (lines.length == 0) {
                    break;
                }

                String[] reqParts = lines[0].split(" ");
                if (reqParts.length < 2) {
                    break;
                }
                String method = reqParts[0].toUpperCase(Locale.US);
                String rawTarget = reqParts[1];
                String httpVersion = reqParts.length >= 3 ? reqParts[2].toUpperCase(Locale.US) : "HTTP/1.1";

                Map<String, String> headers = new HashMap<>();
                for (int i = 1; i < lines.length; i++) {
                    int colon = lines[i].indexOf(':');
                    if (colon > 0) {
                        String k = lines[i].substring(0, colon).trim().toLowerCase(Locale.US);
                        String v = lines[i].substring(colon + 1).trim();
                        headers.put(k, v);
                    }
                }

                String connHeader = headers.get("connection");
                boolean keepAlive;
                if ("HTTP/1.0".equals(httpVersion)) {
                    keepAlive = "keep-alive".equalsIgnoreCase(connHeader);
                } else {
                    keepAlive = !"close".equalsIgnoreCase(connHeader);
                }
                if (reqCount + 1 >= MAX_KEEPALIVE_REQUESTS) {
                    keepAlive = false;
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
                    sendJson(out, 413, "Payload Too Large", "{\"ok\":false,\"error\":\"Payload too large\"}", false);
                    break;
                }

                String bodyText = "";
                if (contentLength > 0) {
                    String expectHdr = headers.get("expect");
                    if (expectHdr != null && expectHdr.toLowerCase(Locale.US).contains("100-continue")) {
                        out.write("HTTP/1.1 100 Continue\r\n\r\n".getBytes(StandardCharsets.ISO_8859_1));
                        out.flush();
                    }
                    byte[] bodyBytes = new byte[contentLength];
                    int read = 0;
                    while (read < contentLength) {
                        int n = in.read(bodyBytes, read, contentLength - read);
                        if (n <= 0) {
                            break;
                        }
                        read += n;
                    }
                    if (read < contentLength) {
                        break;
                    }
                    bodyText = new String(bodyBytes, StandardCharsets.UTF_8);
                }

                if ("OPTIONS".equals(method)) {
                    sendResponse(out, 204, "No Content", null, new byte[0], keepAlive);
                    if (!keepAlive) break;
                    continue;
                }

                String cleanPath = rawTarget;
                String queryString = "";
                int qPos = cleanPath.indexOf('?');
                if (qPos >= 0) {
                    queryString = cleanPath.substring(qPos + 1);
                    cleanPath = cleanPath.substring(0, qPos);
                }

                if (cleanPath.startsWith("/api/coop/")) {
                    handleApi(out, method, cleanPath, queryString, bodyText, keepAlive);
                } else if ("GET".equals(method)) {
                    handleStaticAsset(out, cleanPath, keepAlive);
                } else {
                    sendResponse(
                        out,
                        405,
                        "Method Not Allowed",
                        "text/plain; charset=utf-8",
                        "Method Not Allowed".getBytes(StandardCharsets.UTF_8),
                        keepAlive
                    );
                }

                if (!keepAlive) {
                    break;
                }
            }
        } catch (Exception ignored) {
            // Ignore transient client disconnects / timeouts
        } finally {
            closeQuietly(socket);
        }
    }

    private String buildInfoResponseJson(boolean localOnly) {
        cleanupRooms();
        long now = System.currentTimeMillis();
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
                pruneStaleGuests(rm, now);
                String dedupKey = localServerBase + ":" + rm.code;
                seen.add(dedupKey);
                if (!first) sb.append(',');
                first = false;
                sb.append("{\"code\":").append(jsonQuote(rm.code))
                  .append(",\"hostName\":").append(jsonQuote(rm.hostName))
                  .append(",\"players\":").append(1 + rm.guests.size())
                  .append(",\"maxPlayers\":").append(MAX_PLAYERS)
                  .append(",\"started\":").append(rm.started)
                  .append(",\"wave\":").append(rm.wave)
                  .append(",\"isLocal\":true")
                  .append(",\"ip\":").append(jsonQuote(primaryLanIp))
                  .append(",\"serverBase\":").append(jsonQuote(localServerBase))
                  .append('}');
            }
        }

        if (!localOnly) {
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
                  .append(",\"maxPlayers\":").append(dr.maxPlayers)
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

    private void handleApi(OutputStream out, String method, String path, String queryString, String body, boolean keepAlive) throws IOException {
        cleanupRooms();
        long now = System.currentTimeMillis();

        // 1. GET /api/coop/info
        if ("GET".equals(method) && "/api/coop/info".equals(path)) {
            boolean localOnly = "1".equals(extractQueryParam(queryString, "localOnly"));
            sendJson(out, 200, "OK", buildInfoResponseJson(localOnly), keepAlive);
            return;
        }

        // 1b. GET /api/coop/discover
        if ("GET".equals(method) && "/api/coop/discover".equals(path)) {
            boolean force = "1".equals(extractQueryParam(queryString, "force"));
            runActiveDiscovery(force);
            sendJson(out, 200, "OK", buildInfoResponseJson(false), keepAlive);
            return;
        }

        // 1e. GET /api/coop/resolve?code=XXXX
        if ("GET".equals(method) && "/api/coop/resolve".equals(path)) {
            String code = extractQueryParam(queryString, "code");
            if (code == null || !SAFE_CODE_PATTERN.matcher(code.trim()).matches()) {
                sendJson(out, 400, "Bad Request", "{\"ok\":false,\"error\":\"Некорректный код комнаты\"}", keepAlive);
                return;
            }
            sendJson(out, 200, "OK", resolveRoomByCodeJson(code.trim()), keepAlive);
            return;
        }

        // 1c. POST /api/coop/signal
        if ("POST".equals(method) && "/api/coop/signal".equals(path)) {
            Map<String, String> fields = extractTopLevelFields(body);
            String topic = unquoteRaw(fields.get("topic"), "").trim();
            String signalBody = unquoteRaw(fields.get("body"), null);
            if (!SAFE_TOPIC_PATTERN.matcher(topic).matches() || signalBody == null || signalBody.length() > 65536) {
                sendJson(out, 400, "Bad Request", "{\"ok\":false,\"status\":400,\"error\":\"Некорректные параметры сигналинга\"}", keepAlive);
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
                conn.setRequestProperty("User-Agent", USER_AGENT);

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
                    sendJson(out, 200, "OK", "{\"ok\":true,\"status\":" + status + "}", keepAlive);
                } else {
                    sendJson(out, 200, "OK", "{\"ok\":false,\"status\":" + status + ",\"error\":\"Ошибка сигналинга (" + status + ")\"}", keepAlive);
                }
            } catch (Exception e) {
                sendJson(out, 200, "OK", "{\"ok\":false,\"status\":0,\"error\":\"Нет связи с сервером сигналинга\"}", keepAlive);
            } finally {
                if (conn != null) conn.disconnect();
            }
            return;
        }

        // 1d. GET /api/coop/signal?topic=<topic>
        if ("GET".equals(method) && "/api/coop/signal".equals(path)) {
            String topic = extractQueryParam(queryString, "topic");
            if (topic == null || !SAFE_TOPIC_PATTERN.matcher(topic.trim()).matches()) {
                sendJson(out, 400, "Bad Request", "{\"ok\":false,\"status\":400,\"error\":\"Некорректный topic\"}", keepAlive);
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
                conn.setRequestProperty("User-Agent", USER_AGENT);

                int status = conn.getResponseCode();
                if (status >= 200 && status < 300) {
                    String text = readStreamToString(conn.getInputStream(), 262144);
                    sendJson(out, 200, "OK", "{\"ok\":true,\"text\":" + jsonQuote(text) + "}", keepAlive);
                } else {
                    InputStream errStream = conn.getErrorStream();
                    if (errStream != null) readStreamToString(errStream, 4096);
                    sendJson(out, 200, "OK", "{\"ok\":false,\"status\":" + status + ",\"error\":\"Ошибка сигналинга (" + status + ")\"}", keepAlive);
                }
            } catch (Exception e) {
                sendJson(out, 200, "OK", "{\"ok\":false,\"status\":0,\"error\":\"Нет связи с сервером сигналинга\"}", keepAlive);
            } finally {
                if (conn != null) conn.disconnect();
            }
            return;
        }

        // 2. POST /api/coop/create
        if ("POST".equals(method) && "/api/coop/create".equals(path)) {
            Map<String, String> fields = extractTopLevelFields(body);
            String hostName = unquoteRaw(fields.get("hostName"), "Хост").trim();
            if (hostName.isEmpty()) hostName = "Хост";
            if (hostName.length() > 24) hostName = hostName.substring(0, 24);
            String hostToken = unquoteRaw(fields.get("sessionToken"), "").trim();
            if (hostToken.isEmpty()) {
                hostToken = generateSessionToken();
            }

            String code = null;
            Room createdRoom = null;
            for (int attempt = 0; attempt < 50; attempt++) {
                String candidate = String.valueOf(1000 + rng.nextInt(9000));
                Room fresh = new Room(candidate, hostName, hostToken, now);
                if (rooms.putIfAbsent(candidate, fresh) == null) {
                    code = candidate;
                    createdRoom = fresh;
                    break;
                }
            }
            if (code == null) {
                sendJson(out, 503, "Service Unavailable", "{\"ok\":false,\"error\":\"Нет свободных кодов комнат\"}", keepAlive);
                return;
            }
            if (createdRoom != null) {
                sendUdpBroadcast(formatRoomBeacon(createdRoom));
                publishRoomToDirectoryAsync(createdRoom);
            }
            String resp = "{\"ok\":true,\"code\":" + jsonQuote(code)
                + ",\"role\":\"host\",\"playerId\":\"p1\",\"players\":1,\"maxPlayers\":" + MAX_PLAYERS
                + ",\"sessionToken\":" + jsonQuote(hostToken)
                + ",\"serverTime\":" + now + "}";
            sendJson(out, 200, "OK", resp, keepAlive);
            return;
        }

        // 2b. POST /api/coop/ping (lightweight heartbeat & RTT measurement)
        if ("POST".equals(method) && "/api/coop/ping".equals(path)) {
            Map<String, String> fields = extractTopLevelFields(body);
            String code = unquoteRaw(fields.get("code"), "").trim();
            String role = unquoteRaw(fields.get("role"), "").trim();
            String playerId = unquoteRaw(fields.get("playerId"), "").trim();
            String clientId = unquoteRaw(fields.get("clientId"), "").trim();
            String sessionToken = unquoteRaw(fields.get("sessionToken"), "").trim();
            long clientTime = parseLongSafe(fields.get("clientTime"), 0L);

            Room rm = rooms.get(code);
            if (rm == null) {
                String resp = "{\"ok\":true,\"pong\":true,\"roomAlive\":false,\"hostAlive\":false,\"slotActive\":false"
                    + ",\"error\":\"room_closed\",\"serverTime\":" + now + ",\"clientTime\":" + clientTime + "}";
                sendJson(out, 200, "OK", resp, keepAlive);
                return;
            }

            boolean hostAlive;
            boolean slotActive = false;
            boolean started;
            int playersCount;
            int mapVersion;
            long snapshotSeq;

            synchronized (rm) {
                pruneStaleGuests(rm, now);
                if ("host".equals(role)) {
                    rm.hostLastSeen = now;
                    slotActive = true;
                } else {
                    GuestSlot slot = findGuestSlot(rm, sessionToken, clientId, playerId);
                    if (slot != null) {
                        boolean wasRec = slot.reconnecting;
                        slot.lastSeen = now;
                        slot.reconnecting = false;
                        slotActive = true;
                        if (wasRec) {
                            pushRoomEvent(rm, "reconnected", slot.playerId, slot.name, now);
                        }
                    }
                }
                hostAlive = (now - rm.hostLastSeen) <= HOST_ALIVE_MS;
                started = rm.started;
                playersCount = 1 + rm.guests.size();
                mapVersion = rm.mapVersion;
                snapshotSeq = rm.lastSnapshotSeq;
            }

            String resp = "{\"ok\":true,\"pong\":true,\"roomAlive\":true,\"hostAlive\":" + hostAlive
                + ",\"slotActive\":" + slotActive
                + ",\"started\":" + started
                + ",\"playersCount\":" + playersCount
                + ",\"maxPlayers\":" + MAX_PLAYERS
                + ",\"mapVersion\":" + mapVersion
                + ",\"snapshotSeq\":" + snapshotSeq
                + ",\"serverTime\":" + now
                + ",\"clientTime\":" + clientTime + "}";
            sendJson(out, 200, "OK", resp, keepAlive);
            return;
        }

        // 3. POST /api/coop/join (supports up to 4 players: p1 host + p2, p3, p4)
        if ("POST".equals(method) && "/api/coop/join".equals(path)) {
            Map<String, String> fields = extractTopLevelFields(body);
            String code = unquoteRaw(fields.get("code"), "").trim();
            Room rm = rooms.get(code);
            if (rm == null) {
                sendJson(out, 404, "Not Found", "{\"ok\":false,\"error\":\"Комната не найдена\"}", keepAlive);
                return;
            }

            String rawGuestName = unquoteRaw(fields.get("guestName"), "");
            String skinId = unquoteRaw(fields.get("skinId"), "").trim();
            String clientId = unquoteRaw(fields.get("clientId"), "").trim();
            String reqToken = unquoteRaw(fields.get("sessionToken"), "").trim();
            String preferredPlayerId = unquoteRaw(fields.get("preferredPlayerId"), "").trim();

            String slotId = null;
            String hostName;
            String assignedToken;
            int playersCount;
            int mapVersion;
            long snapshotSeq;
            boolean started;
            boolean reconnected = false;

            synchronized (rm) {
                pruneStaleGuests(rm, now);
                GuestSlot existingSlot = findGuestSlot(rm, reqToken, clientId, "");
                if (existingSlot != null) {
                    slotId = existingSlot.playerId;
                    boolean wasRec = existingSlot.reconnecting;
                    existingSlot.reconnecting = false;
                    existingSlot.lastSeen = now;
                    existingSlot.name = normalizeGuestName(rawGuestName, slotId);
                    if (!skinId.isEmpty()) {
                        existingSlot.skinId = skinId;
                    }
                    if (!clientId.isEmpty() && (existingSlot.clientId == null || existingSlot.clientId.isEmpty())) {
                        existingSlot.clientId = clientId;
                    }
                    if (existingSlot.sessionToken == null || existingSlot.sessionToken.isEmpty()) {
                        existingSlot.sessionToken = reqToken.isEmpty() ? generateSessionToken() : reqToken;
                    }
                    assignedToken = existingSlot.sessionToken;
                    if (existingSlot.inputJson == null) {
                        existingSlot.inputJson = "null";
                    }
                    if (wasRec) {
                        reconnected = true;
                        pushRoomEvent(rm, "reconnected", slotId, existingSlot.name, now);
                    }
                } else {
                    if (isValidGuestSlot(preferredPlayerId) && !rm.guests.containsKey(preferredPlayerId)) {
                        slotId = preferredPlayerId;
                    } else {
                        for (String candidateSlot : GUEST_SLOTS) {
                            if (!rm.guests.containsKey(candidateSlot)) {
                                slotId = candidateSlot;
                                break;
                            }
                        }
                    }
                    if (slotId == null) {
                        sendJson(out, 409, "Conflict", "{\"ok\":false,\"error\":\"Комната уже заполнена (4/4)\"}", keepAlive);
                        return;
                    }
                    assignedToken = reqToken.isEmpty() ? generateSessionToken() : reqToken;
                    String finalName = normalizeGuestName(rawGuestName, slotId);
                    rm.guests.put(slotId, new GuestSlot(slotId, finalName, skinId, clientId, assignedToken, now));
                    pushRoomEvent(rm, "joined", slotId, finalName, now);
                }
                hostName = rm.hostName;
                playersCount = 1 + rm.guests.size();
                started = rm.started;
                mapVersion = rm.mapVersion;
                snapshotSeq = rm.lastSnapshotSeq;
            }

            String resp = "{\"ok\":true,\"code\":" + jsonQuote(code)
                + ",\"role\":\"guest\",\"playerId\":" + jsonQuote(slotId)
                + ",\"hostName\":" + jsonQuote(hostName)
                + ",\"players\":" + playersCount
                + ",\"maxPlayers\":" + MAX_PLAYERS
                + ",\"started\":" + started
                + ",\"sessionToken\":" + jsonQuote(assignedToken)
                + ",\"mapVersion\":" + mapVersion
                + ",\"snapshotSeq\":" + snapshotSeq
                + ",\"reconnected\":" + reconnected
                + ",\"serverTime\":" + now + "}";
            sendJson(out, 200, "OK", resp, keepAlive);
            return;
        }

        // 4. POST /api/coop/host-sync (single-pass JSON parse + seq validation + multi-guest response)
        if ("POST".equals(method) && "/api/coop/host-sync".equals(path)) {
            Map<String, String> fields = extractTopLevelFields(body);
            String code = unquoteRaw(fields.get("code"), "").trim();
            Room rm = rooms.get(code);
            if (rm == null) {
                sendJson(out, 404, "Not Found", "{\"ok\":false,\"error\":\"room_not_found\"}", keepAlive);
                return;
            }

            String startedRaw = fields.get("started");
            String waveRaw = fields.get("wave");
            String mapVersionRaw = fields.get("mapVersion");
            String mapDataRaw = fields.get("mapData");
            String snapshotRaw = fields.get("snapshot");
            long seq = parseLongSafe(fields.get("seq"), 0L);

            StringBuilder resp = new StringBuilder(640);
            synchronized (rm) {
                rm.hostLastSeen = now;
                boolean droppedStale = (seq > 0L && seq < rm.lastSnapshotSeq);
                if (!droppedStale) {
                    if (seq > rm.lastSnapshotSeq) {
                        rm.lastSnapshotSeq = seq;
                    }
                    if (startedRaw != null) {
                        rm.started = "true".equals(startedRaw);
                    }
                    if (waveRaw != null) {
                        rm.wave = parseIntSafe(waveRaw, rm.wave);
                    }
                    if (mapDataRaw != null && !"null".equals(mapDataRaw)) {
                        int incomingMapVer = mapVersionRaw != null ? parseIntSafe(mapVersionRaw, rm.mapVersion) : rm.mapVersion;
                        if (rm.mapDataJson == null || incomingMapVer >= rm.mapVersion) {
                            rm.mapDataJson = mapDataRaw;
                            rm.mapVersion = incomingMapVer;
                        }
                    }
                    if (snapshotRaw != null && !"null".equals(snapshotRaw)) {
                        rm.snapshotJson = snapshotRaw;
                    }
                }

                pruneStaleGuests(rm, now);

                int playersCount = 1 + rm.guests.size();
                boolean guestConnected = !rm.guests.isEmpty();
                String firstGuestName = "";
                String firstGuestInput = "null";

                resp.append("{\"ok\":true,\"playersCount\":").append(playersCount)
                    .append(",\"maxPlayers\":").append(MAX_PLAYERS)
                    .append(",\"snapshotSeq\":").append(rm.lastSnapshotSeq)
                    .append(",\"serverTime\":").append(now)
                    .append(",\"droppedStale\":").append(droppedStale)
                    .append(",\"guests\":[");

                boolean first = true;
                for (String slotKey : GUEST_SLOTS) {
                    GuestSlot slot = rm.guests.get(slotKey);
                    if (slot == null) continue;
                    String inputJson = slot.inputJson != null ? slot.inputJson : "null";
                    if (first) {
                        firstGuestName = slot.name;
                        firstGuestInput = inputJson;
                    } else {
                        resp.append(',');
                    }
                    first = false;
                    resp.append("{\"playerId\":").append(jsonQuote(slot.playerId))
                        .append(",\"name\":").append(jsonQuote(slot.name))
                        .append(",\"skinId\":").append(jsonQuote(slot.skinId))
                        .append(",\"reconnecting\":").append(slot.reconnecting)
                        .append(",\"input\":").append(inputJson)
                        .append('}');
                }

                resp.append("],\"events\":");
                appendEventsJson(resp, rm, now);
                resp.append(",\"guestConnected\":").append(guestConnected)
                    .append(",\"guestName\":").append(jsonQuote(firstGuestName))
                    .append(",\"guestInput\":").append(firstGuestInput)
                    .append('}');
            }

            sendJson(out, 200, "OK", resp.toString(), keepAlive);
            return;
        }

        // 5. POST /api/coop/guest-sync (single-pass JSON parse + seq ordering + slot verification)
        if ("POST".equals(method) && "/api/coop/guest-sync".equals(path)) {
            Map<String, String> fields = extractTopLevelFields(body);
            String code = unquoteRaw(fields.get("code"), "").trim();
            Room rm = rooms.get(code);
            if (rm == null) {
                sendJson(out, 200, "OK", "{\"ok\":true,\"hostAlive\":false,\"error\":\"room_closed\",\"serverTime\":" + now + "}", keepAlive);
                return;
            }

            String playerId = unquoteRaw(fields.get("playerId"), "p2").trim();
            if (!isValidGuestSlot(playerId)) {
                playerId = "p2";
            }
            String rawGuestName = unquoteRaw(fields.get("guestName"), "");
            String skinId = unquoteRaw(fields.get("skinId"), "").trim();
            String clientId = unquoteRaw(fields.get("clientId"), "").trim();
            String sessionToken = unquoteRaw(fields.get("sessionToken"), "").trim();
            String inputRaw = fields.get("input");
            long seq = parseLongSafe(fields.get("seq"), 0L);
            int lastMapVersion = parseIntSafe(fields.get("lastMapVersion"), -1);
            boolean forceFullMap = "true".equals(fields.get("forceFullMap"));

            boolean hostAlive;
            boolean started;
            boolean slotLost = false;
            boolean droppedStale = false;
            int mapVersion;
            long snapshotSeq;
            int playersCount;
            String sendMapData = null;
            String snapshotJson;
            String eventsJson;

            synchronized (rm) {
                pruneStaleGuests(rm, now);
                GuestSlot slot = findGuestSlot(rm, sessionToken, clientId, playerId);
                if (slot != null) {
                    playerId = slot.playerId;
                } else if (!rm.guests.containsKey(playerId) && rm.guests.size() < (MAX_PLAYERS - 1)) {
                    String tok = sessionToken.isEmpty() ? generateSessionToken() : sessionToken;
                    slot = new GuestSlot(playerId, normalizeGuestName(rawGuestName, playerId), skinId, clientId, tok, now);
                    rm.guests.put(playerId, slot);
                }

                hostAlive = (now - rm.hostLastSeen) <= HOST_ALIVE_MS;

                if (slot == null) {
                    slotLost = true;
                    started = rm.started;
                    mapVersion = rm.mapVersion;
                    snapshotSeq = rm.lastSnapshotSeq;
                    playersCount = 1 + rm.guests.size();
                    snapshotJson = "null";
                    eventsJson = "[]";
                } else {
                    boolean wasRec = slot.reconnecting;
                    slot.lastSeen = now;
                    slot.reconnecting = false;
                    if (wasRec) {
                        pushRoomEvent(rm, "reconnected", slot.playerId, slot.name, now);
                    }
                    if (rawGuestName != null && !rawGuestName.trim().isEmpty()
                            && !"Гость".equalsIgnoreCase(rawGuestName.trim())
                            && !"Друг".equalsIgnoreCase(rawGuestName.trim())) {
                        String trimmed = rawGuestName.trim();
                        slot.name = trimmed.length() > 24 ? trimmed.substring(0, 24) : trimmed;
                    }
                    if (!skinId.isEmpty()) {
                        slot.skinId = skinId;
                    }
                    if (inputRaw != null) {
                        if (seq > 0L && seq < slot.lastInputSeq) {
                            droppedStale = true;
                        } else {
                            if (seq > slot.lastInputSeq) {
                                slot.lastInputSeq = seq;
                            }
                            slot.inputJson = inputRaw;
                        }
                    }

                    started = rm.started;
                    mapVersion = rm.mapVersion;
                    snapshotSeq = rm.lastSnapshotSeq;
                    playersCount = 1 + rm.guests.size();
                    if (rm.mapDataJson != null && (forceFullMap || lastMapVersion < 0 || rm.mapVersion != lastMapVersion)) {
                        sendMapData = rm.mapDataJson;
                    }
                    snapshotJson = rm.snapshotJson != null ? rm.snapshotJson : "null";
                    StringBuilder evSb = new StringBuilder(128);
                    appendEventsJson(evSb, rm, now);
                    eventsJson = evSb.toString();
                }
            }

            if (slotLost) {
                String resp = "{\"ok\":false,\"slotLost\":true,\"hostAlive\":" + hostAlive
                    + ",\"error\":\"slot_lost\",\"serverTime\":" + now + "}";
                sendJson(out, 200, "OK", resp, keepAlive);
                return;
            }

            StringBuilder sb = new StringBuilder(snapshotJson.length() + (sendMapData != null ? sendMapData.length() : 0) + eventsJson.length() + 256);
            sb.append("{\"ok\":true,\"hostAlive\":").append(hostAlive)
              .append(",\"started\":").append(started)
              .append(",\"mapVersion\":").append(mapVersion)
              .append(",\"snapshotSeq\":").append(snapshotSeq)
              .append(",\"serverTime\":").append(now)
              .append(",\"droppedStale\":").append(droppedStale)
              .append(",\"playerId\":").append(jsonQuote(playerId))
              .append(",\"playersCount\":").append(playersCount)
              .append(",\"maxPlayers\":").append(MAX_PLAYERS)
              .append(",\"events\":").append(eventsJson);
            if (sendMapData != null) {
                sb.append(",\"mapData\":").append(sendMapData);
            }
            sb.append(",\"snapshot\":").append(snapshotJson).append('}');
            sendJson(out, 200, "OK", sb.toString(), keepAlive);
            return;
        }

        // 6. POST /api/coop/leave
        if ("POST".equals(method) && "/api/coop/leave".equals(path)) {
            Map<String, String> fields = extractTopLevelFields(body);
            String code = unquoteRaw(fields.get("code"), "").trim();
            String role = unquoteRaw(fields.get("role"), "").trim();
            String playerId = unquoteRaw(fields.get("playerId"), "").trim();
            String clientId = unquoteRaw(fields.get("clientId"), "").trim();
            String sessionToken = unquoteRaw(fields.get("sessionToken"), "").trim();
            Room rm = rooms.get(code);
            if (rm != null) {
                if ("host".equals(role)) {
                    rooms.remove(code);
                } else {
                    synchronized (rm) {
                        if (!playerId.isEmpty()) {
                            GuestSlot target = rm.guests.get(playerId);
                            if (target != null
                                    && (target.clientId == null || target.clientId.isEmpty()
                                        || clientId.isEmpty() || clientId.equals(target.clientId))) {
                                rm.guests.remove(playerId);
                                pushRoomEvent(rm, "left", target.playerId, target.name, now);
                            }
                        }
                        if (!sessionToken.isEmpty() || !clientId.isEmpty()) {
                            Iterator<Map.Entry<String, GuestSlot>> it = rm.guests.entrySet().iterator();
                            while (it.hasNext()) {
                                Map.Entry<String, GuestSlot> entry = it.next();
                                GuestSlot s = entry.getValue();
                                if (s != null && (
                                        (!sessionToken.isEmpty() && sessionToken.equals(s.sessionToken))
                                        || (!clientId.isEmpty() && clientId.equals(s.clientId))
                                )) {
                                    it.remove();
                                    pushRoomEvent(rm, "left", s.playerId, s.name, now);
                                }
                            }
                        } else if (playerId.isEmpty() && !rm.guests.isEmpty()) {
                            Iterator<Map.Entry<String, GuestSlot>> it = rm.guests.entrySet().iterator();
                            if (it.hasNext()) {
                                GuestSlot removed = it.next().getValue();
                                it.remove();
                                if (removed != null) {
                                    pushRoomEvent(rm, "left", removed.playerId, removed.name, now);
                                }
                            }
                        }
                    }
                }
            }
            sendJson(out, 200, "OK", "{\"ok\":true}", keepAlive);
            return;
        }

        sendJson(out, 404, "Not Found", "{\"ok\":false,\"error\":\"API endpoint not found\"}", keepAlive);
    }

    private void handleStaticAsset(OutputStream out, String cleanPath, boolean keepAlive) throws IOException {
        String decoded;
        try {
            decoded = URLDecoder.decode(cleanPath, "UTF-8");
        } catch (Exception e) {
            sendResponse(out, 400, "Bad Request", "text/plain; charset=utf-8", "Bad Request".getBytes(StandardCharsets.UTF_8), keepAlive);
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
            sendResponse(out, 403, "Forbidden", "text/plain; charset=utf-8", "Forbidden".getBytes(StandardCharsets.UTF_8), keepAlive);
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
            sendResponse(out, 200, "OK", guessMimeType(rel), buf.toByteArray(), keepAlive);
        } catch (IOException e) {
            sendResponse(out, 404, "Not Found", "text/plain; charset=utf-8", "404 Not Found".getBytes(StandardCharsets.UTF_8), keepAlive);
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
                } else {
                    pruneStaleGuests(rm, now);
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
        List<ScoredStr> fallback = new ArrayList<>();
        try {
            Enumeration<NetworkInterface> nics = NetworkInterface.getNetworkInterfaces();
            if (nics != null) {
                while (nics.hasMoreElements()) {
                    NetworkInterface nic = nics.nextElement();
                    if (!nic.isUp() || nic.isLoopback()) continue;
                    String nicName = nic.getName();
                    boolean excluded = isExcludedInterfaceName(nicName);
                    Enumeration<InetAddress> addrs = nic.getInetAddresses();
                    while (addrs.hasMoreElements()) {
                        InetAddress addr = addrs.nextElement();
                        if (!(addr instanceof Inet4Address) || addr.isLoopbackAddress()) continue;
                        String ip = addr.getHostAddress();
                        if (ip == null || ip.startsWith("127.") || ip.startsWith("169.254.")) continue;
                        if (!excluded) {
                            scored.add(new ScoredStr(lanPriority(nicName, ip), ip));
                        } else if (isPrivateLanIpv4(ip)) {
                            fallback.add(new ScoredStr(lanPriority(nicName, ip), ip));
                        }
                    }
                }
            }
        } catch (Exception ignored) {
            // Ignore network interface enumeration issues
        }
        List<ScoredStr> chosen = scored.isEmpty() ? fallback : scored;
        Collections.sort(chosen, (a, b) -> Integer.compare(b.score, a.score));
        List<String> result = new ArrayList<>(chosen.size());
        for (ScoredStr entry : chosen) {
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

    private static void sendJson(OutputStream out, int code, String status, String json, boolean keepAlive) throws IOException {
        sendResponse(out, code, status, "application/json; charset=utf-8", json.getBytes(StandardCharsets.UTF_8), keepAlive);
    }

    private static void sendResponse(OutputStream out, int code, String status, String contentType, byte[] body, boolean keepAlive) throws IOException {
        StringBuilder sb = new StringBuilder(320);
        sb.append("HTTP/1.1 ").append(code).append(' ').append(status).append("\r\n");
        sb.append("Access-Control-Allow-Origin: *\r\n");
        sb.append("Access-Control-Allow-Methods: GET, POST, OPTIONS\r\n");
        sb.append("Access-Control-Allow-Headers: Content-Type\r\n");
        sb.append("Access-Control-Max-Age: 86400\r\n");
        sb.append("Cache-Control: no-store\r\n");
        if (contentType != null && !contentType.isEmpty()) {
            sb.append("Content-Type: ").append(contentType).append("\r\n");
        }
        sb.append("Content-Length: ").append(body.length).append("\r\n");
        if (keepAlive) {
            sb.append("Connection: keep-alive\r\n");
            sb.append("Keep-Alive: timeout=15, max=500\r\n\r\n");
        } else {
            sb.append("Connection: close\r\n\r\n");
        }

        out.write(sb.toString().getBytes(StandardCharsets.ISO_8859_1));
        if (body.length > 0) {
            out.write(body);
        }
        out.flush();
    }

    // === Single-Pass Top-Level JSON Field Extractor ===

    private static Map<String, String> extractTopLevelFields(String json) {
        Map<String, String> map = new HashMap<>();
        if (json == null || json.isEmpty()) return map;
        int len = json.length();
        int i = skipWs(json, 0, len);
        if (i >= len || json.charAt(i) != '{') return map;
        i++;

        while (i < len) {
            i = skipWs(json, i, len);
            if (i >= len || json.charAt(i) == '}') break;
            if (json.charAt(i) == ',') {
                i++;
                continue;
            }
            if (json.charAt(i) != '"') break;

            int keyEnd = findStringEnd(json, i, len);
            if (keyEnd < 0) break;
            String key = unescapeJsonString(json.substring(i + 1, keyEnd));
            i = skipWs(json, keyEnd + 1, len);
            if (i >= len || json.charAt(i) != ':') break;
            i = skipWs(json, i + 1, len);
            if (i >= len) break;

            int valStart = i;
            int valEnd = findValueEnd(json, valStart, len);
            if (valEnd < 0) break;

            map.put(key, json.substring(valStart, valEnd).trim());
            i = valEnd;
        }
        return map;
    }

    private static String extractJsonFieldRaw(String json, String targetKey) {
        return extractTopLevelFields(json).get(targetKey);
    }

    private static String unquoteRaw(String raw, String defVal) {
        if (raw == null || raw.length() < 2 || raw.charAt(0) != '"' || raw.charAt(raw.length() - 1) != '"') {
            return defVal;
        }
        return unescapeJsonString(raw.substring(1, raw.length() - 1));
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

    private static int parseIntSafe(String raw, int defVal) {
        if (raw == null || raw.isEmpty()) return defVal;
        try {
            return (int) Math.round(Double.parseDouble(raw));
        } catch (NumberFormatException ignored) {
            return defVal;
        }
    }

    private static long parseLongSafe(String raw, long defVal) {
        if (raw == null || raw.isEmpty()) return defVal;
        try {
            return Math.round(Double.parseDouble(raw));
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
