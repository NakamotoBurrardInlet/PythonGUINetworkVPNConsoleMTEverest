"""
Everest Privacy Hub v2 — PyQt6 Advanced Privacy Proxy Workbench.

Capabilities:
- Multi-hop sequential HTTP CONNECT proxy chaining & round-robin/random failover pools
- Strict fail-closed kill-switch (zero direct local IP egress when no upstream is ready)
- Wildcard ephemeral port (0), fixed port, or random-range binding with auto-rotation timer
- Dual-DoH resolver (Cloudflare 1.1.1.1 & Google 8.8.8.8) with Weighted Split & Latency Race
- Custom QPainter live throughput sparkline, animated routing topology, & Everest silhouette card
- Simulated Mount Everest geo-profile (6 presets, micro-jitter, /__geo_profile endpoint)
- Granular HTTP header stripping, domain allow/block lists, & optional local proxy auth
- AES-256-GCM + PBKDF2-HMAC-SHA256 vault, tamper-test, & encrypted .eprof profile save/load
- Sanitized telemetry-only Gemini API policy optimizer with JSON diff preview & 1-click apply
"""

from __future__ import annotations

import base64
import csv
import hashlib
import hmac
import json
import math
import os
import queue
import random
import re
import select
import socket
import socketserver
import sys
import threading
import time
from collections import deque
from dataclasses import asdict, dataclass, field
from typing import Any
from urllib.parse import urlencode, urlsplit
from urllib.request import Request, urlopen

from cryptography.hazmat.primitives import hashes
from cryptography.hazmat.primitives.ciphers.aead import AESGCM
from cryptography.hazmat.primitives.kdf.pbkdf2 import PBKDF2HMAC

from PyQt6.QtCore import QObject, QPointF, QRectF, Qt, QTimer, pyqtSignal
from PyQt6.QtGui import (
    QBrush,
    QColor,
    QFont,
    QLinearGradient,
    QPainter,
    QPainterPath,
    QPen,
)
from PyQt6.QtWidgets import (
    QAbstractItemView,
    QApplication,
    QCheckBox,
    QComboBox,
    QDoubleSpinBox,
    QFileDialog,
    QFormLayout,
    QFrame,
    QGridLayout,
    QGroupBox,
    QHBoxLayout,
    QHeaderView,
    QLabel,
    QLineEdit,
    QListWidget,
    QListWidgetItem,
    QMainWindow,
    QMessageBox,
    QPlainTextEdit,
    QProgressBar,
    QPushButton,
    QScrollArea,
    QSizePolicy,
    QSlider,
    QSpinBox,
    QSplitter,
    QStackedWidget,
    QStatusBar,
    QTableWidget,
    QTableWidgetItem,
    QTextEdit,
    QVBoxLayout,
    QWidget,
)

try:
    from google import genai
    HAS_GENAI = True
except ImportError:
    genai = None  # type: ignore[assignment]
    HAS_GENAI = False


# ---------------------------------------------------------------------------
# Static Constants & Verified Presets
# ---------------------------------------------------------------------------

DOH_PROVIDERS: dict[str, tuple[str, str]] = {
    "cloudflare": ("Cloudflare 1.1.1.1", "https://cloudflare-dns.com/dns-query"),
    "google": ("Google 8.8.8.8", "https://dns.google/resolve"),
}

EVEREST_PRESETS: dict[str, dict[str, Any]] = {
    "Summit (8,848.86 m)": {
        "label": "Mount Everest Summit (Simulated)",
        "latitude": 27.9881,
        "longitude": 86.9250,
        "elevation_m": 8848.86,
        "timezone": "Asia/Kathmandu",
        "region": "Sagarmatha / Tingri Border",
    },
    "Camp IV — South Col (7,950 m)": {
        "label": "Everest Camp IV South Col (Simulated)",
        "latitude": 27.9739,
        "longitude": 86.9297,
        "elevation_m": 7950.0,
        "timezone": "Asia/Kathmandu",
        "region": "Khumbu / South Col",
    },
    "Camp II — Western Cwm (6,400 m)": {
        "label": "Everest Camp II Western Cwm (Simulated)",
        "latitude": 27.9806,
        "longitude": 86.9019,
        "elevation_m": 6400.0,
        "timezone": "Asia/Kathmandu",
        "region": "Western Cwm, Nepal",
    },
    "Base Camp — South (5,364 m)": {
        "label": "Everest Base Camp South (Simulated)",
        "latitude": 28.0026,
        "longitude": 86.8528,
        "elevation_m": 5364.0,
        "timezone": "Asia/Kathmandu",
        "region": "Solukhumbu, Nepal",
    },
    "Base Camp — North (5,150 m)": {
        "label": "Everest Base Camp North (Simulated)",
        "latitude": 28.1419,
        "longitude": 86.8519,
        "elevation_m": 5150.0,
        "timezone": "Asia/Shanghai",
        "region": "Tingri County, Tibet",
    },
}

DEFAULT_STRIP_HEADERS: dict[str, bool] = {
    "referer": True,
    "x-forwarded-for": True,
    "via": True,
    "forwarded": True,
    "client-ip": True,
    "x-real-ip": True,
    "from": True,
    "dnt": False,
    "sec-ch-ua": False,
    "sec-ch-ua-platform": False,
    "sec-ch-ua-mobile": False,
}

PRIVACY_BLOCKLIST_PRESET = [
    "doubleclick.net",
    "googlesyndication.com",
    "google-analytics.com",
    "googletagmanager.com",
    "facebook.net",
    "scorecardresearch.com",
    "taboola.com",
    "outbrain.com",
    "telemetry.local",
]

AI_ALLOWED_KEYS = {
    "doh_mode": {"rotate", "weighted", "race", "cloudflare_fallback", "google_fallback", "cloudflare", "google"},
    "routing_strategy": {"chain", "pool_rr", "pool_random"},
}

DARK_QSS = """
QMainWindow, QWidget {
    background-color: #0b1120;
    color: #e2e8f0;
    font-family: "Segoe UI", "Inter", sans-serif;
    font-size: 9.5pt;
}
QFrame#Sidebar {
    background-color: #0f172a;
    border-right: 1px solid #1e293b;
}
QFrame#TopBar {
    background-color: #0f172a;
    border-bottom: 1px solid #1e293b;
}
QFrame#Card {
    background-color: #131c31;
    border: 1px solid #22304a;
    border-radius: 10px;
}
QFrame#KpiCard {
    background-color: #111a2e;
    border: 1px solid #1f2e49;
    border-radius: 9px;
}
QPushButton#NavBtn {
    text-align: left;
    padding: 10px 14px;
    border: none;
    border-radius: 7px;
    color: #94a3b8;
    background-color: transparent;
    font-weight: 600;
}
QPushButton#NavBtn:hover {
    background-color: #1e293b;
    color: #f1f5f9;
}
QPushButton#NavBtn[active="true"] {
    background-color: #162a47;
    color: #38bdf8;
    border-left: 3px solid #38bdf8;
}
QPushButton {
    background-color: #1e293b;
    color: #e2e8f0;
    border: 1px solid #334155;
    border-radius: 6px;
    padding: 6px 12px;
    font-weight: 600;
}
QPushButton:hover {
    background-color: #293850;
    border-color: #475569;
}
QPushButton#PrimaryBtn {
    background-color: #0ea5e9;
    color: #082f49;
    border: none;
}
QPushButton#PrimaryBtn:hover {
    background-color: #38bdf8;
}
QPushButton#SuccessBtn {
    background-color: #10b981;
    color: #022c22;
    border: none;
}
QPushButton#SuccessBtn:hover {
    background-color: #34d399;
}
QPushButton#DangerBtn {
    background-color: #ef4444;
    color: #ffffff;
    border: none;
}
QPushButton#DangerBtn:hover {
    background-color: #f87171;
}
QPushButton#WarnBtn {
    background-color: #f59e0b;
    color: #1c1917;
    border: none;
}
QPushButton#WarnBtn:hover {
    background-color: #fbbf24;
}
QLineEdit, QComboBox, QSpinBox, QDoubleSpinBox, QTextEdit, QPlainTextEdit, QListWidget {
    background-color: #0b1222;
    color: #e2e8f0;
    border: 1px solid #2a3954;
    border-radius: 6px;
    padding: 5px 8px;
    selection-background-color: #0284c7;
}
QLineEdit:focus, QComboBox:focus, QSpinBox:focus, QDoubleSpinBox:focus, QTextEdit:focus, QPlainTextEdit:focus {
    border-color: #38bdf8;
}
QGroupBox {
    background-color: #131c31;
    border: 1px solid #22304a;
    border-radius: 9px;
    margin-top: 10px;
    padding: 12px 10px 10px 10px;
    font-weight: 700;
    color: #cbd5e1;
}
QGroupBox::title {
    subcontrol-origin: margin;
    subcontrol-position: top left;
    left: 12px;
    padding: 0 5px;
    color: #38bdf8;
}
QTableWidget {
    background-color: #0b1222;
    alternate-background-color: #0f182b;
    gridline-color: #1e293b;
    border: 1px solid #22304a;
    border-radius: 7px;
    color: #e2e8f0;
}
QHeaderView::section {
    background-color: #162036;
    color: #94a3b8;
    border: none;
    border-bottom: 1px solid #2a3954;
    border-right: 1px solid #1e293b;
    padding: 6px 8px;
    font-weight: 700;
    font-size: 8.5pt;
}
QCheckBox {
    spacing: 7px;
    color: #cbd5e1;
}
QCheckBox::indicator {
    width: 16px;
    height: 16px;
    border-radius: 4px;
    border: 1px solid #475569;
    background-color: #0b1222;
}
QCheckBox::indicator:checked {
    background-color: #0ea5e9;
    border-color: #38bdf8;
}
QProgressBar {
    background-color: #0b1222;
    border: 1px solid #22304a;
    border-radius: 5px;
    text-align: center;
    color: #e2e8f0;
    font-size: 8pt;
}
QProgressBar::chunk {
    background-color: qlineargradient(x1:0, y1:0, x2:1, y2:0, stop:0 #0284c7, stop:1 #10b981);
    border-radius: 4px;
}
QScrollBar:vertical {
    background: #0b1120;
    width: 10px;
}
QScrollBar::handle:vertical {
    background: #293850;
    border-radius: 5px;
    min-height: 24px;
}
QScrollBar::add-line:vertical, QScrollBar::sub-line:vertical {
    height: 0px;
}
QStatusBar {
    background-color: #0f172a;
    border-top: 1px solid #1e293b;
    color: #94a3b8;
    font-size: 8.5pt;
}
"""


# ---------------------------------------------------------------------------
# Data Models
# ---------------------------------------------------------------------------

@dataclass
class ProxyHop:
    label: str
    host: str
    port: int
    username: str = ""
    password: str = ""
    enabled: bool = True
    last_latency_ms: float | None = None
    last_status: str = "Untested"


@dataclass
class AppConfig:
    bind_host: str = "127.0.0.1"
    port_mode: str = "ephemeral"  # ephemeral | fixed | range
    fixed_port: int = 8888
    range_min: int = 12000
    range_max: int = 18000
    auto_rotate_sec: int = 0  # 0 = disabled

    routing_strategy: str = "chain"  # chain | pool_rr | pool_random
    strict_kill_switch: bool = True
    redact_logs: bool = True

    doh_mode: str = "rotate"  # rotate | weighted | race | cloudflare_fallback | google_fallback | cloudflare | google
    doh_cf_weight: int = 50
    doh_timeout_sec: float = 4.0

    everest_enabled: bool = True
    everest_preset: str = "Summit (8,848.86 m)"
    everest_label: str = "Mount Everest Summit (Simulated)"
    everest_lat: float = 27.9881
    everest_lon: float = 86.9250
    everest_elev: float = 8848.86
    everest_tz: str = "Asia/Kathmandu"
    everest_jitter: float = 0.0
    everest_header_prefix: str = "X-Simulated-Geo"

    ua_mode: str = "keep"  # keep | minimal | custom
    ua_custom: str = "EverestPrivacyClient/2.0"
    strip_headers: dict[str, bool] = field(default_factory=lambda: dict(DEFAULT_STRIP_HEADERS))

    blocklist: list[str] = field(default_factory=lambda: ["doubleclick.net", "telemetry.local"])
    allowlist: list[str] = field(default_factory=list)

    local_auth_enabled: bool = False
    local_auth_user: str = "everest"
    local_auth_pass: str = ""

    socket_timeout_sec: int = 12
    relay_buffer_bytes: int = 32768
    max_connections: int = 128

    hops: list[ProxyHop] = field(default_factory=list)

    def clone(self) -> "AppConfig":
        return AppConfig(
            bind_host=self.bind_host,
            port_mode=self.port_mode,
            fixed_port=self.fixed_port,
            range_min=self.range_min,
            range_max=self.range_max,
            auto_rotate_sec=self.auto_rotate_sec,
            routing_strategy=self.routing_strategy,
            strict_kill_switch=self.strict_kill_switch,
            redact_logs=self.redact_logs,
            doh_mode=self.doh_mode,
            doh_cf_weight=self.doh_cf_weight,
            doh_timeout_sec=self.doh_timeout_sec,
            everest_enabled=self.everest_enabled,
            everest_preset=self.everest_preset,
            everest_label=self.everest_label,
            everest_lat=self.everest_lat,
            everest_lon=self.everest_lon,
            everest_elev=self.everest_elev,
            everest_tz=self.everest_tz,
            everest_jitter=self.everest_jitter,
            everest_header_prefix=self.everest_header_prefix,
            ua_mode=self.ua_mode,
            ua_custom=self.ua_custom,
            strip_headers=dict(self.strip_headers),
            blocklist=list(self.blocklist),
            allowlist=list(self.allowlist),
            local_auth_enabled=self.local_auth_enabled,
            local_auth_user=self.local_auth_user,
            local_auth_pass=self.local_auth_pass,
            socket_timeout_sec=self.socket_timeout_sec,
            relay_buffer_bytes=self.relay_buffer_bytes,
            max_connections=self.max_connections,
            hops=[ProxyHop(**asdict(h)) for h in self.hops],
        )


# ---------------------------------------------------------------------------
# Thread-Safe Signals & Runtime Statistics
# ---------------------------------------------------------------------------

class BridgeSignals(QObject):
    log_event = pyqtSignal(str, str, str, str)  # ts, category, target, message
    doh_test_done = pyqtSignal(str, bool, str)
    hop_probe_done = pyqtSignal(int, bool, float, str)
    ai_result = pyqtSignal(str, dict)
    ai_error = pyqtSignal(str)
    geo_test_done = pyqtSignal(bool, str)


class RuntimeStats:
    def __init__(self) -> None:
        self._lock = threading.Lock()
        self.counters: dict[str, int] = {
            "active_conns": 0,
            "conns_total": 0,
            "bytes_in": 0,
            "bytes_out": 0,
            "blocked_leaks": 0,
            "blocked_domains": 0,
            "auth_rejects": 0,
            "doh_queries": 0,
            "doh_errors": 0,
            "header_strips": 0,
        }
        self.provider_stats: dict[str, dict[str, Any]] = {
            "cloudflare": {"queries": 0, "errors": 0, "latency_sum": 0.0},
            "google": {"queries": 0, "errors": 0, "latency_sum": 0.0},
        }
        self._last_in = 0
        self._last_out = 0
        self._last_leaks = 0
        self._last_sample_ts = time.monotonic()

    def inc(self, key: str, delta: int = 1) -> None:
        with self._lock:
            self.counters[key] = self.counters.get(key, 0) + delta

    def record_doh(self, provider: str, ok: bool, latency_ms: float) -> None:
        with self._lock:
            p = self.provider_stats[provider]
            if ok:
                p["queries"] += 1
                p["latency_sum"] += latency_ms
                self.counters["doh_queries"] += 1
            else:
                p["errors"] += 1
                self.counters["doh_errors"] += 1

    def snapshot(self) -> dict[str, Any]:
        with self._lock:
            prov_copy = {}
            for k, v in self.provider_stats.items():
                avg = (v["latency_sum"] / v["queries"]) if v["queries"] else 0.0
                prov_copy[k] = {"queries": v["queries"], "errors": v["errors"], "avg_ms": avg}
            return {
                "counters": dict(self.counters),
                "providers": prov_copy,
            }

    def sample_rates(self) -> tuple[float, float, int]:
        now = time.monotonic()
        with self._lock:
            dt = max(0.05, now - self._last_sample_ts)
            b_in = self.counters["bytes_in"]
            b_out = self.counters["bytes_out"]
            leaks = self.counters["blocked_leaks"]
            in_kbs = (b_in - self._last_in) / 1024.0 / dt
            out_kbs = (b_out - self._last_out) / 1024.0 / dt
            leak_delta = leaks - self._last_leaks
            self._last_in = b_in
            self._last_out = b_out
            self._last_leaks = leaks
            self._last_sample_ts = now
            return max(0.0, in_kbs), max(0.0, out_kbs), max(0, leak_delta)

    def reset(self) -> None:
        with self._lock:
            active = self.counters["active_conns"]
            for k in self.counters:
                self.counters[k] = 0
            self.counters["active_conns"] = active
            for p in self.provider_stats.values():
                p["queries"] = 0
                p["errors"] = 0
                p["latency_sum"] = 0.0
            self._last_in = 0
            self._last_out = 0
            self._last_leaks = 0
            self._last_sample_ts = time.monotonic()


# ---------------------------------------------------------------------------
# Cryptography Layer: PBKDF2-HMAC-SHA256 + AES-256-GCM + HMAC-SHA256
# ---------------------------------------------------------------------------

class CryptoVault:
    def __init__(self, passphrase: str = "", iterations: int = 600_000) -> None:
        self.iterations = max(100_000, min(1_200_000, int(iterations)))
        self.salt = os.urandom(16)
        if passphrase:
            self.key = self._derive(passphrase, self.salt, self.iterations)
            self.mode = f"PBKDF2-HMAC-SHA256 ({self.iterations:,} iters) -> AES-256-GCM"
            self.uses_passphrase = True
        else:
            self.key = AESGCM.generate_key(bit_length=256)
            self.mode = "CSPRNG-256 -> AES-256-GCM"
            self.uses_passphrase = False
        self.aesgcm = AESGCM(self.key)

    @staticmethod
    def _derive(passphrase: str, salt: bytes, iterations: int) -> bytes:
        kdf = PBKDF2HMAC(
            algorithm=hashes.SHA256(),
            length=32,
            salt=salt,
            iterations=iterations,
        )
        return kdf.derive(passphrase.encode("utf-8"))

    def key_fingerprint(self) -> str:
        return hashlib.sha256(self.key).hexdigest()[:16].upper()

    def encrypt_envelope(self, plaintext: bytes, aad: bytes = b"everest-hub-v2") -> dict[str, Any]:
        nonce = os.urandom(12)
        ciphertext = self.aesgcm.encrypt(nonce, plaintext, aad)
        digest = hashlib.sha256(ciphertext).hexdigest()
        tag_hmac = hmac.new(self.key, aad + nonce + ciphertext, hashlib.sha256).hexdigest()
        return {
            "version": 2,
            "mode": self.mode,
            "iterations": self.iterations,
            "aad": aad.decode("utf-8", errors="replace"),
            "salt_b64": base64.b64encode(self.salt).decode("ascii"),
            "nonce_b64": base64.b64encode(nonce).decode("ascii"),
            "ciphertext_b64": base64.b64encode(ciphertext).decode("ascii"),
            "sha256_ciphertext": digest,
            "hmac_sha256": tag_hmac,
        }

    def decrypt_envelope(self, envelope: dict[str, Any], aad_override: bytes | None = None) -> bytes:
        aad = aad_override if aad_override is not None else str(envelope.get("aad", "everest-hub-v2")).encode("utf-8")
        nonce = base64.b64decode(envelope["nonce_b64"])
        ciphertext = base64.b64decode(envelope["ciphertext_b64"])
        expected_hmac = hmac.new(self.key, aad + nonce + ciphertext, hashlib.sha256).hexdigest()
        if not hmac.compare_digest(expected_hmac, str(envelope.get("hmac_sha256", ""))):
            raise ValueError("HMAC-SHA256 authentication failed (tampered payload, wrong key, or wrong AAD).")
        return self.aesgcm.decrypt(nonce, ciphertext, aad)

    @classmethod
    def encrypt_with_passphrase(cls, plaintext: bytes, passphrase: str, iterations: int = 600_000) -> dict[str, Any]:
        temp = cls(passphrase=passphrase, iterations=iterations)
        return temp.encrypt_envelope(plaintext, aad=b"everest-profile-v2")

    @classmethod
    def decrypt_with_passphrase(cls, envelope: dict[str, Any], passphrase: str) -> bytes:
        salt = base64.b64decode(envelope["salt_b64"])
        iters = int(envelope.get("iterations", 600_000))
        key = cls._derive(passphrase, salt, iters)
        aad = str(envelope.get("aad", "everest-profile-v2")).encode("utf-8")
        nonce = base64.b64decode(envelope["nonce_b64"])
        ciphertext = base64.b64decode(envelope["ciphertext_b64"])
        expected_hmac = hmac.new(key, aad + nonce + ciphertext, hashlib.sha256).hexdigest()
        if not hmac.compare_digest(expected_hmac, str(envelope.get("hmac_sha256", ""))):
            raise ValueError("Profile decryption failed: wrong passphrase or corrupted file.")
        return AESGCM(key).decrypt(nonce, ciphertext, aad)

    def redact_token(self, text: str) -> str:
        h = hmac.new(self.key, text.encode("utf-8", errors="replace"), hashlib.sha256).hexdigest()
        return f"sha256:{h[:12]}"


# ---------------------------------------------------------------------------
# Dual-Provider DoH Resolver (Cloudflare 1.1.1.1 & Google 8.8.8.8)
# ---------------------------------------------------------------------------

class DoHResolver:
    def __init__(self, stats: RuntimeStats, log_cb) -> None:
        self.stats = stats
        self.log = log_cb
        self._lock = threading.Lock()
        self._cache: dict[str, dict[str, Any]] = {}
        self._rr_index = 0

    def flush_cache(self) -> None:
        with self._lock:
            self._cache.clear()
        self.log("DoH", "-", "DNS cache cleared.")

    def cache_snapshot(self) -> list[dict[str, Any]]:
        now = time.time()
        rows: list[dict[str, Any]] = []
        with self._lock:
            expired = [h for h, entry in self._cache.items() if entry["expires"] <= now]
            for h in expired:
                del self._cache[h]
            for host, entry in self._cache.items():
                rows.append({
                    "host": host,
                    "ip": entry["ip"],
                    "provider": entry["provider"],
                    "ttl_left": max(0, int(entry["expires"] - now)),
                    "latency_ms": entry["latency_ms"],
                })
        rows.sort(key=lambda r: r["ttl_left"], reverse=True)
        return rows

    def _query_one(self, hostname: str, provider_key: str, timeout_sec: float) -> tuple[str, int, float]:
        _, endpoint = DOH_PROVIDERS[provider_key]
        url = f"{endpoint}?{urlencode({'name': hostname, 'type': 'A'})}"
        req = Request(url, headers={"Accept": "application/dns-json"}, method="GET")
        t0 = time.perf_counter()
        try:
            with urlopen(req, timeout=timeout_sec) as resp:
                payload = json.loads(resp.read().decode("utf-8"))
            latency_ms = (time.perf_counter() - t0) * 1000.0
            if payload.get("Status") != 0:
                raise RuntimeError(f"DNS status {payload.get('Status')}")
            for ans in payload.get("Answer", []):
                if ans.get("type") == 1 and ans.get("data"):
                    ip = str(ans["data"])
                    ttl = max(30, min(int(ans.get("TTL", 120)), 3600))
                    self.stats.record_doh(provider_key, True, latency_ms)
                    return ip, ttl, latency_ms
            raise RuntimeError("No A record returned")
        except Exception:
            latency_ms = (time.perf_counter() - t0) * 1000.0
            self.stats.record_doh(provider_key, False, latency_ms)
            raise

    def _pick_order(self, mode: str, cf_weight: int) -> list[str]:
        if mode == "cloudflare":
            return ["cloudflare"]
        if mode == "google":
            return ["google"]
        if mode == "cloudflare_fallback":
            return ["cloudflare", "google"]
        if mode == "google_fallback":
            return ["google", "cloudflare"]
        if mode == "weighted":
            if random.randint(1, 100) <= cf_weight:
                return ["cloudflare", "google"]
            return ["google", "cloudflare"]
        # rotate
        with self._lock:
            order = ["cloudflare", "google"] if self._rr_index % 2 == 0 else ["google", "cloudflare"]
            self._rr_index += 1
        return order

    def resolve_ipv4(
        self,
        hostname: str,
        mode: str = "rotate",
        cf_weight: int = 50,
        timeout_sec: float = 4.0,
        bypass_cache: bool = False,
    ) -> tuple[str, str, int, float]:
        try:
            socket.inet_pton(socket.AF_INET, hostname)
            return hostname, "literal", 0, 0.0
        except OSError:
            pass

        now = time.time()
        if not bypass_cache:
            with self._lock:
                entry = self._cache.get(hostname)
                if entry and entry["expires"] > now:
                    return entry["ip"], f"{entry['provider']}(cache)", max(0, int(entry["expires"] - now)), entry["latency_ms"]

        if mode == "race":
            return self._resolve_race(hostname, timeout_sec)

        last_err: Exception | None = None
        for key in self._pick_order(mode, cf_weight):
            try:
                ip, ttl, ms = self._query_one(hostname, key, timeout_sec)
                with self._lock:
                    self._cache[hostname] = {
                        "ip": ip,
                        "provider": key,
                        "expires": time.time() + ttl,
                        "latency_ms": ms,
                    }
                return ip, key, ttl, ms
            except Exception as exc:  # noqa: BLE001
                last_err = exc
                self.log("DoH", key, f"Lookup error ({type(exc).__name__}); checking fallback.")

        raise RuntimeError(f"DoH lookup failed across providers ({last_err})")

    def _resolve_race(self, hostname: str, timeout_sec: float) -> tuple[str, str, int, float]:
        result_q: queue.Queue[tuple[bool, str, Any]] = queue.Queue()

        def worker(key: str) -> None:
            try:
                ip, ttl, ms = self._query_one(hostname, key, timeout_sec)
                result_q.put((True, key, (ip, ttl, ms)))
            except Exception as exc:  # noqa: BLE001
                result_q.put((False, key, exc))

        for key in ("cloudflare", "google"):
            threading.Thread(target=worker, args=(key,), daemon=True).start()

        errors: list[str] = []
        deadline = time.monotonic() + timeout_sec + 1.0
        for _ in range(2):
            remaining = max(0.1, deadline - time.monotonic())
            try:
                ok, key, payload = result_q.get(timeout=remaining)
            except queue.Empty:
                break
            if ok:
                ip, ttl, ms = payload
                with self._lock:
                    self._cache[hostname] = {
                        "ip": ip,
                        "provider": f"{key}(race)",
                        "expires": time.time() + ttl,
                        "latency_ms": ms,
                    }
                return ip, f"{key}(race)", ttl, ms
            errors.append(f"{key}:{type(payload).__name__}")

        raise RuntimeError(f"DoH latency race failed ({', '.join(errors) or 'timeout'})")


# ---------------------------------------------------------------------------
# Networking Helpers & Multi-Hop Privacy Proxy Server
# ---------------------------------------------------------------------------

def split_host_port(target: str, default_port: int) -> tuple[str, int]:
    t = target.strip()
    if t.startswith("["):
        end = t.find("]")
        if end != -1:
            host = t[1:end]
            rest = t[end + 1:]
            if rest.startswith(":") and rest[1:].isdigit():
                return host, int(rest[1:])
            return host, default_port
    if t.count(":") == 1:
        h, p = t.rsplit(":", 1)
        if p.isdigit():
            return h.strip(), int(p)
    return t, default_port


def make_basic_auth_header(username: str, password: str) -> str:
    raw = f"{username}:{password}".encode("utf-8")
    return "Basic " + base64.b64encode(raw).decode("ascii")


def recv_http_head(sock: socket.socket, max_bytes: int = 65536) -> tuple[bytes, bytes]:
    buf = b""
    while b"\r\n\r\n" not in buf and len(buf) < max_bytes:
        chunk = sock.recv(4096)
        if not chunk:
            break
        buf += chunk
    if b"\r\n\r\n" not in buf:
        return buf, b""
    head, _, rest = buf.partition(b"\r\n\r\n")
    return head, rest


class PrivacyProxyServer(socketserver.ThreadingTCPServer):
    allow_reuse_address = True
    daemon_threads = True

    def __init__(
        self,
        server_address: tuple[str, int],
        config_getter,
        vault_getter,
        resolver: DoHResolver,
        stats: RuntimeStats,
        log_cb,
    ) -> None:
        self.get_config = config_getter
        self.get_vault = vault_getter
        self.resolver = resolver
        self.stats = stats
        self.log = log_cb
        self.stop_event = threading.Event()
        self._rr_lock = threading.Lock()
        self._pool_idx = 0
        super().__init__(server_address, PrivacyProxyHandler)

    def next_pool_order(self, hops: list[ProxyHop], randomize: bool) -> list[ProxyHop]:
        if not hops:
            return []
        if randomize:
            shuffled = list(hops)
            random.shuffle(shuffled)
            return shuffled
        with self._rr_lock:
            idx = self._pool_idx % len(hops)
            self._pool_idx += 1
        return hops[idx:] + hops[:idx]


class PrivacyProxyHandler(socketserver.BaseRequestHandler):
    def _fmt(self, target: str, cfg: AppConfig) -> str:
        if cfg.redact_logs:
            return self.server.get_vault().redact_token(target)  # type: ignore[attr-defined]
        return target

    @staticmethod
    def _host_matches(host: str, patterns: list[str]) -> bool:
        hl = host.lower().rstrip(".")
        for p in patterns:
            pat = p.strip().lower().lstrip(".")
            if pat and (hl == pat or hl.endswith("." + pat)):
                return True
        return False

    def _is_domain_blocked(self, host: str, cfg: AppConfig) -> bool:
        if cfg.allowlist and self._host_matches(host, cfg.allowlist):
            return False
        if cfg.blocklist and self._host_matches(host, cfg.blocklist):
            return True
        return False

    def _send_error(self, code: int, reason: str, message: str, extra_headers: list[str] | None = None) -> None:
        body = (message + "\n").encode("utf-8")
        hdrs = [
            f"HTTP/1.1 {code} {reason}",
            "Content-Type: text/plain; charset=utf-8",
            f"Content-Length: {len(body)}",
            "Connection: close",
        ]
        if extra_headers:
            hdrs.extend(extra_headers)
        resp = ("\r\n".join(hdrs) + "\r\n\r\n").encode("ascii") + body
        try:
            self.request.sendall(resp)
            self.server.stats.inc("bytes_out", len(resp))  # type: ignore[attr-defined]
        except OSError:
            pass

    def _check_local_auth(self, raw_headers: list[str], cfg: AppConfig) -> bool:
        if not cfg.local_auth_enabled or not cfg.local_auth_pass:
            return True
        expected = make_basic_auth_header(cfg.local_auth_user, cfg.local_auth_pass)
        for line in raw_headers:
            if ":" in line:
                k, v = line.split(":", 1)
                if k.strip().lower() == "proxy-authorization":
                    return hmac.compare_digest(v.strip(), expected)
        return False

    def _current_everest_payload(self, cfg: AppConfig) -> dict[str, Any]:
        lat = cfg.everest_lat
        lon = cfg.everest_lon
        if cfg.everest_jitter > 0.0:
            lat += random.uniform(-cfg.everest_jitter, cfg.everest_jitter)
            lon += random.uniform(-cfg.everest_jitter, cfg.everest_jitter)
        return {
            "label": cfg.everest_label,
            "preset": cfg.everest_preset,
            "latitude": round(lat, 6),
            "longitude": round(lon, 6),
            "elevation_m": cfg.everest_elev,
            "timezone": cfg.everest_tz,
            "simulated_only": True,
            "active_port": self.server.server_address[1],
            "timestamp_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        }

    def _serve_local_geo(self, cfg: AppConfig) -> None:
        body = json.dumps(self._current_everest_payload(cfg), indent=2).encode("utf-8")
        resp = (
            "HTTP/1.1 200 OK\r\n"
            "Content-Type: application/json\r\n"
            f"Content-Length: {len(body)}\r\n"
            "Connection: close\r\n\r\n"
        ).encode("ascii") + body
        self.request.sendall(resp)
        self.server.stats.inc("bytes_out", len(resp))  # type: ignore[attr-defined]

    def _open_hop_chain(self, hops: list[ProxyHop], timeout: int) -> tuple[socket.socket, ProxyHop]:
        """Connects to hops[0], then tunnels via HTTP CONNECT through hops[1..N-1]."""
        sock = socket.create_connection((hops[0].host, hops[0].port), timeout=timeout)
        sock.settimeout(timeout)
        try:
            for i in range(len(hops) - 1):
                cur_hop = hops[i]
                next_hop = hops[i + 1]
                req_lines = [
                    f"CONNECT {next_hop.host}:{next_hop.port} HTTP/1.1",
                    f"Host: {next_hop.host}:{next_hop.port}",
                ]
                if cur_hop.username:
                    req_lines.append("Proxy-Authorization: " + make_basic_auth_header(cur_hop.username, cur_hop.password))
                sock.sendall(("\r\n".join(req_lines) + "\r\n\r\n").encode("ascii"))
                head, _ = recv_http_head(sock, max_bytes=16384)
                status_line = head.split(b"\r\n", 1)[0].decode("iso-8859-1", errors="replace")
                if not re.search(r"\s2\d\d(\s|$)", status_line):
                    raise OSError(f"Hop '{cur_hop.label}' rejected tunnel to '{next_hop.label}': {status_line}")
            return sock, hops[-1]
        except Exception:
            sock.close()
            raise

    def _establish_upstream(
        self,
        cfg: AppConfig,
        server: PrivacyProxyServer,
    ) -> tuple[socket.socket | None, ProxyHop | None, str]:
        enabled = [h for h in cfg.hops if h.enabled and h.host.strip() and 1 <= h.port <= 65535]
        if not enabled:
            return None, None, "none"

        if cfg.routing_strategy == "chain":
            try:
                sock, tail = self._open_hop_chain(enabled, cfg.socket_timeout_sec)
                label = "CHAIN(" + "->".join(h.label for h in enabled) + ")"
                return sock, tail, label
            except OSError as exc:
                server.stats.inc("blocked_leaks")
                server.log("BLOCKED", "-", f"Chain connect failed ({exc}); failing closed.")
                return None, None, "chain_fail"

        order = server.next_pool_order(enabled, randomize=(cfg.routing_strategy == "pool_random"))
        for hop in order:
            try:
                sock, tail = self._open_hop_chain([hop], cfg.socket_timeout_sec)
                return sock, tail, f"POOL({hop.label})"
            except OSError as exc:
                server.log("SYSTEM", hop.label, f"Pool hop unreachable ({exc}); trying next.")
        server.stats.inc("blocked_leaks")
        return None, None, "pool_fail"

    def _relay(self, client_sock: socket.socket, remote_sock: socket.socket, buf_size: int) -> None:
        server: PrivacyProxyServer = self.server  # type: ignore[assignment]
        sockets = [client_sock, remote_sock]
        while not server.stop_event.is_set():
            try:
                readable, _, exc_list = select.select(sockets, [], sockets, 0.4)
            except (OSError, ValueError):
                break
            if exc_list:
                break
            if not readable:
                continue
            for sock in readable:
                try:
                    data = sock.recv(buf_size)
                except OSError:
                    return
                if not data:
                    return
                dest = remote_sock if sock is client_sock else client_sock
                try:
                    dest.sendall(data)
                except OSError:
                    return
                if sock is client_sock:
                    server.stats.inc("bytes_out", len(data))
                else:
                    server.stats.inc("bytes_in", len(data))

    def handle(self) -> None:
        server: PrivacyProxyServer = self.server  # type: ignore[assignment]
        cfg: AppConfig = server.get_config()

        if server.stats.snapshot()["counters"]["active_conns"] >= cfg.max_connections:
            self._send_error(503, "Service Unavailable", "Maximum concurrent proxy connections reached.")
            return

        server.stats.inc("active_conns", 1)
        server.stats.inc("conns_total", 1)
        try:
            self.request.settimeout(cfg.socket_timeout_sec)
            head, remainder = recv_http_head(self.request)
            if not head:
                return
            server.stats.inc("bytes_in", len(head) + len(remainder))
            lines = head.decode("iso-8859-1", errors="replace").split("\r\n")
            if not lines or not lines[0].strip():
                return
            parts = lines[0].split()
            if len(parts) < 3:
                self._send_error(400, "Bad Request", "Malformed HTTP request line.")
                return

            method, target, version = parts[0].upper(), parts[1], parts[2]
            raw_headers = lines[1:]

            if method == "GET" and target.rstrip("/") == "/__geo_profile":
                self._serve_local_geo(cfg)
                server.log("SYSTEM", "/__geo_profile", f"Served {cfg.everest_preset}")
                return

            if not self._check_local_auth(raw_headers, cfg):
                server.stats.inc("auth_rejects")
                server.log("BLOCKED", "-", "Rejected client: invalid/missing local proxy credentials.")
                self._send_error(
                    407,
                    "Proxy Authentication Required",
                    "Local proxy authentication required.",
                    extra_headers=['Proxy-Authenticate: Basic realm="EverestPrivacyHub"'],
                )
                return

            if method == "CONNECT":
                self._handle_connect(target, cfg, server)
            else:
                self._handle_http(method, target, version, raw_headers, remainder, cfg, server)
        except OSError:
            pass
        finally:
            server.stats.inc("active_conns", -1)

    def _handle_connect(self, target: str, cfg: AppConfig, server: PrivacyProxyServer) -> None:
        host, port = split_host_port(target, 443)
        if self._is_domain_blocked(host, cfg):
            server.stats.inc("blocked_domains")
            server.log("BLOCKED", self._fmt(host, cfg), "Domain matched blocklist.")
            self._send_error(403, "Forbidden", "Domain blocked by privacy rules.")
            return

        remote: socket.socket | None = None
        try:
            remote, tail_hop, route_lbl = self._establish_upstream(cfg, server)
            if remote is None:
                if route_lbl in {"chain_fail", "pool_fail"}:
                    self._send_error(502, "Bad Gateway", "Configured upstream proxy hop(s) failed; kill-switch held.")
                    return
                if cfg.strict_kill_switch:
                    server.stats.inc("blocked_leaks")
                    server.log("BLOCKED", self._fmt(f"{host}:{port}", cfg), "Kill-switch blocked direct local egress.")
                    self._send_error(
                        403,
                        "Forbidden",
                        "Strict Kill-Switch active: add an upstream proxy hop or disable kill-switch for DoH direct testing.",
                    )
                    return
                ip, prov, _, ms = server.resolver.resolve_ipv4(
                    host, mode=cfg.doh_mode, cf_weight=cfg.doh_cf_weight, timeout_sec=cfg.doh_timeout_sec
                )
                remote = socket.create_connection((ip, port), timeout=cfg.socket_timeout_sec)
                remote.settimeout(cfg.socket_timeout_sec)
                route_lbl = f"DoH:{prov}({ms:.0f}ms)"
            else:
                assert tail_hop is not None
                lines = [f"CONNECT {host}:{port} HTTP/1.1", f"Host: {host}:{port}"]
                if tail_hop.username:
                    lines.append("Proxy-Authorization: " + make_basic_auth_header(tail_hop.username, tail_hop.password))
                remote.sendall(("\r\n".join(lines) + "\r\n\r\n").encode("ascii"))
                up_head, up_leftover = recv_http_head(remote, max_bytes=16384)
                status = up_head.split(b"\r\n", 1)[0].decode("iso-8859-1", errors="replace")
                if not re.search(r"\s2\d\d(\s|$)", status):
                    self._send_error(502, "Bad Gateway", f"Tail hop rejected CONNECT: {status}")
                    return
                self.request.sendall(b"HTTP/1.1 200 Connection Established\r\n\r\n")
                if up_leftover:
                    self.request.sendall(up_leftover)
                server.log("TUNNEL", self._fmt(f"{host}:{port}", cfg), route_lbl)
                self._relay(self.request, remote, cfg.relay_buffer_bytes)
                return

            self.request.sendall(b"HTTP/1.1 200 Connection Established\r\n\r\n")
            server.log("TUNNEL", self._fmt(f"{host}:{port}", cfg), route_lbl)
            self._relay(self.request, remote, cfg.relay_buffer_bytes)
        except Exception as exc:  # noqa: BLE001
            self._send_error(502, "Bad Gateway", f"CONNECT error: {type(exc).__name__}")
        finally:
            if remote is not None:
                try:
                    remote.close()
                except OSError:
                    pass

    def _handle_http(
        self,
        method: str,
        target: str,
        version: str,
        raw_headers: list[str],
        remainder: bytes,
        cfg: AppConfig,
        server: PrivacyProxyServer,
    ) -> None:
        parsed = urlsplit(target)
        host = parsed.hostname
        if not host:
            self._send_error(400, "Bad Request", "Absolute HTTP URL required in proxy mode.")
            return
        port = int(parsed.port or 80)

        if self._is_domain_blocked(host, cfg):
            server.stats.inc("blocked_domains")
            server.log("BLOCKED", self._fmt(host, cfg), "Domain matched blocklist.")
            self._send_error(403, "Forbidden", "Domain blocked by privacy rules.")
            return

        # Clean outbound headers
        clean_hdrs: list[str] = []
        stripped_count = 0
        for line in raw_headers:
            if ":" not in line:
                continue
            k, v = line.split(":", 1)
            kl = k.strip().lower()
            if kl in {"proxy-connection", "proxy-authorization"}:
                stripped_count += 1
                continue
            if cfg.strip_headers.get(kl, False):
                stripped_count += 1
                continue
            if kl == "user-agent":
                if cfg.ua_mode == "minimal":
                    clean_hdrs.append("User-Agent: PrivacyClient/2.0")
                    continue
                if cfg.ua_mode == "custom" and cfg.ua_custom.strip():
                    clean_hdrs.append(f"User-Agent: {cfg.ua_custom.strip()}")
                    continue
            clean_hdrs.append(f"{k.strip()}: {v.strip()}")

        if stripped_count:
            server.stats.inc("header_strips", stripped_count)

        if cfg.everest_enabled:
            geo = self._current_everest_payload(cfg)
            prefix = cfg.everest_header_prefix.strip() or "X-Simulated-Geo"
            clean_hdrs.extend([
                f"{prefix}-Label: {geo['label']}",
                f"{prefix}-Lat: {geo['latitude']}",
                f"{prefix}-Lon: {geo['longitude']}",
                f"{prefix}-Elevation-M: {geo['elevation_m']}",
                f"{prefix}-Timezone: {geo['timezone']}",
            ])

        remote: socket.socket | None = None
        try:
            remote, tail_hop, route_lbl = self._establish_upstream(cfg, server)
            if remote is None:
                if route_lbl in {"chain_fail", "pool_fail"}:
                    self._send_error(502, "Bad Gateway", "Upstream proxy hop(s) failed; kill-switch held.")
                    return
                if cfg.strict_kill_switch:
                    server.stats.inc("blocked_leaks")
                    server.log("BLOCKED", self._fmt(f"{host}:{port}", cfg), "Kill-switch blocked direct HTTP egress.")
                    self._send_error(403, "Forbidden", "Strict Kill-Switch active: direct local egress blocked.")
                    return
                ip, prov, _, ms = server.resolver.resolve_ipv4(
                    host, mode=cfg.doh_mode, cf_weight=cfg.doh_cf_weight, timeout_sec=cfg.doh_timeout_sec
                )
                remote = socket.create_connection((ip, port), timeout=cfg.socket_timeout_sec)
                remote.settimeout(cfg.socket_timeout_sec)
                route_lbl = f"DoH:{prov}({ms:.0f}ms)"
                path = (parsed.path or "/") + (f"?{parsed.query}" if parsed.query else "")
                req_target = path
            else:
                assert tail_hop is not None
                if tail_hop.username:
                    clean_hdrs.append("Proxy-Authorization: " + make_basic_auth_header(tail_hop.username, tail_hop.password))
                req_target = target

            outbound = (
                f"{method} {req_target} {version}\r\n" + "\r\n".join(clean_hdrs) + "\r\n\r\n"
            ).encode("iso-8859-1", errors="replace") + remainder
            remote.sendall(outbound)
            server.stats.inc("bytes_out", len(outbound))
            server.log("HTTP", self._fmt(f"{host}:{port}", cfg), f"{method} via {route_lbl} (-{stripped_count} hdrs)")
            self._relay(self.request, remote, cfg.relay_buffer_bytes)
        except Exception as exc:  # noqa: BLE001
            self._send_error(502, "Bad Gateway", f"HTTP proxy error: {type(exc).__name__}")
        finally:
            if remote is not None:
                try:
                    remote.close()
                except OSError:
                    pass


# ---------------------------------------------------------------------------
# Custom QPainter Visualization Widgets
# ---------------------------------------------------------------------------

class TrafficSparklineWidget(QWidget):
    """Real-time dual-series area sparkline for Inbound/Outbound KB/s + leak markers."""

    def __init__(self, max_points: int = 60, parent: QWidget | None = None) -> None:
        super().__init__(parent)
        self.max_points = max_points
        self.in_series: deque[float] = deque([0.0] * max_points, maxlen=max_points)
        self.out_series: deque[float] = deque([0.0] * max_points, maxlen=max_points)
        self.leak_series: deque[int] = deque([0] * max_points, maxlen=max_points)
        self.paused = False
        self.setMinimumHeight(185)
        self.setSizePolicy(QSizePolicy.Policy.Expanding, QSizePolicy.Policy.Fixed)

    def push(self, in_kbs: float, out_kbs: float, leak_delta: int) -> None:
        if self.paused:
            return
        self.in_series.append(in_kbs)
        self.out_series.append(out_kbs)
        self.leak_series.append(leak_delta)
        self.update()

    def clear_data(self) -> None:
        self.in_series = deque([0.0] * self.max_points, maxlen=self.max_points)
        self.out_series = deque([0.0] * self.max_points, maxlen=self.max_points)
        self.leak_series = deque([0] * self.max_points, maxlen=self.max_points)
        self.update()

    def paintEvent(self, event) -> None:  # noqa: N802
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        w, h = self.width(), self.height()
        rect = QRectF(0, 0, w, h)
        p.fillRect(rect, QColor("#0b1222"))

        pad_l, pad_r, pad_t, pad_b = 54, 16, 26, 20
        pw = max(10.0, w - pad_l - pad_r)
        ph = max(10.0, h - pad_t - pad_b)

        peak = max(10.0, max(self.in_series, default=0.0), max(self.out_series, default=0.0)) * 1.2

        # Gridlines & Y labels
        grid_pen = QPen(QColor("#1c2940"), 1, Qt.PenStyle.DashLine)
        label_font = QFont("Consolas", 8)
        p.setFont(label_font)
        for i in range(5):
            y = pad_t + ph * (i / 4.0)
            p.setPen(grid_pen)
            p.drawLine(QPointF(pad_l, y), QPointF(pad_l + pw, y))
            val = peak * (1.0 - i / 4.0)
            p.setPen(QColor("#64748b"))
            p.drawText(QRectF(4, y - 8, pad_l - 8, 16), Qt.AlignmentFlag.AlignRight | Qt.AlignmentFlag.AlignVCenter, f"{val:.0f}")

        def draw_series(series: deque[float], stroke_hex: str, fill_alpha: int) -> None:
            pts = list(series)
            n = len(pts)
            if n < 2:
                return
            path = QPainterPath()
            fill_path = QPainterPath()
            for idx, val in enumerate(pts):
                x = pad_l + (idx / (n - 1)) * pw
                y = pad_t + ph * (1.0 - min(val, peak) / peak)
                if idx == 0:
                    path.moveTo(x, y)
                    fill_path.moveTo(x, pad_t + ph)
                    fill_path.lineTo(x, y)
                else:
                    path.lineTo(x, y)
                    fill_path.lineTo(x, y)
            fill_path.lineTo(pad_l + pw, pad_t + ph)
            fill_path.closeSubpath()

            col = QColor(stroke_hex)
            grad = QLinearGradient(0, pad_t, 0, pad_t + ph)
            grad.setColorAt(0.0, QColor(col.red(), col.green(), col.blue(), fill_alpha))
            grad.setColorAt(1.0, QColor(col.red(), col.green(), col.blue(), 8))
            p.fillPath(fill_path, grad)
            p.setPen(QPen(col, 2.0, Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap, Qt.PenJoinStyle.RoundJoin))
            p.drawPath(path)

        draw_series(self.in_series, "#38bdf8", 90)
        draw_series(self.out_series, "#10b981", 70)

        # Red vertical spike markers for blocked leaks
        leaks = list(self.leak_series)
        n = len(leaks)
        p.setPen(QPen(QColor("#ef4444"), 2.0))
        for idx, cnt in enumerate(leaks):
            if cnt > 0 and n > 1:
                x = pad_l + (idx / (n - 1)) * pw
                p.drawLine(QPointF(x, pad_t + ph - 10), QPointF(x, pad_t + ph))

        # Legend
        p.setFont(QFont("Segoe UI", 8, QFont.Weight.DemiBold))
        cur_in = self.in_series[-1] if self.in_series else 0.0
        cur_out = self.out_series[-1] if self.out_series else 0.0
        p.setPen(QColor("#38bdf8"))
        p.drawText(QPointF(pad_l, 15), f"● IN: {cur_in:.1f} KB/s")
        p.setPen(QColor("#10b981"))
        p.drawText(QPointF(pad_l + 115, 15), f"● OUT: {cur_out:.1f} KB/s")
        p.setPen(QColor("#ef4444"))
        p.drawText(QPointF(pad_l + 245, 15), "| Blocked Leaks")
        p.setPen(QColor("#64748b"))
        p.drawText(QRectF(pad_l, h - 17, pw, 15), Qt.AlignmentFlag.AlignRight, "Rolling 60s window (KB/s)")
        p.end()


class TopologyCanvasWidget(QWidget):
    """Animated live pipeline diagram depicting active routing path & hop chain."""

    def __init__(self, parent: QWidget | None = None) -> None:
        super().__init__(parent)
        self.running = False
        self.active_port = 0
        self.bind_host = "127.0.0.1"
        self.kill_switch = True
        self.routing_strategy = "chain"
        self.doh_mode = "rotate"
        self.hop_labels: list[str] = []
        self.everest_enabled = True
        self._phase = 0.0
        self.setMinimumHeight(145)
        self.setSizePolicy(QSizePolicy.Policy.Expanding, QSizePolicy.Policy.Fixed)

    def advance(self) -> None:
        if self.running:
            self._phase = (self._phase + 0.03) % 1.0
            self.update()

    def update_state(
        self,
        running: bool,
        bind_host: str,
        active_port: int,
        kill_switch: bool,
        routing_strategy: str,
        doh_mode: str,
        hop_labels: list[str],
        everest_enabled: bool,
    ) -> None:
        self.running = running
        self.bind_host = bind_host
        self.active_port = active_port
        self.kill_switch = kill_switch
        self.routing_strategy = routing_strategy
        self.doh_mode = doh_mode
        self.hop_labels = list(hop_labels)
        self.everest_enabled = everest_enabled
        self.update()

    def paintEvent(self, event) -> None:  # noqa: N802
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        w, h = self.width(), self.height()
        p.fillRect(QRectF(0, 0, w, h), QColor("#0b1222"))

        # Build nodes dynamically
        nodes: list[tuple[str, str, str]] = [
            ("LOCAL APP", "Browser / curl", "#38bdf8"),
            ("EVEREST HUB", f"{self.bind_host}:{self.active_port or '---'}", "#0ea5e9" if self.running else "#475569"),
        ]
        if self.hop_labels:
            shown = self.hop_labels[:3]
            if self.routing_strategy == "chain":
                for i, lbl in enumerate(shown, 1):
                    nodes.append((f"HOP {i}", lbl[:14], "#10b981"))
                if len(self.hop_labels) > 3:
                    nodes.append(("+", f"{len(self.hop_labels) - 3} more hops", "#10b981"))
            else:
                nodes.append(("POOL", f"{len(self.hop_labels)} upstream nodes", "#10b981"))
            edge_col = QColor("#10b981")
            nodes.append(("REMOTE EXIT", "Target Host", "#8b5cf6"))
        else:
            if self.kill_switch:
                nodes.append(("KILL-SWITCH", "Direct Egress BLOCKED", "#ef4444"))
                edge_col = QColor("#ef4444")
            else:
                nodes.append(("DoH RESOLVE", f"1.1.1.1 / 8.8.8.8", "#f59e0b"))
                nodes.append(("DIRECT EXIT", "Real Local IP!", "#f59e0b"))
                edge_col = QColor("#f59e0b")

        n = len(nodes)
        box_w = min(160.0, (w - 40.0 - (n - 1) * 32.0) / max(1, n))
        box_h = 62.0
        gap = (w - 40.0 - box_w * n) / max(1, n - 1) if n > 1 else 0.0
        cy = h * 0.45

        centers: list[QPointF] = []
        rects: list[QRectF] = []
        for i in range(n):
            x = 20.0 + i * (box_w + gap)
            r = QRectF(x, cy - box_h / 2.0, box_w, box_h)
            rects.append(r)
            centers.append(r.center())

        # Connecting edges + animated pulse dot
        for i in range(n - 1):
            x1 = rects[i].right()
            x2 = rects[i + 1].left()
            pen_col = edge_col if i >= 1 else QColor("#38bdf8" if self.running else "#334155")
            p.setPen(QPen(pen_col, 2.2, Qt.PenStyle.SolidLine if self.running else Qt.PenStyle.DashLine))
            p.drawLine(QPointF(x1, cy), QPointF(x2, cy))
            if self.running:
                dot_x = x1 + (x2 - x1) * ((self._phase + i * 0.17) % 1.0)
                p.setBrush(QBrush(pen_col.lighter(135)))
                p.setPen(Qt.PenStyle.NoPen)
                p.drawEllipse(QPointF(dot_x, cy), 4.2, 4.2)

        # Draw node cards
        for (title, sub, col_hex), r in zip(nodes, rects):
            col = QColor(col_hex)
            p.setBrush(QBrush(QColor("#131f36")))
            p.setPen(QPen(col, 1.8))
            p.drawRoundedRect(r, 9, 9)
            p.setPen(col)
            p.setFont(QFont("Segoe UI", 8, QFont.Weight.Bold))
            p.drawText(QRectF(r.left() + 6, r.top() + 8, r.width() - 12, 20), Qt.AlignmentFlag.AlignCenter, title)
            p.setPen(QColor("#cbd5e1"))
            p.setFont(QFont("Consolas", 8))
            p.drawText(QRectF(r.left() + 6, r.top() + 30, r.width() - 12, 22), Qt.AlignmentFlag.AlignCenter, sub)

        # Footer badge strip
        p.setFont(QFont("Segoe UI", 8))
        tag_geo = "Geo Profile: Everest SIMULATED ON" if self.everest_enabled else "Geo Profile: OFF"
        p.setPen(QColor("#64748b"))
        p.drawText(
            QRectF(20, h - 24, w - 40, 18),
            Qt.AlignmentFlag.AlignLeft | Qt.AlignmentFlag.AlignVCenter,
            f"DoH Mode: {self.doh_mode.upper()}   |   Strategy: {self.routing_strategy.upper()}   |   {tag_geo}",
        )
        p.end()


class EverestProfileCard(QWidget):
    """Stylized Mount Everest elevation silhouette with dynamic marker pin."""

    def __init__(self, parent: QWidget | None = None) -> None:
        super().__init__(parent)
        self.elevation_m = 8848.86
        self.lat = 27.9881
        self.lon = 86.9250
        self.preset_name = "Summit (8,848.86 m)"
        self.setMinimumHeight(165)

    def set_profile(self, name: str, lat: float, lon: float, elev: float) -> None:
        self.preset_name = name
        self.lat = lat
        self.lon = lon
        self.elevation_m = elev
        self.update()

    def paintEvent(self, event) -> None:  # noqa: N802
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        w, h = self.width(), self.height()

        sky = QLinearGradient(0, 0, 0, h)
        sky.setColorAt(0.0, QColor("#0c1d36"))
        sky.setColorAt(1.0, QColor("#0f172a"))
        p.fillRect(QRectF(0, 0, w, h), sky)

        # Subtle altitude grid
        p.setPen(QPen(QColor("#1e3152"), 1, Qt.PenStyle.DashLine))
        p.setFont(QFont("Consolas", 7))
        for alt in (5000, 6500, 8000, 8849):
            y = h - 22 - (alt - 4500) / (9200 - 4500) * (h - 48)
            p.drawLine(QPointF(52, y), QPointF(w - 14, y))
            p.setPen(QColor("#64748b"))
            p.drawText(QRectF(6, y - 7, 42, 14), Qt.AlignmentFlag.AlignRight, f"{alt}m")
            p.setPen(QPen(QColor("#1e3152"), 1, Qt.PenStyle.DashLine))

        # Mountain silhouette polygon
        ridge = [
            (0.0, 0.88),
            (0.14, 0.72),
            (0.28, 0.56),
            (0.42, 0.62),
            (0.56, 0.34),
            (0.68, 0.16),
            (0.75, 0.25),
            (0.86, 0.48),
            (1.0, 0.76),
        ]
        path = QPainterPath()
        path.moveTo(52, h - 18)
        for rx, ry in ridge:
            path.lineTo(52 + rx * (w - 66), 16 + ry * (h - 38))
        path.lineTo(w - 14, h - 18)
        path.closeSubpath()

        mgrad = QLinearGradient(0, 18, 0, h - 18)
        mgrad.setColorAt(0.0, QColor("#e2e8f0"))
        mgrad.setColorAt(0.28, QColor("#38bdf8"))
        mgrad.setColorAt(0.75, QColor("#1e3a5f"))
        mgrad.setColorAt(1.0, QColor("#0f172a"))
        p.fillPath(path, mgrad)
        p.setPen(QPen(QColor("#7dd3fc"), 1.5))
        p.drawPath(path)

        # Pin positioned proportionally by elevation
        frac = max(0.0, min(1.0, (self.elevation_m - 5000.0) / (8848.86 - 5000.0)))
        px = 52 + (0.28 + frac * 0.40) * (w - 66)
        py = h - 22 - (self.elevation_m - 4500.0) / (9200.0 - 4500.0) * (h - 48)
        p.setBrush(QBrush(QColor("#f59e0b")))
        p.setPen(QPen(QColor("#ffffff"), 2.0))
        p.drawEllipse(QPointF(px, py), 6.0, 6.0)

        p.setFont(QFont("Segoe UI", 9, QFont.Weight.Bold))
        p.setPen(QColor("#f8fafc"))
        p.drawText(QPointF(62, 22), f"SIMULATED: {self.preset_name}")
        p.setFont(QFont("Consolas", 8))
        p.setPen(QColor("#7dd3fc"))
        p.drawText(QPointF(62, 38), f"{self.lat:.4f}° N, {self.lon:.4f}° E  |  {self.elevation_m:,.2f} m")
        p.end()


# ---------------------------------------------------------------------------
# Main PyQt6 Window
# ---------------------------------------------------------------------------

class EverestPrivacyMainWindow(QMainWindow):
    def __init__(self) -> None:
        super().__init__()
        self.setWindowTitle("Everest Privacy Hub v2 — PyQt6 Multi-Hop Proxy, Dual-DoH, AES-256-GCM & Gemini AI")
        self.resize(1380, 880)

        self.signals = BridgeSignals()
        self.signals.log_event.connect(self._append_log_row)
        self.signals.doh_test_done.connect(self._on_doh_test_done)
        self.signals.hop_probe_done.connect(self._on_hop_probe_done)
        self.signals.ai_result.connect(self._on_ai_result)
        self.signals.ai_error.connect(self._on_ai_error)
        self.signals.geo_test_done.connect(self._on_geo_test_done)

        self._cfg_lock = threading.Lock()
        self.config = AppConfig()
        self.vault = CryptoVault()
        self.stats = RuntimeStats()
        self.resolver = DoHResolver(self.stats, self._emit_log)

        self.server: PrivacyProxyServer | None = None
        self.active_port = 0
        self.last_ai_json: dict[str, Any] = {}
        self.ai_diff_keys: list[tuple[str, Any]] = []
        self.rotate_countdown = 0
        self.log_paused = False
        self.all_log_rows: list[tuple[str, str, str, str]] = []

        self._build_shell()
        self._load_config_into_widgets()
        self._refresh_hop_table()
        self._sync_topology()

        # Timers (UI thread only)
        self.fast_timer = QTimer(self)
        self.fast_timer.timeout.connect(self._on_fast_tick)
        self.fast_timer.start(250)

        self.anim_timer = QTimer(self)
        self.anim_timer.timeout.connect(self.topology.advance)
        self.anim_timer.start(55)

        self.sec_timer = QTimer(self)
        self.sec_timer.timeout.connect(self._on_second_tick)
        self.sec_timer.start(1000)

        self._emit_log("SYSTEM", "-", "Workbench ready. Strict Kill-Switch is ON (fail-closed until upstream hops configured).")
        self._emit_log("DoH", "-", "2.2.2.2 (Orange / AS3215) excluded; Dual-DoH uses Cloudflare 1.1.1.1 & Google 8.8.8.8.")

    # ------------------------------------------------------------------
    # Shell Layout: Sidebar + Top Bar + Stacked Pages + Status Bar
    # ------------------------------------------------------------------

    def _build_shell(self) -> None:
        central = QWidget()
        self.setCentralWidget(central)
        root_h = QHBoxLayout(central)
        root_h.setContentsMargins(0, 0, 0, 0)
        root_h.setSpacing(0)

        # Left Sidebar
        sidebar = QFrame()
        sidebar.setObjectName("Sidebar")
        sidebar.setFixedWidth(215)
        sb_l = QVBoxLayout(sidebar)
        sb_l.setContentsMargins(12, 16, 12, 14)
        sb_l.setSpacing(4)

        brand = QLabel("▲  EVEREST HUB")
        brand.setFont(QFont("Segoe UI", 13, QFont.Weight.Bold))
        brand.setStyleSheet("color: #38bdf8; padding-left: 6px;")
        sb_l.addWidget(brand)

        sub = QLabel("Privacy Proxy Workbench v2")
        sub.setStyleSheet("color: #64748b; font-size: 8pt; padding-left: 8px; padding-bottom: 12px;")
        sb_l.addWidget(sub)

        self.nav_buttons: list[QPushButton] = []
        nav_items = [
            "Command Deck",
            "Multi-Hop & Ports",
            "Dual-DoH Resolver",
            "Everest Geo-Profile",
            "Filters & Headers",
            "Crypto Vault (AES)",
            "Gemini AI Policy",
            "Live Event Log",
        ]
        for idx, text in enumerate(nav_items):
            btn = QPushButton(text)
            btn.setObjectName("NavBtn")
            btn.setCursor(Qt.CursorShape.PointingHandCursor)
            btn.clicked.connect(lambda checked=False, i=idx: self._switch_page(i))
            sb_l.addWidget(btn)
            self.nav_buttons.append(btn)

        sb_l.addStretch()

        self.sb_port_lbl = QLabel("Port: stopped")
        self.sb_port_lbl.setStyleSheet("color: #94a3b8; font-family: Consolas; font-size: 8pt; padding-left: 6px;")
        sb_l.addWidget(self.sb_port_lbl)

        self.sb_key_lbl = QLabel(f"Vault Key: {self.vault.key_fingerprint()}")
        self.sb_key_lbl.setStyleSheet("color: #64748b; font-family: Consolas; font-size: 7.5pt; padding-left: 6px;")
        sb_l.addWidget(self.sb_key_lbl)

        root_h.addWidget(sidebar)

        # Right Main Column
        right_col = QVBoxLayout()
        right_col.setContentsMargins(0, 0, 0, 0)
        right_col.setSpacing(0)

        # Top Bar
        topbar = QFrame()
        topbar.setObjectName("TopBar")
        tb_l = QHBoxLayout(topbar)
        tb_l.setContentsMargins(16, 10, 16, 10)
        tb_l.setSpacing(8)

        self.status_pill = QLabel("STOPPED")
        self.status_pill.setStyleSheet(
            "background-color: #334155; color: #f8fafc; font-weight: 700; "
            "border-radius: 12px; padding: 5px 14px; font-size: 8.5pt;"
        )
        tb_l.addWidget(self.status_pill)

        self.rotate_bar = QProgressBar()
        self.rotate_bar.setFixedWidth(130)
        self.rotate_bar.setFixedHeight(16)
        self.rotate_bar.setFormat("Auto-rot: OFF")
        self.rotate_bar.setValue(0)
        tb_l.addWidget(self.rotate_bar)

        tb_l.addStretch()

        btn_copy_url = QPushButton("Copy Proxy URL")
        btn_copy_url.clicked.connect(self._copy_proxy_url)
        tb_l.addWidget(btn_copy_url)

        self.btn_rotate = QPushButton("Rotate Port")
        self.btn_rotate.setObjectName("WarnBtn")
        self.btn_rotate.clicked.connect(self.rotate_port)
        tb_l.addWidget(self.btn_rotate)

        self.btn_start = QPushButton("Start Proxy")
        self.btn_start.setObjectName("SuccessBtn")
        self.btn_start.clicked.connect(self.start_proxy)
        tb_l.addWidget(self.btn_start)

        self.btn_stop = QPushButton("Stop Proxy")
        self.btn_stop.setObjectName("DangerBtn")
        self.btn_stop.clicked.connect(self.stop_proxy)
        tb_l.addWidget(self.btn_stop)

        right_col.addWidget(topbar)

        # Stacked Pages
        self.stack = QStackedWidget()
        self.stack.addWidget(self._build_page_overview())
        self.stack.addWidget(self._build_page_multihop())
        self.stack.addWidget(self._build_page_doh())
        self.stack.addWidget(self._build_page_everest())
        self.stack.addWidget(self._build_page_filters())
        self.stack.addWidget(self._build_page_crypto())
        self.stack.addWidget(self._build_page_gemini())
        self.stack.addWidget(self._build_page_logs())

        right_col.addWidget(self.stack, 1)
        root_h.addLayout(right_col, 1)

        self.status_bar = QStatusBar()
        self.setStatusBar(self.status_bar)
        self.status_bar.showMessage("Ready — Configure upstream proxy hops under Multi-Hop & Ports for external exit IP routing.")
        self._switch_page(0)

    def _switch_page(self, index: int) -> None:
        self.stack.setCurrentIndex(index)
        for i, btn in enumerate(self.nav_buttons):
            btn.setProperty("active", "true" if i == index else "false")
            btn.style().unpolish(btn)
            btn.style().polish(btn)

    def _make_kpi(self, title: str, initial: str, color: str = "#38bdf8") -> tuple[QFrame, QLabel]:
        card = QFrame()
        card.setObjectName("KpiCard")
        lay = QVBoxLayout(card)
        lay.setContentsMargins(12, 9, 12, 9)
        lay.setSpacing(2)
        t = QLabel(title)
        t.setStyleSheet("color: #64748b; font-size: 7.5pt; font-weight: 700; letter-spacing: 0.6px;")
        v = QLabel(initial)
        v.setStyleSheet(f"color: {color}; font-family: Consolas; font-size: 13pt; font-weight: 700;")
        lay.addWidget(t)
        lay.addWidget(v)
        return card, v

    # ------------------------------------------------------------------
    # Page 0: Command Deck (Overview)
    # ------------------------------------------------------------------

    def _build_page_overview(self) -> QWidget:
        page = QWidget()
        lay = QVBoxLayout(page)
        lay.setContentsMargins(16, 14, 16, 14)
        lay.setSpacing(12)

        # KPI Row
        kpi_row = QHBoxLayout()
        kpi_row.setSpacing(10)
        self.kpi_labels: dict[str, QLabel] = {}
        defs = [
            ("bind", "LISTEN ADDRESS", "stopped", "#38bdf8"),
            ("conns", "ACTIVE / TOTAL", "0 / 0", "#e2e8f0"),
            ("leaks", "LEAKS BLOCKED", "0", "#ef4444"),
            ("doh", "DoH QUERIES", "0", "#f59e0b"),
            ("traffic", "TRAFFIC IN / OUT", "0.0 / 0.0 KB", "#10b981"),
            ("strips", "HDR STRIPS / AUTH", "0 / 0", "#a78bfa"),
        ]
        for key, title, val, col in defs:
            card, lbl = self._make_kpi(title, val, col)
            self.kpi_labels[key] = lbl
            kpi_row.addWidget(card, 1)
        lay.addLayout(kpi_row)

        # Topology Card
        topo_box = QGroupBox("Live Routing & Proxy-Chain Topology")
        tl = QVBoxLayout(topo_box)
        self.topology = TopologyCanvasWidget()
        tl.addWidget(self.topology)
        lay.addWidget(topo_box)

        # Lower split: Sparkline + Quick Controls
        low_row = QHBoxLayout()
        low_row.setSpacing(12)

        chart_box = QGroupBox("Real-Time Bidirectional Throughput (KB/s)")
        cl = QVBoxLayout(chart_box)
        self.sparkline = TrafficSparklineWidget()
        cl.addWidget(self.sparkline)
        cbtn_row = QHBoxLayout()
        self.btn_pause_chart = QPushButton("Pause Chart")
        self.btn_pause_chart.clicked.connect(self._toggle_chart_pause)
        btn_clr_chart = QPushButton("Clear Chart")
        btn_clr_chart.clicked.connect(self.sparkline.clear_data)
        cbtn_row.addWidget(self.btn_pause_chart)
        cbtn_row.addWidget(btn_clr_chart)
        cbtn_row.addStretch()
        cl.addLayout(cbtn_row)
        low_row.addWidget(chart_box, 3)

        qc_box = QGroupBox("Quick Privacy Switches")
        ql = QVBoxLayout(qc_box)
        self.ov_chk_kill = QCheckBox("Strict Kill-Switch (fail closed, 0 direct leaks)")
        self.ov_chk_redact = QCheckBox("HMAC-SHA256 Redact Hostnames in Logs")
        self.ov_chk_everest = QCheckBox("Inject Simulated Everest HTTP Headers")
        self.ov_chk_auth = QCheckBox("Require Local Proxy Authentication")
        for chk in (self.ov_chk_kill, self.ov_chk_redact, self.ov_chk_everest, self.ov_chk_auth):
            chk.stateChanged.connect(self._on_quick_switch_changed)
            ql.addWidget(chk)

        ql.addSpacing(8)
        reality_lbl = QLabel(
            "Scope Note:\n"
            "• Real public IP masking requires 1+ active upstream proxy hop.\n"
            "• Bluetooth, Wi-Fi probes, GPS & browser history are OS-layer.\n"
            "• Plain HTTP receives Everest geo-headers; TLS stays untouched."
        )
        reality_lbl.setStyleSheet(
            "color: #94a3b8; font-size: 8.2pt; background-color: #0b1222; "
            "border: 1px solid #1e293b; border-radius: 6px; padding: 8px;"
        )
        reality_lbl.setWordWrap(True)
        ql.addWidget(reality_lbl)
        ql.addStretch()
        low_row.addWidget(qc_box, 2)

        lay.addLayout(low_row)
        lay.addStretch()
        return page

    # ------------------------------------------------------------------
    # Page 1: Multi-Hop Proxy Chain & Wildcard Port Matrix
    # ------------------------------------------------------------------

    def _build_page_multihop(self) -> QWidget:
        page = QWidget()
        lay = QVBoxLayout(page)
        lay.setContentsMargins(16, 14, 16, 14)
        lay.setSpacing(12)

        # Port & Interface Row
        top_box = QGroupBox("Local Listener & Wildcard Port Allocation")
        grid = QGridLayout(top_box)

        grid.addWidget(QLabel("Bind Interface:"), 0, 0)
        self.cb_bind_host = QComboBox()
        self.cb_bind_host.addItems(["127.0.0.1", "0.0.0.0"])
        self.cb_bind_host.currentTextChanged.connect(self._on_bind_host_warn)
        grid.addWidget(self.cb_bind_host, 0, 1)

        grid.addWidget(QLabel("Port Mode:"), 0, 2)
        self.cb_port_mode = QComboBox()
        self.cb_port_mode.addItem("Ephemeral Wildcard (0)", "ephemeral")
        self.cb_port_mode.addItem("Fixed Port", "fixed")
        self.cb_port_mode.addItem("Random Port Range", "range")
        grid.addWidget(self.cb_port_mode, 0, 3)

        grid.addWidget(QLabel("Fixed Port:"), 1, 0)
        self.sp_fixed_port = QSpinBox()
        self.sp_fixed_port.setRange(1024, 65535)
        grid.addWidget(self.sp_fixed_port, 1, 1)

        grid.addWidget(QLabel("Range Min / Max:"), 1, 2)
        rng_h = QHBoxLayout()
        self.sp_range_min = QSpinBox()
        self.sp_range_min.setRange(1024, 65534)
        self.sp_range_max = QSpinBox()
        self.sp_range_max.setRange(1025, 65535)
        rng_h.addWidget(self.sp_range_min)
        rng_h.addWidget(self.sp_range_max)
        grid.addLayout(rng_h, 1, 3)

        grid.addWidget(QLabel("Routing Strategy:"), 2, 0)
        self.cb_routing = QComboBox()
        self.cb_routing.addItem("Sequential Multi-Hop Chain (H1 → H2 → ...)", "chain")
        self.cb_routing.addItem("Failover Pool — Round-Robin", "pool_rr")
        self.cb_routing.addItem("Failover Pool — Random", "pool_random")
        grid.addWidget(self.cb_routing, 2, 1)

        grid.addWidget(QLabel("Auto-Rotate Port (sec, 0=off):"), 2, 2)
        self.sp_auto_rotate = QSpinBox()
        self.sp_auto_rotate.setRange(0, 3600)
        self.sp_auto_rotate.setSingleStep(30)
        grid.addWidget(self.sp_auto_rotate, 2, 3)

        btn_apply_net = QPushButton("Apply Network & Port Settings")
        btn_apply_net.setObjectName("PrimaryBtn")
        btn_apply_net.clicked.connect(self._apply_all_settings)
        grid.addWidget(btn_apply_net, 3, 0, 1, 4)
        lay.addWidget(top_box)

        # Hop Manager Table + Editor
        hop_box = QGroupBox("Upstream Proxy Hops (Chain Order Top → Bottom)")
        hl = QVBoxLayout(hop_box)

        self.hop_table = QTableWidget(0, 6)
        self.hop_table.setHorizontalHeaderLabels(["Enabled", "Label", "Host", "Port", "Auth", "TCP Latency / Status"])
        self.hop_table.horizontalHeader().setSectionResizeMode(QHeaderView.ResizeMode.Stretch)
        self.hop_table.setSelectionBehavior(QAbstractItemView.SelectionBehavior.SelectRows)
        self.hop_table.setEditTriggers(QAbstractItemView.EditTrigger.NoEditTriggers)
        self.hop_table.setAlternatingRowColors(True)
        hl.addWidget(self.hop_table)

        # Add hop form
        add_h = QHBoxLayout()
        self.ed_hop_label = QLineEdit()
        self.ed_hop_label.setPlaceholderText("Label (e.g. EU-Relay-1)")
        self.ed_hop_host = QLineEdit()
        self.ed_hop_host.setPlaceholderText("Host / IP")
        self.sp_hop_port = QSpinBox()
        self.sp_hop_port.setRange(1, 65535)
        self.sp_hop_port.setValue(8080)
        self.ed_hop_user = QLineEdit()
        self.ed_hop_user.setPlaceholderText("Username (optional)")
        self.ed_hop_pass = QLineEdit()
        self.ed_hop_pass.setPlaceholderText("Password (optional)")
        self.ed_hop_pass.setEchoMode(QLineEdit.EchoMode.Password)
        btn_add_hop = QPushButton("Add Hop")
        btn_add_hop.setObjectName("SuccessBtn")
        btn_add_hop.clicked.connect(self._add_hop)
        for w in (self.ed_hop_label, self.ed_hop_host, self.sp_hop_port, self.ed_hop_user, self.ed_hop_pass, btn_add_hop):
            add_h.addWidget(w)
        hl.addLayout(add_h)

        act_h = QHBoxLayout()
        for label, fn in [
            ("Toggle Enabled", self._toggle_hop_enabled),
            ("Move Up", lambda: self._move_hop(-1)),
            ("Move Down", lambda: self._move_hop(1)),
            ("Probe Selected", self._probe_selected_hop),
            ("Probe All Hops", self._probe_all_hops),
            ("Remove Selected", self._remove_hop),
        ]:
            b = QPushButton(label)
            b.clicked.connect(fn)
            act_h.addWidget(b)
        act_h.addStretch()
        hl.addLayout(act_h)
        lay.addWidget(hop_box, 1)

        # Client command snippets
        snip_box = QGroupBox("Quick Client Snippets (Updated Automatically)")
        sl = QHBoxLayout(snip_box)
        self.ed_snippet = QLineEdit()
        self.ed_snippet.setReadOnly(True)
        self.ed_snippet.setStyleSheet("font-family: Consolas; color: #38bdf8;")
        btn_cp_curl = QPushButton("Copy curl")
        btn_cp_curl.clicked.connect(lambda: QApplication.clipboard().setText(self.ed_snippet.text()))
        sl.addWidget(self.ed_snippet, 1)
        sl.addWidget(btn_cp_curl)
        lay.addWidget(snip_box)
        return page

    # ------------------------------------------------------------------
    # Page 2: Dual-DoH Resolver
    # ------------------------------------------------------------------

    def _build_page_doh(self) -> QWidget:
        page = QWidget()
        lay = QVBoxLayout(page)
        lay.setContentsMargins(16, 14, 16, 14)
        lay.setSpacing(12)

        cfg_box = QGroupBox("DNS-over-HTTPS Strategy (Cloudflare 1.1.1.1 & Google 8.8.8.8)")
        gl = QGridLayout(cfg_box)

        gl.addWidget(QLabel("Resolver Mode:"), 0, 0)
        self.cb_doh_mode = QComboBox()
        self.cb_doh_mode.addItem("Round-Robin Rotate (CF ↔ Google)", "rotate")
        self.cb_doh_mode.addItem("Weighted Split (Slider below)", "weighted")
        self.cb_doh_mode.addItem("Fastest Latency Race (Parallel)", "race")
        self.cb_doh_mode.addItem("Cloudflare Primary → Google Fallback", "cloudflare_fallback")
        self.cb_doh_mode.addItem("Google Primary → Cloudflare Fallback", "google_fallback")
        self.cb_doh_mode.addItem("Cloudflare 1.1.1.1 Only", "cloudflare")
        self.cb_doh_mode.addItem("Google 8.8.8.8 Only", "google")
        gl.addWidget(self.cb_doh_mode, 0, 1)

        gl.addWidget(QLabel("Timeout (sec):"), 0, 2)
        self.sp_doh_timeout = QDoubleSpinBox()
        self.sp_doh_timeout.setRange(1.0, 15.0)
        self.sp_doh_timeout.setSingleStep(0.5)
        gl.addWidget(self.sp_doh_timeout, 0, 3)

        gl.addWidget(QLabel("Weighted Split (CF % vs Google %):"), 1, 0)
        self.sl_cf_weight = QSlider(Qt.Orientation.Horizontal)
        self.sl_cf_weight.setRange(0, 100)
        self.sl_cf_weight.valueChanged.connect(self._update_weight_label)
        gl.addWidget(self.sl_cf_weight, 1, 1, 1, 2)
        self.lbl_cf_weight = QLabel("CF 50% / Google 50%")
        self.lbl_cf_weight.setStyleSheet("font-family: Consolas; color: #38bdf8;")
        gl.addWidget(self.lbl_cf_weight, 1, 3)

        note = QLabel("2.2.2.2 (Orange / France Telecom, AS3215) is excluded because it does not run a public DNS resolver.")
        note.setStyleSheet("color: #94a3b8; font-size: 8.2pt;")
        gl.addWidget(note, 2, 0, 1, 3)

        btn_save_doh = QPushButton("Apply DoH Config")
        btn_save_doh.setObjectName("PrimaryBtn")
        btn_save_doh.clicked.connect(self._apply_all_settings)
        gl.addWidget(btn_save_doh, 2, 3)
        lay.addWidget(cfg_box)

        # Provider Stats
        prov_row = QHBoxLayout()
        self.doh_kpi_cf = self._make_kpi("CLOUDFLARE 1.1.1.1", "0 ok / 0 err / 0 ms", "#f59e0b")
        self.doh_kpi_gg = self._make_kpi("GOOGLE 8.8.8.8", "0 ok / 0 err / 0 ms", "#38bdf8")
        prov_row.addWidget(self.doh_kpi_cf[0])
        prov_row.addWidget(self.doh_kpi_gg[0])
        lay.addLayout(prov_row)

        # Live Lookup Tool
        test_box = QGroupBox("Interactive DoH Lookup & Benchmark")
        tl = QHBoxLayout(test_box)
        self.ed_doh_host = QLineEdit("example.com")
        btn_lookup = QPushButton("Run DoH Lookup")
        btn_lookup.setObjectName("SuccessBtn")
        btn_lookup.clicked.connect(self._run_doh_test)
        btn_flush = QPushButton("Flush Cache")
        btn_flush.clicked.connect(self.resolver.flush_cache)
        self.lbl_doh_result = QLabel("Ready")
        self.lbl_doh_result.setStyleSheet("font-family: Consolas; color: #cbd5e1;")
        tl.addWidget(self.ed_doh_host, 2)
        tl.addWidget(btn_lookup)
        tl.addWidget(btn_flush)
        tl.addWidget(self.lbl_doh_result, 3)
        lay.addWidget(test_box)

        # Live Cache Table
        cache_box = QGroupBox("Active DoH Resolution Cache")
        cl = QVBoxLayout(cache_box)
        self.doh_cache_table = QTableWidget(0, 5)
        self.doh_cache_table.setHorizontalHeaderLabels(["Hostname", "Resolved IPv4", "Provider", "TTL Left (s)", "Latency (ms)"])
        self.doh_cache_table.horizontalHeader().setSectionResizeMode(QHeaderView.ResizeMode.Stretch)
        self.doh_cache_table.setEditTriggers(QAbstractItemView.EditTrigger.NoEditTriggers)
        self.doh_cache_table.setAlternatingRowColors(True)
        cl.addWidget(self.doh_cache_table)
        lay.addWidget(cache_box, 1)
        return page

    # ------------------------------------------------------------------
    # Page 3: Simulated Mount Everest Geo-Profile
    # ------------------------------------------------------------------

    def _build_page_everest(self) -> QWidget:
        page = QWidget()
        lay = QVBoxLayout(page)
        lay.setContentsMargins(16, 14, 16, 14)
        lay.setSpacing(12)

        self.everest_card = EverestProfileCard()
        lay.addWidget(self.everest_card)

        form_box = QGroupBox("Simulated Location Profile & HTTP Header Injection")
        fl = QGridLayout(form_box)

        self.chk_everest_enabled = QCheckBox("Enable Simulated Mount Everest HTTP Headers & /__geo_profile")
        fl.addWidget(self.chk_everest_enabled, 0, 0, 1, 4)

        fl.addWidget(QLabel("Everest Preset:"), 1, 0)
        self.cb_everest_preset = QComboBox()
        self.cb_everest_preset.addItems(list(EVEREST_PRESETS.keys()) + ["Custom"])
        self.cb_everest_preset.currentTextChanged.connect(self._on_everest_preset_changed)
        fl.addWidget(self.cb_everest_preset, 1, 1)

        fl.addWidget(QLabel("Header Prefix:"), 1, 2)
        self.ed_geo_prefix = QLineEdit("X-Simulated-Geo")
        fl.addWidget(self.ed_geo_prefix, 1, 3)

        fl.addWidget(QLabel("Latitude:"), 2, 0)
        self.sp_lat = QDoubleSpinBox()
        self.sp_lat.setDecimals(6)
        self.sp_lat.setRange(-90.0, 90.0)
        fl.addWidget(self.sp_lat, 2, 1)

        fl.addWidget(QLabel("Longitude:"), 2, 2)
        self.sp_lon = QDoubleSpinBox()
        self.sp_lon.setDecimals(6)
        self.sp_lon.setRange(-180.0, 180.0)
        fl.addWidget(self.sp_lon, 2, 3)

        fl.addWidget(QLabel("Elevation (m):"), 3, 0)
        self.sp_elev = QDoubleSpinBox()
        self.sp_elev.setRange(0.0, 9000.0)
        fl.addWidget(self.sp_elev, 3, 1)

        fl.addWidget(QLabel("Timezone:"), 3, 2)
        self.ed_tz = QLineEdit("Asia/Kathmandu")
        fl.addWidget(self.ed_tz, 3, 3)

        fl.addWidget(QLabel("Coordinate Micro-Jitter (± deg):"), 4, 0)
        self.sp_jitter = QDoubleSpinBox()
        self.sp_jitter.setDecimals(4)
        self.sp_jitter.setSingleStep(0.0010)
        self.sp_jitter.setRange(0.0, 0.05)
        fl.addWidget(self.sp_jitter, 4, 1)

        fl.addWidget(QLabel("Custom Label:"), 4, 2)
        self.ed_geo_label = QLineEdit()
        fl.addWidget(self.ed_geo_label, 4, 3)

        btn_apply_geo = QPushButton("Apply Everest Profile")
        btn_apply_geo.setObjectName("PrimaryBtn")
        btn_apply_geo.clicked.connect(self._apply_all_settings)
        btn_test_geo = QPushButton("Query Local /__geo_profile")
        btn_test_geo.clicked.connect(self._test_local_geo)
        fl.addWidget(btn_apply_geo, 5, 0, 1, 2)
        fl.addWidget(btn_test_geo, 5, 2, 1, 2)
        lay.addWidget(form_box)

        prev_box = QGroupBox("Live JSON Output Preview (/ __geo_profile)")
        pl = QVBoxLayout(prev_box)
        self.txt_geo_preview = QPlainTextEdit()
        self.txt_geo_preview.setReadOnly(True)
        self.txt_geo_preview.setStyleSheet("font-family: Consolas; color: #38bdf8;")
        pl.addWidget(self.txt_geo_preview)
        lay.addWidget(prev_box, 1)
        return page

    # ------------------------------------------------------------------
    # Page 4: Filters, Headers, Auth & Tuning
    # ------------------------------------------------------------------

    def _build_page_filters(self) -> QWidget:
        page = QWidget()
        lay = QVBoxLayout(page)
        lay.setContentsMargins(16, 14, 16, 14)
        lay.setSpacing(12)

        top_split = QHBoxLayout()
        top_split.setSpacing(12)

        # Blocklist
        blk_box = QGroupBox("Domain Blocklist (Exact + Subdomains)")
        bl = QVBoxLayout(blk_box)
        self.lst_block = QListWidget()
        bl.addWidget(self.lst_block)
        br = QHBoxLayout()
        self.ed_block = QLineEdit()
        self.ed_block.setPlaceholderText("tracker.example.com")
        btn_ab = QPushButton("Add")
        btn_ab.clicked.connect(lambda: self._add_list_item(self.ed_block, self.lst_block))
        btn_rb = QPushButton("Remove")
        btn_rb.clicked.connect(lambda: self._remove_list_item(self.lst_block))
        btn_pb = QPushButton("Load Privacy Preset")
        btn_pb.clicked.connect(self._load_block_preset)
        for w in (self.ed_block, btn_ab, btn_rb, btn_pb):
            br.addWidget(w)
        bl.addLayout(br)
        top_split.addWidget(blk_box)

        # Allowlist
        alw_box = QGroupBox("Domain Allowlist (Overrides Blocklist)")
        al = QVBoxLayout(alw_box)
        self.lst_allow = QListWidget()
        al.addWidget(self.lst_allow)
        ar = QHBoxLayout()
        self.ed_allow = QLineEdit()
        self.ed_allow.setPlaceholderText("trusted.example.com")
        btn_aa = QPushButton("Add")
        btn_aa.clicked.connect(lambda: self._add_list_item(self.ed_allow, self.lst_allow))
        btn_ra = QPushButton("Remove")
        btn_ra.clicked.connect(lambda: self._remove_list_item(self.lst_allow))
        for w in (self.ed_allow, btn_aa, btn_ra):
            ar.addWidget(w)
        al.addLayout(ar)
        top_split.addWidget(alw_box)
        lay.addLayout(top_split, 1)

        # Header Stripping + UA
        hdr_box = QGroupBox("Outbound HTTP Header Sanitization (Plain HTTP Only)")
        hl = QVBoxLayout(hdr_box)
        chk_grid = QGridLayout()
        self.hdr_checkboxes: dict[str, QCheckBox] = {}
        hdr_keys = list(DEFAULT_STRIP_HEADERS.keys())
        for idx, k in enumerate(hdr_keys):
            chk = QCheckBox(k)
            self.hdr_checkboxes[k] = chk
            chk_grid.addWidget(chk, idx // 4, idx % 4)
        hl.addLayout(chk_grid)

        ua_row = QHBoxLayout()
        ua_row.addWidget(QLabel("User-Agent Mode:"))
        self.cb_ua_mode = QComboBox()
        self.cb_ua_mode.addItem("Leave Unchanged", "keep")
        self.cb_ua_mode.addItem("Minimal Generic (PrivacyClient/2.0)", "minimal")
        self.cb_ua_mode.addItem("Custom String", "custom")
        self.ed_ua_custom = QLineEdit()
        self.ed_ua_custom.setPlaceholderText("Custom User-Agent header value")
        ua_row.addWidget(self.cb_ua_mode)
        ua_row.addWidget(self.ed_ua_custom, 1)
        hl.addLayout(ua_row)
        lay.addWidget(hdr_box)

        # Local Auth + Performance Tuning
        low_split = QHBoxLayout()
        auth_box = QGroupBox("Local Proxy Authentication (Recommended for 0.0.0.0)")
        af = QFormLayout(auth_box)
        self.chk_local_auth = QCheckBox("Require Basic Proxy-Authorization")
        self.ed_auth_user = QLineEdit()
        self.ed_auth_pass = QLineEdit()
        self.ed_auth_pass.setEchoMode(QLineEdit.EchoMode.Password)
        af.addRow(self.chk_local_auth)
        af.addRow("Username:", self.ed_auth_user)
        af.addRow("Password:", self.ed_auth_pass)
        low_split.addWidget(auth_box)

        perf_box = QGroupBox("Socket & Buffer Tuning")
        pf = QFormLayout(perf_box)
        self.sp_timeout = QSpinBox()
        self.sp_timeout.setRange(2, 60)
        self.sp_buf = QSpinBox()
        self.sp_buf.setRange(4096, 131072)
        self.sp_buf.setSingleStep(4096)
        self.sp_max_conns = QSpinBox()
        self.sp_max_conns.setRange(8, 1024)
        pf.addRow("Socket Timeout (sec):", self.sp_timeout)
        pf.addRow("Relay Buffer (bytes):", self.sp_buf)
        pf.addRow("Max Concurrent Conns:", self.sp_max_conns)
        low_split.addWidget(perf_box)
        lay.addLayout(low_split)

        btn_apply_filt = QPushButton("Apply Filter, Header & Auth Rules")
        btn_apply_filt.setObjectName("PrimaryBtn")
        btn_apply_filt.clicked.connect(self._apply_all_settings)
        lay.addWidget(btn_apply_filt)
        return page

    # ------------------------------------------------------------------
    # Page 5: Crypto Vault (AES-256-GCM + PBKDF2-HMAC-SHA256 + .eprof)
    # ------------------------------------------------------------------

    def _build_page_crypto(self) -> QWidget:
        page = QWidget()
        lay = QVBoxLayout(page)
        lay.setContentsMargins(16, 14, 16, 14)
        lay.setSpacing(12)

        key_box = QGroupBox("Key Derivation & Active Vault Identity")
        kl = QGridLayout(key_box)
        kl.addWidget(QLabel("Passphrase (blank = CSPRNG 256-bit key):"), 0, 0)
        self.ed_vault_pw = QLineEdit()
        self.ed_vault_pw.setEchoMode(QLineEdit.EchoMode.Password)
        kl.addWidget(self.ed_vault_pw, 0, 1)

        kl.addWidget(QLabel("PBKDF2 Iterations:"), 0, 2)
        self.sp_iters = QSpinBox()
        self.sp_iters.setRange(100_000, 1_200_000)
        self.sp_iters.setSingleStep(50_000)
        self.sp_iters.setValue(600_000)
        kl.addWidget(self.sp_iters, 0, 3)

        btn_rekey = QPushButton("Rekey Vault")
        btn_rekey.setObjectName("PrimaryBtn")
        btn_rekey.clicked.connect(self._rekey_vault)
        btn_save_prof = QPushButton("Save Encrypted Profile (.eprof)")
        btn_save_prof.clicked.connect(self._save_encrypted_profile)
        btn_load_prof = QPushButton("Load Encrypted Profile (.eprof)")
        btn_load_prof.clicked.connect(self._load_encrypted_profile)
        self.lbl_vault_mode = QLabel(f"Mode: {self.vault.mode}  |  FP: {self.vault.key_fingerprint()}")
        self.lbl_vault_mode.setStyleSheet("font-family: Consolas; color: #38bdf8;")
        kl.addWidget(self.lbl_vault_mode, 1, 0, 1, 2)
        kl.addWidget(btn_rekey, 1, 2)
        prof_h = QHBoxLayout()
        prof_h.addWidget(btn_save_prof)
        prof_h.addWidget(btn_load_prof)
        kl.addLayout(prof_h, 2, 0, 1, 4)
        lay.addWidget(key_box)

        wb_box = QGroupBox("AEAD Envelope Workbench (AES-256-GCM + HMAC-SHA256)")
        wl = QVBoxLayout(wb_box)
        aad_h = QHBoxLayout()
        aad_h.addWidget(QLabel("Associated Data (AAD):"))
        self.ed_aad = QLineEdit("everest-hub-v2")
        aad_h.addWidget(self.ed_aad)
        btn_load_cfg = QPushButton("Load Current Config JSON")
        btn_load_cfg.clicked.connect(self._load_cfg_into_crypto)
        aad_h.addWidget(btn_load_cfg)
        wl.addLayout(aad_h)

        self.txt_crypto_in = QPlainTextEdit()
        self.txt_crypto_in.setMaximumHeight(110)
        self.txt_crypto_in.setStyleSheet("font-family: Consolas;")
        self.txt_crypto_in.setPlainText(json.dumps({"simulated_location": "Mount Everest", "coords": [27.9881, 86.9250]}, indent=2))
        wl.addWidget(self.txt_crypto_in)

        btn_row = QHBoxLayout()
        btn_enc = QPushButton("Encrypt & Sign Envelope")
        btn_enc.setObjectName("SuccessBtn")
        btn_enc.clicked.connect(self._crypto_encrypt)
        btn_dec = QPushButton("Verify HMAC & Decrypt")
        btn_dec.clicked.connect(self._crypto_decrypt)
        btn_tamp = QPushButton("Simulate 1-Byte Tamper")
        btn_tamp.setObjectName("DangerBtn")
        btn_tamp.clicked.connect(self._crypto_tamper)
        for b in (btn_enc, btn_dec, btn_tamp):
            btn_row.addWidget(b)
        btn_row.addStretch()
        wl.addLayout(btn_row)

        self.txt_crypto_out = QPlainTextEdit()
        self.txt_crypto_out.setStyleSheet("font-family: Consolas; color: #38bdf8;")
        wl.addWidget(self.txt_crypto_out, 1)
        lay.addWidget(wb_box, 1)
        return page

    # ------------------------------------------------------------------
    # Page 6: Gemini AI Policy Optimizer (Sanitized Telemetry + Diff)
    # ------------------------------------------------------------------

    def _build_page_gemini(self) -> QWidget:
        page = QWidget()
        lay = QVBoxLayout(page)
        lay.setContentsMargins(16, 14, 16, 14)
        lay.setSpacing(12)

        top_box = QGroupBox("Gemini API Credentials & Posture (Memory-Only Key)")
        gl = QGridLayout(top_box)
        gl.addWidget(QLabel("GEMINI_API_KEY:"), 0, 0)
        self.ed_api_key = QLineEdit(os.environ.get("GEMINI_API_KEY", ""))
        self.ed_api_key.setEchoMode(QLineEdit.EchoMode.Password)
        gl.addWidget(self.ed_api_key, 0, 1)

        gl.addWidget(QLabel("Model:"), 0, 2)
        self.ed_model = QLineEdit("gemini-4-hydrogen")
        gl.addWidget(self.ed_model, 0, 3)

        gl.addWidget(QLabel("Optimization Posture:"), 1, 0)
        self.cb_ai_posture = QComboBox()
        self.cb_ai_posture.addItems([
            "Maximum Leak Prevention",
            "Balanced Multi-Hop Stability",
            "Low-Latency Dual-DoH Tuning",
            "Custom Goal",
        ])
        self.cb_ai_posture.currentTextChanged.connect(self._on_posture_changed)
        gl.addWidget(self.cb_ai_posture, 1, 1)

        self.ed_ai_goal = QLineEdit(
            "Maximize leak protection with strict kill-switch, dual-DoH rotation, log redaction, and safe header stripping."
        )
        gl.addWidget(self.ed_ai_goal, 2, 0, 1, 4)

        b_row = QHBoxLayout()
        btn_prev_san = QPushButton("Refresh Sanitized Telemetry Preview")
        btn_prev_san.clicked.connect(self._refresh_sanitized_preview)
        btn_ask_ai = QPushButton("Ask Gemini for Policy JSON")
        btn_ask_ai.setObjectName("PrimaryBtn")
        btn_ask_ai.clicked.connect(self._run_gemini_query)
        btn_apply_ai = QPushButton("Apply Validated AI Policy Diff")
        btn_apply_ai.setObjectName("SuccessBtn")
        btn_apply_ai.clicked.connect(self._apply_ai_diff)
        for b in (btn_prev_san, btn_ask_ai, btn_apply_ai):
            b_row.addWidget(b)
        if not HAS_GENAI:
            miss = QLabel("Install `pip install google-genai` to enable API calls.")
            miss.setStyleSheet("color: #f59e0b; font-weight: 700;")
            b_row.addWidget(miss)
        b_row.addStretch()
        gl.addLayout(b_row, 3, 0, 1, 4)
        lay.addWidget(top_box)

        split = QSplitter(Qt.Orientation.Horizontal)

        left_w = QGroupBox("Exact Sanitized Payload Sent to Gemini")
        ll = QVBoxLayout(left_w)
        self.txt_sanitized = QPlainTextEdit()
        self.txt_sanitized.setReadOnly(True)
        self.txt_sanitized.setStyleSheet("font-family: Consolas; color: #10b981;")
        ll.addWidget(self.txt_sanitized)
        split.addWidget(left_w)

        right_w = QGroupBox("Validated Policy Diff & Rationale")
        rl = QVBoxLayout(right_w)
        self.ai_diff_table = QTableWidget(0, 3)
        self.ai_diff_table.setHorizontalHeaderLabels(["Setting", "Current", "Gemini Recommended"])
        self.ai_diff_table.horizontalHeader().setSectionResizeMode(QHeaderView.ResizeMode.Stretch)
        self.ai_diff_table.setEditTriggers(QAbstractItemView.EditTrigger.NoEditTriggers)
        rl.addWidget(self.ai_diff_table)
        self.txt_ai_raw = QPlainTextEdit()
        self.txt_ai_raw.setReadOnly(True)
        self.txt_ai_raw.setStyleSheet("font-family: Consolas; color: #cbd5e1;")
        rl.addWidget(self.txt_ai_raw)
        split.addWidget(right_w)
        lay.addWidget(split, 1)
        self._refresh_sanitized_preview()
        return page

    # ------------------------------------------------------------------
    # Page 7: Structured Live Event Log
    # ------------------------------------------------------------------

    def _build_page_logs(self) -> QWidget:
        page = QWidget()
        lay = QVBoxLayout(page)
        lay.setContentsMargins(16, 14, 16, 14)
        lay.setSpacing(10)

        bar = QHBoxLayout()
        bar.addWidget(QLabel("Category:"))
        self.cb_log_cat = QComboBox()
        self.cb_log_cat.addItems(["ALL", "TUNNEL", "HTTP", "BLOCKED", "DoH", "CRYPTO", "AI", "SYSTEM"])
        self.cb_log_cat.currentTextChanged.connect(self._rebuild_log_table)
        bar.addWidget(self.cb_log_cat)

        self.ed_log_filter = QLineEdit()
        self.ed_log_filter.setPlaceholderText("Search text...")
        self.ed_log_filter.textChanged.connect(self._rebuild_log_table)
        bar.addWidget(self.ed_log_filter, 1)

        self.btn_log_pause = QPushButton("Pause Scroll")
        self.btn_log_pause.clicked.connect(self._toggle_log_pause)
        btn_exp_csv = QPushButton("Export CSV")
        btn_exp_csv.clicked.connect(lambda: self._export_logs("csv"))
        btn_exp_jsonl = QPushButton("Export JSONL")
        btn_exp_jsonl.clicked.connect(lambda: self._export_logs("jsonl"))
        btn_clr_log = QPushButton("Clear Log")
        btn_clr_log.clicked.connect(self._clear_logs)
        btn_rst_stats = QPushButton("Reset KPIs")
        btn_rst_stats.clicked.connect(self.stats.reset)
        for b in (self.btn_log_pause, btn_exp_csv, btn_exp_jsonl, btn_clr_log, btn_rst_stats):
            bar.addWidget(b)
        lay.addLayout(bar)

        self.log_table = QTableWidget(0, 4)
        self.log_table.setHorizontalHeaderLabels(["Time", "Category", "Target (Redacted if ON)", "Message"])
        self.log_table.horizontalHeader().setSectionResizeMode(0, QHeaderView.ResizeMode.ResizeToContents)
        self.log_table.horizontalHeader().setSectionResizeMode(1, QHeaderView.ResizeMode.ResizeToContents)
        self.log_table.horizontalHeader().setSectionResizeMode(2, QHeaderView.ResizeMode.ResizeToContents)
        self.log_table.horizontalHeader().setSectionResizeMode(3, QHeaderView.ResizeMode.Stretch)
        self.log_table.setEditTriggers(QAbstractItemView.EditTrigger.NoEditTriggers)
        self.log_table.setSelectionBehavior(QAbstractItemView.SelectionBehavior.SelectRows)
        self.log_table.setAlternatingRowColors(True)
        lay.addWidget(self.log_table, 1)
        return page

    # ------------------------------------------------------------------
    # Config Synchronization Helpers
    # ------------------------------------------------------------------

    def _get_config(self) -> AppConfig:
        with self._cfg_lock:
            return self.config.clone()

    def _get_vault(self) -> CryptoVault:
        return self.vault

    def _load_config_into_widgets(self) -> None:
        cfg = self._get_config()
        # Overview quick switches
        self.ov_chk_kill.setChecked(cfg.strict_kill_switch)
        self.ov_chk_redact.setChecked(cfg.redact_logs)
        self.ov_chk_everest.setChecked(cfg.everest_enabled)
        self.ov_chk_auth.setChecked(cfg.local_auth_enabled)

        # Multi-hop
        self.cb_bind_host.setCurrentText(cfg.bind_host)
        self._set_combo_by_data(self.cb_port_mode, cfg.port_mode)
        self.sp_fixed_port.setValue(cfg.fixed_port)
        self.sp_range_min.setValue(cfg.range_min)
        self.sp_range_max.setValue(cfg.range_max)
        self._set_combo_by_data(self.cb_routing, cfg.routing_strategy)
        self.sp_auto_rotate.setValue(cfg.auto_rotate_sec)

        # DoH
        self._set_combo_by_data(self.cb_doh_mode, cfg.doh_mode)
        self.sl_cf_weight.setValue(cfg.doh_cf_weight)
        self.sp_doh_timeout.setValue(cfg.doh_timeout_sec)

        # Everest
        self.chk_everest_enabled.setChecked(cfg.everest_enabled)
        self.cb_everest_preset.setCurrentText(cfg.everest_preset if cfg.everest_preset in EVEREST_PRESETS else "Custom")
        self.ed_geo_prefix.setText(cfg.everest_header_prefix)
        self.sp_lat.setValue(cfg.everest_lat)
        self.sp_lon.setValue(cfg.everest_lon)
        self.sp_elev.setValue(cfg.everest_elev)
        self.ed_tz.setText(cfg.everest_tz)
        self.sp_jitter.setValue(cfg.everest_jitter)
        self.ed_geo_label.setText(cfg.everest_label)
        self._update_everest_visuals()

        # Filters & Headers
        self.lst_block.clear()
        for item in cfg.blocklist:
            self.lst_block.addItem(item)
        self.lst_allow.clear()
        for item in cfg.allowlist:
            self.lst_allow.addItem(item)
        for k, chk in self.hdr_checkboxes.items():
            chk.setChecked(cfg.strip_headers.get(k, False))
        self._set_combo_by_data(self.cb_ua_mode, cfg.ua_mode)
        self.ed_ua_custom.setText(cfg.ua_custom)
        self.chk_local_auth.setChecked(cfg.local_auth_enabled)
        self.ed_auth_user.setText(cfg.local_auth_user)
        self.ed_auth_pass.setText(cfg.local_auth_pass)
        self.sp_timeout.setValue(cfg.socket_timeout_sec)
        self.sp_buf.setValue(cfg.relay_buffer_bytes)
        self.sp_max_conns.setValue(cfg.max_connections)

        self._refresh_hop_table()
        self._update_client_snippet()
        self._sync_topology()

    @staticmethod
    def _set_combo_by_data(combo: QComboBox, value: str) -> None:
        idx = combo.findData(value)
        if idx >= 0:
            combo.setCurrentIndex(idx)

    def _on_quick_switch_changed(self) -> None:
        with self._cfg_lock:
            self.config.strict_kill_switch = self.ov_chk_kill.isChecked()
            self.config.redact_logs = self.ov_chk_redact.isChecked()
            self.config.everest_enabled = self.ov_chk_everest.isChecked()
            self.config.local_auth_enabled = self.ov_chk_auth.isChecked()
        self.chk_everest_enabled.blockSignals(True)
        self.chk_everest_enabled.setChecked(self.ov_chk_everest.isChecked())
        self.chk_everest_enabled.blockSignals(False)
        self.chk_local_auth.blockSignals(True)
        self.chk_local_auth.setChecked(self.ov_chk_auth.isChecked())
        self.chk_local_auth.blockSignals(False)
        self._sync_topology()
        self._update_status_badge()

    def _apply_all_settings(self) -> None:
        if self.sp_range_min.value() >= self.sp_range_max.value():
            QMessageBox.warning(self, "Invalid Port Range", "Range Min must be smaller than Range Max.")
            return
        with self._cfg_lock:
            self.config.bind_host = self.cb_bind_host.currentText()
            self.config.port_mode = str(self.cb_port_mode.currentData())
            self.config.fixed_port = self.sp_fixed_port.value()
            self.config.range_min = self.sp_range_min.value()
            self.config.range_max = self.sp_range_max.value()
            self.config.routing_strategy = str(self.cb_routing.currentData())
            self.config.auto_rotate_sec = self.sp_auto_rotate.value()

            self.config.doh_mode = str(self.cb_doh_mode.currentData())
            self.config.doh_cf_weight = self.sl_cf_weight.value()
            self.config.doh_timeout_sec = self.sp_doh_timeout.value()

            self.config.everest_enabled = self.chk_everest_enabled.isChecked()
            self.config.everest_preset = self.cb_everest_preset.currentText()
            self.config.everest_header_prefix = self.ed_geo_prefix.text().strip() or "X-Simulated-Geo"
            self.config.everest_lat = self.sp_lat.value()
            self.config.everest_lon = self.sp_lon.value()
            self.config.everest_elev = self.sp_elev.value()
            self.config.everest_tz = self.ed_tz.text().strip() or "Asia/Kathmandu"
            self.config.everest_jitter = self.sp_jitter.value()
            self.config.everest_label = self.ed_geo_label.text().strip() or "Mount Everest (Simulated)"

            self.config.blocklist = [self.lst_block.item(i).text().strip() for i in range(self.lst_block.count())]
            self.config.allowlist = [self.lst_allow.item(i).text().strip() for i in range(self.lst_allow.count())]
            for k, chk in self.hdr_checkboxes.items():
                self.config.strip_headers[k] = chk.isChecked()
            self.config.ua_mode = str(self.cb_ua_mode.currentData())
            self.config.ua_custom = self.ed_ua_custom.text()
            self.config.local_auth_enabled = self.chk_local_auth.isChecked()
            self.config.local_auth_user = self.ed_auth_user.text().strip() or "everest"
            self.config.local_auth_pass = self.ed_auth_pass.text()
            self.config.socket_timeout_sec = self.sp_timeout.value()
            self.config.relay_buffer_bytes = self.sp_buf.value()
            self.config.max_connections = self.sp_max_conns.value()

        # Mirror quick switches
        self.ov_chk_everest.blockSignals(True)
        self.ov_chk_everest.setChecked(self.config.everest_enabled)
        self.ov_chk_everest.blockSignals(False)
        self.ov_chk_auth.blockSignals(True)
        self.ov_chk_auth.setChecked(self.config.local_auth_enabled)
        self.ov_chk_auth.blockSignals(False)

        self.rotate_countdown = self.config.auto_rotate_sec
        self._update_everest_visuals()
        self._update_client_snippet()
        self._sync_topology()
        self._update_status_badge()
        self._emit_log(
            "SYSTEM",
            "-",
            f"Settings applied | Strategy={self.config.routing_strategy} | DoH={self.config.doh_mode} | Kill-Switch={self.config.strict_kill_switch}",
        )
        self.status_bar.showMessage("Settings updated live (restart proxy if bind interface or port mode changed).", 5000)

    def _on_bind_host_warn(self, host: str) -> None:
        if host == "0.0.0.0":
            QMessageBox.information(
                self,
                "LAN Interface Selected",
                "Binding to 0.0.0.0 exposes the proxy to your local network.\n"
                "Enable Local Proxy Authentication under Filters & Headers to restrict access.",
            )

    def _update_weight_label(self, val: int) -> None:
        self.lbl_cf_weight.setText(f"CF {val}% / Google {100 - val}%")

    def _on_everest_preset_changed(self, name: str) -> None:
        data = EVEREST_PRESETS.get(name)
        if not data:
            return
        self.sp_lat.setValue(data["latitude"])
        self.sp_lon.setValue(data["longitude"])
        self.sp_elev.setValue(data["elevation_m"])
        self.ed_tz.setText(data["timezone"])
        self.ed_geo_label.setText(data["label"])
        self._update_everest_visuals()

    def _update_everest_visuals(self) -> None:
        self.everest_card.set_profile(
            self.cb_everest_preset.currentText(),
            self.sp_lat.value(),
            self.sp_lon.value(),
            self.sp_elev.value(),
        )
        preview = {
            "label": self.ed_geo_label.text() or "Mount Everest (Simulated)",
            "latitude": self.sp_lat.value(),
            "longitude": self.sp_lon.value(),
            "elevation_m": self.sp_elev.value(),
            "timezone": self.ed_tz.text(),
            "jitter_deg": self.sp_jitter.value(),
            "simulated_only": True,
            "active_port": self.active_port or None,
        }
        self.txt_geo_preview.setPlainText(json.dumps(preview, indent=2))

    # ------------------------------------------------------------------
    # Proxy Lifecycle & Port Rotation
    # ------------------------------------------------------------------

    def _choose_port(self, cfg: AppConfig) -> int:
        if cfg.port_mode == "ephemeral":
            return 0
        if cfg.port_mode == "fixed":
            return cfg.fixed_port
        # random range probe
        for _ in range(15):
            cand = random.randint(cfg.range_min, cfg.range_max)
            with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as probe:
                try:
                    probe.bind((cfg.bind_host, cand))
                    return cand
                except OSError:
                    continue
        return 0

    def start_proxy(self) -> None:
        if self.server is not None:
            self._emit_log("SYSTEM", "-", "Proxy is already running.")
            return
        self._apply_all_settings()
        cfg = self._get_config()
        chosen_port = self._choose_port(cfg)
        try:
            srv = PrivacyProxyServer(
                (cfg.bind_host, chosen_port),
                self._get_config,
                self._get_vault,
                self.resolver,
                self.stats,
                self._emit_log,
            )
        except OSError as exc:
            QMessageBox.critical(self, "Bind Failed", f"Could not bind {cfg.bind_host}:{chosen_port}\n{exc}")
            return

        self.server = srv
        self.active_port = int(srv.server_address[1])
        self.rotate_countdown = cfg.auto_rotate_sec
        threading.Thread(target=srv.serve_forever, daemon=True).start()

        self._update_status_badge()
        self._update_client_snippet()
        self._update_everest_visuals()
        self._sync_topology()
        self.sb_port_lbl.setText(f"Port: {cfg.bind_host}:{self.active_port}")
        self._emit_log("SYSTEM", f"{cfg.bind_host}:{self.active_port}", "Proxy listener started.")

    def stop_proxy(self) -> None:
        if self.server is None:
            return
        old_srv = self.server
        self.server = None
        self.active_port = 0
        old_srv.stop_event.set()
        threading.Thread(target=self._bg_shutdown, args=(old_srv,), daemon=True).start()
        self._update_status_badge()
        self._update_client_snippet()
        self._sync_topology()
        self.sb_port_lbl.setText("Port: stopped")
        self._emit_log("SYSTEM", "-", "Proxy listener stopped.")

    @staticmethod
    def _bg_shutdown(srv: PrivacyProxyServer) -> None:
        try:
            srv.shutdown()
            srv.server_close()
        except OSError:
            pass

    def rotate_port(self) -> None:
        with self._cfg_lock:
            if self.config.port_mode == "fixed":
                self.config.port_mode = "ephemeral"
                self._set_combo_by_data(self.cb_port_mode, "ephemeral")
        if self.server is not None:
            self._emit_log("SYSTEM", "-", "Rotating listener port...")
            self.stop_proxy()
            QTimer.singleShot(250, self.start_proxy)
        else:
            self.start_proxy()

    def _copy_proxy_url(self) -> None:
        cfg = self._get_config()
        host = "127.0.0.1" if cfg.bind_host == "0.0.0.0" else cfg.bind_host
        url = f"http://{host}:{self.active_port}" if self.active_port else f"http://{host}:<port>"
        QApplication.clipboard().setText(url)
        self.status_bar.showMessage(f"Copied {url}", 3000)

    def _update_client_snippet(self) -> None:
        cfg = self._get_config()
        host = "127.0.0.1" if cfg.bind_host == "0.0.0.0" else cfg.bind_host
        port = self.active_port or 8888
        auth = f"-U {cfg.local_auth_user}:<pass> " if cfg.local_auth_enabled else ""
        self.ed_snippet.setText(f'curl -x http://{host}:{port} {auth}http://{host}:{port}/__geo_profile')

    def _update_status_badge(self) -> None:
        cfg = self._get_config()
        enabled_hops = [h for h in cfg.hops if h.enabled]
        if self.server is None:
            self.status_pill.setText("STOPPED")
            col = "#334155"
            fg = "#f8fafc"
        elif enabled_hops:
            mode = "CHAINED" if cfg.routing_strategy == "chain" else "POOL"
            self.status_pill.setText(f"RUNNING — {mode} ({len(enabled_hops)} HOPS)")
            col = "#10b981"
            fg = "#022c22"
        elif cfg.strict_kill_switch:
            self.status_pill.setText("RUNNING — FAIL-CLOSED")
            col = "#ef4444"
            fg = "#ffffff"
        else:
            self.status_pill.setText("RUNNING — DoH DIRECT")
            col = "#f59e0b"
            fg = "#1c1917"
        self.status_pill.setStyleSheet(
            f"background-color: {col}; color: {fg}; font-weight: 700; "
            "border-radius: 12px; padding: 5px 14px; font-size: 8.5pt;"
        )

    def _sync_topology(self) -> None:
        cfg = self._get_config()
        hop_lbls = [h.label for h in cfg.hops if h.enabled]
        self.topology.update_state(
            running=self.server is not None,
            bind_host=cfg.bind_host,
            active_port=self.active_port,
            kill_switch=cfg.strict_kill_switch,
            routing_strategy=cfg.routing_strategy,
            doh_mode=cfg.doh_mode,
            hop_labels=hop_lbls,
            everest_enabled=cfg.everest_enabled,
        )

    # ------------------------------------------------------------------
    # Multi-Hop Table Operations
    # ------------------------------------------------------------------

    def _refresh_hop_table(self) -> None:
        hops = self._get_config().hops
        self.hop_table.setRowCount(len(hops))
        for r, h in enumerate(hops):
            self.hop_table.setItem(r, 0, QTableWidgetItem("ON" if h.enabled else "OFF"))
            self.hop_table.setItem(r, 1, QTableWidgetItem(h.label))
            self.hop_table.setItem(r, 2, QTableWidgetItem(h.host))
            self.hop_table.setItem(r, 3, QTableWidgetItem(str(h.port)))
            self.hop_table.setItem(r, 4, QTableWidgetItem("Basic Auth" if h.username else "None"))
            lat_txt = f"{h.last_latency_ms:.1f} ms ({h.last_status})" if h.last_latency_ms is not None else h.last_status
            self.hop_table.setItem(r, 5, QTableWidgetItem(lat_txt))

    def _add_hop(self) -> None:
        host = self.ed_hop_host.text().strip()
        if not host:
            QMessageBox.warning(self, "Missing Host", "Enter a valid upstream proxy hostname or IP.")
            return
        lbl = self.ed_hop_label.text().strip() or f"Hop-{len(self.config.hops) + 1}"
        hop = ProxyHop(
            label=lbl,
            host=host,
            port=self.sp_hop_port.value(),
            username=self.ed_hop_user.text().strip(),
            password=self.ed_hop_pass.text(),
            enabled=True,
        )
        with self._cfg_lock:
            self.config.hops.append(hop)
        self.ed_hop_label.clear()
        self.ed_hop_host.clear()
        self.ed_hop_user.clear()
        self.ed_hop_pass.clear()
        self._refresh_hop_table()
        self._sync_topology()
        self._update_status_badge()
        self._emit_log("SYSTEM", lbl, f"Added upstream hop {host}:{hop.port}")

    def _selected_hop_row(self) -> int:
        return self.hop_table.currentRow()

    def _toggle_hop_enabled(self) -> None:
        r = self._selected_hop_row()
        if r < 0:
            return
        with self._cfg_lock:
            if r < len(self.config.hops):
                self.config.hops[r].enabled = not self.config.hops[r].enabled
        self._refresh_hop_table()
        self._sync_topology()
        self._update_status_badge()

    def _move_hop(self, delta: int) -> None:
        r = self._selected_hop_row()
        if r < 0:
            return
        with self._cfg_lock:
            nr = r + delta
            if 0 <= nr < len(self.config.hops):
                self.config.hops[r], self.config.hops[nr] = self.config.hops[nr], self.config.hops[r]
                self._refresh_hop_table()
                self.hop_table.selectRow(nr)
                self._sync_topology()

    def _remove_hop(self) -> None:
        r = self._selected_hop_row()
        if r < 0:
            return
        with self._cfg_lock:
            if r < len(self.config.hops):
                removed = self.config.hops.pop(r)
                self._emit_log("SYSTEM", removed.label, "Removed upstream hop.")
        self._refresh_hop_table()
        self._sync_topology()
        self._update_status_badge()

    def _probe_hop_bg(self, row: int, host: str, port: int) -> None:
        t0 = time.perf_counter()
        try:
            with socket.create_connection((host, port), timeout=4):
                ms = (time.perf_counter() - t0) * 1000.0
            self.signals.hop_probe_done.emit(row, True, ms, "Reachable")
        except OSError as exc:
            ms = (time.perf_counter() - t0) * 1000.0
            self.signals.hop_probe_done.emit(row, False, ms, type(exc).__name__)

    def _probe_selected_hop(self) -> None:
        r = self._selected_hop_row()
        hops = self._get_config().hops
        if 0 <= r < len(hops):
            h = hops[r]
            threading.Thread(target=self._probe_hop_bg, args=(r, h.host, h.port), daemon=True).start()

    def _probe_all_hops(self) -> None:
        for r, h in enumerate(self._get_config().hops):
            threading.Thread(target=self._probe_hop_bg, args=(r, h.host, h.port), daemon=True).start()

    def _on_hop_probe_done(self, row: int, ok: bool, ms: float, status: str) -> None:
        with self._cfg_lock:
            if 0 <= row < len(self.config.hops):
                self.config.hops[row].last_latency_ms = ms
                self.config.hops[row].last_status = status
                lbl = self.config.hops[row].label
            else:
                return
        self._refresh_hop_table()
        self._emit_log("SYSTEM", lbl, f"TCP probe: {status} ({ms:.1f} ms)")

    # ------------------------------------------------------------------
    # DoH & Local Geo Testing
    # ------------------------------------------------------------------

    def _run_doh_test(self) -> None:
        host = self.ed_doh_host.text().strip()
        if not host:
            return
        mode = str(self.cb_doh_mode.currentData())
        cf_w = self.sl_cf_weight.value()
        to = self.sp_doh_timeout.value()
        self.lbl_doh_result.setText("Resolving...")

        def worker() -> None:
            try:
                ip, prov, ttl, ms = self.resolver.resolve_ipv4(
                    host, mode=mode, cf_weight=cf_w, timeout_sec=to, bypass_cache=True
                )
                self.signals.doh_test_done.emit(f"{host} -> {ip}", True, f"via {prov} | TTL={ttl}s | {ms:.1f}ms")
            except Exception as exc:  # noqa: BLE001
                self.signals.doh_test_done.emit(host, False, str(exc))

        threading.Thread(target=worker, daemon=True).start()

    def _on_doh_test_done(self, summary: str, ok: bool, detail: str) -> None:
        col = "#10b981" if ok else "#ef4444"
        self.lbl_doh_result.setStyleSheet(f"font-family: Consolas; color: {col};")
        self.lbl_doh_result.setText(f"{summary}  ({detail})")
        self._emit_log("DoH", summary, detail)

    def _test_local_geo(self) -> None:
        if not self.active_port:
            QMessageBox.information(self, "Proxy Stopped", "Start the proxy first to query /__geo_profile.")
            return
        port = self.active_port
        host = "127.0.0.1"

        def worker() -> None:
            try:
                with urlopen(f"http://{host}:{port}/__geo_profile", timeout=3) as resp:
                    txt = resp.read().decode("utf-8")
                self.signals.geo_test_done.emit(True, txt)
            except Exception as exc:  # noqa: BLE001
                self.signals.geo_test_done.emit(False, str(exc))

        threading.Thread(target=worker, daemon=True).start()

    def _on_geo_test_done(self, ok: bool, payload: str) -> None:
        if ok:
            self.txt_geo_preview.setPlainText(payload)
            self._emit_log("SYSTEM", "/__geo_profile", "Local Everest endpoint verified OK.")
        else:
            QMessageBox.warning(self, "Geo Test Failed", payload)

    # ------------------------------------------------------------------
    # Filter Lists
    # ------------------------------------------------------------------

    @staticmethod
    def _add_list_item(edit: QLineEdit, lst: QListWidget) -> None:
        val = edit.text().strip().lower()
        if not val:
            return
        existing = {lst.item(i).text().lower() for i in range(lst.count())}
        if val not in existing:
            lst.addItem(val)
        edit.clear()

    @staticmethod
    def _remove_list_item(lst: QListWidget) -> None:
        row = lst.currentRow()
        if row >= 0:
            lst.takeItem(row)

    def _load_block_preset(self) -> None:
        existing = {self.lst_block.item(i).text().lower() for i in range(self.lst_block.count())}
        added = 0
        for d in PRIVACY_BLOCKLIST_PRESET:
            if d not in existing:
                self.lst_block.addItem(d)
                added += 1
        self._emit_log("SYSTEM", "-", f"Added {added} privacy tracker domains to blocklist (click Apply to enforce).")

    # ------------------------------------------------------------------
    # Crypto Vault & Encrypted .eprof Profiles
    # ------------------------------------------------------------------

    def _rekey_vault(self) -> None:
        pw = self.ed_vault_pw.text()
        iters = self.sp_iters.value()
        self.vault = CryptoVault(passphrase=pw, iterations=iters)
        fp = self.vault.key_fingerprint()
        self.lbl_vault_mode.setText(f"Mode: {self.vault.mode}  |  FP: {fp}")
        self.sb_key_lbl.setText(f"Vault Key: {fp}")
        self._emit_log("CRYPTO", fp, f"Vault rekeyed ({self.vault.mode})")

    def _load_cfg_into_crypto(self) -> None:
        cfg_dict = asdict(self._get_config())
        self.txt_crypto_in.setPlainText(json.dumps(cfg_dict, indent=2))

    def _crypto_encrypt(self) -> None:
        raw = self.txt_crypto_in.toPlainText().strip().encode("utf-8")
        if not raw:
            return
        aad = self.ed_aad.text().strip().encode("utf-8") or b"everest-hub-v2"
        env = self.vault.encrypt_envelope(raw, aad=aad)
        self.txt_crypto_out.setPlainText(json.dumps(env, indent=2))
        self._emit_log("CRYPTO", env["sha256_ciphertext"][:12], f"Encrypted {len(raw)} bytes (AES-256-GCM + HMAC-SHA256)")

    def _crypto_decrypt(self) -> None:
        try:
            env = json.loads(self.txt_crypto_out.toPlainText().strip())
            aad = self.ed_aad.text().strip().encode("utf-8") or b"everest-hub-v2"
            pt = self.vault.decrypt_envelope(env, aad_override=aad).decode("utf-8")
            self.txt_crypto_out.setPlainText(f"VERIFIED & DECRYPTED:\n{pt}")
            self._emit_log("CRYPTO", "-", "HMAC-SHA256 verified and AES-256-GCM decrypted OK.")
        except Exception as exc:  # noqa: BLE001
            self._emit_log("CRYPTO", "-", f"Decrypt rejected: {exc}")
            QMessageBox.critical(self, "Verification Failed", str(exc))

    def _crypto_tamper(self) -> None:
        try:
            env = json.loads(self.txt_crypto_out.toPlainText().strip())
            ct = bytearray(base64.b64decode(env["ciphertext_b64"]))
            if not ct:
                return
            ct[0] ^= 0xFF
            env["ciphertext_b64"] = base64.b64encode(bytes(ct)).decode("ascii")
            self.txt_crypto_out.setPlainText(json.dumps(env, indent=2))
            self._emit_log("CRYPTO", "-", "Flipped 1 byte in ciphertext — click Verify HMAC & Decrypt to confirm rejection.")
        except Exception as exc:  # noqa: BLE001
            QMessageBox.information(self, "Tamper Test", f"Encrypt an envelope first.\n({exc})")

    def _save_encrypted_profile(self) -> None:
        pw = self.ed_vault_pw.text()
        if not pw:
            QMessageBox.warning(self, "Passphrase Required", "Enter a passphrase in the Crypto Vault field to encrypt your .eprof file.")
            return
        path, _ = QFileDialog.getSaveFileName(self, "Save Encrypted Profile", "everest_profile.eprof", "Encrypted Profile (*.eprof)")
        if not path:
            return
        self._apply_all_settings()
        payload = json.dumps(asdict(self._get_config()), indent=2).encode("utf-8")
        env = CryptoVault.encrypt_with_passphrase(payload, pw, iterations=self.sp_iters.value())
        with open(path, "w", encoding="utf-8") as fh:
            json.dump(env, fh, indent=2)
        self._emit_log("CRYPTO", os.path.basename(path), "Saved AES-256-GCM encrypted profile (.eprof).")

    def _load_encrypted_profile(self) -> None:
        pw = self.ed_vault_pw.text()
        if not pw:
            QMessageBox.warning(self, "Passphrase Required", "Enter the profile passphrase first.")
            return
        path, _ = QFileDialog.getOpenFileName(self, "Load Encrypted Profile", "", "Encrypted Profile (*.eprof)")
        if not path:
            return
        try:
            with open(path, "r", encoding="utf-8") as fh:
                env = json.load(fh)
            raw = CryptoVault.decrypt_with_passphrase(env, pw)
            data = json.loads(raw.decode("utf-8"))
            hops_data = data.pop("hops", [])
            new_cfg = AppConfig(**data)
            new_cfg.hops = [ProxyHop(**h) for h in hops_data]
            with self._cfg_lock:
                self.config = new_cfg
            self._load_config_into_widgets()
            self._emit_log("CRYPTO", os.path.basename(path), "Loaded and verified encrypted profile.")
        except Exception as exc:  # noqa: BLE001
            QMessageBox.critical(self, "Load Failed", str(exc))

    # ------------------------------------------------------------------
    # Gemini AI Policy Assistant
    # ------------------------------------------------------------------

    def _on_posture_changed(self, posture: str) -> None:
        presets = {
            "Maximum Leak Prevention": "Maximize leak protection with strict kill-switch, dual-DoH rotation, log redaction, and safe header stripping.",
            "Balanced Multi-Hop Stability": "Balance multi-hop chaining reliability and DoH failover speed without breaking normal web sessions.",
            "Low-Latency Dual-DoH Tuning": "Optimize DNS-over-HTTPS latency using parallel race or weighted split while keeping safe privacy defaults.",
        }
        if posture in presets:
            self.ed_ai_goal.setText(presets[posture])

    def _build_sanitized_state(self) -> dict[str, Any]:
        cfg = self._get_config()
        snap = self.stats.snapshot()
        return {
            "routing_strategy": cfg.routing_strategy,
            "doh_mode": cfg.doh_mode,
            "doh_cf_weight": cfg.doh_cf_weight,
            "strict_kill_switch": cfg.strict_kill_switch,
            "redact_logs": cfg.redact_logs,
            "everest_enabled": cfg.everest_enabled,
            "auto_rotate_sec": cfg.auto_rotate_sec,
            "enabled_hop_count": sum(1 for h in cfg.hops if h.enabled),
            "counters": snap["counters"],
            "doh_providers": snap["providers"],
        }

    def _refresh_sanitized_preview(self) -> None:
        self.txt_sanitized.setPlainText(json.dumps(self._build_sanitized_state(), indent=2))

    def _run_gemini_query(self) -> None:
        if not HAS_GENAI:
            QMessageBox.warning(self, "SDK Missing", "Install `pip install google-genai` to enable Gemini calls.")
            return
        api_key = self.ed_api_key.text().strip()
        if not api_key:
            QMessageBox.warning(self, "API Key Required", "Enter your Gemini API key (memory-only, never saved).")
            return
        model = self.ed_model.text().strip() or "gemini-4-hydrogen"
        goal = self.ed_ai_goal.text().strip()
        sanitized = self._build_sanitized_state()
        self.txt_sanitized.setPlainText(json.dumps(sanitized, indent=2))
        self.txt_ai_raw.setPlainText(f"Querying {model} with sanitized telemetry only...")

        prompt = (
            "You are a defensive network privacy engineering assistant. "
            "Given ONLY these sanitized local proxy metrics and toggles, propose safe parameter tuning. "
            "Respond with a JSON object containing ONLY these allowed keys:\n"
            '  "doh_mode": "rotate" | "weighted" | "race" | "cloudflare_fallback" | "google_fallback" | "cloudflare" | "google",\n'
            '  "doh_cf_weight": integer 0..100,\n'
            '  "routing_strategy": "chain" | "pool_rr" | "pool_random",\n'
            '  "strict_kill_switch": boolean,\n'
            '  "redact_logs": boolean,\n'
            '  "everest_enabled": boolean,\n'
            '  "auto_rotate_sec": integer 0..3600,\n'
            '  "rationale": concise string explaining the recommendations\n\n'
            f"Goal: {goal}\n"
            f"Sanitized state: {json.dumps(sanitized)}"
        )

        def worker() -> None:
            try:
                client = genai.Client(api_key=api_key)
                resp = client.models.generate_content(model=model, contents=prompt)
                txt = resp.text or "(empty response)"
                parsed = self._extract_json_dict(txt)
                self.signals.ai_result.emit(txt, parsed)
            except Exception as exc:  # noqa: BLE001
                self.signals.ai_error.emit(str(exc))

        threading.Thread(target=worker, daemon=True).start()

    @staticmethod
    def _extract_json_dict(text: str) -> dict[str, Any]:
        s = text.find("{")
        e = text.rfind("}")
        if s == -1 or e <= s:
            return {}
        try:
            obj = json.loads(text[s : e + 1])
            return obj if isinstance(obj, dict) else {}
        except json.JSONDecodeError:
            return {}

    def _on_ai_result(self, text: str, parsed: dict[str, Any]) -> None:
        self.txt_ai_raw.setPlainText(text)
        self.last_ai_json = parsed
        self.ai_diff_keys = []
        cfg = self._get_config()
        current_map: dict[str, Any] = {
            "doh_mode": cfg.doh_mode,
            "doh_cf_weight": cfg.doh_cf_weight,
            "routing_strategy": cfg.routing_strategy,
            "strict_kill_switch": cfg.strict_kill_switch,
            "redact_logs": cfg.redact_logs,
            "everest_enabled": cfg.everest_enabled,
            "auto_rotate_sec": cfg.auto_rotate_sec,
        }
        rows: list[tuple[str, Any, Any]] = []
        for k, cur in current_map.items():
            if k not in parsed:
                continue
            val = parsed[k]
            valid = False
            if k in AI_ALLOWED_KEYS and val in AI_ALLOWED_KEYS[k]:
                valid = True
            elif k in {"strict_kill_switch", "redact_logs", "everest_enabled"} and isinstance(val, bool):
                valid = True
            elif k == "doh_cf_weight" and isinstance(val, int) and 0 <= val <= 100:
                valid = True
            elif k == "auto_rotate_sec" and isinstance(val, int) and 0 <= val <= 3600:
                valid = True
            if valid:
                rows.append((k, cur, val))
                self.ai_diff_keys.append((k, val))

        self.ai_diff_table.setRowCount(len(rows))
        for r, (k, cur, rec) in enumerate(rows):
            self.ai_diff_table.setItem(r, 0, QTableWidgetItem(k))
            self.ai_diff_table.setItem(r, 1, QTableWidgetItem(str(cur)))
            rec_item = QTableWidgetItem(str(rec))
            if cur != rec:
                rec_item.setForeground(QColor("#10b981"))
            self.ai_diff_table.setItem(r, 2, rec_item)
        self._emit_log("AI", "-", f"Received Gemini recommendation ({len(rows)} validated fields).")

    def _on_ai_error(self, err: str) -> None:
        self.txt_ai_raw.setPlainText(f"Gemini API error:\n{err}")
        self._emit_log("AI", "-", f"API error: {err}")

    def _apply_ai_diff(self) -> None:
        if not self.ai_diff_keys:
            QMessageBox.information(self, "Nothing to Apply", "Run 'Ask Gemini for Policy JSON' first.")
            return
        with self._cfg_lock:
            for k, val in self.ai_diff_keys:
                setattr(self.config, k, val)
        self._load_config_into_widgets()
        self.rotate_countdown = self.config.auto_rotate_sec
        self._emit_log("AI", "-", f"Applied {len(self.ai_diff_keys)} validated Gemini policy changes.")
        QMessageBox.information(self, "Applied", "Validated Gemini policy applied to live runtime config.")

    # ------------------------------------------------------------------
    # Event Logging & Exports
    # ------------------------------------------------------------------

    def _emit_log(self, category: str, target: str, message: str) -> None:
        ts = time.strftime("%H:%M:%S")
        self.signals.log_event.emit(ts, category, target, message)

    def _append_log_row(self, ts: str, category: str, target: str, message: str) -> None:
        row = (ts, category, target, message)
        self.all_log_rows.append(row)
        if len(self.all_log_rows) > 1500:
            self.all_log_rows.pop(0)
        if self._row_matches_filter(row):
            self._insert_table_row(row)
            if self.log_table.rowCount() > 1500:
                self.log_table.removeRow(0)
            if not self.log_paused:
                self.log_table.scrollToBottom()

    def _row_matches_filter(self, row: tuple[str, str, str, str]) -> bool:
        cat_f = self.cb_log_cat.currentText()
        if cat_f != "ALL" and row[1] != cat_f:
            return False
        q = self.ed_log_filter.text().strip().lower()
        if q and q not in " ".join(row).lower():
            return False
        return True

    def _insert_table_row(self, row: tuple[str, str, str, str]) -> None:
        idx = self.log_table.rowCount()
        self.log_table.insertRow(idx)
        cat_colors = {
            "BLOCKED": "#f87171",
            "TUNNEL": "#34d399",
            "HTTP": "#38bdf8",
            "DoH": "#fbbf24",
            "CRYPTO": "#c084fc",
            "AI": "#60a5fa",
            "SYSTEM": "#94a3b8",
        }
        col = QColor(cat_colors.get(row[1], "#cbd5e1"))
        for c, val in enumerate(row):
            it = QTableWidgetItem(val)
            if c == 1:
                it.setForeground(col)
            self.log_table.setItem(idx, c, it)

    def _rebuild_log_table(self) -> None:
        self.log_table.setRowCount(0)
        for row in self.all_log_rows:
            if self._row_matches_filter(row):
                self._insert_table_row(row)

    def _toggle_log_pause(self) -> None:
        self.log_paused = not self.log_paused
        self.btn_log_pause.setText("Resume Scroll" if self.log_paused else "Pause Scroll")

    def _toggle_chart_pause(self) -> None:
        self.sparkline.paused = not self.sparkline.paused
        self.btn_pause_chart.setText("Resume Chart" if self.sparkline.paused else "Pause Chart")

    def _clear_logs(self) -> None:
        self.all_log_rows.clear()
        self.log_table.setRowCount(0)

    def _export_logs(self, fmt: str) -> None:
        ext = "csv" if fmt == "csv" else "jsonl"
        path, _ = QFileDialog.getSaveFileName(self, f"Export Logs ({fmt.upper()})", f"everest_log.{ext}", f"{fmt.upper()} (*.{ext})")
        if not path:
            return
        with open(path, "w", encoding="utf-8", newline="") as fh:
            if fmt == "csv":
                w = csv.writer(fh)
                w.writerow(["time", "category", "target", "message"])
                w.writerows(self.all_log_rows)
            else:
                for ts, cat, tgt, msg in self.all_log_rows:
                    fh.write(json.dumps({"time": ts, "category": cat, "target": tgt, "message": msg}) + "\n")
        self.status_bar.showMessage(f"Exported {len(self.all_log_rows)} rows to {path}", 4000)

    # ------------------------------------------------------------------
    # Timers & Teardown
    # ------------------------------------------------------------------

    def _on_fast_tick(self) -> None:
        snap = self.stats.snapshot()
        c = snap["counters"]
        cfg = self._get_config()

        self.kpi_labels["bind"].setText(f"{cfg.bind_host}:{self.active_port}" if self.active_port else "stopped")
        self.kpi_labels["conns"].setText(f"{c['active_conns']} / {c['conns_total']}")
        self.kpi_labels["leaks"].setText(str(c["blocked_leaks"]))
        self.kpi_labels["doh"].setText(str(c["doh_queries"]))
        self.kpi_labels["traffic"].setText(f"{c['bytes_in']/1024.0:.1f} / {c['bytes_out']/1024.0:.1f} KB")
        self.kpi_labels["strips"].setText(f"{c['header_strips']} / {c['auth_rejects']}")

        # DoH provider KPI cards
        p_cf = snap["providers"]["cloudflare"]
        p_gg = snap["providers"]["google"]
        self.doh_kpi_cf[1].setText(f"{p_cf['queries']} ok / {p_cf['errors']} err / {p_cf['avg_ms']:.0f} ms")
        self.doh_kpi_gg[1].setText(f"{p_gg['queries']} ok / {p_gg['errors']} err / {p_gg['avg_ms']:.0f} ms")

    def _on_second_tick(self) -> None:
        in_kbs, out_kbs, leak_delta = self.stats.sample_rates()
        self.sparkline.push(in_kbs, out_kbs, leak_delta)

        # Refresh DoH cache table when DoH page is visible
        if self.stack.currentIndex() == 2:
            rows = self.resolver.cache_snapshot()
            redact = self._get_config().redact_logs
            self.doh_cache_table.setRowCount(len(rows))
            for r, entry in enumerate(rows):
                host_disp = self.vault.redact_token(entry["host"]) if redact else entry["host"]
                self.doh_cache_table.setItem(r, 0, QTableWidgetItem(host_disp))
                self.doh_cache_table.setItem(r, 1, QTableWidgetItem(entry["ip"]))
                self.doh_cache_table.setItem(r, 2, QTableWidgetItem(entry["provider"]))
                self.doh_cache_table.setItem(r, 3, QTableWidgetItem(str(entry["ttl_left"])))
                self.doh_cache_table.setItem(r, 4, QTableWidgetItem(f"{entry['latency_ms']:.1f}"))

        # Auto-rotate port timer
        rot_sec = self._get_config().auto_rotate_sec
        if self.server is not None and rot_sec > 0:
            self.rotate_countdown -= 1
            if self.rotate_countdown <= 0:
                self.rotate_countdown = rot_sec
                self.rotate_port()
            pct = int(100 * (rot_sec - self.rotate_countdown) / rot_sec)
            self.rotate_bar.setValue(max(0, min(100, pct)))
            self.rotate_bar.setFormat(f"Auto-rot: {self.rotate_countdown}s")
        else:
            self.rotate_bar.setValue(0)
            self.rotate_bar.setFormat("Auto-rot: OFF")

    def closeEvent(self, event) -> None:  # noqa: N802
        self.fast_timer.stop()
        self.anim_timer.stop()
        self.sec_timer.stop()
        self.stop_proxy()
        event.accept()


def main() -> None:
    app = QApplication(sys.argv)
    app.setApplicationName("Everest Privacy Hub v2")
    app.setStyleSheet(DARK_QSS)
    win = EverestPrivacyMainWindow()
    win.show()
    sys.exit(app.exec())


if __name__ == "__main__":
    main()
