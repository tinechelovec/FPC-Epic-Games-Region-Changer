from __future__ import annotations

import asyncio
import ctypes
import gc
import gzip
import hashlib
import io
import json
import logging
import lzma
import os
import platform
import random
import re
import shutil
import signal
import socket
import struct
import subprocess
import sys
import tarfile
import tempfile
import threading
import time
from dataclasses import dataclass, field
from pathlib import Path
from types import SimpleNamespace
from typing import Any, Awaitable, Callable, Mapping, Optional
from urllib.parse import quote, urlsplit

_PLAYWRIGHT_PIP_SPEC = "playwright>=1.48.0,<2.0.0"

_REQUIRED_PACKAGES = [
    ("aiohttp", "aiohttp"),
    ("aiohttp_socks", "aiohttp_socks"),
    ("requests", "requests"),
    ("socks", "PySocks"),
    ("colorama", "colorama"),
    ("playwright", _PLAYWRIGHT_PIP_SPEC),
]
_missing_pkgs = []
for _mod, _pkg in _REQUIRED_PACKAGES:
    try:
        __import__(_mod)
    except ImportError:
        _missing_pkgs.append(_pkg)

if _missing_pkgs:
    print(f"[Epic Region Changer] Установка отсутствующих библиотек: {', '.join(_missing_pkgs)}...")
    _installed = False
    for _extra_args in [
        ["--break-system-packages"],
        [],
        ["--user", "--break-system-packages"],
        ["--user"],
    ]:
        try:
            _res_pip = subprocess.run(
                [sys.executable, "-m", "pip", "install", *_missing_pkgs, "--quiet", "--no-warn-script-location", *_extra_args],
                timeout=240,
                capture_output=True,
                text=True,
                encoding="utf-8",
                errors="replace",
            )
            if _res_pip.returncode == 0:
                import importlib
                import site
                try:
                    _user_site = site.getusersitepackages()
                    if _user_site and _user_site not in sys.path and os.path.isdir(_user_site):
                        sys.path.append(_user_site)
                except Exception:
                    pass
                importlib.invalidate_caches()
                print("[Epic Region Changer] Библиотеки успешно установлены.")
                _installed = True
                break
        except Exception:
            continue
    if not _installed:
        print(f"[Epic Region Changer] Ошибка авто-установки. Установите вручную: pip install {' '.join(_missing_pkgs)}")

import requests
import aiohttp
from aiohttp import ClientResponse, ClientSession

import html
try:
    from colorama import Fore, Style
except ImportError:
    class _DummyColor:
        def __getattr__(self, name):
            return ""
    Fore = _DummyColor()
    Style = _DummyColor()

logger = logging.getLogger("FPC.EpicRegionChanger")
LP = "[Epic Region Changer]"

BASE_DIR = os.path.dirname(os.path.dirname(os.path.abspath(__file__))) if "__file__" in globals() else os.getcwd()
STORAGE_DIR = os.path.join(BASE_DIR, "storage", "plugins", "erc_plugin")
PLUGIN_LOG_DIR = STORAGE_DIR
PLUGIN_LOG_FILE = os.path.join(PLUGIN_LOG_DIR, "erc_plugin.log")
_PLAYWRIGHT_READY_MARKER = os.path.join(STORAGE_DIR, "playwright_chromium_ready.json")
_PLAYWRIGHT_PROBE_GUARD_FILE = os.path.join(STORAGE_DIR, "playwright_probe_guard.json")
_MAX_AUTO_REINSTALL_ATTEMPTS = 2
_AUTO_REINSTALL_COOLDOWN_SEC = 180.0
_MAX_RUNTIME_LAUNCH_FAILURES_BEFORE_BLOCK = 3
_playwright_setup_lock = threading.Lock()
_playwright_state_lock = threading.Lock()
_playwright_state: dict[str, Any] = {
    "checked": False,
    "checking": False,
    "ready": False,
    "error": "",
    "error_code": "",
    "launcher": "",
    "chromium_version": "",
    "executable_path": "",
    "verified_strategy": None,
    "sandbox_disabled": False,
    "portable_libs": False,
    "checked_at": 0.0,
    "reinstall_attempts": 0,
    "last_reinstall_ts": 0.0,
    "runtime_launch_failures": 0,
}
_CHROMIUM_BASE_LAUNCH_ARGS = [
    "--disable-blink-features=AutomationControlled",
    "--disable-dev-shm-usage",
    "--disable-gpu",
    "--disable-software-rasterizer",
    "--disable-extensions",
    "--disable-background-networking",
    "--disable-sync",
    "--metrics-recording-only",
    "--no-first-run",
    "--mute-audio",
    "--renderer-process-limit=1",
    "--window-size=1280,800",
]
_CHROMIUM_LAUNCH_ARGS = list(_CHROMIUM_BASE_LAUNCH_ARGS)
_ANSI_STRIP_RE = re.compile(r"(\x1b(?:[@-Z\\-_]|\[[0-?]*[ -/]*[@-~]))")

_PLAYWRIGHT_LOCAL_BROWSERS_DIR = os.path.join(STORAGE_DIR, "ms-playwright")
_PLAYWRIGHT_LINUX_LIBS_DIR = os.path.join(STORAGE_DIR, "linux_libs")

def _is_running_in_container() -> bool:
    if not sys.platform.startswith("linux"):
        return False
    try:
        if os.path.exists("/.dockerenv") or os.path.exists("/run/.containerenv"):
            return True
    except Exception:
        pass
    try:
        cg = Path("/proc/1/cgroup")
        if cg.is_file():
            txt = cg.read_text(encoding="utf-8", errors="ignore").lower()
            if any(tok in txt for tok in ("docker", "kubepods", "containerd", "lxc", "podman", "pterodactyl", "crio")):
                return True
    except Exception:
        pass
    try:
        env_p = Path("/proc/1/environ")
        if env_p.is_file():
            etxt = env_p.read_bytes().decode("utf-8", errors="ignore").lower()
            if "container=" in etxt or "pterodactyl" in etxt:
                return True
    except Exception:
        pass
    return False

def _read_cgroup_memory_info() -> dict[str, Any]:
    info: dict[str, Any] = {
        "version": 0,
        "limit_bytes": 0,
        "current_bytes": 0,
        "oom_events": 0,
        "oom_kills": 0,
    }
    if not sys.platform.startswith("linux"):
        return info

    def _parse_int_file(p: Path) -> int:
        try:
            if not p.is_file():
                return 0
            raw = p.read_text(encoding="utf-8", errors="ignore").strip()
            if not raw or raw == "max":
                return 0
            val = int(raw)
            if val <= 0 or val >= (1 << 50):
                return 0
            return val
        except Exception:
            return 0

    cg2_max = Path("/sys/fs/cgroup/memory.max")
    cg2_cur = Path("/sys/fs/cgroup/memory.current")
    cg2_ev = Path("/sys/fs/cgroup/memory.events")
    if cg2_max.is_file() or cg2_cur.is_file():
        info["version"] = 2
        info["limit_bytes"] = _parse_int_file(cg2_max)
        info["current_bytes"] = _parse_int_file(cg2_cur)
        try:
            if cg2_ev.is_file():
                for line in cg2_ev.read_text(encoding="utf-8", errors="ignore").splitlines():
                    parts = line.strip().split()
                    if len(parts) >= 2 and parts[1].isdigit():
                        if parts[0] == "oom":
                            info["oom_events"] = int(parts[1])
                        elif parts[0] == "oom_kill":
                            info["oom_kills"] = int(parts[1])
        except Exception:
            pass
        return info

    cg1_max = Path("/sys/fs/cgroup/memory/memory.limit_in_bytes")
    cg1_cur = Path("/sys/fs/cgroup/memory/memory.usage_in_bytes")
    cg1_oom = Path("/sys/fs/cgroup/memory/memory.oom_control")
    if cg1_max.is_file() or cg1_cur.is_file():
        info["version"] = 1
        info["limit_bytes"] = _parse_int_file(cg1_max)
        info["current_bytes"] = _parse_int_file(cg1_cur)
        try:
            if cg1_oom.is_file():
                for line in cg1_oom.read_text(encoding="utf-8", errors="ignore").splitlines():
                    parts = line.strip().split()
                    if len(parts) >= 2 and parts[0] == "oom_kill" and parts[1].isdigit():
                        info["oom_kills"] = int(parts[1])
        except Exception:
            pass
    return info

def _detect_memory_info() -> dict[str, Any]:
    host_total_mb = 0
    host_avail_mb = 0
    if sys.platform.startswith("linux"):
        try:
            mi = Path("/proc/meminfo")
            if mi.is_file():
                vals: dict[str, int] = {}
                for line in mi.read_text(encoding="utf-8", errors="ignore").splitlines():
                    if ":" in line:
                        k, rest = line.split(":", 1)
                        nums = rest.strip().split()
                        if nums and nums[0].isdigit():
                            vals[k.strip()] = int(nums[0])
                if vals.get("MemTotal"):
                    host_total_mb = vals["MemTotal"] // 1024
                if vals.get("MemAvailable"):
                    host_avail_mb = vals["MemAvailable"] // 1024
                elif vals.get("MemFree"):
                    host_avail_mb = (vals.get("MemFree", 0) + vals.get("Buffers", 0) + vals.get("Cached", 0)) // 1024
        except Exception:
            pass
    elif sys.platform.startswith("win"):
        try:
            class _MEMORYSTATUSEX(ctypes.Structure):
                _fields_ = [
                    ("dwLength", ctypes.c_ulong),
                    ("dwMemoryLoad", ctypes.c_ulong),
                    ("ullTotalPhys", ctypes.c_ulonglong),
                    ("ullAvailPhys", ctypes.c_ulonglong),
                    ("ullTotalPageFile", ctypes.c_ulonglong),
                    ("ullAvailPageFile", ctypes.c_ulonglong),
                    ("ullTotalVirtual", ctypes.c_ulonglong),
                    ("ullAvailVirtual", ctypes.c_ulonglong),
                    ("ullAvailExtendedVirtual", ctypes.c_ulonglong),
                ]
            st = _MEMORYSTATUSEX()
            st.dwLength = ctypes.sizeof(_MEMORYSTATUSEX)
            if ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(st)):
                host_total_mb = int(st.ullTotalPhys // (1024 * 1024))
                host_avail_mb = int(st.ullAvailPhys // (1024 * 1024))
        except Exception:
            pass
    else:
        try:
            pages = os.sysconf("SC_PHYS_PAGES")
            page_size = os.sysconf("SC_PAGE_SIZE")
            if pages > 0 and page_size > 0:
                host_total_mb = int((pages * page_size) // (1024 * 1024))
                host_avail_mb = host_total_mb
        except Exception:
            pass

    cg = _read_cgroup_memory_info()
    cg_limit_mb = int(cg["limit_bytes"] // (1024 * 1024)) if cg["limit_bytes"] > 0 else 0
    cg_current_mb = int(cg["current_bytes"] // (1024 * 1024)) if cg["current_bytes"] > 0 else 0

    if cg_limit_mb > 0 and host_total_mb > 0:
        effective_limit_mb = min(host_total_mb, cg_limit_mb)
    else:
        effective_limit_mb = cg_limit_mb or host_total_mb

    if cg_limit_mb > 0:
        cg_avail_mb = max(0, cg_limit_mb - cg_current_mb)
        effective_avail_mb = min(host_avail_mb, cg_avail_mb) if host_avail_mb > 0 else cg_avail_mb
    else:
        effective_avail_mb = host_avail_mb

    return {
        "host_total_mb": host_total_mb,
        "host_available_mb": host_avail_mb,
        "cgroup_version": cg["version"],
        "cgroup_limit_mb": cg_limit_mb,
        "cgroup_current_mb": cg_current_mb,
        "cgroup_oom_events": cg["oom_events"],
        "cgroup_oom_kills": cg["oom_kills"],
        "effective_limit_mb": effective_limit_mb,
        "effective_available_mb": effective_avail_mb,
        "is_container": _is_running_in_container() or cg_limit_mb > 0,
    }

def _effective_max_workers(cfg: Mapping[str, Any] | None = None, mem_info: Mapping[str, Any] | None = None) -> int:
    try:
        raw_cfg = cfg if cfg is not None else {}
        configured = max(1, int(raw_cfg.get("max_workers", 3) or 1))
    except Exception:
        configured = 1
    mem = dict(mem_info) if mem_info is not None else _detect_memory_info()
    eff_limit = int(mem.get("effective_limit_mb") or 0)
    eff_avail = int(mem.get("effective_available_mb") or 0)

    if eff_limit > 0 and eff_limit <= 1536:
        ram_cap = 1
    elif eff_avail > 0 and eff_avail <= 750:
        ram_cap = 1
    elif eff_limit > 0 and eff_limit <= 2560:
        ram_cap = 2
    elif eff_limit > 0:
        ram_cap = max(2, eff_limit // 750)
    else:
        ram_cap = configured
    return max(1, min(configured, ram_cap))

def _needs_no_sandbox_flag() -> bool:
    if not sys.platform.startswith("linux"):
        return False
    if os.environ.get("ERC_NO_SANDBOX", "").strip() == "1":
        return True
    if hasattr(os, "geteuid") and os.geteuid() == 0:
        return True
    if _is_running_in_container():
        return True
    try:
        p_ns = Path("/proc/sys/kernel/unprivileged_userns_clone")
        if p_ns.is_file() and p_ns.read_text(encoding="utf-8", errors="ignore").strip() == "0":
            return True
    except Exception:
        pass
    try:
        p_aa = Path("/proc/sys/kernel/apparmor_restrict_unprivileged_userns")
        if p_aa.is_file() and p_aa.read_text(encoding="utf-8", errors="ignore").strip() == "1":
            return True
    except Exception:
        pass
    return False

def _build_chromium_launch_args(force_no_sandbox: bool = False) -> list[str]:
    args = list(_CHROMIUM_BASE_LAUNCH_ARGS)
    if force_no_sandbox or _needs_no_sandbox_flag():
        if "--no-sandbox" not in args:
            args.append("--no-sandbox")
        if "--disable-setuid-sandbox" not in args:
            args.append("--disable-setuid-sandbox")
    return args

def _snapshot_child_chromium_pids() -> set[int]:
    pids: set[int] = set()
    if not sys.platform.startswith("linux"):
        return pids
    my_pid = os.getpid()
    proc_root = Path("/proc")
    try:
        if not proc_root.is_dir():
            return pids
        ppid_map: dict[int, int] = {}
        cmd_map: dict[int, str] = {}
        for entry in proc_root.iterdir():
            if not entry.name.isdigit():
                continue
            pid = int(entry.name)
            try:
                stat_txt = (entry / "stat").read_text(encoding="utf-8", errors="ignore")
                rparen = stat_txt.rfind(")")
                if rparen > 0:
                    fields = stat_txt[rparen + 2:].split()
                    if len(fields) >= 2 and fields[1].isdigit():
                        ppid_map[pid] = int(fields[1])
                cmd_raw = (entry / "cmdline").read_bytes().replace(b"\x00", b" ").decode("utf-8", errors="ignore").lower()
                cmd_map[pid] = cmd_raw
            except Exception:
                continue
        for pid, cmd in cmd_map.items():
            if pid == my_pid:
                continue
            if not any(tok in cmd for tok in ("chrome", "chromium", "headless_shell", "playwright")):
                continue
            cur = pid
            depth = 0
            while cur in ppid_map and depth < 12:
                parent = ppid_map[cur]
                if parent == my_pid:
                    pids.add(pid)
                    break
                if parent <= 1 or parent == cur:
                    break
                cur = parent
                depth += 1
    except Exception:
        pass
    return pids

def _reap_child_chromium_pids(before_pids: set[int]) -> int:
    if not sys.platform.startswith("linux"):
        return 0
    after_pids = _snapshot_child_chromium_pids()
    lingering = sorted(after_pids - set(before_pids or ()))
    if not lingering:
        return 0
    reaped = 0
    for pid in lingering:
        try:
            os.kill(pid, signal.SIGTERM)
            reaped += 1
        except Exception:
            pass
    if reaped:
        time.sleep(0.4)
        still_alive = _snapshot_child_chromium_pids() - set(before_pids or ())
        for pid in still_alive:
            try:
                os.kill(pid, signal.SIGKILL)
            except Exception:
                pass
    return reaped

_FORBIDDEN_PORTABLE_SO_PREFIXES = (
    "libc.so",
    "ld-linux",
    "libm.so",
    "libdl.so",
    "libpthread.so",
    "librt.so",
    "libresolv.so",
    "libgcc_s.so",
    "libstdc++.so",
    "libcrypt.so",
    "libnsl.so",
    "libutil.so",
    "libanl.so",
    "libnss_files.so",
    "libnss_dns.so",
    "libnss_compat.so",
)

_FORBIDDEN_PORTABLE_PKGS = {
    "libc6", "libc-bin", "libgcc-s1", "libgcc1", "libstdc++6",
    "libcrypt1", "zlib1g", "debconf", "dpkg", "base-files",
    "multiarch-support", "gcc-11-base", "gcc-12-base", "gcc-13-base", "gcc-14-base",
}

_CHROMIUM_PORTABLE_SEED_PACKAGES = [
    "libnss3", "libnspr4", "libdbus-1-3",
    "libatk1.0-0", "libatk1.0-0t64",
    "libatk-bridge2.0-0", "libatk-bridge2.0-0t64",
    "libatspi2.0-0", "libatspi2.0-0t64",
    "libcups2", "libcups2t64",
    "libdrm2", "libgbm1", "libxkbcommon0",
    "libxcomposite1", "libxdamage1", "libxfixes3", "libxrandr2",
    "libasound2", "libasound2t64",
    "libpango-1.0-0", "libpangocairo-1.0-0", "libcairo2",
    "libx11-6", "libx11-xcb1", "libxcb1", "libxcb-dri3-0",
    "libxext6", "libxshmfence1", "libxi6", "libxtst6",
    "libxrender1", "libxcursor1", "libxinerama1",
    "libexpat1", "libfontconfig1", "libfreetype6",
    "libglib2.0-0", "libglib2.0-0t64",
    "libwayland-client0", "libwayland-server0", "libwayland-cursor0",
    "libgtk-3-0", "libgtk-3-0t64", "libgdk-pixbuf-2.0-0",
    "libepoxy0", "libsm6", "libice6", "libpixman-1-0",
    "libpng16-16", "libpng16-16t64",
    "libfribidi0", "libharfbuzz0b", "libthai0", "libdatrie1",
    "libgraphite2-3", "libbrotli1", "libpcre2-8-0",
    "libffi8", "libffi7", "libmount1", "libblkid1", "libselinux1",
    "libudev1", "libcap2", "libgcrypt20", "libgpg-error0",
    "liblz4-1", "libzstd1", "liblzma5", "libsystemd0",
    "libgssapi-krb5-2", "libkrb5-3", "libk5crypto3", "libkrb5support0",
    "libkeyutils1", "libcom-err2",
    "libavahi-common3", "libavahi-client3",
    "libgnutls30", "libgnutls30t64", "libp11-kit0",
    "libidn2-0", "libunistring5", "libunistring2",
    "libtasn1-6", "libnettle8", "libnettle8t64", "libhogweed6", "libhogweed6t64",
    "libgmp10", "libsqlite3-0", "libxcb-render0", "libxcb-shm0",
    "libxau6", "libxdmcp6", "libbsd0", "libmd0", "libuuid1",
]

def _collect_portable_linux_lib_dirs() -> list[str]:
    if not sys.platform.startswith("linux"):
        return []
    root = Path(_PLAYWRIGHT_LINUX_LIBS_DIR)
    if not root.is_dir():
        return []
    found_dirs: list[str] = []
    seen: set[str] = set()
    try:
        for dirpath, _dirnames, filenames in os.walk(root):
            if any(".so" in fn for fn in filenames):
                rp = str(Path(dirpath).resolve())
                if rp not in seen:
                    seen.add(rp)
                    found_dirs.append(rp)
    except Exception:
        pass
    found_dirs.sort(
        key=lambda d: (
            0 if d.endswith("linux-gnu") else (1 if d.endswith("/lib") or d.endswith("\\lib") else 2),
            len(d),
        )
    )
    return found_dirs

def _get_chromium_launch_env(base_env: Mapping[str, str] | None = None) -> dict[str, str]:
    env = dict(base_env) if base_env is not None else os.environ.copy()
    if sys.platform.startswith("linux"):
        lib_dirs = _collect_portable_linux_lib_dirs()
        if lib_dirs:
            cur = [p for p in str(env.get("LD_LIBRARY_PATH") or "").split(":") if p]
            merged = list(dict.fromkeys(cur + lib_dirs))
            env["LD_LIBRARY_PATH"] = ":".join(merged)
    return env

def _dir_is_writable(path: Path) -> bool:
    try:
        path.mkdir(parents=True, exist_ok=True)
        probe = path / f".erc_write_test_{os.getpid()}"
        probe.write_text("ok", encoding="utf-8")
        probe.unlink(missing_ok=True)
        return True
    except Exception:
        return False

def _default_playwright_cache_dir() -> Path:
    env_dir = os.environ.get("PLAYWRIGHT_BROWSERS_PATH", "").strip()
    if env_dir and env_dir != "0":
        return Path(env_dir)
    home = Path.home()
    if sys.platform.startswith("win"):
        local_app = os.environ.get("LOCALAPPDATA")
        if local_app:
            return Path(local_app) / "ms-playwright"
    elif sys.platform == "darwin":
        return home / "Library" / "Caches" / "ms-playwright"
    return home / ".cache" / "ms-playwright"

def _configure_playwright_env() -> None:
    local_dir = Path(_PLAYWRIGHT_LOCAL_BROWSERS_DIR)
    try:
        if local_dir.is_dir():
            for entry in local_dir.iterdir():
                if entry.is_dir() and entry.name.startswith("chromium"):
                    os.environ["PLAYWRIGHT_BROWSERS_PATH"] = str(local_dir)
                    return
    except Exception:
        pass
    default_dir = _default_playwright_cache_dir()
    if not _dir_is_writable(default_dir):
        try:
            local_dir.mkdir(parents=True, exist_ok=True)
            os.environ["PLAYWRIGHT_BROWSERS_PATH"] = str(local_dir)
        except Exception:
            pass

_configure_playwright_env()

def _get_playwright_version_str() -> str:
    try:
        import importlib.metadata
        return str(importlib.metadata.version("playwright") or "").strip()
    except Exception:
        return ""

def _get_playwright_expected_browsers() -> dict[str, dict[str, str]]:
    expected: dict[str, dict[str, str]] = {}
    try:
        import playwright
        pw_root = Path(playwright.__file__).resolve().parent
        bj_path = pw_root / "driver" / "package" / "browsers.json"
        if not bj_path.is_file():
            matches = list(pw_root.rglob("browsers.json"))
            if matches:
                bj_path = matches[0]
        if bj_path.is_file():
            data = json.loads(bj_path.read_text(encoding="utf-8", errors="ignore"))
            for item in data.get("browsers") or []:
                if not isinstance(item, dict):
                    continue
                bname = str(item.get("name") or "").strip()
                if bname in ("chromium", "chromium-headless-shell"):
                    expected[bname] = {
                        "revision": str(item.get("revision") or "").strip(),
                        "version": str(item.get("browserVersion") or "").strip(),
                    }
    except Exception:
        pass
    return expected

def _playwright_browser_cache_dirs() -> list[Path]:
    candidates: list[Path] = []
    env_dir = os.environ.get("PLAYWRIGHT_BROWSERS_PATH", "").strip()
    if env_dir and env_dir != "0":
        candidates.append(Path(env_dir))
    home = Path.home()
    if sys.platform.startswith("win"):
        local_app = os.environ.get("LOCALAPPDATA")
        if local_app:
            candidates.append(Path(local_app) / "ms-playwright")
    elif sys.platform == "darwin":
        candidates.append(home / "Library" / "Caches" / "ms-playwright")
    else:
        candidates.append(home / ".cache" / "ms-playwright")
        if hasattr(os, "geteuid") and os.geteuid() == 0:
            candidates.append(Path("/root/.cache/ms-playwright"))
        candidates.append(Path("/ms-playwright"))
    candidates.append(Path(_PLAYWRIGHT_LOCAL_BROWSERS_DIR))

    unique: list[Path] = []
    seen: set[str] = set()
    for p in candidates:
        key = str(p)
        if key not in seen:
            seen.add(key)
            unique.append(p)
    return unique

def _is_usable_executable(path: Path) -> bool:
    try:
        if not path.is_file():
            return False
        if path.stat().st_size <= 0:
            return False
        if sys.platform.startswith("win"):
            return True
        return os.access(str(path), os.X_OK)
    except Exception:
        return False

def _is_valid_chromium_bundle(path: Path, min_size_bytes: int = 1024) -> bool:
    try:
        if not _is_usable_executable(path):
            return False
        if path.stat().st_size < min_size_bytes:
            return False
        return True
    except Exception:
        return False

def _find_playwright_chromium_entries(prefer_headless: bool = True) -> list[dict[str, Any]]:
    expected = _get_playwright_expected_browsers()
    exp_full_rev = (expected.get("chromium") or {}).get("revision", "")
    exp_hs_rev = (expected.get("chromium-headless-shell") or {}).get("revision", "") or exp_full_rev
    target_names = (
        ("chrome.exe", "chrome-headless-shell.exe", "headless_shell.exe")
        if sys.platform.startswith("win")
        else ("chrome", "chrome-headless-shell", "headless_shell")
    )
    entries: list[dict[str, Any]] = []
    seen: set[str] = set()
    for base in _playwright_browser_cache_dirs():
        try:
            if not base.is_dir():
                continue
            for entry in base.iterdir():
                if not entry.is_dir() or not entry.name.startswith("chromium"):
                    continue
                m_rev = re.search(r"(\d+)$", entry.name)
                rev_str = m_rev.group(1) if m_rev else ""
                rev_int = int(rev_str) if rev_str.isdigit() else 0
                is_hs = "headless_shell" in entry.name.lower()
                expected_rev = exp_hs_rev if is_hs else exp_full_rev
                matches_expected = bool(expected_rev and rev_str == expected_rev)
                for root, _dirs, files in os.walk(entry):
                    for fn in files:
                        if fn in target_names:
                            fp = Path(root) / fn
                            fp_str = str(fp)
                            if fp_str in seen:
                                continue
                            if not _is_usable_executable(fp):
                                continue
                            seen.add(fp_str)
                            fn_is_hs = is_hs or ("headless" in fn.lower())
                            entries.append(
                                {
                                    "path": fp_str,
                                    "revision": rev_str,
                                    "rev_int": rev_int,
                                    "kind": "headless_shell" if fn_is_hs else "chromium",
                                    "matches_expected": matches_expected,
                                    "size": fp.stat().st_size,
                                }
                            )
        except Exception:
            continue

    def _sort_key(item: dict[str, Any]) -> tuple[int, int, int]:
        kind_pref = 1 if (item["kind"] == "headless_shell" if prefer_headless else item["kind"] == "chromium") else 0
        return (1 if item["matches_expected"] else 0, kind_pref, item["rev_int"])

    entries.sort(key=_sort_key, reverse=True)
    return entries

def _find_playwright_chromium_executables(prefer_headless: bool = False, matched_only: bool = False) -> list[str]:
    entries = _find_playwright_chromium_entries(prefer_headless=prefer_headless)
    if matched_only:
        entries = [e for e in entries if e["matches_expected"]]
    return [e["path"] for e in entries]

def _find_system_chromium_executable() -> str | None:
    if sys.platform.startswith("win"):
        win_candidates = [
            Path(os.environ.get("PROGRAMFILES", r"C:\Program Files")) / "Google" / "Chrome" / "Application" / "chrome.exe",
            Path(os.environ.get("PROGRAMFILES(X86)", r"C:\Program Files (x86)")) / "Google" / "Chrome" / "Application" / "chrome.exe",
            Path(os.environ.get("LOCALAPPDATA", "")) / "Google" / "Chrome" / "Application" / "chrome.exe",
        ]
        for p in win_candidates:
            if _is_usable_executable(p):
                return str(p)
        return None
    if sys.platform == "darwin":
        mac_candidates = [
            Path("/Applications/Google Chrome.app/Contents/MacOS/Google Chrome"),
            Path("/Applications/Chromium.app/Contents/MacOS/Chromium"),
        ]
        for p in mac_candidates:
            if _is_usable_executable(p):
                return str(p)
        return None
    for name in ("google-chrome-stable", "google-chrome", "chromium", "chromium-browser"):
        resolved = shutil.which(name)
        if resolved and _is_usable_executable(Path(resolved)):
            return resolved
    for raw in ("/usr/bin/google-chrome-stable", "/usr/bin/google-chrome", "/usr/bin/chromium", "/usr/bin/chromium-browser", "/snap/bin/chromium"):
        if _is_usable_executable(Path(raw)):
            return raw
    return None

def _has_playwright_chromium_binary() -> bool:
    return bool(_find_playwright_chromium_executables() or _find_system_chromium_executable())

def _clean_playwright_error(err: Any) -> str:
    raw = str(err or "")
    first_headline = ""
    important: list[str] = []
    fallback: list[str] = []
    for ln in raw.splitlines():
        s = ln.strip()
        if not s:
            continue
        if any(ch in s for ch in ("╔", "╚", "║", "═")):
            continue
        low = s.lower()
        if low in ("browser logs:", "call log:", "=========================== logs ==========================="):
            continue
        if low.startswith("<launching>") or low.startswith("<launched>") or low.startswith("- <launching>") or low.startswith("- <launched>"):
            continue
        if not first_headline:
            first_headline = s
        if any(
            k in low
            for k in (
                "[err]",
                "error while loading shared libraries",
                "cannot open shared object",
                "not found",
                "no such file",
                "permission denied",
                "eacces",
                "executable",
                "missing",
                "failed",
                "crash",
                "abort",
                "trap",
                "segfault",
            )
        ):
            if s != first_headline and s not in important:
                important.append(s)
        elif s != first_headline and s not in fallback:
            fallback.append(s)
    parts: list[str] = []
    if first_headline:
        parts.append(first_headline)
    parts.extend(important[:3] if important else fallback[:2])
    msg = " | ".join(parts) if parts else raw.strip()
    return msg[:380] or "Неизвестная ошибка Chromium"

_SUPPORTED_DEBIAN_CODENAMES = {
    "bullseye": "11",
    "bookworm": "12",
    "trixie": "13",
    "sid": "sid",
}

_SUPPORTED_UBUNTU_CODENAMES = {
    "focal": "20.04",
    "jammy": "22.04",
    "noble": "24.04",
    "oracular": "24.10",
    "plucky": "25.04",
}

_DEBIAN_VERSION_TO_CODENAME = {
    "11": "bullseye",
    "12": "bookworm",
    "13": "trixie",
}

_UBUNTU_VERSION_TO_CODENAME = {
    "20.04": "focal",
    "22.04": "jammy",
    "24.04": "noble",
    "24.10": "oracular",
    "25.04": "plucky",
}

def _detect_linux_env() -> dict[str, Any]:
    raw_id = ""
    id_like = ""
    version_id = ""
    codename = ""
    pretty_name = platform.platform()
    if sys.platform.startswith("linux"):
        try:
            os_rel = Path("/etc/os-release")
            if os_rel.is_file():
                kv: dict[str, str] = {}
                for line in os_rel.read_text(encoding="utf-8", errors="ignore").splitlines():
                    line = line.strip()
                    if "=" in line and not line.startswith("#"):
                        k, v = line.split("=", 1)
                        kv[k.strip()] = v.strip().strip('"').strip("'")
                raw_id = kv.get("ID", "").strip().lower()
                id_like = kv.get("ID_LIKE", "").strip().lower()
                version_id = kv.get("VERSION_ID", "").strip()
                codename = (kv.get("VERSION_CODENAME") or kv.get("UBUNTU_CODENAME") or "").strip().lower()
                pretty_name = kv.get("PRETTY_NAME") or pretty_name
        except Exception:
            pass

    mach = platform.machine().strip().lower()
    if mach in ("x86_64", "amd64", "x64"):
        arch = "amd64"
        arch_supported = True
    elif mach in ("aarch64", "arm64"):
        arch = "arm64"
        arch_supported = True
    else:
        arch = mach or "unknown"
        arch_supported = False

    libc_name = "unknown"
    libc_ver = ""
    is_musl = False
    if sys.platform.startswith("linux"):
        try:
            ln, lv = platform.libc_ver()
            if ln:
                libc_name = ln.lower()
                libc_ver = lv
        except Exception:
            pass
        try:
            if any(Path("/lib").glob("ld-musl-*.so*")) or any(Path("/usr/lib").glob("ld-musl-*.so*")):
                if libc_name != "glibc":
                    is_musl = True
                    libc_name = "musl"
        except Exception:
            pass
        if raw_id == "alpine":
            is_musl = True
            if libc_name == "unknown":
                libc_name = "musl"

    is_alpine = (raw_id == "alpine") or is_musl
    distro_family = "unknown"
    if is_alpine:
        distro_family = "alpine"
    elif raw_id == "ubuntu" or "ubuntu" in id_like.split():
        distro_family = "ubuntu"
        if not codename and version_id:
            codename = _UBUNTU_VERSION_TO_CODENAME.get(version_id, "")
    elif raw_id == "debian" or "debian" in id_like.split():
        distro_family = "debian"
        if not codename and version_id:
            major = version_id.split(".", 1)[0]
            codename = _DEBIAN_VERSION_TO_CODENAME.get(major, "")
    elif raw_id:
        distro_family = raw_id

    supported_portable_debs = False
    unsupported_reason = ""
    if not sys.platform.startswith("linux"):
        unsupported_reason = "not_linux"
    elif not arch_supported:
        unsupported_reason = f"Архитектура процессора {arch} не поддерживается для переносимых Linux-библиотек (нужны amd64 или arm64)."
    elif is_alpine:
        unsupported_reason = (
            "Обнаружен Alpine Linux / musl libc. Стандартные сборки Playwright Chromium и .deb-пакеты требуют glibc "
            "и несовместимы с musl. Установите системный Chromium (apk add chromium) или используйте образ Debian/Ubuntu."
        )
    elif distro_family == "ubuntu":
        if codename in _SUPPORTED_UBUNTU_CODENAMES:
            supported_portable_debs = True
        else:
            unsupported_reason = f"Версия Ubuntu ({version_id or codename or '?'}) не входит в список поддерживаемых для переносимых .deb-библиотек."
    elif distro_family == "debian":
        if codename in _SUPPORTED_DEBIAN_CODENAMES:
            supported_portable_debs = True
        else:
            unsupported_reason = f"Версия Debian ({version_id or codename or '?'}) не входит в список поддерживаемых для переносимых .deb-библиотек."
    else:
        unsupported_reason = (
            f"Дистрибутив {pretty_name or distro_family} не основан на поддерживаемых Debian/Ubuntu; "
            "автозагрузка .deb-библиотек отключена во избежание несовместимости."
        )

    return {
        "id": raw_id,
        "id_like": id_like,
        "distro_family": distro_family,
        "version_id": version_id,
        "codename": codename,
        "pretty_name": pretty_name,
        "arch": arch,
        "arch_supported": arch_supported,
        "libc": libc_name,
        "libc_version": libc_ver,
        "is_alpine": is_alpine,
        "is_musl": is_musl,
        "supported_portable_debs": supported_portable_debs,
        "unsupported_reason": unsupported_reason,
    }

def _detect_linux_deb_distro() -> tuple[str, str, str]:
    info = _detect_linux_env()
    return info["distro_family"], info["codename"], info["arch"]

def _inspect_linux_binary_deps(
    exe_paths: list[str] | None = None,
    extra_env: Mapping[str, str] | None = None,
) -> dict[str, list[str]]:
    result: dict[str, list[str]] = {"missing_so": [], "abi_incompatible": []}
    if not sys.platform.startswith("linux"):
        return result
    ldd_bin = shutil.which("ldd")
    if not ldd_bin:
        return result
    if exe_paths is not None:
        targets = [p for p in exe_paths if p]
    else:
        targets = _find_playwright_chromium_executables(prefer_headless=True)[:2]
        sys_exe = _find_system_chromium_executable()
        if sys_exe and sys_exe not in targets:
            targets.append(sys_exe)
    if not targets:
        return result
    env = _get_chromium_launch_env(extra_env)
    seen_so: set[str] = set()
    seen_abi: set[str] = set()
    for exe in targets[:3]:
        try:
            res = subprocess.run(
                [ldd_bin, exe],
                timeout=15,
                env=env,
                capture_output=True,
                text=True,
                encoding="utf-8",
                errors="replace",
            )
            combined = (res.stdout or "") + "\n" + (res.stderr or "")
            for line in combined.splitlines():
                s = line.strip()
                if not s:
                    continue
                if "=> not found" in s:
                    lib_name = s.split()[0].strip()
                    if lib_name and lib_name not in seen_so:
                        seen_so.add(lib_name)
                        result["missing_so"].append(lib_name)
                elif any(tok in s for tok in ("GLIBC_", "GLIBCXX_", "CXXABI_", "not found (required by")):
                    if "not found" in s.lower() and s not in seen_abi:
                        seen_abi.add(s)
                        result["abi_incompatible"].append(s[:180])
        except Exception:
            continue
    return result

def _find_missing_linux_shared_libs(exe_paths: list[str] | None = None) -> list[str]:
    return _inspect_linux_binary_deps(exe_paths=exe_paths)["missing_so"]

def _parse_deb_depends(dep_str: str) -> list[str]:
    out: list[str] = []
    for group in str(dep_str or "").split(","):
        for alt in group.split("|"):
            tok = alt.strip().split(" ", 1)[0].split(":", 1)[0].strip()
            if tok:
                out.append(tok)
                break
    return out

def _download_file_with_retries(
    session: requests.Session,
    url: str,
    dest_path: Path,
    expected_sha256: str = "",
    timeout: tuple[float, float] = (15.0, 60.0),
    retries: int = 3,
) -> tuple[bool, str]:
    if not str(url or "").lower().startswith("https://"):
        return False, "отклонена небезопасная ссылка (требуется HTTPS)"
    want_hash = str(expected_sha256 or "").strip().lower()
    last_err = ""
    for attempt in range(1, max(1, retries) + 1):
        try:
            with session.get(url, stream=True, timeout=timeout, verify=True) as resp:
                if resp.status_code != 200:
                    last_err = f"HTTP {resp.status_code}"
                    if resp.status_code in (404, 403, 410):
                        break
                else:
                    digest = hashlib.sha256()
                    written = 0
                    with dest_path.open("wb") as fout:
                        for chunk in resp.iter_content(chunk_size=131072):
                            if chunk:
                                fout.write(chunk)
                                digest.update(chunk)
                                written += len(chunk)
                    if written <= 0:
                        last_err = "пустой ответ сервера"
                    elif want_hash and digest.hexdigest().lower() != want_hash:
                        try:
                            dest_path.unlink(missing_ok=True)
                        except Exception:
                            pass
                        last_err = "несовпадение SHA256 контрольной суммы"
                        break
                    else:
                        return True, ""
        except Exception as e:
            last_err = _clean_playwright_error(e)
        try:
            dest_path.unlink(missing_ok=True)
        except Exception:
            pass
        if attempt < retries:
            time.sleep(min(4.0, float(2 ** (attempt - 1))))
    return False, last_err or "ошибка загрузки"

def _fetch_release_sha256_map(
    session: requests.Session,
    base_url: str,
    suite: str,
) -> dict[str, str]:
    hashes: dict[str, str] = {}
    for rel_name in ("InRelease", "Release"):
        url = f"{base_url}/dists/{suite}/{rel_name}"
        try:
            resp = session.get(url, timeout=(15.0, 30.0), verify=True)
            if resp.status_code != 200 or not resp.text:
                continue
            in_sha256 = False
            for line in resp.text.splitlines():
                stripped = line.strip()
                if stripped == "SHA256:":
                    in_sha256 = True
                    continue
                if in_sha256:
                    if not line.startswith(" ") and not line.startswith("\t"):
                        if stripped and not stripped.startswith("-"):
                            break
                        continue
                    parts = stripped.split()
                    if len(parts) >= 3 and len(parts[0]) == 64 and re.fullmatch(r"[0-9a-fA-F]{64}", parts[0]):
                        hashes[parts[2]] = parts[0].lower()
            if hashes:
                return hashes
        except Exception:
            continue
    return hashes

def _fetch_deb_packages_index(
    session: requests.Session,
    distro_id: str,
    codename: str,
    arch: str,
) -> tuple[str, dict[str, dict[str, Any]], dict[str, str], str]:
    if distro_id == "ubuntu":
        base_url = "https://archive.ubuntu.com/ubuntu" if arch == "amd64" else "https://ports.ubuntu.com/ubuntu-ports"
        components = ("main", "universe")
        suites = (codename, f"{codename}-updates")
    elif distro_id == "debian":
        base_url = "https://deb.debian.org/debian"
        components = ("main",)
        suites = (codename,)
    else:
        return "", {}, {}, f"неподдерживаемый дистрибутив {distro_id}"

    index: dict[str, dict[str, Any]] = {}
    provides_map: dict[str, str] = {}
    last_err = ""

    for suite in suites:
        rel_hashes = _fetch_release_sha256_map(session, base_url, suite)
        if not rel_hashes:
            if suite == codename:
                last_err = f"не удалось загрузить и проверить Release-файл ({base_url}/dists/{suite}/Release)"
            continue

        for comp in components:
            with tempfile.TemporaryDirectory(prefix="erc_pkgidx_") as td_idx:
                downloaded_path: Path | None = None
                open_fn = None
                for ext, opener in ((".gz", gzip.open), (".xz", lzma.open)):
                    rel_key = f"{comp}/binary-{arch}/Packages{ext}"
                    expected_sha = rel_hashes.get(rel_key, "")
                    if not expected_sha:
                        continue
                    url = f"{base_url}/dists/{suite}/{rel_key}"
                    tmp_idx = Path(td_idx) / f"Packages{ext}"
                    ok_dl, dl_err = _download_file_with_retries(
                        session,
                        url,
                        tmp_idx,
                        expected_sha256=expected_sha,
                        timeout=(15.0, 60.0),
                        retries=3,
                    )
                    if ok_dl:
                        downloaded_path = tmp_idx
                        open_fn = opener
                        break
                    last_err = dl_err
                if downloaded_path is None or open_fn is None:
                    continue

                cur_pkg = ""
                cur_file = ""
                cur_deps = ""
                cur_prov = ""
                cur_sha256 = ""

                def _commit() -> None:
                    if cur_pkg and cur_file and cur_sha256:
                        if cur_pkg not in index or suite.endswith("-updates"):
                            index[cur_pkg] = {
                                "filename": cur_file,
                                "depends": _parse_deb_depends(cur_deps),
                                "sha256": cur_sha256.lower(),
                            }
                        if cur_prov:
                            for pv in _parse_deb_depends(cur_prov):
                                if pv not in provides_map:
                                    provides_map[pv] = cur_pkg

                try:
                    with open_fn(downloaded_path, "rt", encoding="utf-8", errors="ignore") as f_idx:
                        for line in f_idx:
                            if not line.strip():
                                _commit()
                                cur_pkg = cur_file = cur_deps = cur_prov = cur_sha256 = ""
                                continue
                            if line.startswith("Package: "):
                                cur_pkg = line[9:].strip()
                            elif line.startswith("Filename: "):
                                cur_file = line[10:].strip()
                            elif line.startswith("Depends: "):
                                cur_deps = line[9:].strip()
                            elif line.startswith("Provides: "):
                                cur_prov = line[10:].strip()
                            elif line.startswith("SHA256: "):
                                cur_sha256 = line[8:].strip()
                    _commit()
                except Exception as e_parse:
                    last_err = _clean_playwright_error(e_parse)
                    continue

    return base_url, index, provides_map, last_err

def _scan_existing_linux_sys_libs() -> set[str]:
    existing: set[str] = set()
    for d in (
        "/lib",
        "/usr/lib",
        "/lib64",
        "/usr/lib64",
        "/lib/x86_64-linux-gnu",
        "/usr/lib/x86_64-linux-gnu",
        "/lib/aarch64-linux-gnu",
        "/usr/lib/aarch64-linux-gnu",
    ):
        p = Path(d)
        try:
            if not p.is_dir():
                continue
            for entry in p.iterdir():
                if ".so" in entry.name:
                    existing.add(entry.name)
        except Exception:
            continue
    return existing

def _is_safe_archive_relpath(rel_name: str) -> bool:
    norm = str(rel_name or "").replace("\\", "/")
    if not norm or norm.startswith("/"):
        return False
    cleaned = norm.lstrip("./")
    if not cleaned:
        return False
    parts = Path(cleaned).parts
    if any(part in ("..", "") or part.startswith("/") for part in parts):
        return False
    return True

def _safe_extract_tar_members(tf: tarfile.TarFile, dest_dir: Path) -> None:
    dest_resolved = dest_dir.resolve()
    allowed_prefixes = ("usr/lib/", "lib/", "usr/lib64/", "lib64/")
    for m in tf.getmembers():
        if not (m.isfile() or m.issym()):
            continue
        if not _is_safe_archive_relpath(m.name):
            continue
        rel_clean = m.name.lstrip("./")
        if not any(rel_clean.startswith(pref) for pref in allowed_prefixes):
            continue
        out_path = (dest_resolved / rel_clean).resolve()
        try:
            out_path.relative_to(dest_resolved)
        except Exception:
            continue
        out_path.parent.mkdir(parents=True, exist_ok=True)
        if m.issym():
            link_name = str(m.linkname or "")
            if not link_name:
                continue
            if not link_name.startswith("/"):
                resolved_target = (out_path.parent / link_name).resolve()
                try:
                    resolved_target.relative_to(dest_resolved)
                except Exception:
                    continue
            try:
                if out_path.exists() or out_path.is_symlink():
                    out_path.unlink()
                os.symlink(link_name, out_path)
            except Exception:
                continue
        elif m.isfile():
            fobj = tf.extractfile(m)
            if fobj is None:
                continue
            try:
                with fobj, out_path.open("wb") as fout:
                    shutil.copyfileobj(fobj, fout)
            except Exception:
                continue

def _extract_deb_libs(deb_path: Path, target_root: Path, existing_sys_libs: set[str]) -> int:
    extracted = 0
    target_resolved = target_root.resolve()
    with tempfile.TemporaryDirectory(prefix="erc_deb_") as td:
        td_path = Path(td)
        td_resolved = td_path.resolve()
        unpacked = False
        try:
            raw = deb_path.read_bytes()
            if not raw.startswith(b"!<arch>\n"):
                return 0
            pos = 8
            data_member: tuple[str, bytes] | None = None
            while pos + 60 <= len(raw):
                hdr = raw[pos:pos + 60]
                pos += 60
                name = hdr[0:16].decode("ascii", errors="ignore").strip().rstrip("/")
                size_str = hdr[48:58].decode("ascii", errors="ignore").strip()
                size = int(size_str)
                if size < 0 or pos + size > len(raw):
                    break
                chunk = raw[pos:pos + size]
                pos += size
                if size % 2 == 1:
                    pos += 1
                if name.startswith("data.tar"):
                    data_member = (name, chunk)
                    break
            if data_member is not None:
                mname, mbytes = data_member
                if mname.endswith(".zst"):
                    dpkg_deb = shutil.which("dpkg-deb")
                    if dpkg_deb:
                        res = subprocess.run(
                            [dpkg_deb, "-x", str(deb_path), str(td_path)],
                            timeout=60,
                            capture_output=True,
                            text=True,
                        )
                        unpacked = res.returncode == 0
                    elif shutil.which("tar"):
                        tar_tmp = td_path / mname
                        tar_tmp.write_bytes(mbytes)
                        res = subprocess.run(
                            ["tar", "--zstd", "-xf", str(tar_tmp), "-C", str(td_path)],
                            timeout=60,
                            capture_output=True,
                        )
                        tar_tmp.unlink(missing_ok=True)
                        unpacked = res.returncode == 0
                else:
                    with tarfile.open(fileobj=io.BytesIO(mbytes), mode="r:*") as tf:
                        _safe_extract_tar_members(tf, td_path)
                        unpacked = True
        except Exception:
            unpacked = False

        if not unpacked:
            return 0

        for dirpath, _dirnames, filenames in os.walk(td_path):
            cur_dir = Path(dirpath)
            try:
                rel_dir = cur_dir.resolve().relative_to(td_resolved)
            except Exception:
                continue
            rel_str = rel_dir.as_posix()
            if not any(rel_str == p or rel_str.startswith(p + "/") for p in ("usr/lib", "lib", "usr/lib64", "lib64")):
                continue
            for fn in filenames:
                if ".so" not in fn or "/" in fn or "\\" in fn or fn in (".", ".."):
                    continue
                if any(fn.startswith(pref) for pref in _FORBIDDEN_PORTABLE_SO_PREFIXES):
                    continue
                if fn in existing_sys_libs:
                    continue
                src = cur_dir / fn
                dst = (target_resolved / rel_dir / fn)
                try:
                    dst.parent.resolve().relative_to(target_resolved)
                except Exception:
                    continue
                dst.parent.mkdir(parents=True, exist_ok=True)
                try:
                    if dst.exists() or dst.is_symlink():
                        dst.unlink()
                    if src.is_symlink():
                        link_target = os.readlink(src)
                        if link_target.startswith("/"):
                            if not _is_safe_archive_relpath(link_target.lstrip("/")):
                                continue
                            candidate_local = (target_resolved / link_target.lstrip("/")).resolve()
                            try:
                                candidate_local.relative_to(target_resolved)
                            except Exception:
                                continue
                            link_target = str(candidate_local)
                        else:
                            resolved_rel = (dst.parent / link_target).resolve()
                            try:
                                resolved_rel.relative_to(target_resolved)
                            except Exception:
                                continue
                        os.symlink(link_target, dst)
                    elif src.is_file():
                        shutil.copy2(src, dst)
                    else:
                        continue
                    extracted += 1
                except Exception:
                    continue
    return extracted

def _match_so_to_deb_packages(missing_sos: list[str], index: dict[str, dict[str, Any]]) -> list[str]:
    matched: list[str] = []
    seen: set[str] = set()
    pkg_names = list(index.keys())
    for so_name in missing_sos:
        base = so_name.split(".so", 1)[0].lower()
        so_ver = ""
        m_ver = re.search(r"\.so\.(\d+)", so_name)
        if m_ver:
            so_ver = m_ver.group(1)
        norm = base.replace("_", "-")
        cands = []
        if so_ver:
            cands.extend([f"{norm}{so_ver}", f"{norm}{so_ver}t64", f"{norm}-{so_ver}", f"{norm}-{so_ver}t64"])
        cands.extend([norm, f"{norm}t64"])
        hit = False
        for c in cands:
            if c in index and c not in seen and c not in _FORBIDDEN_PORTABLE_PKGS:
                seen.add(c)
                matched.append(c)
                hit = True
                break
        if not hit:
            for pname in pkg_names:
                if pname in _FORBIDDEN_PORTABLE_PKGS or pname in seen:
                    continue
                if pname.startswith(norm) and not any(x in pname for x in ("-dev", "-dbg", "-doc", "-bin", "-tools")):
                    seen.add(pname)
                    matched.append(pname)
                    break
    return matched

def _install_portable_linux_chromium_libs(exe_paths: list[str] | None = None) -> dict[str, Any]:
    out: dict[str, Any] = {
        "extracted": 0,
        "packages": 0,
        "missing_so": [],
        "abi_incompatible": [],
        "error_code": "",
        "error": "",
    }
    if not sys.platform.startswith("linux"):
        return out

    linux_env = _detect_linux_env()
    if not linux_env["supported_portable_debs"]:
        out["error_code"] = "ABI_INCOMPATIBLE" if linux_env["is_alpine"] else "MISSING_LIBS"
        out["error"] = linux_env["unsupported_reason"]
        logger.warning(f"{LP} Пропуск автозагрузки переносимых библиотек: {out['error']}")
        deps_now = _inspect_linux_binary_deps(exe_paths=exe_paths)
        out["missing_so"] = deps_now["missing_so"]
        out["abi_incompatible"] = deps_now["abi_incompatible"]
        return out

    deps_before = _inspect_linux_binary_deps(exe_paths=exe_paths)
    if deps_before["abi_incompatible"]:
        out["abi_incompatible"] = deps_before["abi_incompatible"]
        out["missing_so"] = deps_before["missing_so"]
        out["error_code"] = "ABI_INCOMPATIBLE"
        out["error"] = f"Несовместимость системной GLIBC/GLIBCXX: {'; '.join(deps_before['abi_incompatible'][:3])}"
        logger.error(f"{LP} {out['error']}")
        return out

    distro_id = linux_env["distro_family"]
    codename = linux_env["codename"]
    arch = linux_env["arch"]
    target_root = Path(_PLAYWRIGHT_LINUX_LIBS_DIR)
    target_root.mkdir(parents=True, exist_ok=True)
    logger.info(
        f"{LP} Загрузка переносимых Linux-библиотек для Chromium по HTTPS с проверкой SHA256 "
        f"({distro_id}/{codename}/{arch} -> {_PLAYWRIGHT_LINUX_LIBS_DIR})..."
    )
    print(f"{LP} Загрузка переносимых библиотек Chromium без root ({distro_id}/{codename}/{arch})...")

    session = requests.Session()
    session.headers.update({"User-Agent": "ERC-Plugin/1.0.3"})
    try:
        base_url, index, provides_map, idx_err = _fetch_deb_packages_index(session, distro_id, codename, arch)
        if not index:
            out["error_code"] = "NETWORK_ERROR"
            out["error"] = f"Не удалось загрузить проверенный индекс пакетов {distro_id}/{codename}/{arch}: {idx_err or 'сервер недоступен'}"
            logger.warning(f"{LP} {out['error']}")
            deps_now = _inspect_linux_binary_deps(exe_paths=exe_paths)
            out["missing_so"] = deps_now["missing_so"]
            out["abi_incompatible"] = deps_now["abi_incompatible"]
            return out

        existing_sys_libs = _scan_existing_linux_sys_libs()
        downloaded_pkgs: set[str] = set()
        total_extracted = 0

        def _resolve_and_install(seed_pkgs: list[str], max_pkgs: int = 130) -> int:
            nonlocal total_extracted
            queue: list[str] = []
            queued: set[str] = set()
            for sp in seed_pkgs:
                real = sp if sp in index else provides_map.get(sp, "")
                if real and real not in _FORBIDDEN_PORTABLE_PKGS and real not in downloaded_pkgs and real not in queued:
                    queued.add(real)
                    queue.append(real)

            selected: list[str] = []
            while queue and len(downloaded_pkgs) + len(selected) < max_pkgs:
                pkg = queue.pop(0)
                if pkg in downloaded_pkgs or pkg in _FORBIDDEN_PORTABLE_PKGS:
                    continue
                meta = index.get(pkg)
                if not meta:
                    continue
                selected.append(pkg)
                for dep in meta.get("depends") or []:
                    dep_real = dep if dep in index else provides_map.get(dep, "")
                    if not dep_real or dep_real in _FORBIDDEN_PORTABLE_PKGS or dep_real in downloaded_pkgs or dep_real in queued:
                        continue
                    if not dep_real.startswith("lib"):
                        continue
                    if any(x in dep_real for x in ("-dev", "-dbg", "-doc", "-perl", "-python")):
                        continue
                    queued.add(dep_real)
                    queue.append(dep_real)

            count_here = 0
            with tempfile.TemporaryDirectory(prefix="erc_debs_") as dl_dir:
                dl_path = Path(dl_dir)
                for pkg in selected:
                    meta = index.get(pkg)
                    if not meta:
                        continue
                    rel_fn = meta["filename"]
                    exp_sha = meta.get("sha256", "")
                    if not exp_sha:
                        continue
                    deb_url = f"{base_url}/{rel_fn}"
                    deb_file = dl_path / f"{pkg}.deb"
                    try:
                        ok_dl, dl_err = _download_file_with_retries(
                            session,
                            deb_url,
                            deb_file,
                            expected_sha256=exp_sha,
                            timeout=(15.0, 45.0),
                            retries=2,
                        )
                        if not ok_dl:
                            logger.debug(f"{LP} Пропуск пакета {pkg}: {dl_err}")
                            continue
                        ext_n = _extract_deb_libs(deb_file, target_root, existing_sys_libs)
                        count_here += ext_n
                        total_extracted += ext_n
                        downloaded_pkgs.add(pkg)
                    except Exception:
                        continue
                    finally:
                        try:
                            deb_file.unlink(missing_ok=True)
                        except Exception:
                            pass
            return count_here

        initial_missing = deps_before["missing_so"]
        seed_list = list(_CHROMIUM_PORTABLE_SEED_PACKAGES) + _match_so_to_deb_packages(initial_missing, index)
        _resolve_and_install(seed_list)

        deps_after = _inspect_linux_binary_deps(exe_paths=exe_paths)
        if deps_after["missing_so"] and not deps_after["abi_incompatible"]:
            extra_seeds = _match_so_to_deb_packages(deps_after["missing_so"], index)
            if extra_seeds:
                logger.info(f"{LP} Догружаем оставшиеся библиотеки ({len(deps_after['missing_so'])} шт.): {', '.join(deps_after['missing_so'][:8])}")
                _resolve_and_install(extra_seeds, max_pkgs=180)
                deps_after = _inspect_linux_binary_deps(exe_paths=exe_paths)

        out["extracted"] = total_extracted
        out["packages"] = len(downloaded_pkgs)
        out["missing_so"] = deps_after["missing_so"]
        out["abi_incompatible"] = deps_after["abi_incompatible"]
        if deps_after["abi_incompatible"]:
            out["error_code"] = "ABI_INCOMPATIBLE"
            out["error"] = f"Несовместимость GLIBC/GLIBCXX: {'; '.join(deps_after['abi_incompatible'][:3])}"
        logger.info(
            f"{LP} Переносимые Linux-библиотеки извлечены: {total_extracted} файлов "
            f"(проверено пакетов SHA256: {len(downloaded_pkgs)}, осталось не найденных .so: {len(out['missing_so'])})."
        )
        return out
    finally:
        session.close()

def _set_playwright_state(
    *,
    checked: bool | None = None,
    checking: bool | None = None,
    ready: bool | None = None,
    error: str | None = None,
    error_code: str | None = None,
    launcher: str | None = None,
    chromium_version: str | None = None,
    executable_path: str | None = None,
    verified_strategy: dict[str, Any] | None = None,
    clear_verified_strategy: bool = False,
    sandbox_disabled: bool | None = None,
    portable_libs: bool | None = None,
) -> None:
    with _playwright_state_lock:
        if checked is not None:
            _playwright_state["checked"] = checked
        if checking is not None:
            _playwright_state["checking"] = checking
        if ready is not None:
            _playwright_state["ready"] = ready
            if ready:
                _playwright_state["runtime_launch_failures"] = 0
        if error is not None:
            _playwright_state["error"] = error
        if error_code is not None:
            _playwright_state["error_code"] = error_code
        if launcher is not None:
            _playwright_state["launcher"] = launcher
        if chromium_version is not None:
            _playwright_state["chromium_version"] = chromium_version
        if executable_path is not None:
            _playwright_state["executable_path"] = executable_path
        if clear_verified_strategy:
            _playwright_state["verified_strategy"] = None
        elif verified_strategy is not None:
            _playwright_state["verified_strategy"] = dict(verified_strategy)
        if sandbox_disabled is not None:
            _playwright_state["sandbox_disabled"] = sandbox_disabled
        if portable_libs is not None:
            _playwright_state["portable_libs"] = portable_libs
        if checked:
            _playwright_state["checked_at"] = time.time()

def _get_verified_launch_strategy() -> dict[str, Any] | None:
    with _playwright_state_lock:
        st = _playwright_state.get("verified_strategy")
        return dict(st) if isinstance(st, dict) else None

def _is_playwright_ready() -> tuple[bool, str]:
    with _playwright_state_lock:
        checked = bool(_playwright_state.get("checked"))
        checking = bool(_playwright_state.get("checking"))
        ready = bool(_playwright_state.get("ready"))
        err = str(_playwright_state.get("error") or "").strip()
    if checked and ready:
        return True, ""
    if checking:
        return False, "Идёт проверка/установка браузера Chromium, подождите 1–2 минуты."
    if checked and not ready:
        return False, err or "Браузер Chromium (Playwright) не установлен или не запускается."
    return False, "Проверка браузера Chromium (Playwright) ещё не завершена."

def _get_playwright_status_summary() -> tuple[bool, str]:
    with _playwright_state_lock:
        checked = bool(_playwright_state.get("checked"))
        checking = bool(_playwright_state.get("checking"))
        ready = bool(_playwright_state.get("ready"))
        err = str(_playwright_state.get("error") or "").strip()
        launcher = str(_playwright_state.get("launcher") or "").strip()
        cr_ver = str(_playwright_state.get("chromium_version") or "").strip()
    if checked and ready:
        suffix = f" ({cr_ver})" if cr_ver else ""
        return True, f"{launcher or 'chromium'}{suffix}"
    if checking:
        return False, "идёт проверка / установка..."
    if checked and not ready:
        return False, err or "не установлен или не запускается"
    return False, "проверка ещё не завершена"

def _playwright_status_banner() -> str:
    ok, info = _get_playwright_status_summary()
    if ok:
        return ""
    with _playwright_state_lock:
        checking = bool(_playwright_state.get("checking"))
    if checking:
        return "\n⏳ <b>Chromium (Playwright):</b> <i>идёт проверка / установка...</i>\n"
    safe_info = html.escape(info[:200])
    return (
        "\n⛔ <b>Chromium (Playwright) не установлен или не запускается!</b>\n"
        f"<i>Причина: {safe_info}</i>\n"
        "<i>Запуск плагина и включение лотов заблокированы.</i>\n"
    )

def _install_playwright_package() -> tuple[bool, str]:
    try:
        import playwright.sync_api
        return True, ""
    except Exception:
        pass
    last_err = ""
    for extra_args in (
        ["--break-system-packages"],
        [],
        ["--user", "--break-system-packages"],
        ["--user"],
    ):
        try:
            res = subprocess.run(
                [sys.executable, "-m", "pip", "install", _PLAYWRIGHT_PIP_SPEC, "--quiet", "--no-warn-script-location", *extra_args],
                timeout=240,
                capture_output=True,
                text=True,
                encoding="utf-8",
                errors="replace",
            )
            if res.returncode == 0:
                import importlib
                import site
                try:
                    user_site = site.getusersitepackages()
                    if user_site and user_site not in sys.path and os.path.isdir(user_site):
                        sys.path.append(user_site)
                except Exception:
                    pass
                importlib.invalidate_caches()
                try:
                    import playwright.sync_api
                    return True, ""
                except Exception as e_imp:
                    last_err = _clean_playwright_error(e_imp)
            else:
                last_err = _clean_playwright_error((res.stderr or "") + "\n" + (res.stdout or ""))
        except Exception as e_pip:
            last_err = _clean_playwright_error(e_pip)
    return False, f"Библиотека playwright не установлена ({last_err or 'pip install playwright не удался'})"

def _read_linux_boot_id() -> str:
    if not sys.platform.startswith("linux"):
        return ""
    try:
        p = Path("/proc/sys/kernel/random/boot_id")
        if p.is_file():
            return p.read_text(encoding="utf-8", errors="ignore").strip()
    except Exception:
        pass
    return ""

def _read_probe_guard() -> dict[str, Any]:
    if not os.path.exists(_PLAYWRIGHT_PROBE_GUARD_FILE):
        return {}
    try:
        with open(_PLAYWRIGHT_PROBE_GUARD_FILE, "r", encoding="utf-8") as fg:
            data = json.load(fg)
            return data if isinstance(data, dict) else {}
    except Exception:
        return {}

def _write_probe_guard(
    stage: str,
    crashes: int = 1,
    blocked: bool = False,
    oom_confirmed: bool = False,
) -> None:
    try:
        os.makedirs(STORAGE_DIR, exist_ok=True)
        mem = _detect_memory_info()
        payload = {
            "in_progress": not blocked,
            "blocked": blocked,
            "stage": stage,
            "crashes": int(crashes),
            "oom_kills_before": int(mem.get("cgroup_oom_kills") or 0),
            "oom_confirmed": bool(oom_confirmed),
            "boot_id": _read_linux_boot_id(),
            "pid": os.getpid(),
            "ts": time.time(),
        }
        with open(_PLAYWRIGHT_PROBE_GUARD_FILE, "w", encoding="utf-8") as fg:
            json.dump(payload, fg, indent=2)
            fg.flush()
            try:
                os.fsync(fg.fileno())
            except Exception:
                pass
    except Exception:
        pass

def _clear_probe_guard() -> None:
    try:
        if os.path.exists(_PLAYWRIGHT_PROBE_GUARD_FILE):
            os.remove(_PLAYWRIGHT_PROBE_GUARD_FILE)
    except Exception:
        pass

def _is_oom_error(err: str) -> bool:
    low = str(err or "").lower()
    return any(
        tok in low
        for tok in (
            "out of memory",
            "cgroup oom",
            "подтверждён oom",
            "недостаточно озу",
            "нехватка озу",
            "out_of_memory",
        )
    )

def _classify_playwright_failure(
    err_text: str,
    *,
    returncode: int = 0,
    missing_so: list[str] | None = None,
    abi_incompat: list[str] | None = None,
    oom_confirmed: bool = False,
    is_alpine: bool = False,
) -> str:
    low = str(err_text or "").lower().replace("\u2019", "'")
    if oom_confirmed or _is_oom_error(low):
        return "OUT_OF_MEMORY"
    if abi_incompat or is_alpine or "glibc_" in low or "glibcxx_" in low or "musl" in low:
        return "ABI_INCOMPATIBLE"
    if missing_so or "error while loading shared libraries" in low or "cannot open shared object" in low or "missing dependencies" in low:
        return "MISSING_LIBS"
    if "no module named 'playwright'" in low or "библиотека playwright не установлена" in low:
        return "MISSING_PACKAGE"
    if ("executable" in low and "exist" in low) or "playwright install" in low or "не найден рабочий браузер" in low:
        return "MISSING_BROWSER"
    if "protocol error" in low or "version mismatch" in low or "несовместим" in low:
        return "VERSION_MISMATCH"
    if "permission denied" in low or "eacces" in low or "read-only file system" in low:
        return "PERMISSION_DENIED"
    if any(k in low for k in ("err_proxy", "err_tunnel", "socks", "proxy")):
        return "PROXY_ERROR"
    if any(k in low for k in ("timed out", "connectionerror", "dns", "name or service not known", "ssl", "http 5")):
        return "NETWORK_ERROR"
    if returncode in (-9, 137):
        mem = _detect_memory_info()
        if int(mem.get("effective_available_mb") or 9999) < 350 or int(mem.get("effective_limit_mb") or 9999) <= 600:
            return "OUT_OF_MEMORY"
    return "LAUNCH_FAILED"

def _collect_environment_diagnostics(extra: Mapping[str, Any] | None = None) -> dict[str, Any]:
    mem = _detect_memory_info()
    pw_ver = _get_playwright_version_str()
    expected = _get_playwright_expected_browsers()
    linux_env = _detect_linux_env() if sys.platform.startswith("linux") else {}
    with _playwright_state_lock:
        st_launcher = str(_playwright_state.get("launcher") or "")
        st_cr_ver = str(_playwright_state.get("chromium_version") or "")
        st_exe = str(_playwright_state.get("executable_path") or "")
        st_err_code = str(_playwright_state.get("error_code") or "")
    diag: dict[str, Any] = {
        "os": linux_env.get("pretty_name") if linux_env else f"{platform.system()} {platform.release()}",
        "arch": linux_env.get("arch") if linux_env else platform.machine(),
        "libc": f"{linux_env.get('libc', '')} {linux_env.get('libc_version', '')}".strip() if linux_env else "",
        "container": bool(mem.get("is_container")),
        "cgroup_v": int(mem.get("cgroup_version") or 0),
        "ram_avail_mb": int(mem.get("effective_available_mb") or 0),
        "ram_limit_mb": int(mem.get("effective_limit_mb") or 0),
        "ram_host_mb": int(mem.get("host_total_mb") or 0),
        "cgroup_oom_kills": int(mem.get("cgroup_oom_kills") or 0),
        "is_root": bool(hasattr(os, "geteuid") and os.geteuid() == 0),
        "adaptive_workers": _effective_max_workers(None, mem_info=mem),
        "playwright_ver": pw_ver or "none",
        "expected_rev": (expected.get("chromium-headless-shell") or expected.get("chromium") or {}).get("revision", ""),
        "launcher": st_launcher,
        "chromium_ver": st_cr_ver,
        "browser_path": st_exe,
        "portable_lib_dirs": len(_collect_portable_linux_lib_dirs()),
        "error_code": st_err_code,
    }
    if extra:
        for k, v in extra.items():
            diag[k] = v
    return diag

def _log_environment_diagnostics(level: int = logging.INFO, extra: Mapping[str, Any] | None = None) -> dict[str, Any]:
    diag = _collect_environment_diagnostics(extra=extra)
    parts = [
        f"os={diag['os']}",
        f"arch={diag['arch']}",
        f"container={diag['container']}(cgv{diag['cgroup_v']})",
        f"ram={diag['ram_avail_mb']}/{diag['ram_limit_mb']}MB(host={diag['ram_host_mb']}MB)",
        f"oom_kills={diag['cgroup_oom_kills']}",
        f"root={diag['is_root']}",
        f"workers_cap={diag['adaptive_workers']}",
        f"pw={diag['playwright_ver']}(rev={diag['expected_rev'] or '?'})",
    ]
    if diag.get("libc"):
        parts.append(f"libc={diag['libc']}")
    if diag.get("launcher"):
        parts.append(f"launcher={diag['launcher']}")
    if diag.get("chromium_ver"):
        parts.append(f"chromium={diag['chromium_ver']}")
    if diag.get("browser_path"):
        parts.append(f"exe={diag['browser_path']}")
    if diag.get("portable_lib_dirs"):
        parts.append(f"portable_libs={diag['portable_lib_dirs']}")
    if diag.get("error_code"):
        parts.append(f"err_code={diag['error_code']}")
    logger.log(level, f"{LP} diag: " + " | ".join(parts))
    return diag

def _build_launch_candidates(verified_strategy: Mapping[str, Any] | None = None) -> list[dict[str, Any]]:
    candidates: list[dict[str, Any]] = []
    seen_keys: set[str] = set()

    def _add(item: dict[str, Any]) -> None:
        key = f"{item.get('kind')}:{item.get('channel') or ''}:{item.get('executable_path') or ''}"
        if key not in seen_keys:
            seen_keys.add(key)
            candidates.append(item)

    expected = _get_playwright_expected_browsers()
    mem = _detect_memory_info()
    eff_limit = int(mem.get("effective_limit_mb") or 0)
    eff_avail = int(mem.get("effective_available_mb") or 0)
    prefer_full_for_cf = (eff_limit == 0 or eff_limit > 900) and (eff_avail == 0 or eff_avail > 500)
    entries = _find_playwright_chromium_entries(prefer_headless=(not prefer_full_for_cf))
    has_matched_hs = any(e["kind"] == "headless_shell" and e["matches_expected"] for e in entries)
    has_matched_full = any(e["kind"] == "chromium" and e["matches_expected"] for e in entries)

    if isinstance(verified_strategy, Mapping) and verified_strategy.get("kind"):
        v_kind = str(verified_strategy.get("kind"))
        v_exe = str(verified_strategy.get("executable_path") or "")
        skip_stale_hs = bool(prefer_full_for_cf and v_kind == "bundled_headless_shell" and (has_matched_full or "chromium" in expected))
        if not skip_stale_hs and (not v_exe or _is_usable_executable(Path(v_exe))):
            _add(
                {
                    "label": str(verified_strategy.get("label") or v_kind),
                    "kind": v_kind,
                    "channel": str(verified_strategy.get("channel") or ""),
                    "executable_path": v_exe,
                }
            )

    if prefer_full_for_cf:
        if has_matched_full or "chromium" in expected or not expected:
            _add({"label": "channel=chromium", "kind": "channel", "channel": "chromium", "executable_path": ""})
        if "chromium-headless-shell" in expected or has_matched_hs or not expected:
            _add({"label": "bundled_headless_shell", "kind": "bundled_headless_shell", "channel": "", "executable_path": ""})
    else:
        if "chromium-headless-shell" in expected or has_matched_hs or not expected:
            _add({"label": "bundled_headless_shell", "kind": "bundled_headless_shell", "channel": "", "executable_path": ""})
        if has_matched_full or "chromium" in expected or not expected:
            _add({"label": "channel=chromium", "kind": "channel", "channel": "chromium", "executable_path": ""})

    for ent in entries:
        if ent["matches_expected"]:
            _add(
                {
                    "label": f"cache:{ent['kind']}-{ent['revision']}",
                    "kind": "executable",
                    "channel": "",
                    "executable_path": ent["path"],
                }
            )
            if len(candidates) >= 4:
                break

    sys_exe = _find_system_chromium_executable()
    if sys_exe:
        _add({"label": f"system:{os.path.basename(sys_exe)}", "kind": "executable", "channel": "", "executable_path": sys_exe})

    if len(candidates) < 4:
        for ent in entries:
            if not ent["matches_expected"]:
                _add(
                    {
                        "label": f"cache_fallback:{ent['kind']}-{ent['revision']}",
                        "kind": "executable",
                        "channel": "",
                        "executable_path": ent["path"],
                    }
                )
                break

    return candidates[:4]

def _probe_chromium_launch(
    candidates: list[dict[str, Any]] | None = None,
    force_no_sandbox: bool = False,
) -> dict[str, Any]:
    try:
        import playwright.sync_api
    except Exception as e:
        return {
            "ok": False,
            "label": "",
            "strategy": None,
            "chromium_version": "",
            "executable_path": "",
            "sandbox_disabled": False,
            "error_code": "MISSING_PACKAGE",
            "error": f"Библиотека playwright не установлена: {_clean_playwright_error(e)}",
            "returncode": 0,
            "oom_confirmed": False,
        }

    _configure_playwright_env()
    mem_before = _detect_memory_info()
    oom_before = int(mem_before.get("cgroup_oom_kills") or 0)
    eff_limit = int(mem_before.get("effective_limit_mb") or 0)
    per_attempt_sec = 20 if (0 < eff_limit <= 1536) else 15
    cand_list = list(candidates) if candidates is not None else _build_launch_candidates(_get_verified_launch_strategy())
    if not cand_list:
        cand_list = [{"label": "bundled_headless_shell", "kind": "bundled_headless_shell", "channel": "", "executable_path": ""}]

    launch_args = _build_chromium_launch_args(force_no_sandbox=force_no_sandbox)
    sandbox_disabled = "--no-sandbox" in launch_args
    outer_timeout = min(110, len(cand_list) * per_attempt_sec + 20)

    probe_cfg = {
        "args": launch_args,
        "timeout_ms": per_attempt_sec * 1000,
        "candidates": cand_list,
    }
    probe_script = (
        "import json, sys\n"
        "from playwright.sync_api import sync_playwright\n"
        "cfg = json.loads(sys.argv[1])\n"
        "base = {'headless': True, 'args': cfg['args'], 'timeout': cfg['timeout_ms']}\n"
        "last_err = ''\n"
        "try:\n"
        "    with sync_playwright() as p:\n"
        "        for cand in cfg['candidates']:\n"
        "            kw = dict(base)\n"
        "            if cand.get('channel'):\n"
        "                kw['channel'] = cand['channel']\n"
        "            if cand.get('executable_path'):\n"
        "                kw['executable_path'] = cand['executable_path']\n"
        "            b = None\n"
        "            ctx = None\n"
        "            pg = None\n"
        "            try:\n"
        "                b = p.chromium.launch(**kw)\n"
        "                cr_ver = str(getattr(b, 'version', '') or '')\n"
        "                ctx = b.new_context(viewport={'width': 1280, 'height': 800}, locale='en-US')\n"
        "                pg = ctx.new_page()\n"
        "                pg.set_default_timeout(cfg['timeout_ms'])\n"
        "                pg.set_content('<!doctype html><html><body><div id=\"ok\">erc</div></body></html>')\n"
        "                js_res = pg.evaluate('() => ({ sum: 2 + 2, text: document.getElementById(\"ok\")?.textContent || \"\" })')\n"
        "                if not isinstance(js_res, dict) or js_res.get('sum') != 4 or js_res.get('text') != 'erc':\n"
        "                    raise RuntimeError('JS verification failed')\n"
        "                pg.close()\n"
        "                pg = None\n"
        "                ctx.close()\n"
        "                ctx = None\n"
        "                b.close()\n"
        "                b = None\n"
        "                exe_path = cand.get('executable_path') or str(getattr(p.chromium, 'executable_path', '') or '')\n"
        "                print('ERC_PROBE_OK:' + json.dumps({\n"
        "                    'ok': True,\n"
        "                    'label': cand.get('label') or 'chromium',\n"
        "                    'strategy': cand,\n"
        "                    'chromium_version': cr_ver,\n"
        "                    'executable_path': exe_path,\n"
        "                }))\n"
        "                sys.exit(0)\n"
        "            except Exception as e:\n"
        "                last_err = str(e)\n"
        "                for obj in (pg, ctx, b):\n"
        "                    if obj is not None:\n"
        "                        try:\n"
        "                            obj.close()\n"
        "                        except Exception:\n"
        "                            pass\n"
        "except Exception as e_out:\n"
        "    last_err = str(e_out)\n"
        "print('ERC_PROBE_FAIL:' + json.dumps({'ok': False, 'error': last_err[:2000]}))\n"
        "sys.exit(2)\n"
    )

    env = _get_chromium_launch_env()
    popen_kw: dict[str, Any] = {
        "env": env,
        "stdout": subprocess.PIPE,
        "stderr": subprocess.PIPE,
        "text": True,
        "encoding": "utf-8",
        "errors": "replace",
    }
    if not sys.platform.startswith("win"):
        popen_kw["start_new_session"] = True

    proc = None
    try:
        proc = subprocess.Popen([sys.executable, "-c", probe_script, json.dumps(probe_cfg)], **popen_kw)
        stdout_txt, stderr_txt = proc.communicate(timeout=outer_timeout)
        rc = int(proc.returncode or 0)
    except subprocess.TimeoutExpired:
        if proc is not None:
            try:
                if not sys.platform.startswith("win"):
                    os.killpg(proc.pid, signal.SIGKILL)
                else:
                    proc.kill()
            except Exception:
                try:
                    proc.kill()
                except Exception:
                    pass
            try:
                proc.communicate(timeout=5)
            except Exception:
                pass
        return {
            "ok": False,
            "label": "",
            "strategy": None,
            "chromium_version": "",
            "executable_path": "",
            "sandbox_disabled": sandbox_disabled,
            "error_code": "LAUNCH_FAILED",
            "error": f"Таймаут функциональной проверки Chromium ({outer_timeout} сек).",
            "returncode": -1,
            "oom_confirmed": False,
        }
    except Exception as e_sub:
        return {
            "ok": False,
            "label": "",
            "strategy": None,
            "chromium_version": "",
            "executable_path": "",
            "sandbox_disabled": sandbox_disabled,
            "error_code": "LAUNCH_FAILED",
            "error": _clean_playwright_error(e_sub),
            "returncode": -1,
            "oom_confirmed": False,
        }

    mem_after = _detect_memory_info()
    oom_after = int(mem_after.get("cgroup_oom_kills") or 0)
    oom_confirmed = oom_after > oom_before

    for line in reversed((stdout_txt or "").splitlines()):
        s = line.strip()
        if s.startswith("ERC_PROBE_OK:"):
            try:
                data = json.loads(s[len("ERC_PROBE_OK:"):])
                return {
                    "ok": True,
                    "label": str(data.get("label") or "chromium"),
                    "strategy": data.get("strategy"),
                    "chromium_version": str(data.get("chromium_version") or ""),
                    "executable_path": str(data.get("executable_path") or ""),
                    "sandbox_disabled": sandbox_disabled,
                    "error_code": "",
                    "error": "",
                    "returncode": 0,
                    "oom_confirmed": False,
                }
            except Exception:
                return {
                    "ok": True,
                    "label": "chromium",
                    "strategy": cand_list[0],
                    "chromium_version": "",
                    "executable_path": "",
                    "sandbox_disabled": sandbox_disabled,
                    "error_code": "",
                    "error": "",
                    "returncode": 0,
                    "oom_confirmed": False,
                }
        if s.startswith("ERC_PROBE_FAIL:"):
            try:
                data = json.loads(s[len("ERC_PROBE_FAIL:"):])
                err_clean = _clean_playwright_error(data.get("error") or stderr_txt)
            except Exception:
                err_clean = _clean_playwright_error(stderr_txt or s)
            if not sandbox_disabled and sys.platform.startswith("linux") and any(
                tok in err_clean.lower() for tok in ("sandbox", "suid", "user namespaces", "setuid", "zygote")
            ):
                return _probe_chromium_launch(candidates=cand_list, force_no_sandbox=True)
            err_code = _classify_playwright_failure(err_clean, returncode=rc, oom_confirmed=oom_confirmed)
            return {
                "ok": False,
                "label": "",
                "strategy": None,
                "chromium_version": "",
                "executable_path": "",
                "sandbox_disabled": sandbox_disabled,
                "error_code": err_code,
                "error": err_clean,
                "returncode": rc,
                "oom_confirmed": oom_confirmed,
            }

    if oom_confirmed:
        err_msg = (
            f"Подтверждён cgroup OOM-kill при запуске Chromium (oom_kills={oom_after}, "
            f"доступно {mem_before.get('effective_available_mb', 0)}/{mem_before.get('effective_limit_mb', 0)} МБ)."
        )
        return {
            "ok": False,
            "label": "",
            "strategy": None,
            "chromium_version": "",
            "executable_path": "",
            "sandbox_disabled": sandbox_disabled,
            "error_code": "OUT_OF_MEMORY",
            "error": err_msg,
            "returncode": rc,
            "oom_confirmed": True,
        }

    if rc in (-9, 137):
        err_code = _classify_playwright_failure(f"killed (code {rc})", returncode=rc, oom_confirmed=False)
        err_msg = (
            f"Дочерний процесс проверки Chromium был прерван сигналом SIGKILL (код {rc}). "
            f"Доступно RAM: {mem_before.get('effective_available_mb', 0)}/{mem_before.get('effective_limit_mb', 0)} МБ."
        )
        return {
            "ok": False,
            "label": "",
            "strategy": None,
            "chromium_version": "",
            "executable_path": "",
            "sandbox_disabled": sandbox_disabled,
            "error_code": err_code,
            "error": err_msg,
            "returncode": rc,
            "oom_confirmed": False,
        }

    combined = ((stderr_txt or "") + "\n" + (stdout_txt or "")).strip()
    err_clean = _clean_playwright_error(combined or f"Проверка Chromium завершилась с кодом {rc}")
    err_code = _classify_playwright_failure(err_clean, returncode=rc, oom_confirmed=oom_confirmed)
    return {
        "ok": False,
        "label": "",
        "strategy": None,
        "chromium_version": "",
        "executable_path": "",
        "sandbox_disabled": sandbox_disabled,
        "error_code": err_code,
        "error": err_clean,
        "returncode": rc,
        "oom_confirmed": oom_confirmed,
    }

def _ensure_playwright_ready(force: bool = False) -> bool:
    with _playwright_setup_lock:
        _set_playwright_state(checking=True)
        try:
            now_ts = time.time()
            mem_info = _detect_memory_info()
            guard = _read_probe_guard()
            prior_crashes = 0
            if force:
                _clear_probe_guard()
                guard = {}
                with _playwright_state_lock:
                    _playwright_state["reinstall_attempts"] = 0
            elif guard:
                guard_ts = float(guard.get("ts") or 0.0)
                guard_age = max(0.0, now_ts - guard_ts)
                cur_boot = _read_linux_boot_id()
                prev_boot = str(guard.get("boot_id") or "")
                boot_changed = bool(cur_boot and prev_boot and cur_boot != prev_boot)
                cur_oom = int(mem_info.get("cgroup_oom_kills") or 0)
                prev_oom = int(guard.get("oom_kills_before") or 0)
                real_oom_happened = (cur_oom > prev_oom) or bool(guard.get("oom_confirmed"))

                if boot_changed or guard_age > 1800.0:
                    logger.info(
                        f"{LP} Обнаружен незакрытый файл проверки после штатной перезагрузки/таймаута "
                        f"(boot_changed={boot_changed}, age={int(guard_age)}с) — сбрасываем guard и продолжаем проверку."
                    )
                    _clear_probe_guard()
                    guard = {}
                elif guard.get("in_progress") or guard.get("blocked"):
                    prior_crashes = int(guard.get("crashes") or 1)
                    stage = str(guard.get("stage") or "probe")
                    if prior_crashes >= 2 or (real_oom_happened and guard_age < 600.0):
                        _write_probe_guard(stage=stage, crashes=prior_crashes, blocked=True, oom_confirmed=real_oom_happened)
                        err_code = "OUT_OF_MEMORY" if real_oom_happened else "LAUNCH_FAILED"
                        crash_msg = (
                            f"Обнаружен циклический аварийный перезапуск при проверке Chromium "
                            f"({'подтверждён cgroup OOM' if real_oom_happened else 'аварийное завершение процесса'}, "
                            f"stage={stage}, повторов={prior_crashes}, RAM={mem_info.get('effective_available_mb', 0)}/{mem_info.get('effective_limit_mb', 0)} МБ). "
                            "Автопроверка приостановлена на 30 минут, чтобы не перезагружать бота. "
                            "Вы можете запустить проверку вручную в «Обслуживание»."
                        )
                        logger.error(f"{LP} {crash_msg}")
                        _set_playwright_state(checked=True, checking=False, ready=False, error=crash_msg, error_code=err_code, launcher="", clear_verified_strategy=True)
                        _log_environment_diagnostics(logging.ERROR)
                        return False
                    logger.warning(
                        f"{LP} Предыдущая проверка Chromium не завершилась (stage={stage}, age={int(guard_age)}с). "
                        "Выполняем одну контролируемую повторную проверку."
                    )

            pkg_ok, pkg_err = _install_playwright_package()
            if not pkg_ok:
                logger.error(f"{LP} {pkg_err}")
                _set_playwright_state(checked=True, checking=False, ready=False, error=pkg_err, error_code="MISSING_PACKAGE", launcher="", clear_verified_strategy=True)
                _log_environment_diagnostics(logging.ERROR)
                return False

            is_linux = sys.platform.startswith("linux")
            linux_env = _detect_linux_env() if is_linux else {}
            pw_ver = _get_playwright_version_str()
            expected_browsers = _get_playwright_expected_browsers()
            expected_rev = (expected_browsers.get("chromium-headless-shell") or expected_browsers.get("chromium") or {}).get("revision", "")

            marker_data: dict[str, Any] = {}
            if os.path.exists(_PLAYWRIGHT_READY_MARKER):
                try:
                    with open(_PLAYWRIGHT_READY_MARKER, "r", encoding="utf-8") as fm:
                        parsed = json.load(fm)
                        if isinstance(parsed, dict):
                            marker_data = parsed
                except Exception:
                    marker_data = {}

            marker_matches = bool(
                marker_data
                and bool(marker_data.get("launch_verified"))
                and (not pw_ver or marker_data.get("playwright_version") == pw_ver)
                and (not expected_rev or not marker_data.get("expected_revision") or marker_data.get("expected_revision") == expected_rev)
            )
            saved_strategy = marker_data.get("verified_strategy") if (marker_matches and isinstance(marker_data.get("verified_strategy"), dict)) else None
            if saved_strategy:
                _set_playwright_state(verified_strategy=saved_strategy)

            entries = _find_playwright_chromium_entries(prefer_headless=True)
            has_matched_binary = any(e["matches_expected"] for e in entries) or (not expected_rev and bool(entries))
            has_any_binary = bool(entries) or bool(_find_system_chromium_executable())
            version_mismatch_detected = bool(expected_rev and entries and not has_matched_binary)

            with _playwright_state_lock:
                already_verified = bool(_playwright_state.get("checked") and _playwright_state.get("ready"))
                reinstall_attempts = int(_playwright_state.get("reinstall_attempts") or 0)
                last_reinstall_ts = float(_playwright_state.get("last_reinstall_ts") or 0.0)

            def _save_ready_marker(probe_res: dict[str, Any], deps_flag: bool, portable_flag: bool) -> None:
                try:
                    os.makedirs(STORAGE_DIR, exist_ok=True)
                    with open(_PLAYWRIGHT_READY_MARKER, "w", encoding="utf-8") as f_m:
                        json.dump(
                            {
                                "platform": sys.platform,
                                "playwright_version": pw_ver,
                                "expected_revision": expected_rev,
                                "headless_shell_checked": True,
                                "launch_verified": True,
                                "launcher": probe_res.get("label") or "chromium",
                                "chromium_version": probe_res.get("chromium_version") or "",
                                "executable_path": probe_res.get("executable_path") or "",
                                "verified_strategy": probe_res.get("strategy"),
                                "sandbox_disabled": bool(probe_res.get("sandbox_disabled")),
                                "portable_libs": portable_flag,
                                "installed_at": time.strftime("%Y-%m-%d %H:%M:%S"),
                                "deps_ok": deps_flag,
                            },
                            f_m,
                            indent=2,
                        )
                except Exception:
                    pass

            def _commit_probe_success(probe_res: dict[str, Any], portable_flag: bool) -> bool:
                _save_ready_marker(probe_res, True, portable_flag)
                _set_playwright_state(
                    checked=True,
                    checking=False,
                    ready=True,
                    error="",
                    error_code="",
                    launcher=probe_res.get("label") or "chromium",
                    chromium_version=probe_res.get("chromium_version") or "",
                    executable_path=probe_res.get("executable_path") or "",
                    verified_strategy=probe_res.get("strategy"),
                    sandbox_disabled=bool(probe_res.get("sandbox_disabled")),
                    portable_libs=portable_flag,
                )
                _log_environment_diagnostics(logging.INFO)
                logger.info(
                    f"{LP} Функциональная проверка Chromium пройдена "
                    f"({probe_res.get('label')}, v{probe_res.get('chromium_version') or '?'}"
                    f"{', portable_libs' if portable_flag else ''}). Плагин готов к работе."
                )
                return True

            def _guarded_probe(stage: str, cand_list: list[dict[str, Any]] | None = None) -> dict[str, Any]:
                _write_probe_guard(stage=stage, crashes=prior_crashes + 1, blocked=False)
                try:
                    return _probe_chromium_launch(candidates=cand_list)
                finally:
                    _clear_probe_guard()

            if not force and has_any_binary and already_verified and marker_matches:
                _set_playwright_state(checking=False)
                return True

            deps_initial = _inspect_linux_binary_deps() if (is_linux and has_any_binary) else {"missing_so": [], "abi_incompatible": []}
            if not force and has_any_binary and not deps_initial["missing_so"] and not deps_initial["abi_incompatible"] and not version_mismatch_detected:
                probe_res = _guarded_probe("startup_probe", _build_launch_candidates(saved_strategy))
                if probe_res["ok"]:
                    used_portable = bool(is_linux and _collect_portable_linux_lib_dirs())
                    return _commit_probe_success(probe_res, used_portable)
                if probe_res["error_code"] == "OUT_OF_MEMORY":
                    logger.error(f"{LP} Браузер Chromium (Playwright) не готов ({probe_res['error_code']}): {probe_res['error']}")
                    _set_playwright_state(
                        checked=True,
                        checking=False,
                        ready=False,
                        error=probe_res["error"],
                        error_code=probe_res["error_code"],
                        launcher="",
                        clear_verified_strategy=True,
                    )
                    _log_environment_diagnostics(logging.ERROR)
                    return False
                logger.warning(f"{LP} Стартовая проверка Chromium не пройдена ({probe_res['error_code']}: {probe_res['error']}).")

            os.makedirs(STORAGE_DIR, exist_ok=True)
            can_auto_reinstall = force or (reinstall_attempts < _MAX_AUTO_REINSTALL_ATTEMPTS and (now_ts - last_reinstall_ts >= _AUTO_REINSTALL_COOLDOWN_SEC or last_reinstall_ts == 0.0))
            need_install = force or (not has_matched_binary and not (is_linux and linux_env.get("is_alpine") and bool(_find_system_chromium_executable())))
            binary_ok = has_matched_binary or (bool(_find_system_chromium_executable()) and is_linux and linux_env.get("is_alpine"))
            deps_ok = (not is_linux) or (bool(marker_data.get("deps_ok")) and not force and not deps_initial["missing_so"] and not deps_initial["abi_incompatible"])
            last_install_err = ""

            def _run_pw_install(extra_env: dict[str, str] | None = None) -> bool:
                nonlocal last_install_err
                env = os.environ.copy()
                if extra_env:
                    env.update(extra_env)
                if is_linux and not _dir_is_writable(Path.home() / ".cache"):
                    local_cache = os.path.join(STORAGE_DIR, ".cache")
                    try:
                        os.makedirs(local_cache, exist_ok=True)
                        env["XDG_CACHE_HOME"] = local_cache
                    except Exception:
                        pass
                target_sets: list[list[str]] = []
                eff_lim_inst = int(mem_info.get("effective_limit_mb") or 0)
                if "chromium-headless-shell" in expected_browsers or not expected_browsers:
                    if 0 < eff_lim_inst <= 900:
                        target_sets.append(["chromium-headless-shell"])
                        target_sets.append(["chromium", "chromium-headless-shell"])
                    else:
                        target_sets.append(["chromium", "chromium-headless-shell"])
                        target_sets.append(["chromium-headless-shell"])
                target_sets.append(["chromium"])
                for targets in target_sets:
                    try:
                        res = subprocess.run(
                            [sys.executable, "-m", "playwright", "install", *targets],
                            timeout=420,
                            env=env,
                            capture_output=True,
                            text=True,
                            encoding="utf-8",
                            errors="replace",
                        )
                        if res.returncode == 0:
                            return True
                        detail = ((res.stderr or "") + "\n" + (res.stdout or "")).strip()
                        detail_short = " | ".join(line.strip() for line in detail.splitlines() if line.strip())[-300:]
                        last_install_err = f"playwright install ({res.returncode}): {detail_short or 'без вывода'}"
                        logger.warning(
                            f"{LP} playwright install {' '.join(targets)} завершился с кодом {res.returncode}: {detail_short or 'без вывода'}"
                        )
                    except Exception as inst_err:
                        last_install_err = f"playwright install: {_clean_playwright_error(inst_err)}"
                        logger.warning(f"{LP} playwright install {' '.join(targets)} завершился с ошибкой: {inst_err}")
                return False

            if need_install and can_auto_reinstall:
                if is_linux and linux_env.get("is_alpine"):
                    logger.warning(f"{LP} {linux_env.get('unsupported_reason')}")
                else:
                    with _playwright_state_lock:
                        _playwright_state["reinstall_attempts"] = int(_playwright_state.get("reinstall_attempts") or 0) + 1
                        _playwright_state["last_reinstall_ts"] = time.time()
                    _configure_playwright_env()
                    print(f"{LP} Установка браузера Chromium для Playwright (первый запуск, займёт 1-2 мин)...")
                    logger.info(f"{LP} Автоустановка Playwright Chromium (PLAYWRIGHT_BROWSERS_PATH={os.environ.get('PLAYWRIGHT_BROWSERS_PATH', 'default')})...")
                    if _run_pw_install():
                        binary_ok = True
                        print(f"{LP} Браузер Chromium для Playwright успешно установлен.")
                        logger.info(f"{LP} Браузер Chromium для Playwright успешно установлен.")
                    else:
                        try:
                            os.makedirs(_PLAYWRIGHT_LOCAL_BROWSERS_DIR, exist_ok=True)
                            logger.warning(f"{LP} Пробуем установить Chromium в локальную папку плагина: {_PLAYWRIGHT_LOCAL_BROWSERS_DIR}")
                            if _run_pw_install({"PLAYWRIGHT_BROWSERS_PATH": _PLAYWRIGHT_LOCAL_BROWSERS_DIR}):
                                os.environ["PLAYWRIGHT_BROWSERS_PATH"] = _PLAYWRIGHT_LOCAL_BROWSERS_DIR
                                binary_ok = True
                                logger.info(f"{LP} Chromium успешно установлен в {_PLAYWRIGHT_LOCAL_BROWSERS_DIR}.")
                        except Exception as e_loc:
                            last_install_err = _clean_playwright_error(e_loc)
                            logger.error(f"{LP} Ошибка локальной автоустановки Chromium: {e_loc}")
            elif need_install and not can_auto_reinstall:
                logger.warning(f"{LP} Достигнут лимит автоматических переустановок Chromium ({_MAX_AUTO_REINSTALL_ATTEMPTS}); ожидание ручного запуска.")

            if not binary_ok:
                binary_ok = _has_playwright_chromium_binary()

            deps_now = _inspect_linux_binary_deps() if (is_linux and binary_ok) else {"missing_so": [], "abi_incompatible": []}
            if is_linux and not deps_ok and not linux_env.get("is_alpine") and not deps_now["abi_incompatible"] and (deps_now["missing_so"] or force):
                is_root = hasattr(os, "geteuid") and os.geteuid() == 0
                can_try_sys_deps = is_root
                if not is_root and shutil.which("sudo"):
                    try:
                        chk = subprocess.run(["sudo", "-n", "true"], timeout=5, capture_output=True)
                        can_try_sys_deps = chk.returncode == 0
                    except Exception:
                        can_try_sys_deps = False
                if can_try_sys_deps:
                    print(f"{LP} Установка системных зависимостей Chromium для Linux (playwright install-deps chromium)...")
                    logger.info(f"{LP} Автоустановка системных зависимостей Playwright для Linux...")
                    cmd = [sys.executable, "-m", "playwright", "install-deps", "chromium"]
                    if not is_root:
                        cmd = ["sudo", "-n", *cmd]
                    try:
                        res_deps = subprocess.run(
                            cmd,
                            timeout=360,
                            capture_output=True,
                            text=True,
                            encoding="utf-8",
                            errors="replace",
                        )
                        if res_deps.returncode == 0:
                            deps_ok = True
                            print(f"{LP} Системные зависимости Chromium для Linux успешно установлены.")
                            logger.info(f"{LP} Системные зависимости Chromium для Linux успешно установлены.")
                        else:
                            detail = ((res_deps.stderr or "") + "\n" + (res_deps.stdout or "")).strip()
                            detail_short = " | ".join(line.strip() for line in detail.splitlines() if line.strip())[-240:]
                            logger.warning(
                                f"{LP} Системный install-deps завершился с кодом {res_deps.returncode} ({detail_short or 'ошибка apt'}), переходим к проверке/переносимым библиотекам."
                            )
                    except Exception as e:
                        logger.warning(f"{LP} Ошибка install-deps ({e}), переходим к проверке/переносимым библиотекам.")

            probe_res = _guarded_probe("post_install_probe", _build_launch_candidates(saved_strategy))
            used_portable_libs = bool(is_linux and _collect_portable_linux_lib_dirs())

            if not probe_res["ok"] and is_linux and binary_ok and probe_res["error_code"] not in ("OUT_OF_MEMORY", "ABI_INCOMPATIBLE"):
                try:
                    _write_probe_guard(stage="portable_libs", crashes=prior_crashes + 1, blocked=False)
                    try:
                        port_res = _install_portable_linux_chromium_libs()
                    finally:
                        _clear_probe_guard()
                    if port_res["extracted"] > 0 or _collect_portable_linux_lib_dirs():
                        used_portable_libs = True
                        probe_res = _guarded_probe("post_portable_probe", _build_launch_candidates(saved_strategy))
                    if not probe_res["ok"]:
                        if port_res.get("error"):
                            probe_res["error"] = f"{probe_res['error']} | {port_res['error']}"
                            if port_res.get("error_code"):
                                probe_res["error_code"] = port_res["error_code"]
                        elif port_res.get("missing_so"):
                            probe_res["error"] = f"{probe_res['error']} | Отсутствуют .so: {', '.join(port_res['missing_so'][:8])}"
                            probe_res["error_code"] = "MISSING_LIBS"
                except Exception as e_port:
                    logger.warning(f"{LP} Ошибка загрузки переносимых Linux-библиотек Chromium: {e_port}")

            if probe_res["ok"]:
                return _commit_probe_success(probe_res, used_portable_libs)

            try:
                if os.path.exists(_PLAYWRIGHT_READY_MARKER):
                    os.remove(_PLAYWRIGHT_READY_MARKER)
            except Exception:
                pass
            if is_linux and not probe_res["ok"] and probe_res["error_code"] != "OUT_OF_MEMORY":
                rem_deps = _inspect_linux_binary_deps()
                if rem_deps["abi_incompatible"]:
                    probe_res["error_code"] = "ABI_INCOMPATIBLE"
                    if "GLIBC" not in probe_res["error"]:
                        probe_res["error"] = f"{probe_res['error']} | ABI: {'; '.join(rem_deps['abi_incompatible'][:2])}"
                elif rem_deps["missing_so"] and "Отсутствуют .so" not in (probe_res["error"] or ""):
                    probe_res["error_code"] = "MISSING_LIBS"
                    probe_res["error"] = f"{probe_res['error']} | Отсутствуют .so: {', '.join(rem_deps['missing_so'][:8])}"
                elif linux_env.get("is_alpine") and linux_env.get("unsupported_reason") not in (probe_res["error"] or ""):
                    probe_res["error_code"] = "ABI_INCOMPATIBLE"
                    probe_res["error"] = linux_env["unsupported_reason"]
            err_code = probe_res.get("error_code") or "LAUNCH_FAILED"
            reason = probe_res.get("error") or last_install_err or "Chromium не установлен или не запускается"
            logger.error(f"{LP} Браузер Chromium (Playwright) не готов [{err_code}]: {reason}")
            _set_playwright_state(
                checked=True,
                checking=False,
                ready=False,
                error=reason,
                error_code=err_code,
                launcher="",
                clear_verified_strategy=True,
            )
            _log_environment_diagnostics(logging.ERROR)
            return False
        except Exception as e_top:
            reason = _clean_playwright_error(e_top)
            err_code = _classify_playwright_failure(reason)
            logger.error(f"{LP} Критическая ошибка проверки Playwright/Chromium [{err_code}]: {reason}")
            _set_playwright_state(
                checked=True,
                checking=False,
                ready=False,
                error=reason,
                error_code=err_code,
                launcher="",
                clear_verified_strategy=True,
            )
            _log_environment_diagnostics(logging.ERROR)
            return False

class _CleanFileFormatter(logging.Formatter):
    def format(self, record: logging.LogRecord) -> str:
        s = super().format(record)
        return _ANSI_STRIP_RE.sub("", s)

try:
    os.makedirs(PLUGIN_LOG_DIR, exist_ok=True)
    if os.path.exists(PLUGIN_LOG_FILE) and os.path.getsize(PLUGIN_LOG_FILE) < 15 * 1024 * 1024:
        try:
            with open(PLUGIN_LOG_FILE, "r", encoding="utf-8", errors="ignore") as _f_clean:
                _content = _f_clean.read()
            if "\x1b" in _content:
                with open(PLUGIN_LOG_FILE, "w", encoding="utf-8") as _f_clean:
                    _f_clean.write(_ANSI_STRIP_RE.sub("", _content))
        except Exception:
            pass
    _fh = logging.FileHandler(PLUGIN_LOG_FILE, encoding="utf-8")
    _fh.setFormatter(_CleanFileFormatter("[%(asctime)s] [%(levelname)s] [%(name)s] %(message)s"))
    logger.addHandler(_fh)
except Exception:
    pass

def _mask_proxy(p: str) -> str:
    s = str(p or "")
    s = re.sub(r':([^@:]+)@', ':***@', s)
    if "://" in s:
        return s
    parts = s.split(":")
    if len(parts) == 4 and not parts[0].lower().startswith(("http", "socks")):
        if parts[1].isdigit():
            return f"{parts[0]}:{parts[1]}:{parts[2]}:***"
        elif parts[3].isdigit():
            return f"{parts[0]}:***:{parts[2]}:{parts[3]}"
    return s

def _log_event(event: str, level: int = logging.INFO, **fields: Any) -> None:
    tag = f"{Fore.CYAN}{LP}{Style.RESET_ALL}"
    ev_str = f"{Fore.YELLOW}event={event}{Style.RESET_ALL}"
    parts = [tag, ev_str]
    for k, v in fields.items():
        if v is None:
            continue
        v_str = str(v).replace('\r', ' ').replace('\n', ' ')
        if any(token in k.lower() for token in ('password', 'secret', 'token', 'code')):
            v_str = '***'
        elif 'proxy' in k.lower():
            v_str = _mask_proxy(v_str)
        if k in ('status', 'result'):
            if str(v).lower() in ('ok', 'success', 'alive', '200', 'fixed'):
                val_colored = f"{Fore.GREEN}{v_str}{Style.RESET_ALL}"
            else:
                val_colored = f"{Fore.RED}{v_str}{Style.RESET_ALL}"
        elif any(w in k.lower() for w in ('err', 'fail', 'reason', 'error')):
            val_colored = f"{Fore.RED}{v_str}{Style.RESET_ALL}"
        elif k in ('ms', 'latency', 'latency_ms', 'ping'):
            val_colored = f"{Fore.MAGENTA}{v_str}{Style.RESET_ALL}"
        else:
            val_colored = f"{Fore.WHITE}{v_str}{Style.RESET_ALL}"
        parts.append(f"{Fore.LIGHTBLUE_EX}{k}={Style.RESET_ALL}{val_colored}")
    logger.log(level, " ".join(parts))

try:
    from tg_bot import CBT as _CBT
except Exception:
    _CBT = None
try:
    from telebot import types as tg_types
except Exception:
    tg_types = None

NAME = "Epic Region Changer"
VERSION = "1.0.3"
DESCRIPTION = "Смена региона Epic Games"
CREDITS = "@tinechelovec"
UUID = "e2c1a904-8b1e-42c2-9e3f-6308daaf55e1"
SETTINGS_PAGE = True

EPIC_ACCOUNT_API_BASE = "https://account-public-service-prod03.ol.epicgames.com/account/api"
EPIC_DEVICE_CLIENT_BASIC = "OThmN2U0MmMyZTNhNGY4NmE3NGViNDNmYmI0MWVkMzk6MGEyNDQ5YTItMDAxYS00NTFlLWFmZWMtM2U4MTI5MDFjNGQ3"
EPIC_LAUNCHER_CLIENT_BASIC = "MzRhMDJjZjhmNDQxNGUyOWIxNTkyMTg3NmRhMzZmOWE6ZGFhZmJjY2M3Mzc3NDUwMzlkZmZlNTNkOTRmYzc2Y2Y="
EPIC_ACTIVATION_MAX_REFRESHES = 5

_CBT_PLUGIN_SETTINGS = getattr(_CBT, 'PLUGIN_SETTINGS', None) if _CBT else None
CBT_SETTINGS = f"{_CBT_PLUGIN_SETTINGS}:{UUID}:0" if _CBT_PLUGIN_SETTINGS is not None else ""
CB_PLUGINS_LIST_OPEN = f"{getattr(_CBT, 'PLUGINS_LIST', '44')}:0" if _CBT else "44:0"

CREATOR_URL = "https://t.me/tinechelovec"
GROUP_URL = "https://t.me/dev_thc_chat"
CHANNEL_URL = "https://t.me/by_thc"
GITHUB_URL = "https://github.com/tinechelovec/FPC-Epic-Games-Region-Changer"
GITHUB_UPDATE_URL = os.getenv("ERC_PLUGIN_UPDATE_URL", "https://raw.githubusercontent.com/tinechelovec/FPC-Epic-Games-Region-Changer/main/ERC-Plugin.py").strip()
INSTRUCTION_URL = "https://teletype.in/@tinechelovec/Epic-Games-Region-Changer"

REGION_REQUEST_TIMEOUT = float(os.getenv("ERC_REQUEST_TIMEOUT", "45"))
REGION_CONNECT_TIMEOUT = float(os.getenv("ERC_CONNECT_TIMEOUT", "15"))

FUNPAY_EPIC_CATEGORIES = ("2189", "1229")

COUNTRY_NAMES: dict[str, str] = {
    "TR": "🇹🇷 Турция",
    "KZ": "🇰🇿 Казахстан",
    "UA": "🇺🇦 Украина",
    "RU": "🇷🇺 Россия",
    "US": "🇺🇸 США",
    "AR": "🇦🇷 Аргентина",
    "BR": "🇧🇷 Бразилия",
    "GB": "🇬🇧 Великобритания",
    "DE": "🇩🇪 Германия",
    "PL": "🇵🇱 Польша",
    "FR": "🇫🇷 Франция",
    "IN": "🇮🇳 Индия",
    "CL": "🇨🇱 Чили",
    "CO": "🇨🇴 Колумбия",
    "PE": "🇵🇪 Перу",
    "ZA": "🇿🇦 ЮАР",
    "JP": "🇯🇵 Япония",
    "KR": "🇰🇷 Ю. Корея",
    "VN": "🇻🇳 Вьетнам",
    "TH": "🇹🇭 Таиланд",
    "ID": "🇮🇩 Индонезия",
    "MY": "🇲🇾 Малайзия",
    "PH": "🇵🇭 Филиппины",
    "SG": "🇸🇬 Сингапур",
    "CH": "🇨🇭 Швейцария",
    "SE": "🇸🇪 Швеция",
    "NO": "🇳🇴 Норвегия",
    "MX": "🇲🇽 Мексика",
    "NZ": "🇳🇿 Нов. Зеландия",
    "AU": "🇦🇺 Австралия",
    "HK": "🇭🇰 Гонконг",
    "TW": "🇹🇼 Тайвань",
    "SA": "🇸🇦 Саудовская Аравия",
    "AE": "🇦🇪 ОАЭ",
    "IL": "🇮🇱 Израиль",
    "EG": "🇪🇬 Египет",
    "GE": "🇬🇪 Грузия",
    "AZ": "🇦🇿 Азербайджан",
    "AM": "🇦🇲 Армения",
    "UZ": "🇺🇿 Узбекистан",
    "BY": "🇧🇾 Беларусь",
}

COUNTRY_ENGLISH_NAMES: dict[str, tuple[str, ...]] = {
    "TR": ("turkey", "türkiye", "turkiye", "турция"),
    "KZ": ("kazakhstan", "казахстан"),
    "UA": ("ukraine", "украина"),
    "RU": ("russia", "russian federation", "россия"),
    "US": ("united states", "united states of america", "сша"),
    "AR": ("argentina", "аргентина"),
    "BR": ("brazil", "бразилия"),
    "GB": ("united kingdom", "great britain", "великобритания"),
    "DE": ("germany", "германия"),
    "PL": ("poland", "польша"),
    "FR": ("france", "франция"),
    "IN": ("india", "индия"),
    "CL": ("chile", "чили"),
    "CO": ("colombia", "колумбия"),
    "PE": ("peru", "перу"),
    "ZA": ("south africa", "юар"),
    "JP": ("japan", "япония"),
    "KR": ("south korea", "korea, republic of", "южная корея"),
    "VN": ("vietnam", "viet nam", "вьетнам"),
    "TH": ("thailand", "таиланд"),
    "ID": ("indonesia", "индонезия"),
    "MY": ("malaysia", "малайзия"),
    "PH": ("philippines", "филиппины"),
    "SG": ("singapore", "сингапур"),
    "CH": ("switzerland", "швейцария"),
    "SE": ("sweden", "швеция"),
    "NO": ("norway", "норвегия"),
    "MX": ("mexico", "мексика"),
    "NZ": ("new zealand", "новая зеландия"),
    "AU": ("australia", "австралия"),
    "HK": ("hong kong", "гонконг"),
    "TW": ("taiwan", "тайвань"),
    "SA": ("saudi arabia", "саудовская аравия"),
    "AE": ("united arab emirates", "оаэ"),
    "IL": ("israel", "израиль"),
    "EG": ("egypt", "египет"),
    "GE": ("georgia", "грузия"),
    "AZ": ("azerbaijan", "азербайджан"),
    "AM": ("armenia", "армения"),
    "UZ": ("uzbekistan", "узбекистан"),
    "BY": ("belarus", "беларусь"),
}

def _country_matches_text(text: str | None, country_code: str) -> bool:
    if not text or not country_code:
        return False
    cc = country_code.strip().upper()
    raw = str(text).strip()
    if not raw:
        return False
    if raw.upper() == cc:
        return True
    if re.search(rf'(?<![A-Za-z]){re.escape(cc)}(?![A-Za-z])', raw.upper()):
        return True
    low = raw.lower()
    for name in COUNTRY_ENGLISH_NAMES.get(cc, ()):
        if name in low:
            return True
    return False

class RegionResult:
    OK = "OK"
    ALREADY = "ALREADY"
    FAIL_WRONG_PASS = "FAIL_WRONG_PASS"
    FAIL_WRONG_GUARD = "FAIL_WRONG_GUARD"
    FAIL_COOLDOWN = "FAIL_COOLDOWN"
    FAIL_BALANCE_CANCEL = "FAIL_BALANCE_CANCEL"
    FAIL_REGION_CODE = "FAIL_REGION_CODE"
    FAIL_SESSION = "FAIL_SESSION"
    FAIL_VPN_PROXY = "FAIL_VPN_PROXY"
    FAIL_ACTIVATION_TIMEOUT = "FAIL_ACTIVATION_TIMEOUT"
    FAIL_CHANGE = "FAIL_CHANGE"
    ERROR = "ERROR"
    SKIPPED = "SKIPPED"

@dataclass
class AccountRegionResult:
    login: str
    status: str
    new_region: str | None = None
    error: str | None = None
    balance_info: str | None = None

    @property
    def success(self) -> bool:
        return self.status in (RegionResult.OK, RegionResult.ALREADY)

    @property
    def is_success(self) -> bool:
        return self.success

def _is_valid_port(p: Any) -> bool:
    try:
        val = int(p)
        return 1 <= val <= 65535
    except (ValueError, TypeError):
        return False

def _is_ip_or_host(s: str) -> bool:
    s = str(s or "").strip()
    if re.match(r'^\d{1,3}\.\d{1,3}\.\d{1,3}\.\d{1,3}$', s):
        return True
    if '.' in s and re.match(r'^[a-zA-Z0-9_\-\.]+$', s):
        return True
    return False

def normalize_proxy_url(p: str) -> str:
    p = (p or "").strip().strip("'\"` \t\r\n")
    if not p:
        return ""
    if any(c in p for c in (" ", "\t", "\r", "\n")):
        return ""
    scheme = "http"
    m_scheme = re.match(r'^(https?|socks5h?|socks4a?)(?::/{1,3}|:)', p, re.IGNORECASE)
    if m_scheme:
        scheme = m_scheme.group(1).lower()
        rest = p[m_scheme.end():]
    elif "://" in p:
        scheme, rest = p.split("://", 1)
        scheme = scheme.lower()
    else:
        rest = p
    rest = rest.rstrip("/").strip()

    if "@" in rest:
        left, right = rest.rsplit("@", 1)
        r_parts = right.split(":")
        if len(r_parts) == 2 and _is_ip_or_host(r_parts[0]) and _is_valid_port(r_parts[1]):
            return f"{scheme}://{left}@{right}"
        l_parts = left.split(":")
        if len(l_parts) == 2 and _is_ip_or_host(l_parts[0]) and _is_valid_port(l_parts[1]):
            return f"{scheme}://{right}@{left}"
        return ""

    parts = rest.split(":")
    if len(parts) >= 4:
        if _is_ip_or_host(parts[0]) and _is_valid_port(parts[1]):
            host = parts[0]
            port = parts[1]
            creds = ":".join(parts[2:])
            if ":" in creds:
                user, pword = creds.split(":", 1)
                return f"{scheme}://{user}:{pword}@{host}:{port}"
            else:
                return f"{scheme}://{creds}@{host}:{port}"
        elif _is_ip_or_host(parts[-2]) and _is_valid_port(parts[-1]):
            host = parts[-2]
            port = parts[-1]
            creds = ":".join(parts[:-2])
            if ":" in creds:
                user, pword = creds.split(":", 1)
                return f"{scheme}://{user}:{pword}@{host}:{port}"
            else:
                return f"{scheme}://{creds}@{host}:{port}"
    elif len(parts) == 2:
        if _is_ip_or_host(parts[0]) and _is_valid_port(parts[1]):
            return f"{scheme}://{parts[0]}:{parts[1]}"
        return ""

    return ""

def parse_proxy_components(proxy_url: str) -> dict[str, Any]:
    norm = normalize_proxy_url(proxy_url)
    if not norm:
        return {}
    scheme = "http"
    if "://" in norm:
        scheme, rest = norm.split("://", 1)
    else:
        rest = norm

    if "@" in rest:
        creds, host_port = rest.rsplit("@", 1)
        hp = host_port.split(":")
        if len(hp) == 2 and _is_valid_port(hp[1]):
            res = {"server": f"{scheme}://{hp[0]}:{hp[1]}", "scheme": scheme.lower(), "host": hp[0], "port": int(hp[1])}
            if ":" in creds:
                u, pw = creds.split(":", 1)
                res["username"] = u
                res["password"] = pw
            else:
                res["username"] = creds
            return res

    hp = rest.split(":")
    if len(hp) == 2 and _is_valid_port(hp[1]):
        return {"server": f"{scheme}://{hp[0]}:{hp[1]}", "scheme": scheme.lower(), "host": hp[0], "port": int(hp[1])}

    return {"server": norm, "scheme": scheme.lower()}

def _is_socks_proxy(proxy_url: str | None) -> bool:
    s = (normalize_proxy_url(proxy_url or "") or "").lower()
    return s.startswith(("socks4://", "socks4a://", "socks5://", "socks5h://"))

def _toggle_proxy_scheme(proxy_url: str) -> str | None:
    norm = normalize_proxy_url(proxy_url)
    if not norm:
        return None
    low = norm.lower()
    if low.startswith("http://"):
        return "socks5h://" + norm[len("http://"):]
    if low.startswith("socks5h://"):
        return "http://" + norm[len("socks5h://"):]
    if low.startswith("socks5://"):
        return "http://" + norm[len("socks5://"):]
    return None

def _make_socks_connector(proxy_url: str, force_close: bool = True):
    import aiohttp_socks

    url = normalize_proxy_url(proxy_url)
    rdns = False
    low = url.lower()
    if low.startswith("socks5h://"):
        url = "socks5://" + url[len("socks5h://"):]
        rdns = True
    elif low.startswith("socks4a://"):
        url = "socks4://" + url[len("socks4a://"):]
        rdns = True
    elif low.startswith("socks5://"):
        rdns = True

    kwargs: dict[str, Any] = {
        "ssl": False,
        "rdns": rdns,
        "force_close": force_close,
    }
    try:
        return aiohttp_socks.ProxyConnector.from_url(url, **kwargs)
    except TypeError:
        return aiohttp_socks.ProxyConnector.from_url(url, ssl=False, rdns=rdns)

class _LocalSocksToHttpBridge:

    def __init__(self, socks_proxy_url: str, connect_timeout: float = 15.0):
        self.socks_proxy_url = normalize_proxy_url(socks_proxy_url)
        comp = parse_proxy_components(self.socks_proxy_url)
        self.scheme = str(comp.get("scheme") or "socks5").lower()
        self.proxy_host = str(comp.get("host") or "")
        self.proxy_port = int(comp.get("port") or 0)
        self.username = str(comp.get("username") or "")
        self.password = str(comp.get("password") or "")
        self.connect_timeout = max(5.0, float(connect_timeout or 15.0))

        self._loop: asyncio.AbstractEventLoop | None = None
        self._server: asyncio.AbstractServer | None = None
        self._thread: threading.Thread | None = None
        self._ready = threading.Event()
        self._start_error: Exception | None = None
        self.local_port: int = 0
        self.tunnels_ok: int = 0
        self.tunnels_err: int = 0
        self.last_error: str = ""

    @property
    def local_url(self) -> str:
        return f"http://127.0.0.1:{self.local_port}"

    def start(self) -> str:
        if not self.proxy_host or not self.proxy_port:
            raise ValueError(f"Некорректный SOCKS-прокси: {_mask_proxy(self.socks_proxy_url)}")
        self._ready.clear()
        self._start_error = None
        self._thread = threading.Thread(target=self._run_loop, daemon=True, name="ERC_SocksHttpBridge")
        self._thread.start()
        if not self._ready.wait(timeout=10.0):
            raise RuntimeError("Таймаут запуска локального HTTP→SOCKS5 моста")
        if self._start_error is not None:
            raise self._start_error
        return self.local_url

    def stop(self) -> None:
        loop = self._loop
        if loop and not loop.is_closed():
            try:
                fut = asyncio.run_coroutine_threadsafe(self._shutdown(), loop)
                fut.result(timeout=3.0)
            except Exception:
                pass
            try:
                loop.call_soon_threadsafe(loop.stop)
            except Exception:
                pass
        if self._thread and self._thread.is_alive():
            self._thread.join(timeout=2.0)

    def _run_loop(self) -> None:
        loop = asyncio.new_event_loop()
        asyncio.set_event_loop(loop)
        self._loop = loop
        try:
            self._server = loop.run_until_complete(
                asyncio.start_server(self._handle_client, "127.0.0.1", 0)
            )
            sock = self._server.sockets[0]
            self.local_port = int(sock.getsockname()[1])
        except Exception as e:
            self._start_error = e
            self._ready.set()
            loop.close()
            return
        self._ready.set()
        try:
            loop.run_forever()
        finally:
            try:
                pending = asyncio.all_tasks(loop)
                for task in pending:
                    task.cancel()
                if pending:
                    loop.run_until_complete(asyncio.gather(*pending, return_exceptions=True))
            except Exception:
                pass
            try:
                loop.close()
            except Exception:
                pass

    async def _shutdown(self) -> None:
        if self._server is not None:
            self._server.close()
            try:
                await self._server.wait_closed()
            except Exception:
                pass
            self._server = None

    async def _open_socks_tunnel(self, target_host: str, target_port: int) -> tuple[asyncio.StreamReader, asyncio.StreamWriter]:
        reader, writer = await asyncio.wait_for(
            asyncio.open_connection(self.proxy_host, self.proxy_port),
            timeout=self.connect_timeout,
        )
        try:
            if self.scheme in ("socks4", "socks4a"):
                uid_bytes = self.username.encode("utf-8", errors="ignore")
                try:
                    ip_bytes = socket.inet_aton(target_host)
                    req = b"\x04\x01" + struct.pack("!H", target_port) + ip_bytes + uid_bytes + b"\x00"
                except OSError:
                    host_bytes = target_host.encode("idna")
                    req = b"\x04\x01" + struct.pack("!H", target_port) + b"\x00\x00\x00\x01" + uid_bytes + b"\x00" + host_bytes + b"\x00"
                writer.write(req)
                await writer.drain()
                resp = await asyncio.wait_for(reader.readexactly(8), timeout=self.connect_timeout)
                if resp[1] != 0x5A:
                    raise ConnectionError(f"SOCKS4 connect rejected (code=0x{resp[1]:02x})")
                return reader, writer

            if self.username or self.password:
                writer.write(b"\x05\x02\x00\x02")
            else:
                writer.write(b"\x05\x01\x00")
            await writer.drain()

            ver, method = await asyncio.wait_for(reader.readexactly(2), timeout=self.connect_timeout)
            if ver != 0x05:
                raise ConnectionError(f"Upstream proxy is not SOCKS5 (ver={ver})")

            if method == 0x02:
                u_bytes = self.username.encode("utf-8")[:255]
                p_bytes = self.password.encode("utf-8")[:255]
                writer.write(bytes([0x01, len(u_bytes)]) + u_bytes + bytes([len(p_bytes)]) + p_bytes)
                await writer.drain()
                _aver, astatus = await asyncio.wait_for(reader.readexactly(2), timeout=self.connect_timeout)
                if astatus != 0x00:
                    raise ConnectionError(f"SOCKS5 auth failed (status={astatus})")
            elif method != 0x00:
                raise ConnectionError(f"SOCKS5 unsupported auth method: {method}")

            clean_host = target_host.strip("[]")
            addr_part: bytes
            try:
                addr_part = b"\x01" + socket.inet_aton(clean_host)
            except OSError:
                try:
                    addr_part = b"\x04" + socket.inet_pton(socket.AF_INET6, clean_host)
                except OSError:
                    h_bytes = clean_host.encode("idna")[:255]
                    addr_part = b"\x03" + bytes([len(h_bytes)]) + h_bytes

            writer.write(b"\x05\x01\x00" + addr_part + struct.pack("!H", target_port))
            await writer.drain()

            head = await asyncio.wait_for(reader.readexactly(4), timeout=self.connect_timeout)
            if head[0] != 0x05 or head[1] != 0x00:
                raise ConnectionError(f"SOCKS5 CONNECT failed (rep=0x{head[1]:02x})")

            atyp = head[3]
            if atyp == 0x01:
                await asyncio.wait_for(reader.readexactly(6), timeout=self.connect_timeout)
            elif atyp == 0x04:
                await asyncio.wait_for(reader.readexactly(18), timeout=self.connect_timeout)
            elif atyp == 0x03:
                dlen = (await asyncio.wait_for(reader.readexactly(1), timeout=self.connect_timeout))[0]
                await asyncio.wait_for(reader.readexactly(dlen + 2), timeout=self.connect_timeout)
            else:
                raise ConnectionError(f"SOCKS5 unknown ATYP: {atyp}")

            return reader, writer
        except Exception:
            try:
                writer.close()
            except Exception:
                pass
            raise

    @staticmethod
    async def _pipe(src: asyncio.StreamReader, dst: asyncio.StreamWriter) -> None:
        try:
            while True:
                chunk = await src.read(65536)
                if not chunk:
                    break
                dst.write(chunk)
                await dst.drain()
        except Exception:
            pass
        finally:
            try:
                if dst.can_write_eof():
                    dst.write_eof()
            except Exception:
                pass

    async def _handle_client(self, c_reader: asyncio.StreamReader, c_writer: asyncio.StreamWriter) -> None:
        u_writer: asyncio.StreamWriter | None = None
        try:
            raw_head = await asyncio.wait_for(c_reader.readuntil(b"\r\n\r\n"), timeout=15.0)
        except Exception:
            try:
                c_writer.close()
            except Exception:
                pass
            return

        try:
            header_text = raw_head.decode("latin-1", errors="ignore")
            lines = header_text.split("\r\n")
            if not lines:
                c_writer.close()
                return
            req_parts = lines[0].split(" ", 2)
            if len(req_parts) < 3:
                c_writer.write(b"HTTP/1.1 400 Bad Request\r\n\r\n")
                await c_writer.drain()
                c_writer.close()
                return

            method, target, http_ver = req_parts[0].upper(), req_parts[1], req_parts[2]

            if method == "CONNECT":
                if target.startswith("["):
                    host_end = target.find("]")
                    t_host = target[1:host_end]
                    t_port = int(target[host_end + 2:]) if host_end != -1 and ":" in target[host_end:] else 443
                elif ":" in target:
                    t_host, p_str = target.rsplit(":", 1)
                    t_port = int(p_str)
                else:
                    t_host, t_port = target, 443

                u_reader, u_writer = await self._open_socks_tunnel(t_host, t_port)
                self.tunnels_ok += 1
                c_writer.write(b"HTTP/1.1 200 Connection Established\r\n\r\n")
                await c_writer.drain()
            else:
                parsed = urlsplit(target)
                t_host = parsed.hostname or ""
                t_port = parsed.port or (443 if parsed.scheme == "https" else 80)
                if not t_host:
                    for hdr in lines[1:]:
                        if hdr.lower().startswith("host:"):
                            hval = hdr.split(":", 1)[1].strip()
                            if ":" in hval and not hval.startswith("["):
                                t_host, p_str = hval.rsplit(":", 1)
                                t_port = int(p_str)
                            else:
                                t_host = hval
                            break
                if not t_host:
                    c_writer.write(b"HTTP/1.1 400 Bad Request\r\n\r\n")
                    await c_writer.drain()
                    c_writer.close()
                    return

                u_reader, u_writer = await self._open_socks_tunnel(t_host, t_port)
                path = parsed.path or "/"
                if parsed.query:
                    path += "?" + parsed.query
                rebuilt = [f"{method} {path} {http_ver}"]
                for hdr in lines[1:]:
                    if not hdr:
                        continue
                    low_h = hdr.lower()
                    if low_h.startswith("proxy-connection:") or low_h.startswith("proxy-authorization:"):
                        continue
                    rebuilt.append(hdr)
                u_writer.write(("\r\n".join(rebuilt) + "\r\n\r\n").encode("latin-1"))
                await u_writer.drain()

            t1 = asyncio.create_task(self._pipe(c_reader, u_writer))
            t2 = asyncio.create_task(self._pipe(u_reader, c_writer))
            await asyncio.gather(t1, t2, return_exceptions=True)
        except Exception as exc:
            self.tunnels_err += 1
            self.last_error = _mask_proxy(str(exc))[:140]
            if self.tunnels_err <= 3:
                logger.warning(f"[{NAME}] LocalSocksBridge error (#{self.tunnels_err}): {self.last_error}")
            try:
                c_writer.write(b"HTTP/1.1 502 Bad Gateway\r\n\r\n")
                await c_writer.drain()
            except Exception:
                pass
        finally:
            for w in (u_writer, c_writer):
                if w is not None:
                    try:
                        w.close()
                    except Exception:
                        pass

_EPIC_DC_KEYWORDS = (
    "digitalocean", "hetzner", "ovh", "linode", "akamai connected cloud",
    "vultr", "amazon", "aws", "google cloud", "microsoft azure", "oracle cloud",
    "contabo", "choopa", "m247", "datacamp", "cdn77", "cloudflare",
    "mullvad", "nordvpn", "expressvpn", "surfshark", "proton", "tor exit",
    "scaleway", "timeweb", "aeza", "selectel", "firstbyte", "beget",
    "hostinger", "kamatera", "leaseweb", "packet", "upcloud", "ionos",
    "hosting", "datacenter", "data center", "vps", "dedicated server",
)

def _evaluate_epic_proxy_signals(
    *,
    proxy_raw: str,
    effective_url: str,
    expected_country: str = "",
    reachable: bool = False,
    connect_err: str = "",
    epic_csrf_status: int = 0,
    epic_loc_status: int = 0,
    epic_country: str = "",
    epic_city: str = "",
    geo_country: str = "",
    ip: str = "",
    isp: str = "",
    org: str = "",
    asn: str = "",
    is_mobile: bool = False,
    is_proxy: bool = False,
    is_hosting: bool = False,
    pc_proxy: str = "",
    pc_type: str = "",
    pc_risk: int = -1,
    pc_provider: str = "",
    ms: int = 0,
) -> dict[str, Any]:
    exp_cc = str(expected_country or "").strip().upper()
    if exp_cc in ("ANY", "ALL", "*"):
        exp_cc = ""
    epic_cc = str(epic_country or "").strip().upper()
    geo_cc = str(geo_country or "").strip().upper()
    eff_cc = epic_cc or geo_cc or "??"
    scheme = effective_url.split("://", 1)[0].lower() if "://" in effective_url else ""

    res: dict[str, Any] = {
        "proxy": proxy_raw,
        "clean_proxy": _mask_proxy(proxy_raw),
        "effective_url": effective_url,
        "scheme": scheme,
        "reachable": reachable,
        "verdict": "bad",
        "suitable": False,
        "ip": ip,
        "epic_country": epic_cc,
        "epic_city": epic_city,
        "geo_country": geo_cc,
        "country": eff_cc,
        "expected_country": exp_cc,
        "isp": isp or pc_provider or org,
        "org": org,
        "asn": asn,
        "ip_type": "Неизвестно",
        "risk": pc_risk,
        "ms": ms,
        "reasons": [],
        "warnings": [],
    }

    if not reachable:
        res["reasons"].append(connect_err or "не удалось подключиться")
        return res

    if epic_csrf_status in (403, 429) or epic_loc_status in (403, 429):
        code_hit = epic_loc_status if epic_loc_status in (403, 429) else epic_csrf_status
        res["reasons"].append(f"блок Epic Games / Cloudflare (HTTP {code_hit})")
        return res

    if epic_csrf_status not in (200, 204, 301, 302) and epic_loc_status != 200:
        res["reasons"].append(connect_err or f"Epic недоступен (HTTP {epic_csrf_status or epic_loc_status})")
        return res

    pc_type_low = str(pc_type or "").strip().lower()
    pc_is_proxy = str(pc_proxy or "").strip().lower() == "yes"
    org_blob = " ".join(x for x in (isp, org, asn, pc_provider) if x).lower()
    dc_kw_hit = any(kw in org_blob for kw in _EPIC_DC_KEYWORDS)

    if pc_type_low in ("vpn", "tor", "compromised server", "open proxy", "socks", "http"):
        res["ip_type"] = f"🚫 {pc_type or 'VPN/Прокси'}"
    elif pc_is_proxy or is_proxy:
        res["ip_type"] = "🚫 VPN / Прокси"
    elif is_mobile or pc_type_low in ("wireless", "mobile"):
        res["ip_type"] = "📱 Мобильный"
    elif is_hosting or pc_type_low == "hosting" or dc_kw_hit:
        res["ip_type"] = "☁️ Хостинг / DC"
    elif pc_type_low == "residential":
        res["ip_type"] = "🏠 Резидентский"
    elif pc_type_low == "business":
        res["ip_type"] = "🏢 Бизнес / ISP"
    elif isp:
        res["ip_type"] = "🏠 Резидентский / ISP"

    if pc_is_proxy or is_proxy or pc_type_low in ("vpn", "tor", "compromised server", "open proxy"):
        risk_part = f", риск {pc_risk}" if pc_risk >= 0 else ""
        res["reasons"].append(f"обнаружен VPN/анонимайзер ({pc_type or 'Proxy'}{risk_part}) — Epic отклонит")
    elif pc_risk >= 66:
        res["reasons"].append(f"высокий риск VPN/прокси ({pc_risk}/100) — Epic скорее всего отклонит")

    if res["reasons"]:
        res["verdict"] = "bad"
        res["suitable"] = False
        return res

    if exp_cc and eff_cc != "??" and eff_cc != exp_cc:
        src_lbl = "Epic" if epic_cc else "GeoIP"
        res["warnings"].append(f"страна {eff_cc} ({src_lbl}) ≠ {exp_cc}")

    if is_hosting or pc_type_low == "hosting" or dc_kw_hit or (33 <= pc_risk < 66):
        risk_part = f", риск {pc_risk}" if pc_risk >= 0 else ""
        res["warnings"].append(f"хостинг/датацентр{risk_part} — Epic может отклонить как VPN")

    if epic_cc and geo_cc and epic_cc != geo_cc:
        res["warnings"].append(f"расхождение: Epic видит {epic_cc}, GeoIP — {geo_cc}")

    if exp_cc and eff_cc == "??":
        res["warnings"].append("не удалось точно определить страну IP")

    if res["warnings"]:
        res["verdict"] = "warn"
        res["suitable"] = True
    else:
        res["verdict"] = "good"
        res["suitable"] = True
    return res

async def _check_proxy_for_epic_once(
    proxy_raw: str,
    p_url: str,
    expected_country: str = "",
    timeout: float = 12.0,
) -> dict[str, Any]:
    clean_p = _mask_proxy(proxy_raw)
    t0 = time.monotonic()
    is_socks = _is_socks_proxy(p_url)
    connector = None
    if is_socks:
        try:
            connector = _make_socks_connector(p_url, force_close=True)
        except Exception:
            pass
    if connector is None:
        connector = aiohttp.TCPConnector(ssl=False)
    client_timeout = aiohttp.ClientTimeout(total=timeout, connect=max(4.0, timeout / 2))
    proxy_arg = None if is_socks else p_url
    epic_headers = {
        "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36",
        "Accept": "application/json, text/plain, */*",
        "Accept-Language": "en-US,en;q=0.9",
    }

    epic_loc_status = 0
    epic_csrf_status = 0
    epic_country = ""
    epic_city = ""
    geo_country = ""
    ip = ""
    isp = ""
    org = ""
    asn = ""
    is_mobile = False
    is_proxy = False
    is_hosting = False
    connect_err = ""
    reachable = False

    try:
        async with aiohttp.ClientSession(connector=connector, timeout=client_timeout) as session:
            try:
                async with session.get("https://www.epicgames.com/id/api/location", proxy=proxy_arg, headers=epic_headers) as resp_loc:
                    epic_loc_status = resp_loc.status
                    reachable = True
                    if resp_loc.status == 200:
                        try:
                            loc_data = await resp_loc.json(content_type=None)
                            if isinstance(loc_data, dict):
                                epic_country = str(loc_data.get("country") or "").strip().upper()
                                epic_city = str(loc_data.get("city") or "").strip()
                        except Exception:
                            pass
            except asyncio.TimeoutError:
                connect_err = "таймаут подключения к Epic Games"
            except Exception as e_loc:
                connect_err = _mask_proxy(str(e_loc))[:90]

            if reachable and epic_loc_status not in (403, 429):
                try:
                    async with session.get("https://www.epicgames.com/id/api/csrf", proxy=proxy_arg, headers=epic_headers) as resp_csrf:
                        epic_csrf_status = resp_csrf.status
                except Exception:
                    pass

            if not reachable:
                elapsed_ms = int((time.monotonic() - t0) * 1000)
                return _evaluate_epic_proxy_signals(
                    proxy_raw=proxy_raw,
                    effective_url=p_url,
                    expected_country=expected_country,
                    reachable=False,
                    connect_err=connect_err,
                    ms=elapsed_ms,
                )

            try:
                async with session.get(
                    "http://ip-api.com/json/?fields=status,countryCode,country,city,isp,org,as,mobile,proxy,hosting,query",
                    proxy=proxy_arg,
                ) as resp_geo:
                    if resp_geo.status == 200:
                        gdata = await resp_geo.json(content_type=None)
                        if isinstance(gdata, dict) and gdata.get("status") == "success":
                            ip = str(gdata.get("query") or "").strip()
                            geo_country = str(gdata.get("countryCode") or "").strip().upper()
                            isp = str(gdata.get("isp") or "").strip()
                            org = str(gdata.get("org") or "").strip()
                            asn = str(gdata.get("as") or "").strip()
                            is_mobile = bool(gdata.get("mobile"))
                            is_proxy = bool(gdata.get("proxy"))
                            is_hosting = bool(gdata.get("hosting"))
            except Exception:
                pass

            if not ip or not geo_country:
                for geo_url, cc_key, ip_key in (
                    ("https://ipwho.is/", "country_code", "ip"),
                    ("https://api.myip.com", "cc", "ip"),
                ):
                    try:
                        async with session.get(geo_url, proxy=proxy_arg) as r_fb:
                            if r_fb.status == 200:
                                fb_data = await r_fb.json(content_type=None)
                                if isinstance(fb_data, dict):
                                    if not geo_country and fb_data.get(cc_key):
                                        geo_country = str(fb_data.get(cc_key)).strip().upper()
                                    if not ip and fb_data.get(ip_key):
                                        ip = str(fb_data.get(ip_key)).strip()
                                    conn_info = fb_data.get("connection")
                                    if isinstance(conn_info, dict) and not isp:
                                        isp = str(conn_info.get("isp") or conn_info.get("org") or "").strip()
                                    if ip and geo_country:
                                        break
                    except Exception:
                        continue
    except Exception as e_outer:
        elapsed_ms = int((time.monotonic() - t0) * 1000)
        return _evaluate_epic_proxy_signals(
            proxy_raw=proxy_raw,
            effective_url=p_url,
            expected_country=expected_country,
            reachable=False,
            connect_err=_mask_proxy(str(e_outer))[:90],
            ms=elapsed_ms,
        )

    pc_proxy = ""
    pc_type = ""
    pc_risk = -1
    pc_provider = ""
    if ip:
        try:
            pc_timeout = aiohttp.ClientTimeout(total=min(6.0, timeout))
            async with aiohttp.ClientSession(timeout=pc_timeout) as direct_sess:
                async with direct_sess.get(f"https://proxycheck.io/v2/{quote(ip)}?vpn=1&asn=1&risk=1") as r_pc:
                    if r_pc.status == 200:
                        pc_data = await r_pc.json(content_type=None)
                        if isinstance(pc_data, dict) and pc_data.get("status") == "ok":
                            ip_obj = pc_data.get(ip)
                            if isinstance(ip_obj, dict):
                                pc_proxy = str(ip_obj.get("proxy") or "").strip()
                                pc_type = str(ip_obj.get("type") or "").strip()
                                pc_provider = str(ip_obj.get("provider") or ip_obj.get("organisation") or "").strip()
                                try:
                                    pc_risk = int(ip_obj.get("risk"))
                                except Exception:
                                    pc_risk = -1
        except Exception:
            pass

    elapsed_ms = int((time.monotonic() - t0) * 1000)
    res = _evaluate_epic_proxy_signals(
        proxy_raw=proxy_raw,
        effective_url=p_url,
        expected_country=expected_country,
        reachable=True,
        connect_err=connect_err,
        epic_csrf_status=epic_csrf_status,
        epic_loc_status=epic_loc_status,
        epic_country=epic_country,
        epic_city=epic_city,
        geo_country=geo_country,
        ip=ip,
        isp=isp,
        org=org,
        asn=asn,
        is_mobile=is_mobile,
        is_proxy=is_proxy,
        is_hosting=is_hosting,
        pc_proxy=pc_proxy,
        pc_type=pc_type,
        pc_risk=pc_risk,
        pc_provider=pc_provider,
        ms=elapsed_ms,
    )
    _log_event(
        "proxy_epic_check",
        level=logging.INFO if res["verdict"] != "bad" else logging.WARNING,
        proxy=clean_p,
        verdict=res["verdict"],
        epic_cc=res["epic_country"] or "?",
        geo_cc=res["geo_country"] or "?",
        expected=res["expected_country"] or "ANY",
        ip_type=res["ip_type"],
        risk=res["risk"],
        ms=elapsed_ms,
    )
    return res

async def check_proxy_for_epic(proxy_url: str, expected_country: str = "", timeout: float = 12.0) -> dict[str, Any]:
    clean_p = _mask_proxy(proxy_url)
    p_url = normalize_proxy_url(proxy_url)
    if not p_url:
        _log_event("proxy_epic_check", level=logging.WARNING, proxy=clean_p, verdict="bad", err="invalid_url")
        return _evaluate_epic_proxy_signals(
            proxy_raw=proxy_url,
            effective_url="",
            expected_country=expected_country,
            reachable=False,
            connect_err="пустой или неверный формат прокси",
        )
    res = await _check_proxy_for_epic_once(proxy_url, p_url, expected_country=expected_country, timeout=timeout)
    if res["reachable"]:
        return res
    alt = _toggle_proxy_scheme(p_url)
    if alt:
        res_alt = await _check_proxy_for_epic_once(proxy_url, alt, expected_country=expected_country, timeout=timeout)
        if res_alt["reachable"]:
            return res_alt
    return res

def _format_epic_proxy_check_line(res: dict[str, Any]) -> str:
    v = res.get("verdict", "bad")
    ico = "🟢" if v == "good" else ("🟡" if v == "warn" else "🔴")
    clean_p = html.escape(str(res.get("clean_proxy") or "?"))
    if not res.get("reachable"):
        err = html.escape("; ".join(res.get("reasons") or ["недоступен"]))
        return f"{ico} <code>{clean_p}</code> → {err}"
    cc = str(res.get("country") or "??")
    cc_lbl = _country_display(cc) if cc != "??" else "??"
    ip_type = html.escape(str(res.get("ip_type") or ""))
    ms = int(res.get("ms") or 0)
    parts = [f"<b>{cc_lbl}</b>"]
    if ip_type:
        parts.append(ip_type)
    if ms > 0:
        parts.append(f"{ms}мс")
    tail = ""
    if res.get("reasons"):
        tail = f" — <i>{html.escape('; '.join(res['reasons']))}</i>"
    elif res.get("warnings"):
        tail = f" — <i>{html.escape('; '.join(res['warnings']))}</i>"
    return f"{ico} <code>{clean_p}</code> → {' · '.join(parts)}{tail}"

async def check_proxy(proxy_url: str, timeout: float = 8.0) -> tuple[bool, str]:
    res = await check_proxy_for_epic(proxy_url, expected_country="", timeout=max(8.0, timeout))
    if res["verdict"] in ("good", "warn"):
        cc = res.get("country") or "??"
        scheme = res.get("scheme")
        extra = f" ({scheme})" if scheme else ""
        return True, f"{cc}{extra}"
    err = "; ".join(res.get("reasons") or ["не подходит для Epic"])
    return False, err

class ProxyPool:
    def __init__(self, proxies: list[str]):
        self._initial = [p for p in (proxies or []) if p]
        self._proxies = list(self._initial)
        self._failures: dict[str, int] = {}
        self._idx = 0

    def __len__(self) -> int:
        return len(self._proxies)

    @property
    def total_configured(self) -> int:
        return len(self._initial)

    def get_next(self) -> str | None:
        if not self._proxies:
            return None
        p = self._proxies[self._idx % len(self._proxies)]
        self._idx += 1
        return p

    def ban(self, proxy: str | None) -> None:
        if not proxy:
            return
        self._failures[proxy] = self._failures.get(proxy, 0) + 1
        threshold = 2 if len(self._initial) <= 3 else 1
        if self._failures[proxy] >= threshold:
            try:
                if proxy in self._proxies:
                    self._proxies.remove(proxy)
                    logger.warning(f"Прокси временно исключён из пула ({self._failures[proxy]} ошибок): {_mask_proxy(proxy)}")
            except ValueError:
                pass

def parse_proxies(text: str) -> list[str]:
    proxies: list[str] = []
    lines = (text or "").splitlines()
    for raw_line in lines:
        raw_line = raw_line.strip().strip("'\"` \t")
        if not raw_line or raw_line.startswith("#"):
            continue
        norm = normalize_proxy_url(raw_line)
        if norm:
            if norm not in proxies:
                proxies.append(norm)
            continue
        sub_tokens = re.split(r'[\s,;]+', raw_line)
        for tok in sub_tokens:
            tok = tok.strip().strip("'\"` \t")
            if not tok or tok.startswith("#"):
                continue
            norm = normalize_proxy_url(tok)
            if norm and norm not in proxies:
                proxies.append(norm)
    return proxies

cardinal_instance = None
bot_instance = None
admin_chat_id = None

CONFIG_FILE = os.path.join(STORAGE_DIR, "settings.json")
STATS_FILE = os.path.join(STORAGE_DIR, "stats.json")
PROCESSED_ORDERS_FILE = os.path.join(STORAGE_DIR, "processed_orders.json")

_config_lock = threading.Lock()
_waiting: dict[int, dict[str, Any]] = {}

DEFAULT_BUYER_MESSAGES: dict[str, str] = {
    "order_received": (
        "✅ Оплата получена! Готовлю ссылку для подключения вашего аккаунта Epic Games ({country_name}), это займёт несколько секунд..."
    ),
    "activation_link": (
        "🔗 Ссылка для подключения аккаунта Epic Games (действует {expires_min} минут):\n"
        "{activation_url}\n\n"
        "1️⃣ Откройте ссылку и войдите в свой аккаунт Epic Games\n"
        "2️⃣ На сайте нажмите «Подтвердить»\n"
        "3️⃣ Вернитесь в этот чат и напишите «подтвердил»\n\n"
        "Пароль мы не получаем: вы даёте разрешение на вход только для выполнения смены региона.\n"
        "Если ссылка истекла, напишите «новая»."
    ),
    "activation_pending": (
        "⏳ Подтверждение на сайте ещё не поступило.\n\n"
        "Убедитесь, что вы открыли ссылку, вошли в свой аккаунт Epic Games и нажали «Подтвердить», "
        "затем подождите несколько секунд (или напишите «новая», если ссылка истекла)."
    ),
    "activation_expired": (
        "⌛ Срок действия ссылки для подключения аккаунта истёк.\n\n"
        "Напишите «новая» в этот чат, и я сразу отправлю новую ссылку."
    ),
    "activation_connected": (
        "✅ Аккаунт подключён ({login})! Оформляю смену региона на {country_name}, обычно это занимает 1—5 минут. "
        "Если Epic Games запросит код подтверждения, я напишу вам: пришлите его в чат."
    ),
    "balance_rewards_warning": (
        "⚠️ <b>ВНИМАНИЕ! На аккаунте обнаружен баланс / Epic Rewards!</b>\n\n"
        "На вашем аккаунте Epic Games ({login}) обнаружены активные средства:\n"
        "• <b>{balance_info}</b>\n\n"
        "🛑 <b>При смене региона баланс кошелька и накопленные награды (Epic Rewards) ПОЛНОСТЬЮ СГОРАЮТ и не восстанавливаются!</b>\n\n"
        "Вы точно уверены, что хотите сменить регион?\n\n"
        "• Отправьте «<b>да</b>» или «<b>подтверждаю</b>», чтобы продолжить смену региона.\n"
        "• Отправьте «<b>отмена</b>», если хотите отменить заказ."
    ),
    "balance_confirmed": (
        "✅ Подтверждение получено. Продолжаем смену региона на {country_name}..."
    ),
    "balance_cancelled": (
        "🛑 Вы отменили заказ из-за наличия баланса / наград Epic Rewards.\n\n"
        "{refund_text}"
    ),
    "region_code_request": (
        "📩 <b>Требуется проверочный код для смены региона!</b>\n\n"
        "Epic Games отправил 6-значный код безопасности на почту вашей учётной записи ({login}) для подтверждения смены региона на {country_name}.\n\n"
        "Пожалуйста, проверьте вашу почту и отправьте проверочный код в этот чат:"
    ),
    "region_code_retry": (
        "⚠️ Введённый проверочный код для смены региона неверен или истёк!\n\n"
        "Пожалуйста, проверьте почту и отправьте новый проверочный код в этот чат:"
    ),
    "region_code_received": (
        "✅ Код подтверждения смены региона принят!\n\n"
        "⏳ Применяем смену региона на {country_name} в Epic Games..."
    ),
    "success": (
        "🎉 <b>Регион Epic Games успешно изменён!</b>\n\n"
        "• Новый регион: {country_name}\n"
        "• Аккаунт: {login}\n\n"
        "Спасибо за покупку! Пожалуйста, подтвердите выполнение заказа на FunPay и оставьте отзыв ⭐⭐⭐⭐⭐"
    ),
    "already_target_region": (
        "ℹ️ <b>Регион уже установлен!</b>\n\n"
        "На вашем аккаунте ({login}) уже установлен целевой регион: {country_name}.\n"
        "Смена региона не требуется.\n\n"
        "Пожалуйста, подтвердите выполнение заказа на FunPay ⭐⭐⭐⭐⭐"
    ),
    "cooldown_limit_refund": (
        "🛑 <b>Смена региона невозможна!</b>\n\n"
        "Epic Games позволяет менять регион <b>не чаще одного раза в 6 месяцев</b>. На данном аккаунте регион уже менялся недавно.\n\n"
        "💸 Мы оформили автоматический возврат средств за ваш заказ #{order_id}.\n"
        "Деньги уже возвращены на ваш баланс FunPay."
    ),
    "cooldown_limit_no_refund": (
        "🛑 <b>Смена региона невозможна!</b>\n\n"
        "Epic Games позволяет менять регион <b>не чаще одного раза в 6 месяцев</b>. На данном аккаунте регион уже менялся недавно.\n\n"
        "Пожалуйста, свяжитесь с продавцом в этом чате для урегулирования заказа."
    ),
    "no_proxies_refund": (
        "⚠️ Временная недоступность прокси\n\n"
        "К сожалению, для целевого региона {country_name} временно закончились рабочие прокси в пуле лота.\n\n"
        "💸 Оформлен автоматический возврат средств за ваш заказ #{order_id}.\n"
        "Приносим извинения за неудобства!"
    ),
    "no_proxies_no_refund": (
        "⚠️ Временная недоступность прокси\n\n"
        "К сожалению, для целевого региона {country_name} временно закончились рабочие прокси в пуле лота.\n\n"
        "Пожалуйста, ожидайте ответа продавца в этом чате."
    ),
    "error_refund": (
        "❌ Не удалось сменить регион Epic Games ({reason})\n\n"
        "💸 Мы оформили автоматический возврат средств за ваш заказ #{order_id}.\n"
        "Деньги уже возвращены на ваш баланс FunPay."
    ),
    "error_no_refund": (
        "❌ Не удалось сменить регион Epic Games ({reason})\n\n"
        "Пожалуйста, ожидайте ответа продавца в этом чате."
    ),
    "reminder_activation": (
        "🔗 Напоминание по заказу #{order_id}!\n\n"
        "Для смены региона Epic Games на {country_name} откройте ссылку подключения выше, нажмите «Подтвердить» на сайте и напишите «подтвердил» в этот чат.\n"
        "Если ссылка истекла — напишите «новая»."
    ),
    "reminder_balance": (
        "⚠️ Напоминание по заказу #{order_id}!\n\n"
        "Мы ожидаем вашего ответа по поводу сгорания баланса / наград Epic Rewards ({login}).\n"
        "Отправьте «да» для продолжения смены региона на {country_name} или «отмена» для отмены заказа."
    ),
    "reminder_region_code": (
        "📩 Напоминание по заказу #{order_id}!\n\n"
        "Для завершения смены региона на {country_name} требуется проверочный код безопасности из письма Epic Games на почте ({login}).\n"
        "Пожалуйста, проверьте вашу почту и отправьте код в этот чат."
    ),
}

BUYER_MESSAGE_LABELS: dict[str, str] = {
    "order_received": "✅ Оплата получена (подготовка ссылки)",
    "activation_link": "🔗 Ссылка подключения Epic Games",
    "activation_pending": "⏳ Подтверждение ещё не поступило",
    "activation_expired": "⌛ Ссылка истекла (запрос «новая»)",
    "activation_connected": "🚀 Аккаунт подключён (старт смены)",
    "balance_rewards_warning": "⚠️ Предупреждение о сгорании баланса/Rewards",
    "balance_confirmed": "✅ Баланс/Rewards подтверждён покупателем",
    "balance_cancelled": "🛑 Покупатель отменил из-за баланса",
    "region_code_request": "📩 Запрос кода на смену региона",
    "region_code_retry": "⚠️ Повторный запрос кода смены региона",
    "region_code_received": "✅ Код смены региона принят",
    "success": "🎉 Успешная смена региона",
    "already_target_region": "ℹ️ Регион уже совпадает",
    "cooldown_limit_refund": "🛑 Ограничение 6 месяцев (с автовозвратом)",
    "cooldown_limit_no_refund": "🛑 Ограничение 6 месяцев (без возврата)",
    "no_proxies_refund": "⚠️ Закончились прокси (автовозврат)",
    "no_proxies_no_refund": "⚠️ Закончились прокси (без автовозврата)",
    "error_refund": "❌ Ошибка смены (автовозврат)",
    "error_no_refund": "❌ Ошибка смены (без автовозврата)",
    "reminder_activation": "🔔 Напоминание: переход по ссылке",
    "reminder_balance": "🔔 Напоминание: подтверждение баланса",
    "reminder_region_code": "🔔 Напоминание: ввод кода смены региона",
}

BUYER_MESSAGE_HINTS: dict[str, str] = {
    "order_received": "Переменные: <code>{buyer_username}</code>, <code>{country_name}</code>, <code>{order_id}</code>",
    "activation_link": "Переменные: <code>{activation_url}</code>, <code>{user_code}</code>, <code>{expires_min}</code>, <code>{country_name}</code>, <code>{order_id}</code>, <code>{buyer_username}</code>",
    "activation_pending": "Переменные: <code>{activation_url}</code>, <code>{order_id}</code>, <code>{buyer_username}</code>",
    "activation_expired": "Переменные: <code>{order_id}</code>, <code>{country_name}</code>, <code>{buyer_username}</code>",
    "activation_connected": "Переменные: <code>{login}</code>, <code>{country_name}</code>, <code>{order_id}</code>, <code>{buyer_username}</code>",
    "balance_rewards_warning": "Переменные: <code>{login}</code>, <code>{balance_info}</code>, <code>{country_name}</code>, <code>{order_id}</code>",
    "balance_confirmed": "Переменные: <code>{country_name}</code>, <code>{order_id}</code>",
    "balance_cancelled": "Переменные: <code>{order_id}</code>, <code>{refund_text}</code>",
    "region_code_request": "Переменные: <code>{login}</code>, <code>{country_name}</code>, <code>{order_id}</code>",
    "region_code_retry": "Переменные: <code>{login}</code>, <code>{country_name}</code>, <code>{order_id}</code>",
    "region_code_received": "Переменные: <code>{country_name}</code>, <code>{order_id}</code>",
    "success": "Переменные: <code>{country_name}</code>, <code>{login}</code>, <code>{order_id}</code>",
    "already_target_region": "Переменные: <code>{country_name}</code>, <code>{login}</code>, <code>{order_id}</code>",
    "cooldown_limit_refund": "Переменные: <code>{order_id}</code>, <code>{login}</code>",
    "cooldown_limit_no_refund": "Переменные: <code>{order_id}</code>, <code>{login}</code>",
    "no_proxies_refund": "Переменные: <code>{order_id}</code>, <code>{country_name}</code>",
    "no_proxies_no_refund": "Переменные: <code>{order_id}</code>, <code>{country_name}</code>",
    "error_refund": "Переменные: <code>{order_id}</code>, <code>{reason}</code>",
    "error_no_refund": "Переменные: <code>{order_id}</code>, <code>{reason}</code>",
    "reminder_activation": "Переменные: <code>{buyer_username}</code>, <code>{country_name}</code>, <code>{order_id}</code>, <code>{activation_url}</code>",
    "reminder_balance": "Переменные: <code>{login}</code>, <code>{country_name}</code>, <code>{order_id}</code>",
    "reminder_region_code": "Переменные: <code>{login}</code>, <code>{country_name}</code>, <code>{order_id}</code>",
}

DEFAULT_CONFIG: dict[str, Any] = {
    "plugin_enabled": True,
    "warn_balance_rewards": True,
    "auto_refund_enabled": True,
    "auto_deactivate_lots": True,
    "buyer_inactivity_reminders": True,
    "notify_tg_orders": True,
    "notify_tg_success": True,
    "notify_tg_errors": True,
    "auto_update_enabled": False,
    "notify_new_version": False,
    "max_workers": 3,
    "request_timeout": 45.0,
    "connect_timeout": 15.0,
    "lots": {},
    "buyer_messages": dict(DEFAULT_BUYER_MESSAGES),
}

DEFAULT_STATS: dict[str, Any] = {
    "total_operations": 0,
    "success": 0,
    "failed": 0,
    "last_operation": "нет данных",
    "history": [],
}

def _get_buyer_messages() -> dict[str, str]:
    cfg = _load_config()
    saved = cfg.get("buyer_messages")
    merged = dict(DEFAULT_BUYER_MESSAGES)
    if isinstance(saved, dict):
        for k, v in saved.items():
            if k in DEFAULT_BUYER_MESSAGES and v:
                merged[k] = str(v)
    return merged

def _render_buyer_msg(key: str, **kwargs) -> str:
    msgs = _get_buyer_messages()
    tmpl = msgs.get(key, DEFAULT_BUYER_MESSAGES.get(key, ""))
    defaults = {
        "buyer_username": "покупатель",
        "login": "аккаунт",
        "country_name": "выбранную страну",
        "order_id": "",
        "reason": "ошибка смены региона",
        "balance_info": "баланс кошелька / Epic Rewards",
        "refund_text": "",
        "activation_url": "",
        "user_code": "",
        "expires_min": "10",
    }
    merged_kwargs = {**defaults, **kwargs}
    try:
        return tmpl.format(**merged_kwargs)
    except Exception:
        res = tmpl
        for k, v in merged_kwargs.items():
            res = res.replace(f"{{{k}}}", str(v))
        return res

def _init_storage():
    os.makedirs(STORAGE_DIR, exist_ok=True)
    if not os.path.exists(CONFIG_FILE):
        with open(CONFIG_FILE, "w", encoding="utf-8") as f:
            json.dump(DEFAULT_CONFIG, f, indent=2, ensure_ascii=False)
    if not os.path.exists(STATS_FILE):
        with open(STATS_FILE, "w", encoding="utf-8") as f:
            json.dump(DEFAULT_STATS, f, indent=2, ensure_ascii=False)
    _load_processed_orders()

def _load_config() -> dict[str, Any]:
    with _config_lock:
        if not os.path.exists(CONFIG_FILE):
            return dict(DEFAULT_CONFIG)
        try:
            with open(CONFIG_FILE, "r", encoding="utf-8") as f:
                data = json.load(f)
            cfg = dict(DEFAULT_CONFIG)
            if isinstance(data, dict):
                cfg.update(data)
            return cfg
        except Exception as e:
            logger.error(f"[{NAME}] Ошибка чтения {CONFIG_FILE}: {e}")
            return dict(DEFAULT_CONFIG)

def _save_config(cfg: dict[str, Any]) -> None:
    with _config_lock:
        try:
            with open(CONFIG_FILE, "w", encoding="utf-8") as f:
                json.dump(cfg, f, indent=2, ensure_ascii=False)
        except Exception as e:
            logger.error(f"[{NAME}] Ошибка сохранения {CONFIG_FILE}: {e}")

_stats_lock = threading.Lock()

def _load_stats() -> dict[str, Any]:
    with _stats_lock:
        if not os.path.exists(STATS_FILE):
            return dict(DEFAULT_STATS)
        try:
            with open(STATS_FILE, "r", encoding="utf-8") as f:
                data = json.load(f)
            res = dict(DEFAULT_STATS)
            if isinstance(data, dict):
                res.update(data)
            return res
        except Exception as e:
            logger.warning(f"[{NAME}] Ошибка чтения {STATS_FILE}: {e}")
            return dict(DEFAULT_STATS)

def _save_stats(st: dict[str, Any]) -> None:
    with _stats_lock:
        try:
            with open(STATS_FILE, "w", encoding="utf-8") as f:
                json.dump(st, f, indent=2, ensure_ascii=False)
        except Exception as e:
            logger.error(f"[{NAME}] Ошибка сохранения {STATS_FILE}: {e}")

def _record_stats_operation(
    order_id: str,
    country: str,
    status: str,
    buyer: str = "",
    login: str = "",
    reason: str = "",
) -> None:
    st = _load_stats()
    st["total_operations"] = int(st.get("total_operations", 0) or 0) + 1
    if status in ("ok", "already"):
        st["success"] = int(st.get("success", 0) or 0) + 1
    else:
        st["failed"] = int(st.get("failed", 0) or 0) + 1
    st["last_operation"] = f"{time.strftime('%d.%m.%Y %H:%M:%S')} (Заказ #{order_id})"
    hist = st.get("history")
    if not isinstance(hist, list):
        hist = []
    hist.insert(0, {
        "order_id": str(order_id or "").strip().lstrip("#"),
        "country": str(country or "").upper(),
        "status": str(status or "failed"),
        "buyer": str(buyer or "").strip(),
        "login": str(login or "").strip(),
        "reason": str(reason or "").strip()[:80],
        "time": time.strftime("%d.%m %H:%M"),
    })
    st["history"] = hist[:20]
    _save_stats(st)

def _get_lots_dict(cfg: dict[str, Any]) -> dict[str, dict[str, Any]]:
    raw = cfg.get("lots")
    res: dict[str, dict[str, Any]] = {}
    if isinstance(raw, dict):
        for k, v in raw.items():
            if isinstance(v, dict):
                res[str(k)] = {
                    "id": str(v.get("id", k)),
                    "title": str(v.get("title", f"Лот {k}")),
                    "enabled": bool(v.get("enabled", True)),
                    "country": str(v.get("country", "TR")).upper(),
                    "proxies": list(v.get("proxies") or []),
                }
    elif isinstance(raw, list):
        for item in raw:
            if isinstance(item, dict):
                lid = str(item.get("id", ""))
                if lid:
                    res[lid] = {
                        "id": lid,
                        "title": str(item.get("title", f"Лот {lid}")),
                        "enabled": bool(item.get("enabled", True)),
                        "country": str(item.get("country", "TR")).upper(),
                        "proxies": list(item.get("proxies") or []),
                    }
            elif isinstance(item, (int, str)):
                lid = str(item)
                res[lid] = {
                    "id": lid,
                    "title": f"Лот {lid}",
                    "enabled": True,
                    "country": "TR",
                    "proxies": [],
                }
    return res

def _country_display(code: str) -> str:
    code = (code or "").upper()
    return COUNTRY_NAMES.get(code, f"🌐 {code}")

_buyer_sessions: dict[str, dict[str, Any]] = {}
_active_sessions: list[dict[str, Any]] = []
_sessions_lock = threading.Lock()
_terminated_orders: set[str] = set()
_terminated_orders_lock = threading.Lock()

def _is_order_terminated(oid: Any) -> bool:
    s = str(oid or "").strip().lstrip("#")
    if not s:
        return False
    with _terminated_orders_lock:
        return s in _terminated_orders

def _terminate_buyer_session(order_id: Any, reason: str = "", *, chat_id: Any = None) -> bool:
    if not order_id:
        return False
    oid = str(order_id).strip().lstrip("#")
    with _terminated_orders_lock:
        _terminated_orders.add(oid)

    terminated_any = False
    with _sessions_lock:
        to_del = [k for k, v in _buyer_sessions.items() if str(v.get("order_id") or "").strip().lstrip("#") == oid]
        matched = [s for s in _active_sessions if str(s.get("order_id") or "").strip().lstrip("#") == oid]
        for s in matched:
            s["canceled"] = True
            s["step"] = "finished"
            for ev_key in ("cancel_event", "check_now_event", "balance_event", "region_code_event"):
                ev = s.get(ev_key)
                if isinstance(ev, threading.Event):
                    ev.set()
            terminated_any = True
        for k in to_del:
            _buyer_sessions.pop(k, None)
        _active_sessions[:] = [s for s in _active_sessions if str(s.get("order_id") or "").strip().lstrip("#") != oid]
        if chat_id is not None:
            to_del_chat = [
                k for k, v in _buyer_sessions.items()
                if str(v.get("chat_id") or "") == str(chat_id)
                and str(v.get("order_id") or "").strip().lstrip("#") == oid
            ]
            for k in to_del_chat:
                _buyer_sessions.pop(k, None)

    if terminated_any:
        _log_event("session_terminated", order_id=oid, reason=reason)
    return terminated_any

def _is_funpay_order_closed_or_refunded(cardinal, oid: str) -> bool:
    oid = str(oid or "").strip().lstrip("#")
    if not oid:
        return False
    if _is_order_terminated(oid):
        return True
    card = cardinal or cardinal_instance
    acc = getattr(card, "account", None) if card else None
    if not acc or not hasattr(acc, "get_order"):
        return False
    try:
        ord_obj = acc.get_order(oid)
        if ord_obj is None:
            return False
        st = getattr(ord_obj, "status", None)
        st_name = str(getattr(st, "name", st) or "").upper()
        if st_name in ("CLOSED", "REFUNDED", "PARTIALLY_REFUNDED", "1", "2", "3"):
            _terminate_buyer_session(oid, reason=f"order_status_check:{st_name}")
            return True
    except Exception:
        pass
    return False

def _register_buyer_session(sess: dict[str, Any], buyer_id=None):
    oid = str(sess.get("order_id") or "").strip().lstrip("#")
    if oid and _is_order_terminated(oid):
        return
    with _sessions_lock:
        cid = str(sess.get("chat_id") or "")
        bname = str(sess.get("buyer_username") or "").lower()
        if oid:
            _buyer_sessions[f"order:{oid}"] = sess
        if cid and cid != "?":
            _buyer_sessions[f"chat:{cid}"] = sess
        if bname and bname != "?":
            _buyer_sessions[f"user:{bname}"] = sess
        if buyer_id:
            _buyer_sessions[f"uid:{buyer_id}"] = sess
        if sess not in _active_sessions:
            _active_sessions.append(sess)

def _find_buyer_session(chat_id=None, chat_name=None, author=None, author_id=None) -> dict[str, Any] | None:
    with _sessions_lock:
        for key in (
            f"chat:{chat_id}" if chat_id else None,
            f"uid:{author_id}" if author_id else None,
            f"user:{str(chat_name).lower()}" if chat_name else None,
            f"user:{str(author).lower()}" if author else None,
        ):
            if not key:
                continue
            s = _buyer_sessions.get(key)
            if s and not s.get("canceled") and s.get("step") not in ("finished", "failed", "refunded"):
                return s
    return None

@dataclass
class DeviceAuthSession:
    user_code: str
    device_code: str
    verification_uri: str
    verification_uri_complete: str
    expires_in: int = 600
    interval: int = 10
    created_at: float = field(default_factory=time.time)

    @property
    def expires_at(self) -> float:
        return self.created_at + max(60, int(self.expires_in or 600))

    @property
    def is_expired(self) -> bool:
        return time.time() >= self.expires_at

    @property
    def expires_minutes(self) -> int:
        return max(1, int(round(max(60, int(self.expires_in or 600)) / 60)))

@dataclass
class EpicAuthTokens:
    access_token: str
    account_id: str
    display_name: str = ""
    refresh_token: str = ""
    launcher_access_token: str = ""
    email: str = ""
    current_country: str = ""

    @property
    def label(self) -> str:
        return self.display_name or self.email or (self.account_id[:10] if self.account_id else "аккаунт")

class EpicOAuthClient:

    def __init__(self, proxy_url: str | None = None, timeout: float = 20.0):
        self.proxy_url = normalize_proxy_url(proxy_url or "") if proxy_url else ""
        self.timeout = max(8.0, float(timeout or 20.0))

    def _request(
        self,
        method: str,
        url: str,
        headers: dict[str, str] | None = None,
        data: dict[str, Any] | None = None,
        params: dict[str, Any] | None = None,
    ) -> requests.Response:
        req_headers = {
            "User-Agent": "UELauncher/16.12.1-37095857+++Portal+Release-Live Windows/10.0.22631.1.256.64bit",
            "Accept": "application/json",
        }
        if headers:
            req_headers.update(headers)
        try:
            return requests.request(
                method,
                url,
                headers=req_headers,
                data=data,
                params=params,
                timeout=self.timeout,
            )
        except requests.RequestException as direct_err:
            if not self.proxy_url:
                raise
            logger.warning(f"[{NAME}] Прямой OAuth-запрос не удался ({direct_err}), пробуем через прокси {_mask_proxy(self.proxy_url)}")
            proxies = {"http": self.proxy_url, "https": self.proxy_url}
            return requests.request(
                method,
                url,
                headers=req_headers,
                data=data,
                params=params,
                proxies=proxies,
                timeout=self.timeout,
            )

    def create_device_authorization(self) -> DeviceAuthSession:
        r_tok = self._request(
            "POST",
            f"{EPIC_ACCOUNT_API_BASE}/oauth/token",
            headers={
                "Authorization": f"Basic {EPIC_DEVICE_CLIENT_BASIC}",
                "Content-Type": "application/x-www-form-urlencoded",
            },
            data={"grant_type": "client_credentials"},
        )
        if r_tok.status_code != 200:
            raise RuntimeError(f"Epic client_credentials HTTP {r_tok.status_code}: {r_tok.text[:200]}")
        client_token = (r_tok.json() or {}).get("access_token")
        if not client_token:
            raise RuntimeError("Epic client_credentials не вернул access_token")

        r_dev = self._request(
            "POST",
            f"{EPIC_ACCOUNT_API_BASE}/oauth/deviceAuthorization",
            headers={
                "Authorization": f"Bearer {client_token}",
                "Content-Type": "application/x-www-form-urlencoded",
            },
            data={"prompt": "login"},
        )
        if r_dev.status_code != 200:
            raise RuntimeError(f"Epic deviceAuthorization HTTP {r_dev.status_code}: {r_dev.text[:200]}")
        payload = r_dev.json() or {}
        user_code = str(payload.get("user_code") or "").strip()
        device_code = str(payload.get("device_code") or "").strip()
        ver_uri = str(payload.get("verification_uri") or "https://www.epicgames.com/activate").strip()
        ver_complete = str(
            payload.get("verification_uri_complete")
            or (f"{ver_uri}?userCode={user_code}" if user_code else ver_uri)
        ).strip()
        if not user_code or not device_code:
            raise RuntimeError("Epic deviceAuthorization вернул неполные данные")

        return DeviceAuthSession(
            user_code=user_code,
            device_code=device_code,
            verification_uri=ver_uri,
            verification_uri_complete=ver_complete,
            expires_in=int(payload.get("expires_in") or 600),
            interval=max(5, int(payload.get("interval") or 10)),
        )

    def poll_device_code(self, device_code: str) -> tuple[str, EpicAuthTokens | None, str]:
        r = self._request(
            "POST",
            f"{EPIC_ACCOUNT_API_BASE}/oauth/token",
            headers={
                "Authorization": f"Basic {EPIC_DEVICE_CLIENT_BASIC}",
                "Content-Type": "application/x-www-form-urlencoded",
            },
            data={
                "grant_type": "device_code",
                "device_code": device_code,
            },
        )
        try:
            body = r.json()
        except Exception:
            body = {}

        if r.status_code == 200 and isinstance(body, dict) and body.get("access_token"):
            tokens = EpicAuthTokens(
                access_token=str(body.get("access_token") or ""),
                account_id=str(body.get("account_id") or ""),
                display_name=str(body.get("displayName") or body.get("display_name") or ""),
                refresh_token=str(body.get("refresh_token") or ""),
            )
            return ("ok", tokens, "")

        err_code = str(body.get("errorCode") or "").lower() if isinstance(body, dict) else ""
        err_msg = str(body.get("errorMessage") or "").strip() if isinstance(body, dict) else r.text[:200]
        if "authorization_pending" in err_code:
            return ("pending", None, "")
        if "slow_down" in err_code or r.status_code == 429:
            return ("slow_down", None, "")
        if any(k in err_code for k in ("expired", "invalid_grant", "not_found", "access_denied", "not_found")):
            return ("expired", None, err_msg or err_code)
        return ("error", None, f"HTTP {r.status_code}: {err_code or err_msg}")

    def create_exchange_code(self, access_token: str) -> str:
        r = self._request(
            "GET",
            f"{EPIC_ACCOUNT_API_BASE}/oauth/exchange",
            headers={"Authorization": f"Bearer {access_token}"},
        )
        if r.status_code != 200:
            raise RuntimeError(f"Epic oauth/exchange HTTP {r.status_code}: {r.text[:200]}")
        code = str((r.json() or {}).get("code") or "").strip()
        if not code:
            raise RuntimeError("Epic oauth/exchange не вернул exchange code")
        return code

    def upgrade_to_launcher_token(self, tokens: EpicAuthTokens) -> EpicAuthTokens:
        try:
            ex_code = self.create_exchange_code(tokens.access_token)
            r = self._request(
                "POST",
                f"{EPIC_ACCOUNT_API_BASE}/oauth/token",
                headers={
                    "Authorization": f"Basic {EPIC_LAUNCHER_CLIENT_BASIC}",
                    "Content-Type": "application/x-www-form-urlencoded",
                },
                data={
                    "grant_type": "exchange_code",
                    "exchange_code": ex_code,
                },
            )
            if r.status_code == 200:
                data = r.json() or {}
                if data.get("access_token"):
                    tokens.launcher_access_token = str(data["access_token"])
                if not tokens.display_name and data.get("displayName"):
                    tokens.display_name = str(data["displayName"])
                if not tokens.account_id and data.get("account_id"):
                    tokens.account_id = str(data["account_id"])
            else:
                logger.warning(f"[{NAME}] Не удалось обновить токен до Launcher (HTTP {r.status_code}), используем исходный токен")
        except Exception as e:
            logger.warning(f"[{NAME}] Ошибка обмена на Launcher-токен: {e}")
        return tokens

    def get_account_info(self, tokens: EpicAuthTokens) -> dict[str, Any]:
        if not tokens.account_id:
            return {}
        candidate_tokens = [t for t in (tokens.launcher_access_token, tokens.access_token) if t]
        for tok in candidate_tokens:
            try:
                r = self._request(
                    "GET",
                    f"{EPIC_ACCOUNT_API_BASE}/public/account/{tokens.account_id}",
                    headers={"Authorization": f"Bearer {tok}"},
                )
                if r.status_code == 200:
                    data = r.json() or {}
                    if isinstance(data, dict):
                        if data.get("country"):
                            tokens.current_country = str(data["country"]).strip().upper()
                        if data.get("email"):
                            tokens.email = str(data["email"]).strip()
                        if data.get("displayName"):
                            tokens.display_name = str(data["displayName"]).strip()
                        return data
            except Exception as e:
                logger.debug(f"[{NAME}] get_account_info error: {e}")
        return {}

    def get_web_exchange_url(
        self,
        tokens: EpicAuthTokens,
        redirect_url: str = "https://www.epicgames.com/account/personal",
    ) -> str:
        last_err = None
        for tok in [t for t in (tokens.launcher_access_token, tokens.access_token) if t]:
            try:
                code = self.create_exchange_code(tok)
                return f"https://www.epicgames.com/id/exchange?exchangeCode={quote(code, safe='')}&redirectUrl={quote(redirect_url, safe='')}"
            except Exception as e:
                last_err = e
        raise RuntimeError(f"Не удалось получить exchangeCode для веб-входа: {last_err}")

    def logout_session(self, tokens: EpicAuthTokens | None) -> None:
        if not tokens:
            return
        for tok in {t for t in (tokens.launcher_access_token, tokens.access_token) if t}:
            try:
                self._request(
                    "DELETE",
                    f"{EPIC_ACCOUNT_API_BASE}/oauth/sessions/kill/{tok}",
                    headers={"Authorization": f"Bearer {tok}"},
                )
            except Exception:
                pass

class EpicRegionAutomation:
    def __init__(
        self,
        tokens: EpicAuthTokens,
        oauth_client: EpicOAuthClient,
        country_code: str,
        proxy_url: str | None = None,
        balance_confirm_provider: Callable[[str], bool] | None = None,
        region_code_provider: Callable[[bool], str | None] | None = None,
        progress_cb: Callable[[str], None] | None = None,
        timeout: float = 45.0,
    ):
        self.tokens = tokens
        self.oauth_client = oauth_client
        self.login = tokens.label
        self.country_code = (country_code or "TR").strip().upper()
        self.proxy_url = proxy_url
        self.balance_confirm_provider = balance_confirm_provider
        self.region_code_provider = region_code_provider
        self.progress_cb = progress_cb
        self.timeout = max(15.0, float(timeout or 45.0))

    def _notify(self, text: str):
        if self.progress_cb:
            try:
                self.progress_cb(text)
            except Exception:
                pass

    @staticmethod
    def _is_cloudflare_page(page) -> bool:
        try:
            title_low = (page.title() or "").lower()
            if any(cf in title_low for cf in ("just a moment", "attention required", "access denied", "verify you are human")):
                return True
        except Exception:
            pass
        return False

    @staticmethod
    def _dismiss_cookie_banners(page) -> None:
        for sel in (
            "button#onetrust-accept-btn-handler",
            "button:has-text('Accept All')",
            "button:has-text('Принять все')",
            "button[aria-label='Close']",
        ):
            try:
                el = page.query_selector(sel)
                if el and el.is_visible():
                    el.click(timeout=2000)
                    time.sleep(0.3)
                    break
            except Exception:
                pass

    @staticmethod
    def _all_scopes(page) -> list[Any]:
        scopes = [page]
        try:
            for fr in page.frames:
                if fr is not page.main_frame:
                    scopes.append(fr)
        except Exception:
            pass
        return scopes

    @staticmethod
    def _get_clean_content_text(page) -> str:
        chunks: list[str] = []
        try:
            dialog_txt = page.evaluate("""() => {
                const dlg = document.querySelector('[role="dialog"], .MuiDialog-root, .modal-content');
                if (!dlg) return '';
                const st = window.getComputedStyle(dlg);
                if (st.display === 'none' || st.visibility === 'hidden') return '';
                return (dlg.innerText || '').trim();
            }""")
            if dialog_txt and len(dialog_txt) > 15:
                chunks.append(dialog_txt)
        except Exception:
            pass

        for scope in EpicRegionAutomation._all_scopes(page):
            try:
                txt = scope.evaluate("""() => {
                    if (!document.body) return '';
                    const main = document.querySelector('main, [role="main"]');
                    if (main) {
                        const t = (main.innerText || '').trim();
                        if (t.length > 10) return t;
                    }
                    const skipTags = new Set(['script', 'style', 'noscript', 'template', 'nav', 'aside', 'header', 'footer', 'svg']);
                    const parts = [];
                    for (const el of document.body.children) {
                        const tag = (el.tagName || '').toLowerCase();
                        if (skipTags.has(tag)) continue;
                        const role = (el.getAttribute && (el.getAttribute('role') || '')).toLowerCase();
                        if (role === 'navigation') continue;
                        const st = window.getComputedStyle(el);
                        if (st.display === 'none' || st.visibility === 'hidden') continue;
                        const t = (el.innerText || '').trim();
                        if (t) parts.push(t);
                    }
                    return parts.join('\\n').trim();
                }""")
                if txt and txt not in chunks:
                    chunks.append(txt)
            except Exception:
                continue
        return "\n".join(chunks).strip()

    @staticmethod
    def _list_visible_buttons(page) -> list[str]:
        found: list[str] = []
        for scope in EpicRegionAutomation._all_scopes(page):
            try:
                btns = scope.evaluate("""() => {
                    const out = [];
                    const els = document.querySelectorAll('button, a[role="button"], input[type="submit"], [role="checkbox"]');
                    for (const el of els) {
                        if (el.closest('nav, aside, header, footer, [role="navigation"]')) continue;
                        const rect = el.getBoundingClientRect();
                        if (rect.width <= 0 || rect.height <= 0) continue;
                        const role = (el.getAttribute('role') || '').toLowerCase();
                        if (role === 'checkbox') {
                            const aria = (el.getAttribute('aria-checked') || '').toLowerCase();
                            const dstate = (el.getAttribute('data-state') || '').toLowerCase();
                            const state = (aria === 'true' || dstate === 'checked') ? 'checked' : 'unchecked';
                            out.push(`checkbox(${state})`);
                            continue;
                        }
                        const t = (el.innerText || el.value || el.getAttribute('aria-label') || '').trim().replace(/\\s+/g, ' ');
                        if (t && t.length <= 80) {
                            const dis = (el.disabled || el.getAttribute('aria-disabled') === 'true') ? ' [disabled]' : '';
                            out.push(t + dis);
                        }
                    }
                    return out.slice(0, 15);
                }""")
                for b in (btns or []):
                    if b not in found:
                        found.append(b)
            except Exception:
                continue
        return found[:15]

    def _save_debug_snapshot(self, page, tag: str) -> None:
        try:
            url_str = (page.url or "")[:140]
            clean_txt = self._get_clean_content_text(page)
            snippet = re.sub(r'\s+', ' ', clean_txt)[:320]
            btns = self._list_visible_buttons(page)
            _log_event(
                f"epic_ui_{tag}",
                login=self.login,
                url=url_str,
                buttons=", ".join(btns[:8]) if btns else "(none)",
                text=snippet,
            )
            os.makedirs(STORAGE_DIR, exist_ok=True)
            shot_path = os.path.join(STORAGE_DIR, f"debug_{tag}.png")
            page.screenshot(path=shot_path, full_page=False)
        except Exception:
            pass

    @staticmethod
    def _try_direct_country_select(page, country_code: str) -> bool:
        cc = (country_code or "").upper()
        try:
            sel = page.query_selector("select[name='country'], select#country, select[data-testid*='country' i]")
            if sel and sel.is_visible() and sel.is_enabled():
                sel.select_option(value=cc)
                time.sleep(0.5)
                save_btn = page.query_selector("button:has-text('Save Changes'), button:has-text('Сохранить изменения'), button[type='submit']")
                if save_btn and save_btn.is_visible() and save_btn.is_enabled():
                    save_btn.click(timeout=5000)
                    return True
        except Exception:
            pass
        return False

    @staticmethod
    def _find_country_change_href_or_click(page) -> tuple[str, str | None]:
        href_selectors = [
            "a[href*='wizards/w3']",
            "a[href*='how-do-i-change-the-country']",
            "a[href*='change-country']",
            "a[href*='country-change']",
        ]
        for sel in href_selectors:
            try:
                el = page.query_selector(sel)
                if el and el.is_visible():
                    href = el.get_attribute("href")
                    if href:
                        return ("href", href)
                    el.scroll_into_view_if_needed()
                    el.click(timeout=5000)
                    return ("clicked", None)
            except Exception:
                continue

        btn_selectors = [
            "button[data-testid='change-country-button']",
            "button:has-text('Change Country')",
            "button:has-text('Изменить страну')",
        ]
        for sel in btn_selectors:
            try:
                el = page.query_selector(sel)
                if el and el.is_visible():
                    el.scroll_into_view_if_needed()
                    el.click(timeout=5000)
                    return ("clicked", None)
            except Exception:
                continue

        try:
            href_val = page.evaluate("""() => {
                const links = Array.from(document.querySelectorAll('a[href]'));
                for (const a of links) {
                    if (a.closest('nav, aside, header, footer, [role="navigation"]')) continue;
                    const rect = a.getBoundingClientRect();
                    if (rect.width <= 0 || rect.height <= 0) continue;
                    const aTxt = (a.innerText || '').trim().toLowerCase();
                    const href = (a.getAttribute('href') || '').toLowerCase();
                    const parentTxt = (a.parentElement ? a.parentElement.innerText : '').toLowerCase();
                    if (href.includes('wizard') || href.includes('country')) return a.href;
                    if (
                        (aTxt === 'here' || aTxt.includes('click here') || aTxt === 'здесь' || aTxt.includes('нажмите здесь')) &&
                        (parentTxt.includes('country') || parentTxt.includes('region') || parentTxt.includes('стран') || parentTxt.includes('регион'))
                    ) {
                        return a.href;
                    }
                }
                return null;
            }""")
            if href_val:
                return ("href", str(href_val))
        except Exception:
            pass

        return ("none", None)

    @staticmethod
    def _find_wizard_code_inputs(page) -> tuple[str, list[Any]]:
        single_sel = (
            "input#securityCode, input[name='securityCode'], input#security-code, "
            "input[name*='code' i], input[id*='code' i], input[name*='otp' i], "
            "input[name*='pin' i], input[name*='token' i], input[aria-label*='code' i], "
            "input[placeholder*='code' i], input[placeholder*='код' i], "
            "input[inputmode='numeric'], input[autocomplete='one-time-code']"
        )
        for scope in EpicRegionAutomation._all_scopes(page):
            try:
                otp_boxes = [e for e in scope.query_selector_all("input[maxlength='1']") if e.is_visible()]
                if len(otp_boxes) >= 4:
                    return ("otp", otp_boxes)
            except Exception:
                pass

            try:
                for el in scope.query_selector_all(single_sel):
                    if not el.is_visible():
                        continue
                    in_ignored = scope.evaluate(
                        "(el) => Boolean(el.closest('nav, aside, header, footer, [role=\"navigation\"], [class*=\"chat\" i], [id*=\"chat\" i]'))",
                        el,
                    )
                    if not in_ignored:
                        return ("single", [el])
            except Exception:
                pass

            try:
                for el in scope.query_selector_all("main input, [role='main'] input, form input, [role='dialog'] input"):
                    if not el.is_visible():
                        continue
                    itype = (el.get_attribute("type") or "text").strip().lower()
                    if itype in ("checkbox", "radio", "hidden", "submit", "button", "search", "file", "image"):
                        continue
                    in_ignored = scope.evaluate(
                        "(el) => Boolean(el.closest('nav, aside, header, footer, [role=\"navigation\"], [class*=\"chat\" i], [id*=\"chat\" i]'))",
                        el,
                    )
                    if not in_ignored:
                        return ("single", [el])
            except Exception:
                pass
        return ("none", [])

    @staticmethod
    def _has_security_code_input(page) -> bool:
        kind, els = EpicRegionAutomation._find_wizard_code_inputs(page)
        return kind != "none" and bool(els)

    @staticmethod
    def _fill_security_code(page, code: str) -> bool:
        clean = re.sub(r'\s+', '', code or '')
        kind, els = EpicRegionAutomation._find_wizard_code_inputs(page)
        if kind == "otp":
            try:
                for idx, box in enumerate(els):
                    if idx < len(clean):
                        box.click()
                        box.fill("")
                        box.type(clean[idx], delay=35)
                return True
            except Exception:
                return False
        if kind == "single" and els:
            try:
                el = els[0]
                el.click()
                el.fill("")
                el.type(clean, delay=30)
                return True
            except Exception:
                return False
        return False

    @staticmethod
    def _check_wizard_checkboxes(page) -> int:
        checked_now = 0
        for scope in EpicRegionAutomation._all_scopes(page):
            try:
                role_boxes = scope.query_selector_all("[role='checkbox']")
                for box in role_boxes:
                    try:
                        state_info = scope.evaluate(
                            """(el) => {
                                if (el.closest('nav, aside, header, footer, [role="navigation"], [class*="chat" i], [id*="chat" i]')) {
                                    return null;
                                }
                                const rect = el.getBoundingClientRect();
                                const visible = rect.width > 0 && rect.height > 0;
                                const aria = (el.getAttribute('aria-checked') || '').toLowerCase();
                                const dstate = (el.getAttribute('data-state') || '').toLowerCase();
                                const disabled = Boolean(el.disabled || el.getAttribute('aria-disabled') === 'true');
                                return {visible, checked: aria === 'true' || dstate === 'checked', disabled};
                            }""",
                            box,
                        )
                        if not state_info or not state_info.get("visible") or state_info.get("disabled") or state_info.get("checked"):
                            continue
                        try:
                            box.scroll_into_view_if_needed(timeout=2000)
                        except Exception:
                            pass
                        try:
                            box.click(timeout=3000)
                        except Exception:
                            box.click(force=True, timeout=3000)
                        time.sleep(0.15)
                        still_unchecked = scope.evaluate(
                            """(el) => {
                                const aria = (el.getAttribute('aria-checked') || '').toLowerCase();
                                const dstate = (el.getAttribute('data-state') || '').toLowerCase();
                                return aria !== 'true' && dstate !== 'checked';
                            }""",
                            box,
                        )
                        if still_unchecked:
                            try:
                                scope.evaluate(
                                    """(el) => {
                                        const lbl = el.closest('label') || (el.id ? document.querySelector(`label[for="${CSS.escape(el.id)}"]`) : null);
                                        if (lbl) { lbl.click(); return; }
                                        el.click();
                                    }""",
                                    box,
                                )
                                time.sleep(0.15)
                            except Exception:
                                pass
                        checked_now += 1
                    except Exception:
                        continue
            except Exception:
                pass

            try:
                for chk in scope.query_selector_all("input[type='checkbox']"):
                    try:
                        skip_native = scope.evaluate(
                            """(el) => {
                                if (el.closest('nav, aside, header, footer, [role="navigation"], [class*="chat" i], [id*="chat" i]')) {
                                    return true;
                                }
                                if (el.closest('[role="checkbox"]')) return true;
                                const p = el.parentElement;
                                if (p && p.querySelector('[role="checkbox"]')) return true;
                                return false;
                            }""",
                            chk,
                        )
                        if skip_native or chk.is_checked():
                            continue
                        if chk.is_visible():
                            try:
                                chk.check(force=True, timeout=3000)
                            except Exception:
                                chk.click(force=True, timeout=3000)
                            checked_now += 1
                        else:
                            if (chk.get_attribute("aria-hidden") or "").lower() == "true":
                                continue
                            clicked_lbl = scope.evaluate(
                                """(el) => {
                                    const lbl = el.closest('label') || (el.id ? document.querySelector(`label[for="${CSS.escape(el.id)}"]`) : null);
                                    if (!lbl) return false;
                                    const rect = lbl.getBoundingClientRect();
                                    if (rect.width <= 0 || rect.height <= 0) return false;
                                    lbl.click();
                                    return true;
                                }""",
                                chk,
                            )
                            if clicked_lbl:
                                checked_now += 1
                    except Exception:
                        continue
            except Exception:
                pass
        return checked_now

    @staticmethod
    def _click_wizard_button(page, labels: tuple[str, ...]) -> str | None:
        for scope in EpicRegionAutomation._all_scopes(page):
            for label in labels:
                try:
                    clicked_text = scope.evaluate("""(targetLabel) => {
                        const want = targetLabel.toLowerCase();
                        const els = Array.from(document.querySelectorAll('button, a[role="button"], input[type="submit"], a.btn, a[href*="wizards/w3"]'));
                        for (const el of els) {
                            if (el.closest('nav, aside, header, footer, [role="navigation"]')) continue;
                            const role = (el.getAttribute('role') || '').toLowerCase();
                            if (role === 'checkbox' || role === 'switch') continue;
                            if (el.disabled || el.getAttribute('aria-disabled') === 'true') continue;
                            const rect = el.getBoundingClientRect();
                            if (rect.width <= 0 || rect.height <= 0) continue;
                            const txt = (el.innerText || el.value || '').trim().replace(/\\s+/g, ' ');
                            const low = txt.toLowerCase();
                            if (low === want || low.includes(want)) {
                                el.scrollIntoView({block: 'center'});
                                el.click();
                                return txt || targetLabel;
                            }
                        }
                        return null;
                    }""", label)
                    if clicked_text:
                        return str(clicked_text)
                except Exception:
                    continue
        return None

    def run(self) -> AccountRegionResult:
        from playwright.sync_api import sync_playwright

        clean_p = _mask_proxy(self.proxy_url or "")
        _log_event("epic_run_start", login=self.login, country=self.country_code, proxy=clean_p)
        self._notify(f"Генерация одноразового веб-входа и запуск браузера через прокси {clean_p}...")

        wizard_url = "https://www.epicgames.com/help/en-US/wizards/w3"
        try:
            exchange_url = self.oauth_client.get_web_exchange_url(
                self.tokens,
                redirect_url=wizard_url,
            )
        except Exception as ex_err:
            _log_event("epic_exchange_url_error", level=logging.WARNING, login=self.login, err=str(ex_err)[:120])
            return AccountRegionResult(self.login, RegionResult.FAIL_SESSION, error=f"Не удалось получить exchangeCode для входа: {ex_err}")

        playwright_proxy = None
        socks_bridge: _LocalSocksToHttpBridge | None = None
        if self.proxy_url:
            norm_proxy = normalize_proxy_url(self.proxy_url)
            if _is_socks_proxy(norm_proxy):
                socks_bridge = _LocalSocksToHttpBridge(norm_proxy, connect_timeout=min(20.0, self.timeout))
                try:
                    local_http_proxy = socks_bridge.start()
                    playwright_proxy = {"server": local_http_proxy}
                    _log_event("socks_bridge_started", login=self.login, proxy=clean_p, local=local_http_proxy)
                except Exception as br_err:
                    socks_bridge.stop()
                    socks_bridge = None
                    return AccountRegionResult(self.login, RegionResult.FAIL_SESSION, error=f"Не удалось запустить HTTP→SOCKS5 мост: {br_err}")
            else:
                comp = parse_proxy_components(norm_proxy)
                if comp and comp.get("server"):
                    playwright_proxy = {"server": comp["server"]}
                    if comp.get("username"):
                        playwright_proxy["username"] = comp["username"]
                    if comp.get("password"):
                        playwright_proxy["password"] = comp["password"]

        _ensure_playwright_ready(force=False)
        before_pids = _snapshot_child_chromium_pids()

        browser = None
        context = None
        page = None
        try:
            with sync_playwright() as p:
                with _playwright_state_lock:
                    need_no_sandbox = bool(_playwright_state.get("sandbox_disabled"))
                launch_args = _build_chromium_launch_args(force_no_sandbox=need_no_sandbox)
                launch_timeout_ms = int(min(45000, max(15000, self.timeout * 1000)))

                def _launch_browser(force_no_sandbox: bool = False):
                    eff_args = _build_chromium_launch_args(force_no_sandbox=(need_no_sandbox or force_no_sandbox))
                    base_kwargs: dict[str, Any] = {
                        "headless": True,
                        "ignore_default_args": ["--enable-automation"],
                        "args": eff_args,
                        "proxy": playwright_proxy,
                        "timeout": launch_timeout_ms,
                    }
                    if sys.platform.startswith("linux") and _collect_portable_linux_lib_dirs():
                        base_kwargs["env"] = _get_chromium_launch_env()
                    cand_list = _build_launch_candidates(_get_verified_launch_strategy())
                    if not cand_list:
                        cand_list = [{"label": "bundled_headless_shell", "kind": "bundled_headless_shell", "channel": "", "executable_path": ""}]

                    last_err: Exception | None = None
                    for cand in cand_list:
                        kw = dict(base_kwargs)
                        if cand.get("channel"):
                            kw["channel"] = cand["channel"]
                        if cand.get("executable_path"):
                            kw["executable_path"] = cand["executable_path"]
                        label = str(cand.get("label") or cand.get("kind") or "chromium")
                        try:
                            b = p.chromium.launch(**kw)
                            _set_playwright_state(
                                verified_strategy=cand,
                                launcher=label,
                                chromium_version=str(getattr(b, "version", "") or ""),
                                sandbox_disabled=("--no-sandbox" in eff_args),
                            )
                            logger.info(f"[{self.login}] Браузер запущен ({label})")
                            return b
                        except Exception as e_try:
                            last_err = e_try
                            first_line = _clean_playwright_error(e_try)[:160]
                            logger.info(f"[{self.login}] Вариант запуска {label} недоступен: {first_line}")
                    if last_err is not None:
                        raise last_err
                    raise RuntimeError("Не удалось запустить Chromium")

                try:
                    browser = _launch_browser()
                except Exception as e_launch:
                    err_clean = _clean_playwright_error(e_launch)
                    err_low = err_clean.lower().replace("\u2019", "'")
                    if (
                        sys.platform.startswith("linux")
                        and "--no-sandbox" not in launch_args
                        and any(tok in err_low for tok in ("sandbox", "suid", "user namespaces", "setuid", "zygote"))
                    ):
                        browser = _launch_browser(force_no_sandbox=True)
                    elif (
                        ("executable" in err_low and "exist" in err_low)
                        or any(k in err_low for k in (
                            "chrome-headless-shell",
                            "headless_shell",
                            "playwright install",
                            "shared libraries",
                            "missing dependencies",
                            "no such file",
                            "libnss3",
                            "libgbm",
                            "libatk",
                        ))
                    ):
                        with _playwright_state_lock:
                            _playwright_state["runtime_launch_failures"] = int(_playwright_state.get("runtime_launch_failures") or 0) + 1
                            fail_cnt = _playwright_state["runtime_launch_failures"]
                        logger.warning(
                            f"[{self.login}] Проблема с Chromium/зависимостями ({err_clean[:140]}), "
                            f"сбой #{fail_cnt}/{_MAX_RUNTIME_LAUNCH_FAILURES_BEFORE_BLOCK}..."
                        )
                        if _ensure_playwright_ready(force=False):
                            browser = _launch_browser()
                        else:
                            if fail_cnt >= _MAX_RUNTIME_LAUNCH_FAILURES_BEFORE_BLOCK:
                                _, pw_err = _is_playwright_ready()
                                threading.Thread(
                                    target=_enforce_playwright_block,
                                    args=(cardinal_instance, pw_err or err_clean),
                                    daemon=True,
                                ).start()
                            raise
                    else:
                        raise

                cr_ver = str(getattr(browser, "version", "") or "").strip()
                ua_ver = cr_ver if re.fullmatch(r"\d+(?:\.\d+){1,3}", cr_ver) else "131.0.0.0"
                context = browser.new_context(
                    user_agent=f"Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/{ua_ver} Safari/537.36",
                    viewport={"width": 1280, "height": 800},
                    locale="en-US",
                )
                page = context.new_page()
                page.add_init_script("Object.defineProperty(navigator, 'webdriver', {get: () => undefined});")
                page.set_default_timeout(int(self.timeout * 1000))

                self._notify("Вход в мастер смены региона Epic Games по токену активации...")
                nav_timeout_ms = int(max(60.0, self.timeout) * 1000)
                try:
                    page.goto(exchange_url, wait_until="commit", timeout=nav_timeout_ms)
                except Exception as e:
                    cur_u_after = (page.url or "").lower()
                    safe_e = re.sub(r"exchangeCode=[A-Za-z0-9_-]+", "exchangeCode=***", _clean_playwright_error(e))
                    if "wizards/w3" not in cur_u_after and "account/personal" not in cur_u_after and "epicgames.com" not in cur_u_after:
                        br_info = ""
                        if socks_bridge is not None:
                            br_info = f" (bridge ok={socks_bridge.tunnels_ok}, err={socks_bridge.tunnels_err}, last={socks_bridge.last_error or '-'})"
                        logger.warning(f"[{self.login}] Ошибка перехода на /id/exchange (url={cur_u_after or 'about:blank'}){br_info}: {safe_e}")
                        return AccountRegionResult(self.login, RegionResult.FAIL_SESSION, error=f"Не удалось загрузить страницу Epic Games через прокси: {safe_e}")

                deadline = time.monotonic() + max(60.0, self.timeout)
                logged_in = False
                retried_exchange = False
                while time.monotonic() < deadline:
                    curr_url = (page.url or "").lower()
                    if ("wizards/w3" in curr_url or "account/personal" in curr_url) and "/id/login" not in curr_url and "/id/exchange" not in curr_url:
                        logged_in = True
                        break
                    if self._is_cloudflare_page(page):
                        time.sleep(2)
                        if time.monotonic() >= deadline:
                            return AccountRegionResult(self.login, RegionResult.FAIL_SESSION, error="Прокси заблокирован защитой Cloudflare Epic Games")
                        continue
                    if "/id/login" in curr_url and not retried_exchange:
                        retried_exchange = True
                        try:
                            retry_url = self.oauth_client.get_web_exchange_url(
                                self.tokens,
                                redirect_url=wizard_url,
                            )
                            page.goto(retry_url, wait_until="commit", timeout=nav_timeout_ms)
                        except Exception:
                            break
                    time.sleep(1.0)

                if not logged_in:
                    final_u = (page.url or "").lower()
                    if ("wizards/w3" in final_u or "account/personal" in final_u) and "/id/login" not in final_u and "/id/exchange" not in final_u:
                        logged_in = True

                if not logged_in:
                    self._save_debug_snapshot(page, "login_timeout")
                    if self._is_cloudflare_page(page):
                        return AccountRegionResult(self.login, RegionResult.FAIL_SESSION, error="Прокси заблокирован защитой Cloudflare Epic Games")
                    return AccountRegionResult(self.login, RegionResult.FAIL_SESSION, error=f"Не удалось выполнить беспарольный вход в Epic Games (URL: {page.url[:80]})")

                if _country_matches_text(self.tokens.current_country, self.country_code):
                    return AccountRegionResult(self.login, RegionResult.ALREADY, new_region=self.country_code)

                if "wizards/w3" not in (page.url or "").lower():
                    try:
                        page.goto(wizard_url, wait_until="domcontentloaded", timeout=nav_timeout_ms)
                    except Exception as nav_err:
                        logger.warning(f"[{self.login}] Ошибка перехода на {wizard_url}: {nav_err}")

                wiz_load_deadline = time.monotonic() + 30.0
                while time.monotonic() < wiz_load_deadline:
                    self._dismiss_cookie_banners(page)
                    body_now = (self._get_clean_content_text(page) or "").lower()
                    is_loading = ("please wait" in body_now) or ("подождите" in body_now)
                    if not is_loading and any(k in body_now for k in (
                        "send a code", "send code", "contacting us from", "6 months", "vpn", "sign in",
                        "отправить код", "код безопасности", "email verification",
                        "epic rewards", "will be lost", "will be forfeited", "change country",
                    )):
                        break
                    time.sleep(1.0)

                cur_url_check = (page.url or "").lower()
                cur_body_low = (self._get_clean_content_text(page) or "").lower()
                if "/id/login" in cur_url_check or any(
                    s in cur_body_low for s in ("sign in to your epic games account", "please sign in", "войдите в учетную запись")
                ):
                    try:
                        wiz_ex_url = self.oauth_client.get_web_exchange_url(self.tokens, redirect_url=wizard_url)
                        page.goto(wiz_ex_url, wait_until="domcontentloaded", timeout=nav_timeout_ms)
                        ex_deadline = time.monotonic() + max(45.0, self.timeout)
                        while time.monotonic() < ex_deadline:
                            u_now = (page.url or "").lower()
                            if "wizards/w3" in u_now and "/id/login" not in u_now and "/id/exchange" not in u_now:
                                break
                            time.sleep(1.0)
                        time.sleep(3)
                        self._dismiss_cookie_banners(page)
                    except Exception as wiz_auth_err:
                        logger.warning(f"[{self.login}] Ошибка повторного exchange для визарда: {wiz_auth_err}")

                if self._is_cloudflare_page(page):
                    self._save_debug_snapshot(page, "cf_wizard")
                    return AccountRegionResult(self.login, RegionResult.FAIL_SESSION, error="Прокси заблокирован защитой Cloudflare на странице смены региона")

                self._save_debug_snapshot(page, "wizard_entry")

                balance_desc = ""
                balance_already_confirmed = False
                got_code_input = False
                sent_code_clicked = False

                for wiz_step in range(1, 6):
                    clean_text = self._get_clean_content_text(page)
                    clean_low = clean_text.lower()

                    if self._has_security_code_input(page):
                        got_code_input = True
                        break

                    m_from_to = re.search(r'contacting us from\s*\[?([A-Za-z\s]+?)\]?\s*but your account', clean_text, re.IGNORECASE)
                    if m_from_to:
                        detected_ip_country = m_from_to.group(1).strip()
                        _log_event("epic_wizard_ip_country", login=self.login, ip_country=detected_ip_country, target=self.country_code)

                    can_proceed_now = (
                        ("send a code" in clean_low)
                        or ("send code" in clean_low)
                        or (sent_code_clicked and any(w in clean_low for w in ("enter", "verification", "resend", "verify", "6-digit", "код")))
                    )

                    if not can_proceed_now and any(kw in clean_low for kw in (
                        "once every 6 months", "once every six months", "every 6 months",
                        "180 days", "не чаще одного раза в 6 месяцев", "раз в 6 месяцев",
                        "already changed your country", "recently changed your country",
                    )):
                        self._save_debug_snapshot(page, "cooldown")
                        _log_event("epic_cooldown_detected", level=logging.WARNING, login=self.login)
                        return AccountRegionResult(self.login, RegionResult.FAIL_COOLDOWN, error="Смена региона невозможна: регион уже менялся за последние 6 месяцев")

                    if not can_proceed_now and any(kw in clean_low for kw in (
                        "active vpn", "disable your vpn", "turn off your vpn", "using a vpn",
                        "vpn or proxy", "proxy or vpn", "hosting service", "anonymizer",
                        "отключите vpn", "используете vpn", "обнаружен vpn", "прокси-сервер",
                        "unable to determine your location", "не удалось определить ваше местоположение",
                    )):
                        self._save_debug_snapshot(page, "vpn_block")
                        _log_event("epic_vpn_proxy_detected", level=logging.WARNING, login=self.login, proxy=clean_p)
                        return AccountRegionResult(self.login, RegionResult.FAIL_VPN_PROXY, error="Epic Games определил прокси как VPN/Proxy")

                    if not can_proceed_now and any(kw in clean_low for kw in (
                        "more than $10", "exceeds $10", "wallet balance is too high",
                        "более 10", "превышает 10",
                    )):
                        return AccountRegionResult(self.login, RegionResult.FAIL_CHANGE, error="Смена региона невозможна: баланс кошелька Epic Games превышает $10")

                    if not can_proceed_now and any(kw in clean_low for kw in (
                        "already set to your current", "matches your current country",
                        "already in this country", "same country",
                        "совпадает с вашей текущей страной", "уже установлена ваша текущая страна",
                    )):
                        self.oauth_client.get_account_info(self.tokens)
                        if _country_matches_text(self.tokens.current_country, self.country_code):
                            return AccountRegionResult(self.login, RegionResult.ALREADY, new_region=self.country_code)
                        return AccountRegionResult(self.login, RegionResult.FAIL_VPN_PROXY, error="IP прокси не соответствует целевой стране (совпадает с текущим регионом аккаунта)")

                    has_balance_topic = any(w in clean_low for w in (
                        "epic rewards", "rewards balance", "wallet balance", "account balance",
                        "will be forfeited", "forfeit your", "баланс кошелька", "наград", "сгорят",
                    ))
                    if not balance_already_confirmed and has_balance_topic:
                        balance_found = False
                        numeric_bal_patterns = [
                            r'(\b(?:USD|EUR|RUB|TRY|KZT|UAH|ARS|BRL|GBP)\b\s*[1-9]\d*(?:[\.,]\d+)?)',
                            r'([\$€₽₺₸₴]\s*[1-9]\d*(?:[\.,]\d+)?)',
                            r'([1-9]\d*(?:[\.,]\d+)?\s*(?:\b(?:USD|EUR|RUB|TRY|KZT|UAH|ARS|BRL|GBP)\b|[\$€₽₺₸₴]))',
                            r'(?:Epic Rewards|Wallet balance|Account balance|Баланс кошелька)[\s\:]+([^\n]*[1-9][^\n]*)',
                        ]
                        for bp in numeric_bal_patterns:
                            m_bal = re.search(bp, clean_text, re.IGNORECASE)
                            if m_bal:
                                cand = m_bal.group(1).strip()
                                ctx = clean_text[max(0, m_bal.start() - 25):m_bal.end() + 15]
                                if not re.search(r'(?:less than|more than|under|over)\s*\$?10', ctx, re.IGNORECASE):
                                    balance_found = True
                                    balance_desc = cand[:100]
                                    break

                        if not balance_found and any(kw in clean_low for kw in (
                            "will be forfeited", "forfeit your", "will be lost",
                            "сгорят", "будут утеряны", "обнулится",
                        )):
                            balance_found = True
                            balance_desc = "активный баланс кошелька / Epic Rewards"

                        cfg = _load_config()
                        if balance_found and cfg.get("warn_balance_rewards", True):
                            _log_event("epic_balance_detected", login=self.login, balance=balance_desc)
                            self._notify(f"Обнаружен баланс/награды ({balance_desc}). Ожидаем подтверждения от покупателя...")
                            if self.balance_confirm_provider:
                                confirmed = self.balance_confirm_provider(balance_desc)
                                if not confirmed:
                                    return AccountRegionResult(
                                        self.login,
                                        RegionResult.FAIL_BALANCE_CANCEL,
                                        balance_info=balance_desc,
                                        error="Покупатель отменил смену региона из-за наличия баланса/Rewards",
                                    )
                            balance_already_confirmed = True

                    checked_cnt = self._check_wizard_checkboxes(page)
                    if checked_cnt > 0:
                        _log_event("epic_wizard_checkbox_checked", login=self.login, step=wiz_step, count=checked_cnt)
                        time.sleep(0.4)

                    self._notify(f"Шаг {wiz_step}: инициация смены региона на {self.country_code}...")
                    clicked_label = self._click_wizard_button(page, (
                        "Send a code",
                        "Send Code",
                        "Send Security Code",
                        "Send Verification Code",
                        "Отправить код",
                        "Start the country change process",
                        "Start",
                        "Change Country",
                        "Confirm Country Change",
                        "Continue",
                        "Confirm",
                        "Next",
                        "Verify",
                        "Submit",
                        "Yes",
                        "Продолжить",
                        "Подтвердить",
                        "Далее",
                        "Начать",
                    ))
                    _log_event("epic_wizard_step", login=self.login, step=wiz_step, clicked=clicked_label or "(none)", url=(page.url or "")[:120])

                    if clicked_label and any(w in clicked_label.lower() for w in ("send a code", "send code", "отправить код")):
                        sent_code_clicked = True

                    if not clicked_label:
                        time.sleep(2.5)
                        if self._has_security_code_input(page):
                            got_code_input = True
                            break
                        if wiz_step >= 2:
                            break
                        continue

                    prev_clean_low = clean_low
                    step_deadline = time.monotonic() + 18.0
                    while time.monotonic() < step_deadline:
                        if self._has_security_code_input(page):
                            got_code_input = True
                            break
                        if not sent_code_clicked:
                            now_low = (self._get_clean_content_text(page) or "").lower()
                            if now_low and now_low != prev_clean_low and any(
                                kw in now_low for kw in ("send a code", "send code", "отправить код", "contacting us from")
                            ):
                                break
                        time.sleep(0.8)
                    if got_code_input:
                        break

                if not got_code_input:
                    self.oauth_client.get_account_info(self.tokens)
                    if _country_matches_text(self.tokens.current_country, self.country_code):
                        _log_event("epic_region_changed_ok", login=self.login, country=self.country_code, verified="api_no_code")
                        return AccountRegionResult(self.login, RegionResult.OK, new_region=self.country_code, balance_info=balance_desc)
                    self._save_debug_snapshot(page, "last_fail")
                    return AccountRegionResult(self.login, RegionResult.FAIL_CHANGE, error="Не удалось инициировать отправку проверочного кода смены региона")

                self._save_debug_snapshot(page, "code_prompt")
                _log_event("epic_region_code_requested", login=self.login, country=self.country_code)
                self._notify("Epic Games отправил проверочный код смены региона на почту. Ожидаем ввод кода...")

                code_success = False
                for code_attempt in range(1, 4):
                    if not self.region_code_provider:
                        return AccountRegionResult(self.login, RegionResult.SKIPPED, error="Требуется код подтверждения смены региона, но провайдер кода не задан")
                    sec_code = (self.region_code_provider(code_attempt > 1) or "").strip()
                    if not sec_code:
                        return AccountRegionResult(self.login, RegionResult.SKIPPED, error="Ввод проверочного кода смены региона отменён или истёк таймаут")

                    self._notify(f"Отправка проверочного кода смены региона в Epic Games (попытка {code_attempt}/3)...")
                    filled = self._fill_security_code(page, sec_code)
                    if not filled:
                        logger.warning(f"[{self.login}] Не удалось заполнить поле кода смены региона")

                    submitted = bool(self._click_wizard_button(page, (
                        "Confirm",
                        "Verify",
                        "Verify code",
                        "Update country",
                        "Change country",
                        "Submit",
                        "Continue",
                        "Save",
                        "Подтвердить",
                        "Продолжить",
                        "Отправить",
                    )))
                    if not submitted:
                        try:
                            page.keyboard.press("Enter")
                        except Exception:
                            pass

                    time.sleep(5)
                    after_code_txt = (self._get_clean_content_text(page) or "").lower()
                    if any(w in after_code_txt for w in (
                        "invalid code", "invalid security code", "incorrect code",
                        "code expired", "expired code", "неверный код", "код недействителен", "срок действия кода",
                    )):
                        _log_event("epic_region_code_invalid", level=logging.WARNING, login=self.login, attempt=code_attempt)
                        if code_attempt < 3:
                            continue
                        return AccountRegionResult(self.login, RegionResult.FAIL_REGION_CODE, error="Неверный проверочный код смены региона (исчерпаны попытки ввода)")

                    if any(kw in after_code_txt for kw in ("active vpn", "disable your vpn", "using a vpn", "vpn or proxy", "отключите vpn")):
                        return AccountRegionResult(self.login, RegionResult.FAIL_VPN_PROXY, error="Epic Games отклонил смену: обнаружен VPN/Proxy")

                    code_success = True
                    break

                if not code_success:
                    return AccountRegionResult(self.login, RegionResult.FAIL_REGION_CODE, error="Не удалось подтвердить проверочный код смены региона")

                time.sleep(3)
                self.oauth_client.get_account_info(self.tokens)
                final_text = self._get_clean_content_text(page) or ""
                final_low = final_text.lower()

                api_verified = _country_matches_text(self.tokens.current_country, self.country_code)
                page_verified = any(w in final_low for w in (
                    "successfully", "has been updated", "has been changed",
                    "успешно", "страна изменена", "регион изменен", "регион изменён",
                )) or (not self._has_security_code_input(page) and _country_matches_text(final_text, self.country_code))

                if api_verified or page_verified:
                    _log_event("epic_region_changed_ok", login=self.login, country=self.country_code, api_country=self.tokens.current_country)
                    return AccountRegionResult(self.login, RegionResult.OK, new_region=self.country_code, balance_info=balance_desc)

                _log_event("epic_region_verify_failed", level=logging.WARNING, login=self.login, api_country=self.tokens.current_country)
                return AccountRegionResult(
                    self.login,
                    RegionResult.FAIL_CHANGE,
                    error=f"Epic Games не подтвердил смену региона (текущая страна в API: {self.tokens.current_country or '?'})",
                )

        except Exception as exc:
            err_str = _clean_playwright_error(exc)
            logger.error(f"[{self.login}] Исключение автоматизации Epic Games: {exc}", exc_info=True)
            return AccountRegionResult(self.login, RegionResult.ERROR, error=err_str[:200])
        finally:
            for obj in (page, context, browser):
                if obj is not None:
                    try:
                        obj.close()
                    except Exception:
                        pass
            if socks_bridge is not None:
                try:
                    socks_bridge.stop()
                except Exception:
                    pass
            try:
                reaped = _reap_child_chromium_pids(before_pids)
                if reaped:
                    logger.warning(f"[{self.login}] Принудительно завершено зависших процессов Chromium: {reaped}")
            except Exception:
                pass
            try:
                gc.collect()
            except Exception:
                pass

def _clean_funpay_text(text: str) -> str:
    s = re.sub(r'<[^>]+>', '', text or '')
    s = html.unescape(s)
    s = re.sub(r'\n{3,}', '\n\n', s)
    return s.strip()

def _send_buyer_fp_msg(cardinal, chat_id, text: str, buyer_username: str | None = None) -> bool:
    card = cardinal or cardinal_instance
    acc = getattr(card, 'account', None) if card else None
    if not acc:
        logger.error(f"[{NAME}] send_message: аккаунт Cardinal недоступен")
        return False
    cid = chat_id
    bname = buyer_username if (buyer_username and buyer_username != "?") else None
    if (cid is None or str(cid).strip() in ("", "?") or not str(cid).isdigit()) and bname:
        try:
            chat = acc.get_chat_by_name(bname, True)
            if chat and getattr(chat, 'id', None):
                cid = int(chat.id)
        except Exception as e:
            logger.warning(f"[{NAME}] get_chat_by_name({bname}): {e}")
    if cid is None and not bname:
        logger.error(f"[{NAME}] Нет chat_id для отправки сообщения покупателю {buyer_username}")
        return False
    target_cids = []
    if cid is not None:
        if isinstance(cid, str) and cid.isdigit():
            target_cids = [int(cid), cid]
        else:
            target_cids = [cid]
    clean_text = _clean_funpay_text(text)
    for attempt in range(3):
        for target in target_cids:
            try:
                if card and hasattr(card, "send_message"):
                    res = card.send_message(target, clean_text, chat_name=bname, watermark=False)
                    if res is not None:
                        return True
                else:
                    acc.send_message(target, clean_text, chat_name=bname)
                    return True
            except Exception as e:
                logger.warning(f"[{NAME}] Ошибка отправки сообщения в FunPay (target={target}, попытка {attempt + 1}): {e}")
                time.sleep(0.5)
        if attempt == 0 and bname:
            try:
                chat = acc.get_chat_by_name(bname, True)
                if chat and getattr(chat, 'id', None):
                    new_cid = int(chat.id)
                    if new_cid not in target_cids:
                        target_cids.insert(0, new_cid)
            except Exception:
                pass
        time.sleep(1)
    return False

def _try_refund(cardinal, order_id: str) -> bool:
    acc = getattr(cardinal, 'account', None) if cardinal else None
    if not acc:
        acc = getattr(cardinal_instance, 'account', None) if cardinal_instance else None
    if not acc:
        return False
    try:
        oid = str(order_id).strip().lstrip('#')
        acc.refund(oid)
        logger.info(f"[{NAME}] Возврат средств по заказу #{oid} успешно выполнен")
        return True
    except Exception as e:
        logger.error(f"[{NAME}] Ошибка возврата средств #{order_id}: {e}")
        return False

def _set_funpay_lot_active(cardinal, lot_id: str | int, active: bool) -> bool:
    if active:
        pw_ok, pw_err = _is_playwright_ready()
        if not pw_ok:
            logger.warning(f"[{NAME}] Включение лота #{lot_id} на FunPay заблокировано: Chromium/Playwright не готов ({pw_err})")
            return False
    acc = getattr(cardinal, 'account', None) if cardinal else None
    if not acc:
        acc = getattr(cardinal_instance, 'account', None) if cardinal_instance else None
    if not acc:
        return False
    try:
        lf = acc.get_lot_fields(int(lot_id))
        if getattr(lf, "active", None) == active:
            return True
        lf.active = bool(active)
        renew = getattr(lf, "renew_fields", None)
        if callable(renew):
            renewed = renew()
            if renewed is not None:
                lf = renewed
        acc.save_lot(lf)
        logger.info(f"[{NAME}] Статус лота #{lot_id} на FunPay изменён: active={active}")
        return True
    except Exception as e:
        logger.warning(f"[{NAME}] Ошибка изменения активности лота #{lot_id} на FunPay: {e}")
        return False

def _deactivate_funpay_lot(cardinal, lot_id: str | int) -> bool:
    return _set_funpay_lot_active(cardinal, lot_id, False)

def _delete_funpay_lot(cardinal, lot_id: str | int) -> bool:
    acc = getattr(cardinal, 'account', None) if cardinal else None
    if not acc:
        acc = getattr(cardinal_instance, 'account', None) if cardinal_instance else None
    if not acc:
        return False
    try:
        lid_int = int(str(lot_id).strip().lstrip('#'))
        if hasattr(acc, "delete_lot"):
            acc.delete_lot(lid_int)
        else:
            try:
                from FunPayAPI.types import LotFields
                acc.save_lot(LotFields(lid_int, {"csrf_token": getattr(acc, "csrf_token", ""), "offer_id": lid_int, "deleted": "1"}))
            except Exception:
                acc.method("post", "https://funpay.com/lots/offerEdit", {"csrf_token": getattr(acc, "csrf_token", ""), "offer_id": lid_int, "deleted": "1"})
        logger.info(f"[{NAME}] Лот #{lot_id} удалён с FunPay")
        return True
    except Exception as e:
        logger.warning(f"[{NAME}] Ошибка удаления лота #{lot_id} с FunPay: {e}")
        return False

_processed_orders_list: list[str] = []
_processed_orders: set[str] = set()
_processed_orders_lock = threading.Lock()

def _load_processed_orders() -> None:
    global _processed_orders_list, _processed_orders
    with _processed_orders_lock:
        if os.path.exists(PROCESSED_ORDERS_FILE):
            try:
                with open(PROCESSED_ORDERS_FILE, "r", encoding="utf-8") as f:
                    data = json.load(f)
                if isinstance(data, list):
                    _processed_orders_list = [str(x).strip().lstrip('#') for x in data[-2000:] if x]
                    _processed_orders = set(_processed_orders_list)
            except Exception as e:
                logger.warning(f"[{NAME}] Ошибка чтения {PROCESSED_ORDERS_FILE}: {e}")

def _mark_order_processed(oid: str) -> None:
    oid = str(oid).strip().lstrip('#')
    if not oid:
        return
    with _processed_orders_lock:
        if oid not in _processed_orders:
            _processed_orders.add(oid)
            _processed_orders_list.append(oid)
            if len(_processed_orders_list) > 2000:
                old = _processed_orders_list.pop(0)
                _processed_orders.discard(old)
            try:
                with open(PROCESSED_ORDERS_FILE, "w", encoding="utf-8") as f:
                    json.dump(_processed_orders_list, f, indent=2)
            except Exception as e:
                logger.error(f"[{NAME}] Ошибка записи {PROCESSED_ORDERS_FILE}: {e}")

def _is_order_processed(oid: str) -> bool:
    oid = str(oid).strip().lstrip('#')
    with _processed_orders_lock:
        return oid in _processed_orders

ORDER_PAID_RE = re.compile(r'оплатил(?:а)?\s+заказ\s*#([A-Za-z0-9]+)', re.IGNORECASE)
_REFUND_RE = re.compile(r'(?:вернул(?:а)?\s+деньги|возврат\s+средств|отменен[оа]?|отменён[оа]?).*?#([A-Za-z0-9]+)', re.IGNORECASE)
_CONFIRM_RE = re.compile(r'(?:подтвердил(?:а)?\s+.*?(?:заказ|завершение|выполнение).*?#([A-Za-z0-9]+)|заказ\s*#([A-Za-z0-9]+)\s*(?:подтвержден|подтверждён|закрыт|завершен|завершён))', re.IGNORECASE)

_EPIC_EXPLICIT_MARKERS = [
    "epic", "эпик", "epic games", "эпик геймс",
    "смена региона epic", "сменить регион epic",
    "epic region", "epic change region"
]
_NON_EPIC_MARKERS = [
    "steam", "стим", "xbox", "playstation", "psn", "spotify", "discord", "battle.net"
]

def _find_lot_for_order(cardinal, order, event=None, order_text: str = "") -> tuple[str | None, dict[str, Any] | None, str]:
    cfg = _load_config()
    lots = _get_lots_dict(cfg)
    if not lots:
        return (None, None, "no_configured_lots")

    texts: list[str] = []
    for s in [
        getattr(order, 'description', None),
        getattr(order, 'title', None),
        getattr(order, 'full_description', None),
        getattr(order, 'subcategory_name', None),
        order_text,
    ]:
        txt = str(s or '').strip()
        if txt and txt not in texts:
            texts.append(txt)
    combined_texts = " ".join(texts).lower()

    candidates: list[tuple[str, str]] = []
    for obj in (event, order):
        if obj is not None:
            lid = getattr(obj, 'lot_id', None)
            if lid is not None and str(lid).strip():
                candidates.append((str(lid).strip(), "event_attribute"))
            lot_obj = getattr(obj, 'lot', None) or getattr(obj, 'offer', None)
            if lot_obj is not None:
                lid2 = getattr(lot_obj, 'id', None)
                if lid2 is not None and str(lid2).strip():
                    candidates.append((str(lid2).strip(), "lot_object"))
    for cand_id, src in candidates:
        if cand_id in lots:
            return (cand_id, lots[cand_id], f"direct_candidate_{src}")

    subcat = getattr(order, 'subcategory', None)
    subcat_id = getattr(subcat, 'id', None) or getattr(order, 'subcategory_id', None)
    subcat_name = str(getattr(subcat, 'name', '') or getattr(order, 'subcategory_name', '') or '').lower()

    is_epic_cat = False
    if subcat_id is not None and str(subcat_id) in FUNPAY_EPIC_CATEGORIES:
        is_epic_cat = True
    elif any(p in subcat_name for p in ("epic games", "epic", "эпик")):
        is_epic_cat = True

    has_epic_marker = any(m in combined_texts for m in _EPIC_EXPLICIT_MARKERS)

    if subcat_id is not None and str(subcat_id) not in FUNPAY_EPIC_CATEGORIES and not is_epic_cat:
        return (None, None, "different_category_id_ignored")

    if not is_epic_cat and not has_epic_marker:
        return (None, None, "not_epic_order_ignored")

    if not is_epic_cat and any(nm in combined_texts for nm in _NON_EPIC_MARKERS):
        return (None, None, "other_platform_order_ignored")

    for lid, lcfg in lots.items():
        ltitle = str(lcfg.get("title") or '').strip().lower()
        if ltitle and not ltitle.startswith("лот ") and not ltitle.startswith("лот #") and len(ltitle) >= 4:
            for t in texts:
                t_low = t.lower()
                if ltitle in t_low or t_low in ltitle:
                    return (lid, lcfg, "config_title_match")

    detected_cc = None
    if any(k in combined_texts for k in ["турци", "лир", " tr", "(tr)", "tr "]):
        detected_cc = "TR"
    elif any(k in combined_texts for k in ["казахстан", "тенге", " kz", "(kz)", "kz "]):
        detected_cc = "KZ"
    elif any(k in combined_texts for k in ["украин", "гривн", " ua", "(ua)", "ua "]):
        detected_cc = "UA"
    elif any(k in combined_texts for k in ["росси", "рубл", " ru", "(ru)", "ru "]):
        detected_cc = "RU"
    elif any(k in combined_texts for k in ["сша", "доллар", " us", "(us)", "usa"]):
        detected_cc = "US"
    elif any(k in combined_texts for k in ["аргентин", "песо", " ar", "(ar)", "ar "]):
        detected_cc = "AR"
    elif any(k in combined_texts for k in ["бразил", " br", "(br)", "br "]):
        detected_cc = "BR"

    if detected_cc:
        matched = [
            (lid, lcfg) for lid, lcfg in lots.items()
            if lcfg.get("country", "").upper() == detected_cc and lcfg.get("enabled", True)
        ]
        if not matched:
            matched = [
                (lid, lcfg) for lid, lcfg in lots.items()
                if lcfg.get("country", "").upper() == detected_cc
            ]
        if len(matched) == 1:
            return (matched[0][0], matched[0][1], f"country_match_{detected_cc}")
        elif len(matched) > 1:
            return (matched[0][0], matched[0][1], f"country_match_{detected_cc}_first")

    return (None, None, "no_matching_lot")

_worker_cond = threading.Condition()
_active_workers_count = 0

def _acquire_worker_slot() -> None:
    global _active_workers_count
    with _worker_cond:
        while True:
            limit = _effective_max_workers(_load_config())
            if _active_workers_count < limit:
                _active_workers_count += 1
                return
            _worker_cond.wait(timeout=2.0)

def _release_worker_slot() -> None:
    global _active_workers_count
    with _worker_cond:
        _active_workers_count = max(0, _active_workers_count - 1)
        _worker_cond.notify_all()

def _cleanup_buyer_session(oid: str) -> None:
    oid = str(oid or "")
    with _sessions_lock:
        to_del = [k for k, v in _buyer_sessions.items() if str(v.get("order_id") or "") == oid]
        for k in to_del:
            _buyer_sessions.pop(k, None)
        _active_sessions[:] = [s for s in _active_sessions if str(s.get("order_id") or "") != oid]

def _run_order_process(cardinal, sess: dict[str, Any]):
    chat_id = sess["chat_id"]
    tokens: EpicAuthTokens | None = sess.get("tokens")
    oauth_client: EpicOAuthClient = sess.get("oauth_client") or EpicOAuthClient()
    login = (tokens.label if tokens else sess.get("login", "")) or "аккаунт"
    country = sess["country"]
    proxies = sess.get("proxies") or []
    lot_id = sess.get("lot_id")
    oid = str(sess.get("order_id", ""))
    buyer_user = sess.get("buyer_username", "")
    cfg = _load_config()

    if not tokens:
        _log_event("order_no_tokens", level=logging.WARNING, order_id=oid)
        sess["step"] = "failed"
        _cleanup_buyer_session(oid)
        return

    if not proxies:
        if sess.get("canceled") or _is_order_terminated(oid) or _is_funpay_order_closed_or_refunded(cardinal, oid):
            oauth_client.logout_session(tokens)
            _cleanup_buyer_session(oid)
            return
        if cfg.get("auto_deactivate_lots", True) and lot_id:
            _deactivate_funpay_lot(cardinal, lot_id)
            lots = _get_lots_dict(cfg)
            if str(lot_id) in lots:
                lots[str(lot_id)]["enabled"] = False
                cfg["lots"] = lots
                _save_config(cfg)
        refund_ok = False
        if cfg.get("auto_refund_enabled", True):
            refund_ok = _try_refund(cardinal, oid)
        _record_stats_operation(
            order_id=oid,
            country=country,
            status="refunded" if refund_ok else "failed",
            buyer=buyer_user,
            login=login,
            reason="Нет прокси",
        )
        msg_key = "no_proxies_refund" if refund_ok else "no_proxies_no_refund"
        _send_buyer_fp_msg(cardinal, chat_id, _render_buyer_msg(msg_key, order_id=oid, country_name=_country_display(country)), buyer_username=buyer_user)
        _log_event("order_refund", level=logging.WARNING, order_id=oid, reason="no_proxies", refund_ok=refund_ok)
        sess["step"] = "failed"
        oauth_client.logout_session(tokens)
        if refund_ok:
            _terminate_buyer_session(oid, reason="auto_refund_no_proxies")
        else:
            _cleanup_buyer_session(oid)
        return

    _log_event("order_process_start", order_id=oid, lot_id=lot_id, login=login, country=country)

    def _is_aborted() -> bool:
        return bool(sess.get("canceled") or _is_order_terminated(oid))

    if _is_aborted() or _is_funpay_order_closed_or_refunded(cardinal, oid):
        oauth_client.logout_session(tokens)
        _cleanup_buyer_session(oid)
        return

    def _balance_confirm_cb(balance_text: str) -> bool:
        if _is_aborted() or _is_funpay_order_closed_or_refunded(cardinal, oid):
            return False
        sess["step"] = "waiting_balance_confirmation"
        sess.pop("balance_confirmed", None)
        sess["balance_event"] = threading.Event()
        sess["balance_prompt_at"] = time.time()
        sess["reminded_balance"] = False
        sess["detected_balance"] = balance_text
        _register_buyer_session(sess)

        warn_msg = _render_buyer_msg(
            "balance_rewards_warning",
            login=login,
            balance_info=balance_text,
            order_id=oid,
            buyer_username=buyer_user,
            country_name=_country_display(country),
        )
        _send_buyer_fp_msg(cardinal, chat_id, warn_msg, buyer_username=buyer_user)
        _log_event("order_balance_warn_prompt", order_id=oid, balance=balance_text)

        got = sess["balance_event"].wait(timeout=300)
        if _is_aborted() or _is_funpay_order_closed_or_refunded(cardinal, oid):
            return False
        if got:
            is_conf = bool(sess.get("balance_confirmed", False))
            sess["step"] = "processing"
            _log_event("order_balance_response", order_id=oid, confirmed=is_conf)
            return is_conf
        sess["step"] = "failed"
        return False

    def _region_code_cb(is_retry: bool = False) -> str | None:
        if _is_aborted() or _is_funpay_order_closed_or_refunded(cardinal, oid):
            return None
        sess["step"] = "waiting_region_code"
        sess.pop("region_code", None)
        sess["region_code_event"] = threading.Event()
        sess["region_code_prompt_at"] = time.time()
        sess["reminded_region_code"] = False
        _register_buyer_session(sess)

        msg_key = "region_code_retry" if is_retry else "region_code_request"
        req_msg = _render_buyer_msg(
            msg_key,
            login=login,
            order_id=oid,
            buyer_username=buyer_user,
            country_name=_country_display(country),
        )
        _send_buyer_fp_msg(cardinal, chat_id, req_msg, buyer_username=buyer_user)
        _log_event("order_region_code_prompt", order_id=oid, login=login, retry=is_retry)

        got = sess["region_code_event"].wait(timeout=300)
        if _is_aborted() or _is_funpay_order_closed_or_refunded(cardinal, oid):
            return None
        if got:
            code = sess.get("region_code", "")
            sess["step"] = "processing"
            _log_event("order_region_code_received", order_id=oid)
            return code
        sess["step"] = "failed"
        return None

    result: AccountRegionResult | None = None
    _acquire_worker_slot()
    try:
        if _is_aborted() or _is_funpay_order_closed_or_refunded(cardinal, oid):
            return
        if _country_matches_text(tokens.current_country, country):
            result = AccountRegionResult(login=login, status=RegionResult.ALREADY, new_region=country)
        else:
            proxy_pool = ProxyPool(proxies)
            max_proxy_tries = min(3, max(1, len(proxy_pool)))
            for attempt_idx in range(1, max_proxy_tries + 1):
                if _is_aborted() or _is_funpay_order_closed_or_refunded(cardinal, oid):
                    return
                chosen_proxy = proxy_pool.get_next()
                if not chosen_proxy:
                    break

                candidate_urls = [chosen_proxy]
                alt_scheme_url = _toggle_proxy_scheme(chosen_proxy)
                if alt_scheme_url and alt_scheme_url != chosen_proxy:
                    candidate_urls.append(alt_scheme_url)

                for scheme_idx, eff_proxy in enumerate(candidate_urls):
                    if _is_aborted() or _is_funpay_order_closed_or_refunded(cardinal, oid):
                        return
                    automation = EpicRegionAutomation(
                        tokens=tokens,
                        oauth_client=oauth_client,
                        country_code=country,
                        proxy_url=eff_proxy,
                        balance_confirm_provider=_balance_confirm_cb,
                        region_code_provider=_region_code_cb,
                        timeout=float(cfg.get("request_timeout", 45.0)),
                    )
                    result = automation.run()
                    if _is_aborted():
                        return
                    err_low_res = str(result.error or "").lower()
                    is_transport_err = any(k in err_low_res for k in (
                        "err_empty_response",
                        "err_proxy_",
                        "err_tunnel_",
                        "err_connection_",
                        "timeout",
                        "timed out",
                        "socks",
                        "мост",
                    ))
                    if (
                        result.status == RegionResult.FAIL_SESSION
                        and is_transport_err
                        and scheme_idx + 1 < len(candidate_urls)
                        and "cloudflare" not in err_low_res
                    ):
                        _log_event(
                            "order_proxy_scheme_fallback",
                            level=logging.WARNING,
                            order_id=oid,
                            from_proxy=eff_proxy,
                            to_proxy=candidate_urls[scheme_idx + 1],
                            reason=result.error,
                        )
                        continue
                    break

                if result and result.status in (RegionResult.FAIL_SESSION, RegionResult.FAIL_VPN_PROXY) and attempt_idx < max_proxy_tries:
                    _log_event(
                        "order_proxy_retry",
                        level=logging.WARNING,
                        order_id=oid,
                        attempt=attempt_idx,
                        proxy=chosen_proxy,
                        reason=result.error,
                    )
                    proxy_pool.ban(chosen_proxy)
                    continue
                break

            if result is None:
                result = AccountRegionResult(login=login, status=RegionResult.ERROR, error="Не удалось подобрать рабочий прокси")
    finally:
        _release_worker_slot()
        oauth_client.logout_session(tokens)

    if _is_aborted() or _is_funpay_order_closed_or_refunded(cardinal, oid):
        _cleanup_buyer_session(oid)
        return

    if result.is_success:
        st_tag = "already" if result.status == RegionResult.ALREADY else "ok"
        _record_stats_operation(order_id=oid, country=country, status=st_tag, buyer=buyer_user, login=login)
        sess["step"] = "finished"

        if result.status == RegionResult.ALREADY:
            msg_key = "already_target_region"
        else:
            msg_key = "success"

        success_msg = _render_buyer_msg(
            msg_key,
            country_name=_country_display(country),
            order_id=oid,
            login=login,
            buyer_username=buyer_user
        )
        _send_buyer_fp_msg(cardinal, chat_id, success_msg, buyer_username=buyer_user)
        _log_event("order_success", order_id=oid, login=login, country=country)
        _notify_tg(
            f"✅ <b>Заказ #{oid} успешно выполнен!</b>\n\n"
            f"• Покупатель: <b>{buyer_user or '?'}</b>\n"
            f"• Аккаунт: <code>{login}</code>\n"
            f"• Новый регион: <b>{_country_display(country)}</b>",
            ntype="success"
        )
    else:
        sess["step"] = "failed"

        fail_reason = str(result.error or "").strip() or "Epic Games отклонил запрос смены региона"
        fail_reason_clean = fail_reason.split("╔")[0].strip().splitlines()[0].strip() if fail_reason else "Epic Games отклонил запрос смены региона"
        fail_low = fail_reason_clean.lower().replace("\u2019", "'")
        is_internal_browser_err = any(
            k in fail_low
            for k in (
                "browsertype.launch",
                "executable doesn't exist",
                "chrome-headless-shell",
                "ms-playwright",
                "playwright install",
                "shared libraries",
                "missing dependencies",
            )
        )
        buyer_fail_reason = (
            "Временная техническая ошибка сервиса смены региона. Попробуйте позже."
            if is_internal_browser_err
            else fail_reason_clean
        )
        refund_ok = False
        is_cooldown = (result.status == RegionResult.FAIL_COOLDOWN)
        is_balance_cancel = (result.status == RegionResult.FAIL_BALANCE_CANCEL)

        if cfg.get("auto_refund_enabled", True):
            refund_ok = _try_refund(cardinal, oid)

        _record_stats_operation(
            order_id=oid,
            country=country,
            status="refunded" if refund_ok else "failed",
            buyer=buyer_user,
            login=login,
            reason=fail_reason_clean,
        )

        refund_text = "💸 Мы оформили автоматический возврат средств за ваш заказ." if refund_ok else "Пожалуйста, свяжитесь с продавцом для возврата средств."

        if is_cooldown:
            fail_msg = _render_buyer_msg("cooldown_limit_refund" if refund_ok else "cooldown_limit_no_refund", order_id=oid, login=login)
        elif is_balance_cancel:
            fail_msg = _render_buyer_msg("balance_cancelled", order_id=oid, refund_text=refund_text)
        else:
            fail_msg = _render_buyer_msg("error_refund" if refund_ok else "error_no_refund", order_id=oid, reason=buyer_fail_reason, login=login)

        _send_buyer_fp_msg(cardinal, chat_id, fail_msg, buyer_username=buyer_user)
        _log_event("order_failed", level=logging.WARNING, order_id=oid, login=login, reason=fail_reason_clean, refund_ok=refund_ok)
        _notify_tg(
            f"💸 <b>{'Автовозврат выполнен' if refund_ok else 'Заказ отменён'} · Заказ #{oid}</b>\n\n"
            f"• Покупатель: <b>{buyer_user or '?'}</b>\n"
            f"• Аккаунт: <code>{login}</code>\n"
            f"• Причина: {html.escape(fail_reason_clean)}",
            ntype="error"
        )
        if refund_ok:
            _terminate_buyer_session(oid, reason="auto_refund")
            return

    _cleanup_buyer_session(oid)

def _issue_activation_link_and_poll(cardinal, sess: dict[str, Any], is_refresh: bool = False):
    oid = str(sess.get("order_id", ""))
    chat_id = sess.get("chat_id")
    buyer_user = sess.get("buyer_username", "")
    country = sess.get("country", "TR")
    country_name = _country_display(country)
    proxies = sess.get("proxies") or []
    cfg = _load_config()

    oauth_client: EpicOAuthClient = sess.get("oauth_client")
    if oauth_client is None:
        oauth_client = EpicOAuthClient(
            proxy_url=proxies[0] if proxies else None,
            timeout=max(15.0, float(cfg.get("connect_timeout", 15.0)) + 5.0),
        )
        sess["oauth_client"] = oauth_client

    if sess.get("canceled") or _is_order_terminated(oid) or _is_funpay_order_closed_or_refunded(cardinal, oid):
        _cleanup_buyer_session(oid)
        return

    dev_auth: DeviceAuthSession | None = None
    last_err = None
    for attempt in range(2):
        if sess.get("canceled") or _is_order_terminated(oid):
            _cleanup_buyer_session(oid)
            return
        try:
            dev_auth = oauth_client.create_device_authorization()
            break
        except Exception as e:
            last_err = e
            logger.warning(f"[{NAME}] Ошибка создания ссылки активации (заказ #{oid}, попытка {attempt + 1}): {e}")
            time.sleep(1.5)

    if sess.get("canceled") or _is_order_terminated(oid) or _is_funpay_order_closed_or_refunded(cardinal, oid):
        _cleanup_buyer_session(oid)
        return

    if not dev_auth:
        err_reason = f"Не удалось создать ссылку подключения Epic Games: {last_err}"
        _log_event("activation_link_failed", level=logging.ERROR, order_id=oid, err=str(last_err)[:120])
        refund_ok = False
        if not is_refresh and cfg.get("auto_refund_enabled", True):
            refund_ok = _try_refund(cardinal, oid)
        if not is_refresh:
            _record_stats_operation(
                order_id=oid,
                country=country,
                status="refunded" if refund_ok else "failed",
                buyer=buyer_user,
                reason=err_reason,
            )
        fail_msg = _render_buyer_msg(
            "error_refund" if refund_ok else "error_no_refund",
            order_id=oid,
            reason=err_reason,
            buyer_username=buyer_user,
        )
        _send_buyer_fp_msg(cardinal, chat_id, fail_msg, buyer_username=buyer_user)
        _notify_tg(
            f"❌ <b>Ошибка генерации ссылки · Заказ #{oid}</b>\n\n"
            f"• Покупатель: <b>{buyer_user or '?'}</b>\n"
            f"• Причина: {err_reason}",
            ntype="error",
        )
        if not is_refresh:
            sess["step"] = "failed"
            if refund_ok:
                _terminate_buyer_session(oid, reason="auto_refund_link_failed")
            else:
                _cleanup_buyer_session(oid)
        return

    my_gen = int(sess.get("activation_generation", 0)) + 1
    sess["activation_generation"] = my_gen
    sess["device_auth"] = dev_auth
    sess["activation_url"] = dev_auth.verification_uri_complete
    sess["activation_sent_at"] = time.time()
    sess["reminded_activation"] = False
    sess["step"] = "waiting_activation"
    check_ev = threading.Event()
    sess["check_now_event"] = check_ev
    _register_buyer_session(sess)

    link_msg = _render_buyer_msg(
        "activation_link",
        activation_url=dev_auth.verification_uri_complete,
        user_code=dev_auth.user_code,
        expires_min=str(dev_auth.expires_minutes),
        country_name=country_name,
        order_id=oid,
        buyer_username=buyer_user,
    )
    _send_buyer_fp_msg(cardinal, chat_id, link_msg, buyer_username=buyer_user)
    _log_event(
        "activation_link_sent",
        order_id=oid,
        country=country,
        refresh=is_refresh,
        expires_in=dev_auth.expires_in,
    )

    if not is_refresh:
        _notify_tg(
            f"🛒 <b>Новый заказ #{oid}</b>\n\n"
            f"• Покупатель: <b>{buyer_user}</b>\n"
            f"• Лот: <b>#{sess.get('lot_id')}</b> ({country_name})\n"
            f"• Ссылка активации Epic Games отправлена, ожидаем подтверждения.",
            ntype="order",
        )

    poll_interval = max(6.0, float(dev_auth.interval or 10))
    cancel_ev: threading.Event = sess.get("cancel_event") or threading.Event()
    consecutive_errors = 0

    while (
        not cancel_ev.is_set()
        and not sess.get("canceled")
        and not _is_order_terminated(oid)
        and sess.get("activation_generation") == my_gen
        and sess.get("step") == "waiting_activation"
    ):
        woken = check_ev.wait(timeout=poll_interval)
        if woken:
            check_ev.clear()

        if (
            cancel_ev.is_set()
            or sess.get("canceled")
            or _is_order_terminated(oid)
            or sess.get("activation_generation") != my_gen
            or sess.get("step") != "waiting_activation"
        ):
            return

        manual_trigger = bool(sess.pop("manual_check_requested", False))

        if dev_auth.is_expired:
            if _is_funpay_order_closed_or_refunded(cardinal, oid):
                return
            sess["step"] = "activation_expired"
            sess["expired_at"] = time.time()
            exp_msg = _render_buyer_msg("activation_expired", order_id=oid, country_name=country_name, buyer_username=buyer_user)
            _send_buyer_fp_msg(cardinal, chat_id, exp_msg, buyer_username=buyer_user)
            _log_event("activation_link_expired", level=logging.INFO, order_id=oid)
            return

        try:
            status, tokens, err_detail = oauth_client.poll_device_code(dev_auth.device_code)
            if status == "pending" and manual_trigger:
                time.sleep(2.5)
                status, tokens, err_detail = oauth_client.poll_device_code(dev_auth.device_code)
            consecutive_errors = 0
        except Exception as poll_err:
            consecutive_errors += 1
            logger.warning(f"[{NAME}] Ошибка опроса device_code (заказ #{oid}): {poll_err}")
            if consecutive_errors >= 8:
                sess["step"] = "activation_expired"
                sess["expired_at"] = time.time()
                return
            continue

        if status == "ok" and tokens is not None:
            if sess.get("canceled") or _is_funpay_order_closed_or_refunded(cardinal, oid):
                oauth_client.logout_session(tokens)
                _cleanup_buyer_session(oid)
                return
            sess["step"] = "processing"
            oauth_client.upgrade_to_launcher_token(tokens)
            oauth_client.get_account_info(tokens)
            sess["tokens"] = tokens
            sess["login"] = tokens.label
            _register_buyer_session(sess)

            conn_msg = _render_buyer_msg(
                "activation_connected",
                login=tokens.label,
                country_name=country_name,
                order_id=oid,
                buyer_username=buyer_user,
            )
            _send_buyer_fp_msg(cardinal, chat_id, conn_msg, buyer_username=buyer_user)
            _log_event(
                "activation_confirmed",
                order_id=oid,
                login=tokens.label,
                current_country=tokens.current_country or "?",
                target_country=country,
            )
            _run_order_process(cardinal, sess)
            return

        if status == "slow_down":
            poll_interval = min(20.0, poll_interval + 4.0)
            continue

        if status == "expired":
            sess["step"] = "activation_expired"
            sess["expired_at"] = time.time()
            exp_msg = _render_buyer_msg("activation_expired", order_id=oid, country_name=country_name, buyer_username=buyer_user)
            _send_buyer_fp_msg(cardinal, chat_id, exp_msg, buyer_username=buyer_user)
            _log_event("activation_link_expired", level=logging.INFO, order_id=oid, reason=err_detail)
            return

        if status == "pending":
            if manual_trigger:
                pend_msg = _render_buyer_msg(
                    "activation_pending",
                    activation_url=dev_auth.verification_uri_complete,
                    order_id=oid,
                    buyer_username=buyer_user,
                )
                _send_buyer_fp_msg(cardinal, chat_id, pend_msg, buyer_username=buyer_user)
            continue

        consecutive_errors += 1
        logger.warning(f"[{NAME}] Ошибка device_code (заказ #{oid}): {err_detail}")
        if consecutive_errors >= 5:
            sess["step"] = "activation_expired"
            sess["expired_at"] = time.time()
            exp_msg = _render_buyer_msg("activation_expired", order_id=oid, country_name=country_name, buyer_username=buyer_user)
            _send_buyer_fp_msg(cardinal, chat_id, exp_msg, buyer_username=buyer_user)
            return

def _process_incoming_order(cardinal, order, event=None, order_text: str = ""):
    global cardinal_instance
    if cardinal_instance is None:
        cardinal_instance = cardinal
    cfg = _load_config()
    if not cfg.get("plugin_enabled", True):
        return
    pw_ok, pw_err = _is_playwright_ready()
    if not pw_ok:
        _log_event("order_blocked_no_playwright", level=logging.ERROR, reason=pw_err)
        return
    oid = str(getattr(order, 'id', '') or getattr(event, 'order_id', '') or getattr(event, 'id', '') or '').strip().lstrip('#')
    if not oid or _is_order_processed(oid) or _is_order_terminated(oid):
        return
    ord_status = getattr(order, 'status', None) or getattr(event, 'status', None)
    ord_status_name = str(getattr(ord_status, 'name', ord_status) or '').upper()
    if ord_status_name in ('CLOSED', 'REFUNDED', 'PARTIALLY_REFUNDED', '1', '2', '3'):
        _terminate_buyer_session(oid, reason=f"incoming_already_{ord_status_name}")
        return

    buyer_name = str(
        getattr(order, 'buyer_username', None)
        or getattr(event, 'buyer_username', None)
        or getattr(event, 'user_name', None)
        or '?'
    ).strip()
    buyer_id = getattr(order, 'buyer_id', None) or getattr(event, 'buyer_id', None) or getattr(event, 'user_id', None)

    _log_event("order_received", order_id=oid, buyer=buyer_name)
    lot_id, lot_cfg, match_reason = _find_lot_for_order(cardinal, order, event, order_text)
    if not lot_id or not lot_cfg:
        _log_event("order_miss", level=logging.INFO, order_id=oid, reason=match_reason)
        return

    country = lot_cfg.get("country", "TR")
    if not lot_cfg.get("enabled", False):
        _log_event("lot_disabled", level=logging.WARNING, order_id=oid, lot_id=lot_id)
        return

    chat_id = getattr(order, 'chat_id', None) or getattr(event, 'chat_id', None)
    if (not chat_id or not str(chat_id).isdigit()) and getattr(cardinal, 'account', None):
        if buyer_name and buyer_name != '?':
            try:
                chat = cardinal.account.get_chat_by_name(buyer_name, True)
                if chat and getattr(chat, 'id', None):
                    chat_id = int(chat.id)
            except Exception:
                pass
        if not chat_id:
            try:
                full_ord = cardinal.account.get_order(oid)
                cid = getattr(full_ord, 'chat_id', None)
                if cid and str(cid).isdigit():
                    chat_id = int(cid)
                elif cid:
                    chat_id = cid
                if not buyer_name or buyer_name == '?':
                    buyer_name = str(getattr(full_ord, 'buyer_username', '?') or '?')
            except Exception:
                pass

    if not chat_id and not (buyer_name and buyer_name != '?'):
        _log_event("order_no_chat_id", level=logging.WARNING, order_id=oid, lot_id=lot_id)
        return

    country_name = _country_display(country)
    proxies = list(lot_cfg.get("proxies") or [])
    if not proxies:
        _mark_order_processed(oid)
        if _is_order_terminated(oid) or _is_funpay_order_closed_or_refunded(cardinal, oid):
            return
        if cfg.get("auto_deactivate_lots", True):
            lot_cfg["enabled"] = False
            cfg["lots"][str(lot_id)] = lot_cfg
            _save_config(cfg)
            _deactivate_funpay_lot(cardinal, lot_id)
        refund_ok = False
        if cfg.get("auto_refund_enabled", True):
            refund_ok = _try_refund(cardinal, oid)
        _record_stats_operation(
            order_id=oid,
            country=country,
            status="refunded" if refund_ok else "failed",
            buyer=buyer_name,
            reason="Нет прокси",
        )
        msg_key = "no_proxies_refund" if refund_ok else "no_proxies_no_refund"
        _send_buyer_fp_msg(cardinal, chat_id, _render_buyer_msg(msg_key, order_id=oid, country_name=country_name), buyer_username=buyer_name)
        _notify_tg(
            f"🛑 <b>Заказ #{oid} отклонён</b>\n\n"
            f"• Лот: <b>#{lot_id}</b> ({country_name})\n"
            f"• Причина: отсутствуют привязанные прокси.",
            ntype="error"
        )
        if refund_ok:
            _terminate_buyer_session(oid, reason="auto_refund_no_proxies")
        return

    sess = {
        "order_id": oid,
        "buyer_username": buyer_name,
        "buyer_id": buyer_id,
        "lot_id": str(lot_id),
        "lot_cfg": lot_cfg,
        "step": "preparing_activation",
        "chat_id": chat_id,
        "country": country,
        "proxies": proxies,
        "created_at": time.time(),
        "activation_generation": 0,
        "refresh_count": 0,
        "cancel_event": threading.Event(),
    }
    _register_buyer_session(sess, buyer_id=buyer_id)
    _mark_order_processed(oid)

    prep_text = _render_buyer_msg(
        "order_received",
        country_name=country_name,
        order_id=oid,
        buyer_username=buyer_name,
    )
    _send_buyer_fp_msg(cardinal, chat_id, prep_text, buyer_username=buyer_name)
    _log_event("order_preparing_activation", order_id=oid, chat_id=chat_id, country=country)

    threading.Thread(
        target=_issue_activation_link_and_poll,
        args=(cardinal, sess, False),
        daemon=True,
        name=f"ERC_Activate_{oid}",
    ).start()

def handle_new_order(cardinal, event, *args):
    order = getattr(event, 'order', None) or event
    _process_incoming_order(cardinal, order, event=event)

_recent_processed_msgs: dict[tuple[str, str], float] = {}
_processed_msgs_lock = threading.Lock()

def handle_new_message(cardinal, event, *args):
    global cardinal_instance
    if cardinal_instance is None:
        cardinal_instance = cardinal
    cfg = _load_config()
    if not cfg.get("plugin_enabled", True):
        return
    pw_ok, _ = _is_playwright_ready()
    if not pw_ok:
        return

    chat_obj = getattr(event, 'chat', None)
    message_obj = getattr(event, 'message', None)
    my_id = getattr(getattr(cardinal, 'account', None), 'id', None)

    if chat_obj is not None:
        if getattr(chat_obj, 'last_by_bot', False):
            return
        chat_id = getattr(chat_obj, 'id', None)
        chat_name = getattr(chat_obj, 'name', None)
        author = chat_name
        author_id = None
        msg_text = str(getattr(chat_obj, 'last_message_text', '') or '').strip()
    elif message_obj is not None:
        if getattr(message_obj, 'by_bot', False):
            return
        author_id = getattr(message_obj, 'author_id', None)
        if my_id is not None and author_id is not None and str(author_id) == str(my_id):
            return
        chat_id = getattr(message_obj, 'chat_id', None)
        chat_name = getattr(message_obj, 'chat_name', None) or getattr(event, 'chat_name', None)
        author = getattr(message_obj, 'author', None) or getattr(message_obj, 'author_name', None)
        msg_text = str(getattr(message_obj, 'text', '') or getattr(message_obj, 'content', '') or '').strip()
    else:
        if getattr(event, 'by_bot', False) or getattr(event, 'last_by_bot', False):
            return
        author_id = getattr(event, 'author_id', None)
        if my_id is not None and author_id is not None and str(author_id) == str(my_id):
            return
        chat_id = getattr(event, 'chat_id', None) or getattr(event, 'id', None)
        chat_name = getattr(event, 'chat_name', None) or getattr(event, 'name', None)
        author = getattr(event, 'author', None) or getattr(event, 'author_name', None)
        msg_text = str(getattr(event, 'text', '') or getattr(event, 'last_message_text', '') or getattr(event, 'content', '') or '').strip()

    if not msg_text:
        return

    dedup_key = (str(chat_id or '?'), msg_text)
    now_ts = time.time()
    with _processed_msgs_lock:
        old_k = [k for k, t in _recent_processed_msgs.items() if (now_ts - t) > 60]
        for k in old_k:
            _recent_processed_msgs.pop(k, None)
        if dedup_key in _recent_processed_msgs and (now_ts - _recent_processed_msgs[dedup_key]) < 8.0:
            return
        _recent_processed_msgs[dedup_key] = now_ts

    author_str = str(author or '').strip().lower()
    chat_name_str = str(chat_name or '').strip().lower()
    msg_low = msg_text.lower()

    m_ref = _REFUND_RE.search(msg_text)
    if m_ref:
        ref_oid = m_ref.group(1).strip()
        logger.info(f"[{NAME}] Обнаружено сообщение о возврате средств по заказу #{ref_oid}")
        _terminate_buyer_session(ref_oid, reason="chat_refund_notice", chat_id=chat_id)
        return

    m_conf = _CONFIRM_RE.search(msg_text)
    if m_conf:
        conf_oid = next((g for g in m_conf.groups() if g), "").strip()
        if conf_oid:
            logger.info(f"[{NAME}] Обнаружено сообщение о подтверждении/закрытии заказа #{conf_oid}")
            _terminate_buyer_session(conf_oid, reason="chat_confirm_notice", chat_id=chat_id)
            return

    is_system_msg = (
        author_str in ('funpay', 'system', 'фанпей')
        or chat_name_str in ('funpay', 'system')
        or msg_text.startswith('FunPay:')
        or 'оплатил заказ #' in msg_low
        or 'оплатила заказ #' in msg_low
        or 'подтвердить выполнение заказа' in msg_low
        or 'вернул деньги' in msg_low
        or 'возврат средств' in msg_low
        or 'служба поддержки funpay' in msg_low
    )

    m = ORDER_PAID_RE.search(msg_text)
    if m:
        oid = m.group(1).strip()
        if not _is_order_processed(oid) and not _is_order_terminated(oid):
            full_ord = None
            if getattr(cardinal, 'account', None):
                try:
                    full_ord = cardinal.account.get_order(oid)
                except Exception:
                    pass
            order_obj = full_ord or SimpleNamespace(id=oid, chat_id=chat_id, description=msg_text, buyer_username=chat_name or author)
            _process_incoming_order(cardinal, order_obj, event=event, order_text=msg_text)
        return

    if is_system_msg:
        sess_chk = _find_buyer_session(chat_id=chat_id, chat_name=chat_name, author=author, author_id=author_id)
        if sess_chk:
            chk_oid = str(sess_chk.get("order_id", "")).strip().lstrip('#')
            if any(w in msg_low for w in ('вернул', 'возврат', 'подтвердил', 'закрыт', 'отменен', 'отменён')):
                _terminate_buyer_session(chk_oid, reason="chat_system_msg_closure", chat_id=chat_id)
        return

    sess = _find_buyer_session(chat_id=chat_id, chat_name=chat_name, author=author, author_id=author_id)
    if not sess:
        return

    oid = str(sess.get("order_id", "")).strip().lstrip('#')
    if sess.get("canceled") or _is_order_terminated(oid):
        _terminate_buyer_session(oid, reason="terminated_order_filter", chat_id=chat_id)
        return

    if chat_id is not None:
        sess["chat_id"] = chat_id
    oid = str(sess.get("order_id", ""))
    country_name = _country_display(sess.get("country", "TR"))
    step = sess.get("step")

    if step in ("waiting_activation", "activation_expired"):
        clean_ans = msg_low.strip()
        wants_new_link = any(w in clean_ans for w in (
            "новая", "новую", "новый", "обнови", "истекла", "истёк", "истек",
            "протухла", "не работает ссылка", "new", "refresh",
        )) or clean_ans in ("ссылка", "ссылку", "дай ссылку")

        if wants_new_link:
            ref_cnt = int(sess.get("refresh_count", 0))
            if ref_cnt >= EPIC_ACTIVATION_MAX_REFRESHES:
                _send_buyer_fp_msg(
                    cardinal,
                    chat_id,
                    "⚠️ Превышен лимит обновлений ссылки подключения. Пожалуйста, дождитесь ответа продавца в этом чате.",
                    buyer_username=sess.get("buyer_username"),
                )
                return
            sess["refresh_count"] = ref_cnt + 1
            sess["step"] = "preparing_activation"
            old_ev = sess.get("check_now_event")
            if isinstance(old_ev, threading.Event):
                old_ev.set()
            _send_buyer_fp_msg(
                cardinal,
                chat_id,
                "⏳ Генерирую новую ссылку для подключения вашего аккаунта Epic Games...",
                buyer_username=sess.get("buyer_username"),
            )
            threading.Thread(
                target=_issue_activation_link_and_poll,
                args=(cardinal, sess, True),
                daemon=True,
                name=f"ERC_ActivateRefresh_{oid}",
            ).start()
            return

        if step == "waiting_activation":
            is_confirm_msg = any(w in clean_ans for w in (
                "подтвердил", "подтвердила", "подтверждено", "готово", "сделал", "сделала",
                "вошел", "вошёл", "вошла", "активировал", "подключил", "нажал",
                "done", "confirmed", "confirm", "ready",
            )) or clean_ans in ("+", "ок", "ok", "да", "yes")
            if is_confirm_msg:
                sess["manual_check_requested"] = True
                ev = sess.get("check_now_event")
                if isinstance(ev, threading.Event):
                    ev.set()
                _log_event("activation_buyer_confirmed_msg", order_id=oid)
        else:
            exp_msg = _render_buyer_msg("activation_expired", order_id=oid, country_name=country_name, buyer_username=sess.get("buyer_username", ""))
            _send_buyer_fp_msg(cardinal, chat_id, exp_msg, buyer_username=sess.get("buyer_username"))

    elif step == "waiting_balance_confirmation":
        clean_ans = msg_low.strip()
        ev = sess.get("balance_event")
        if any(yes_w in clean_ans for yes_w in ("да", "yes", "подтверждаю", "+", "ок", "ok", "продолжить", "меняй", "согласен")):
            sess["balance_confirmed"] = True
            ack_msg = _render_buyer_msg("balance_confirmed", order_id=oid, country_name=country_name)
            _send_buyer_fp_msg(cardinal, chat_id, ack_msg, buyer_username=sess.get("buyer_username"))
            _log_event("order_balance_confirmed_by_buyer", order_id=oid)
            if ev and isinstance(ev, threading.Event):
                ev.set()
        elif any(no_w in clean_ans for no_w in ("нет", "отмена", "cancel", "-", "не надо", "стоп", "stop")):
            sess["balance_confirmed"] = False
            _log_event("order_balance_cancelled_by_buyer", order_id=oid)
            if ev and isinstance(ev, threading.Event):
                ev.set()
        else:
            hint_msg = (
                "⚠️ Пожалуйста, подтвердите решение по смене региона при наличии баланса/наград:\n\n"
                "• Отправьте «<b>да</b>» или «<b>подтверждаю</b>», если вы согласны со списанием средств.\n"
                "• Отправьте «<b>отмена</b>», если хотите отменить заказ."
            )
            _send_buyer_fp_msg(cardinal, chat_id, hint_msg, buyer_username=sess.get("buyer_username"))

    elif step == "waiting_region_code":
        raw_val = msg_text.strip()
        clean_code = re.sub(r'[^A-Za-z0-9]', '', raw_val)
        if len(clean_code) >= 6:
            sess["region_code"] = clean_code[:8]
            ev = sess.get("region_code_event")
            ack_msg = _render_buyer_msg("region_code_received", order_id=oid, country_name=country_name)
            _send_buyer_fp_msg(cardinal, chat_id, ack_msg, buyer_username=sess.get("buyer_username"))
            _log_event("order_region_code_received", order_id=oid)
            if ev and isinstance(ev, threading.Event):
                ev.set()
        else:
            hint_msg = "⚠️ Пожалуйста, отправьте 6-значный проверочный код безопасности из письма Epic Games."
            _send_buyer_fp_msg(cardinal, chat_id, hint_msg, buyer_username=sess.get("buyer_username"))

_stop_inactivity_watcher = threading.Event()

def _inactivity_watcher_loop(cardinal):
    while not _stop_inactivity_watcher.is_set():
        try:
            if _stop_inactivity_watcher.wait(timeout=30):
                break
            cfg = _load_config()
            if not cfg.get("plugin_enabled", True) or not _is_playwright_ready()[0]:
                continue
            remind_enabled = cfg.get("buyer_inactivity_reminders", True)
            now = time.time()
            with _sessions_lock:
                sessions_snapshot = list(_active_sessions)
            for sess in sessions_snapshot:
                step = sess.get("step")
                oid = str(sess.get("order_id", "")).strip().lstrip("#")
                if sess.get("canceled") or _is_order_terminated(oid) or step in ("finished", "failed", "refunded"):
                    _cleanup_buyer_session(oid)
                    continue
                chat_id = sess.get("chat_id")
                buyer_user = sess.get("buyer_username", "")
                country_name = _country_display(sess.get("country", "TR"))
                login = sess.get("login", "")
                created = float(sess.get("created_at", now))

                if step == "activation_expired" and (now - float(sess.get("expired_at", now))) >= 1800:
                    _cleanup_buyer_session(oid)
                    continue
                if (now - created) >= 5400 and step in ("waiting_activation", "activation_expired", "preparing_activation"):
                    _terminate_buyer_session(oid, reason="session_timeout")
                    continue

                if not remind_enabled:
                    continue

                if step == "waiting_activation":
                    sent_at = float(sess.get("activation_sent_at", created))
                    if (now - sent_at) >= 180 and not sess.get("reminded_activation"):
                        if _is_funpay_order_closed_or_refunded(cardinal, oid):
                            continue
                        sess["reminded_activation"] = True
                        msg = _render_buyer_msg(
                            "reminder_activation",
                            order_id=oid,
                            buyer_username=buyer_user,
                            country_name=country_name,
                            activation_url=sess.get("activation_url", ""),
                        )
                        _send_buyer_fp_msg(cardinal, chat_id, msg, buyer_username=buyer_user)
                elif step == "waiting_balance_confirmation":
                    prompt_at = float(sess.get("balance_prompt_at", now))
                    if (now - prompt_at) >= 120 and not sess.get("reminded_balance"):
                        if _is_funpay_order_closed_or_refunded(cardinal, oid):
                            continue
                        sess["reminded_balance"] = True
                        msg = _render_buyer_msg("reminder_balance", order_id=oid, buyer_username=buyer_user, country_name=country_name, login=login)
                        _send_buyer_fp_msg(cardinal, chat_id, msg, buyer_username=buyer_user)
                elif step == "waiting_region_code":
                    prompt_at = float(sess.get("region_code_prompt_at", now))
                    if (now - prompt_at) >= 120 and not sess.get("reminded_region_code"):
                        if _is_funpay_order_closed_or_refunded(cardinal, oid):
                            continue
                        sess["reminded_region_code"] = True
                        msg = _render_buyer_msg("reminder_region_code", order_id=oid, buyer_username=buyer_user, country_name=country_name, login=login)
                        _send_buyer_fp_msg(cardinal, chat_id, msg, buyer_username=buyer_user)
        except Exception as e:
            logger.debug(f"[{NAME}] Ошибка цикла проверки неактивности: {e}")

def _is_authorized(user_id) -> bool:
    if user_id is None:
        return False
    try:
        auth = getattr(getattr(cardinal_instance, 'telegram', None), 'authorized_users', None)
        if isinstance(auth, dict) and auth:
            return user_id in auth or int(user_id) in auth or str(user_id) in auth
    except Exception:
        pass
    return False

def _tg_send(chat_id, text: str, reply_markup=None) -> None:
    if not bot_instance or not chat_id:
        return
    for attempt in range(2):
        try:
            bot_instance.send_message(int(chat_id), text, parse_mode='HTML', reply_markup=reply_markup, disable_web_page_preview=True)
            return
        except Exception as e:
            if attempt == 0:
                time.sleep(0.5)
                continue
            logger.warning(f"[{NAME}] TG send error: {e}")

def _tg_edit(chat_id, message_id, text: str, reply_markup=None) -> None:
    if not bot_instance or not chat_id:
        return
    if not message_id:
        _tg_send(chat_id, text, reply_markup)
        return
    try:
        bot_instance.edit_message_text(text, int(chat_id), int(message_id), parse_mode='HTML', reply_markup=reply_markup, disable_web_page_preview=True)
    except Exception as e:
        if "message is not modified" in str(e).lower():
            return
        logger.debug(f"[{NAME}] TG edit fallback to send: {e}")
        _tg_send(chat_id, text, reply_markup)

def _notify_tg(text: str, ntype: str = "order", reply_markup=None) -> None:
    cfg = _load_config()
    if ntype == "order" and not cfg.get("notify_tg_orders", True):
        return
    if ntype == "success" and not cfg.get("notify_tg_success", True):
        return
    if ntype == "error" and not cfg.get("notify_tg_errors", True):
        return
    targets = []
    if cardinal_instance and getattr(cardinal_instance, 'telegram', None):
        auth = getattr(cardinal_instance.telegram, 'authorized_users', None)
        if isinstance(auth, dict) and auth:
            targets = list(auth.keys())
    if not targets and admin_chat_id:
        targets = [admin_chat_id]
    if not targets or not bot_instance:
        return
    for cid in targets:
        try:
            _tg_send(cid, text, reply_markup=reply_markup)
        except Exception:
            pass

def _make_kb(rows: list[list[tuple[str, str]]]):
    if not tg_types:
        return None
    kb = tg_types.InlineKeyboardMarkup()
    for row in rows:
        kb.row(*[tg_types.InlineKeyboardButton(text, callback_data=data) for text, data in row])
    return kb

def _about_text():
    pw_banner = _playwright_status_banner()
    return (
        f"🧩 <b>Плагин:</b> {NAME}\n"
        f"📦 <b>Версия:</b> {VERSION}\n"
        f"👤 <b>Автор:</b> <a href=\"{CREATOR_URL}\">{CREDITS}</a>\n"
        f"{pw_banner}\n"
        "Выберите раздел ниже."
    )

def _home_kb():
    return _make_kb([
        [("⚙️ Настройки", "erc_settings_panel"), ("ℹ️ Информация", "erc_info")],
        [("⬆️ Обновить плагин", "erc_update_menu"), ("🗑 Удалить", "erc_delete_ask")],
        [("🔙 К списку плагинов", CB_PLUGINS_LIST_OPEN)],
    ])

def _open_home(chat_id, message_id=None):
    _waiting.pop(chat_id, None)
    _tg_edit(chat_id, message_id, _about_text(), _home_kb()) if message_id else _tg_send(chat_id, _about_text(), _home_kb())

def _info_text():
    return (
        "ℹ️ <b>Информация</b>\n\n"
        f"Официальные ссылки {NAME}:\n\n"
        "• <b>Инструкция</b> — подробное руководство по настройке и запуску.\n"
        "• <b>Чат</b> — помощь и общение разработчиков.\n"
        "• <b>Канал</b> — новости и анонсы обновлений."
    )

def _info_kb():
    if not tg_types:
        return None
    kb = tg_types.InlineKeyboardMarkup()
    kb.row(tg_types.InlineKeyboardButton("📖 Инструкция", url=INSTRUCTION_URL))
    kb.row(tg_types.InlineKeyboardButton("💬 Чат", url=GROUP_URL), tg_types.InlineKeyboardButton("📢 Канал", url=CHANNEL_URL))
    kb.row(tg_types.InlineKeyboardButton("👤 Мой Telegram", url=CREATOR_URL))
    kb.add(tg_types.InlineKeyboardButton("◀️ Назад", callback_data="erc_home"))
    return kb

def _open_info(chat_id, message_id=None):
    _waiting.pop(chat_id, None)
    _tg_edit(chat_id, message_id, _info_text(), _info_kb()) if message_id else _tg_send(chat_id, _info_text(), _info_kb())

_stop_update_watcher = threading.Event()
_wake_update_watcher = threading.Event()
_update_check_lock = threading.Lock()
_auto_updated_version = ""
_notified_update_version = ""
_last_update_check_ts = 0.0
_UPDATE_CHECK_INTERVAL_SEC = 1800.0

def _update_menu_text():
    cfg = _load_config()
    auto_upd = bool(cfg.get("auto_update_enabled", False))
    notify_upd = bool(cfg.get("notify_new_version", False))
    return (
        f"⬆️ <b>Обновление {NAME}</b>\n\n"
        f"Текущая версия: <b>v{VERSION}</b>\n"
        f"• Автообновление: <b>{'🟢 ВКЛ' if auto_upd else '🔴 ВЫКЛ'}</b>\n"
        f"• Уведомления о новых версиях: <b>{'🟢 ВКЛ' if notify_upd else '🔴 ВЫКЛ'}</b>"
    )

def _update_menu_kb():
    cfg = _load_config()
    auto_upd = bool(cfg.get("auto_update_enabled", False))
    notify_upd = bool(cfg.get("notify_new_version", False))
    return _make_kb([
        [("📥 Обновить локально", "erc_update_local")],
        [("🌐 Обновить онлайн", "erc_update_online")],
        [(f"🔄 Автообновление: {'🟢 ВКЛ' if auto_upd else '🔴 ВЫКЛ'}", "erc_tgl_auto_update")],
        [(f"🔔 Уведомление об обновлениях: {'🟢 ВКЛ' if notify_upd else '🔴 ВЫКЛ'}", "erc_tgl_update_notify")],
        [("◀️ Назад", "erc_home")],
    ])

def _open_update_menu(chat_id, message_id=None):
    _waiting.pop(chat_id, None)
    _tg_edit(chat_id, message_id, _update_menu_text(), _update_menu_kb()) if message_id else _tg_send(chat_id, _update_menu_text(), _update_menu_kb())

def _plugin_version_key(value):
    nums = [int(x) for x in re.findall(r'\d+', str(value or ''))[:4]]
    nums.extend([0] * (4 - len(nums)))
    return tuple(nums[:4])

def _trigger_cardinal_restart(chat_id, message_id=None):
    if message_id:
        try:
            _tg_edit(chat_id, message_id, "🔄 <b>Перезапускаю FunPay Cardinal...</b>", None)
        except Exception:
            pass
    else:
        _tg_send(chat_id, "🔄 <b>Перезапускаю FunPay Cardinal...</b>")

    def _do_restart():
        time.sleep(1.0)
        try:
            from Utils import cardinal_tools
            cardinal_tools.restart_program()
            return
        except Exception:
            pass
        try:
            tg = getattr(cardinal_instance, "telegram", None)
            if tg and hasattr(tg, "restart_cardinal"):
                fake_msg = SimpleNamespace(chat=SimpleNamespace(id=int(chat_id)))
                tg.restart_cardinal(fake_msg)
                return
        except Exception:
            pass
        try:
            os.execl(sys.executable, sys.executable, *sys.argv)
        except Exception as e:
            logger.error(f"[{NAME}] Ошибка перезапуска Cardinal: {e}")

    threading.Thread(target=_do_restart, daemon=True, name="ERC_Restart").start()

def _fetch_remote_plugin_source() -> tuple[str | None, str | None, str | None]:
    resp = requests.get(GITHUB_UPDATE_URL, timeout=15)
    if resp.status_code != 200 or not resp.content:
        return None, None, f"код {resp.status_code}"
    source = resp.text
    m = re.search(r'(?m)^\s*VERSION\s*=\s*["\']([^"\']+)["\']', source)
    if not m:
        return None, None, "в файле на GitHub не найдено поле VERSION"
    remote_version = m.group(1).strip()
    try:
        compile(source, "ERC-Plugin.py", "exec")
    except Exception as e:
        return None, None, f"ошибка синтаксиса в файле обновления: {e}"
    return source, remote_version, None

def _install_plugin_source(source: str, prefix: str = "pre-online-update") -> str:
    plugin_file = os.path.abspath(__file__)
    stamp = time.strftime('%Y%m%d-%H%M%S')
    backup_file = plugin_file + f'.{prefix}.{stamp}.bak'
    shutil.copy2(plugin_file, backup_file)
    tmp_file = plugin_file + f'.tmp.{stamp}'
    try:
        with open(tmp_file, "w", encoding="utf-8") as f:
            f.write(source)
        os.replace(tmp_file, plugin_file)
    except Exception:
        try:
            if os.path.exists(tmp_file):
                os.remove(tmp_file)
        except Exception:
            pass
        with open(plugin_file, "w", encoding="utf-8") as f:
            f.write(source)
    return backup_file

def _check_github_update_once() -> None:
    global _auto_updated_version, _notified_update_version, _last_update_check_ts
    cfg = _load_config()
    auto_upd = bool(cfg.get("auto_update_enabled", False))
    notify_upd = bool(cfg.get("notify_new_version", False))
    if not auto_upd and not notify_upd:
        return
    if not bot_instance:
        return
    if not _update_check_lock.acquire(blocking=False):
        return
    try:
        _last_update_check_ts = time.monotonic()
        source, remote_version, err = _fetch_remote_plugin_source()
        if err or not source or not remote_version:
            logger.debug(f"[{NAME}] Проверка обновлений пропущена: {err}")
            return
        if _plugin_version_key(remote_version) <= _plugin_version_key(VERSION):
            return
        if auto_upd:
            if _auto_updated_version == remote_version:
                return
            backup_file = _install_plugin_source(source, prefix="pre-auto-update")
            _auto_updated_version = remote_version
            _notified_update_version = remote_version
            _log_event("auto_update_installed", from_ver=VERSION, to_ver=remote_version, backup=os.path.basename(backup_file))
            text = (
                f"⬆️ <b>Вышло новое обновление {NAME} v{remote_version}</b>\n\n"
                f"Обновление установлено автоматически (была <b>v{VERSION}</b>).\n"
                f"Напишите /restart или нажмите кнопку ниже, чтобы применить обновление."
            )
            kb = _make_kb([[("🔄 /restart", "erc_restart_cardinal")]])
            _notify_tg(text, ntype="update", reply_markup=kb)
        elif notify_upd:
            if _notified_update_version == remote_version:
                return
            _notified_update_version = remote_version
            _log_event("update_available_notified", current_ver=VERSION, remote_ver=remote_version)
            text = (
                f"🔔 <b>Вышло новое обновление {NAME} v{remote_version}</b>\n\n"
                f"Текущая версия: <b>v{VERSION}</b>\n"
                f"Нажмите кнопку ниже, чтобы установить обновление."
            )
            kb = _make_kb([[("🌐 Обновить сейчас", "erc_update_online")]])
            _notify_tg(text, ntype="update", reply_markup=kb)
    except Exception as e:
        logger.debug(f"[{NAME}] Ошибка фоновой проверки обновлений: {e}")
    finally:
        _update_check_lock.release()

def _update_watcher_loop():
    for _ in range(20):
        if _stop_update_watcher.is_set():
            return
        if _wake_update_watcher.is_set():
            break
        time.sleep(1.0)
    while not _stop_update_watcher.is_set():
        _wake_update_watcher.clear()
        try:
            _check_github_update_once()
        except Exception as e:
            logger.debug(f"[{NAME}] Ошибка цикла автообновления: {e}")
        wait_deadline = time.monotonic() + _UPDATE_CHECK_INTERVAL_SEC
        while not _stop_update_watcher.is_set() and time.monotonic() < wait_deadline:
            if _wake_update_watcher.wait(timeout=2.0):
                _wake_update_watcher.clear()
                if (time.monotonic() - _last_update_check_ts) >= 20.0:
                    break

def _online_update_worker(chat_id, message_id=None):
    global _auto_updated_version, _notified_update_version
    _tg_edit(chat_id, message_id, "⏳ <b>Проверка обновлений на GitHub...</b>", _make_kb([[("◀️ Назад", "erc_update_menu")]]))
    try:
        source, remote_version, err = _fetch_remote_plugin_source()
        if err or not source or not remote_version:
            _tg_edit(chat_id, message_id, f"⚠️ Не удалось загрузить обновление с GitHub ({err}).\nРепозиторий: {GITHUB_URL}", _make_kb([[("◀️ Назад", "erc_update_menu")]]))
            return
        if _plugin_version_key(remote_version) <= _plugin_version_key(VERSION):
            _tg_edit(chat_id, message_id, f"✅ <b>У вас уже установлена актуальная версия v{VERSION}.</b>", _make_kb([[("◀️ Назад", "erc_update_menu")]]))
            return
        backup_file = _install_plugin_source(source, prefix="pre-online-update")
        _auto_updated_version = remote_version
        _notified_update_version = remote_version
        text = (
            f"✅ <b>Онлайн-обновление установлено: v{remote_version}!</b>\n\n"
            f"Резервная копия: <code>{os.path.basename(backup_file)}</code>\n"
            f"Напишите /restart или нажмите кнопку ниже для применения."
        )
        _tg_edit(chat_id, message_id, text, _make_kb([
            [("🔄 /restart", "erc_restart_cardinal")],
            [("◀️ В меню", "erc_home")],
        ]))
    except Exception as e:
        _tg_edit(chat_id, message_id, f"❌ Ошибка обновления: {e}", _make_kb([[("◀️ Назад", "erc_update_menu")]]))

def _self_delete(chat_id, message_id=None):
    errors = []
    try:
        shutil.rmtree(STORAGE_DIR, ignore_errors=True)
    except Exception as e:
        errors.append(f"данные: {e}")
    plugin_file = os.path.abspath(__file__)
    try:
        if os.path.exists(plugin_file):
            os.remove(plugin_file)
    except Exception as e:
        errors.append(f"файл: {e}")
    if not errors:
        text = f"✅ <b>Плагин {NAME} успешно удалён.</b>\n\nВыполните команду <code>/restart</code>."
    else:
        text = f"⚠️ <b>Плагин удалён с замечаниями:</b>\n" + "\n".join(errors)
    _tg_edit(chat_id, message_id, text, _make_kb([[("🔙 К списку плагинов", CB_PLUGINS_LIST_OPEN)]]))

def _settings_panel_text(chat_id):
    cfg = _load_config()
    pw_ok, _ = _is_playwright_ready()
    if not pw_ok:
        plugin_state = "⛔ Заблокирован (нет Chromium)"
    else:
        plugin_state = "🟢 Включено" if cfg.get("plugin_enabled", True) else "🔴 Выключено"
    lots = _get_lots_dict(cfg)
    total_lots = len(lots)
    active_lots = sum(1 for l in lots.values() if l.get("enabled", False))
    total_proxies = sum(len(l.get("proxies") or []) for l in lots.values())
    pw_banner = _playwright_status_banner()
    return (
        "⚙️ <b>Панель настроек</b>\n\n"
        f"• Плагин: <b>{plugin_state}</b>\n"
        f"• Лоты: <b>🟢 Активных: {active_lots} / Всего: {total_lots} шт.</b>\n"
        f"• Прокси в базе: <code>{total_proxies}</code> шт.\n"
        f"{pw_banner}\n"
        "Выберите раздел:"
    )

def _settings_panel_kb(chat_id):
    cfg = _load_config()
    lots = _get_lots_dict(cfg)
    rows = [
        [("⚙️ Настройки плагина", "erc_mini_settings")],
        [(f"⭐ Настройка лотов · {len(lots)}", "erc_lots_menu")],
        [("📊 Статистика", "erc_stats")],
        [("◀️ Назад", "erc_home")],
    ]
    return _make_kb(rows)

def _open_settings_panel(chat_id, message_id=None):
    _waiting.pop(chat_id, None)
    text = _settings_panel_text(chat_id)
    kb = _settings_panel_kb(chat_id)
    _tg_edit(chat_id, message_id, text, kb) if message_id else _tg_send(chat_id, text, kb)

def _mini_settings_text(chat_id):
    cfg = _load_config()
    pw_ok, _ = _is_playwright_ready()
    enabled = bool(cfg.get("plugin_enabled", True)) and pw_ok
    warn_balance = cfg.get("warn_balance_rewards", True)
    auto_refund = cfg.get("auto_refund_enabled", True)
    auto_deact = cfg.get("auto_deactivate_lots", True)
    workers = cfg.get("max_workers", 3)
    timeout = cfg.get("request_timeout", 45.0)
    state_label = "🟢 включён" if enabled else ("⛔ заблокирован (нет Chromium)" if not pw_ok else "🔴 выключен")
    pw_banner = _playwright_status_banner()
    return (
        f"⚙️ <b>Параметры плагина</b>\n\n"
        f"• Состояние: <b>{state_label}</b>\n"
        f"• Напоминание о балансе/Rewards: <b>{'🟢 ВКЛ' if warn_balance else '🔴 ВЫКЛ'}</b>\n"
        f"• Автовозврат: <b>{'🟢 ВКЛ' if auto_refund else '🔴 ВЫКЛ'}</b>\n"
        f"• Автодеактивация лотов: <b>{'🟢 ВКЛ' if auto_deact else '🔴 ВЫКЛ'}</b>\n"
        f"• Одновременных смен: <b>{workers}</b>\n"
        f"• Таймаут операций: <b>{int(timeout)} сек</b>\n"
        f"{pw_banner}\n"
        "Выберите категорию настроек:"
    )

def _mini_settings_kb(chat_id):
    cfg = _load_config()
    pw_ok, _ = _is_playwright_ready()
    enabled = bool(cfg.get("plugin_enabled", True)) and pw_ok
    rows = [
        [(f"🧩 Состояние плагина: {'🟢 ВКЛ' if enabled else '🔴 ВЫКЛ'}", "erc_tgl_state")],
    ]
    if not pw_ok:
        rows.append([("🔄 Установить / проверить Chromium", "erc_pw_reinstall")])
    rows.extend([
        [("🛒 Заказы и напоминания", "erc_cat_orders")],
        [("🔔 Уведомления Telegram", "erc_cat_notif")],
        [("📦 Очередь и лимиты", "erc_cat_queue")],
        [("🧰 Обслуживание", "erc_cat_maint")],
        [("◀️ Назад", "erc_settings_panel")],
    ])
    return _make_kb(rows)

def _open_mini_settings(chat_id, message_id=None):
    _waiting.pop(chat_id, None)
    text = _mini_settings_text(chat_id)
    kb = _mini_settings_kb(chat_id)
    _tg_edit(chat_id, message_id, text, kb) if message_id else _tg_send(chat_id, text, kb)

def _orders_menu_text():
    cfg = _load_config()
    warn_balance = cfg.get("warn_balance_rewards", True)
    auto_refund = cfg.get("auto_refund_enabled", True)
    auto_deact = cfg.get("auto_deactivate_lots", True)
    remind_inact = cfg.get("buyer_inactivity_reminders", True)
    return (
        "🛒 <b>Настройки заказов и диалога</b>\n\n"
        f"• Напоминание о балансе/Rewards: <b>{'🟢 ВКЛ' if warn_balance else '🔴 ВЫКЛ'}</b>\n"
        "  <i>(Если на аккаунте есть баланс кошелька или Epic Rewards, бот предупредит покупателя о полном сгорании средств и запросит подтверждение перед сменой региона)</i>\n\n"
        f"• Автовозврат средств: <b>{'🟢 ВКЛ' if auto_refund else '🔴 ВЫКЛ'}</b>\n"
        "  <i>(Автоматический возврат на FunPay при кулдауне 6 месяцев, отсутствии прокси или отмене)</i>\n\n"
        f"• Напоминания при молчании: <b>{'🟢 ВКЛ' if remind_inact else '🔴 ВЫКЛ'}</b>\n"
        "  <i>(Отправлять ненавязчивые напоминания в чат покупателю, если он не подтвердил ссылку или не ввёл код)</i>\n\n"
        f"• Автодеактивация лотов: <b>{'🟢 ВКЛ' if auto_deact else '🔴 ВЫКЛ'}</b>\n"
        "  <i>(Автоматическое скрытие лота на FunPay, если у него закончились рабочие прокси)</i>\n\n"
        "Нажмите на кнопку для изменения параметра:"
    )

def _orders_menu_kb():
    cfg = _load_config()
    warn_balance = cfg.get("warn_balance_rewards", True)
    auto_refund = cfg.get("auto_refund_enabled", True)
    auto_deact = cfg.get("auto_deactivate_lots", True)
    remind_inact = cfg.get("buyer_inactivity_reminders", True)
    rows = [
        [(f"⚠️ Баланс/Rewards: {'🟢 ВКЛ' if warn_balance else '🔴 ВЫКЛ'}", "erc_tgl_warn_balance")],
        [(f"💸 Автовозврат: {'🟢 ВКЛ' if auto_refund else '🔴 ВЫКЛ'}", "erc_tgl_refund")],
        [(f"🔔 Напоминания молчунам: {'🟢 ВКЛ' if remind_inact else '🔴 ВЫКЛ'}", "erc_tgl_inact_remind")],
        [(f"🛑 Автодеактивация лотов: {'🟢 ВКЛ' if auto_deact else '🔴 ВЫКЛ'}", "erc_tgl_deact")],
        [("💬 Шаблоны сообщений", "erc_cat_messages")],
        [("◀️ Назад", "erc_mini_settings")],
    ]
    return _make_kb(rows)

def _open_orders_menu(chat_id, message_id=None):
    _waiting.pop(chat_id, None)
    text = _orders_menu_text()
    kb = _orders_menu_kb()
    _tg_edit(chat_id, message_id, text, kb) if message_id else _tg_send(chat_id, text, kb)

def _messages_menu_text():
    return (
        "💬 <b>Шаблоны сообщений покупателям</b>\n\n"
        "Выберите сообщение для просмотра и изменения текста:"
    )

def _messages_menu_kb():
    rows = []
    for key, label in BUYER_MESSAGE_LABELS.items():
        rows.append([(f"✏️ {label}", f"erc_msg_view:{key}")])
    rows.append([("🔄 Сбросить все шаблоны", "erc_msg_reset_all")])
    rows.append([("◀️ Назад", "erc_cat_orders")])
    return _make_kb(rows)

def _open_messages_menu(chat_id, message_id=None):
    _waiting.pop(chat_id, None)
    text = _messages_menu_text()
    kb = _messages_menu_kb()
    _tg_edit(chat_id, message_id, text, kb) if message_id else _tg_send(chat_id, text, kb)

def _open_msg_editor(chat_id, key, message_id=None):
    _waiting[chat_id] = {"action": "edit_buyer_message", "key": key, "prompt_id": message_id}
    label = BUYER_MESSAGE_LABELS.get(key, key)
    cur = _get_buyer_messages().get(key, "")
    hint = BUYER_MESSAGE_HINTS.get(key, "")
    safe_cur = html.escape(cur)
    text = (
        f"💬 <b>Редактирование сообщения</b>\n"
        f"<b>Тип:</b> {label}\n\n"
        f"<b>Текущий текст:</b>\n"
        f"<pre>{safe_cur}</pre>\n\n"
        f"💡 {hint}\n\n"
        "Отправьте новый текст сообщением в чат или выберите действие ниже:"
    )
    kb = _make_kb([
        [("🔄 Сбросить на стандартный", f"erc_msg_reset_one:{key}")],
        [("◀️ К списку сообщений", "erc_cat_messages")],
    ])
    _tg_edit(chat_id, message_id, text, kb) if message_id else _tg_send(chat_id, text, kb)

def _notif_menu_text():
    cfg = _load_config()
    n_ord = bool(cfg.get("notify_tg_orders", True))
    n_suc = bool(cfg.get("notify_tg_success", True))
    n_err = bool(cfg.get("notify_tg_errors", True))
    all_on = n_ord and n_suc and n_err
    return (
        "🔔 <b>Настройки уведомлений в Telegram</b>\n\n"
        f"• Все уведомления: <b>{'🟢 ВКЛ' if all_on else '🔴 ВЫКЛ'}</b>\n"
        f"• Новые заказы: <b>{'🟢 ВКЛ' if n_ord else '🔴 ВЫКЛ'}</b>\n"
        f"• Успешная смена: <b>{'🟢 ВКЛ' if n_suc else '🔴 ВЫКЛ'}</b>\n"
        f"• Ошибки и возвраты: <b>{'🟢 ВКЛ' if n_err else '🔴 ВЫКЛ'}</b>\n\n"
        "Нажмите на кнопку для переключения:"
    )

def _notif_menu_kb():
    cfg = _load_config()
    n_ord = bool(cfg.get("notify_tg_orders", True))
    n_suc = bool(cfg.get("notify_tg_success", True))
    n_err = bool(cfg.get("notify_tg_errors", True))
    all_on = n_ord and n_suc and n_err
    rows = [
        [(f"🔔 Все уведомления: {'🟢 ВКЛ' if all_on else '🔴 ВЫКЛ'}", "erc_tgl_notif_all")],
        [(f"🛒 Новые заказы: {'🟢 ВКЛ' if n_ord else '🔴 ВЫКЛ'}", "erc_tgl_notif_orders")],
        [(f"✅ Успешная смена: {'🟢 ВКЛ' if n_suc else '🔴 ВЫКЛ'}", "erc_tgl_notif_success")],
        [(f"⚠️ Ошибки и возвраты: {'🟢 ВКЛ' if n_err else '🔴 ВЫКЛ'}", "erc_tgl_notif_errors")],
        [("◀️ Назад", "erc_mini_settings")],
    ]
    return _make_kb(rows)

def _open_notif_menu(chat_id, message_id=None):
    _waiting.pop(chat_id, None)
    text = _notif_menu_text()
    kb = _notif_menu_kb()
    _tg_edit(chat_id, message_id, text, kb) if message_id else _tg_send(chat_id, text, kb)

def _queue_menu_text():
    cfg = _load_config()
    workers = cfg.get("max_workers", 3)
    timeout = cfg.get("request_timeout", 45.0)
    return (
        "📦 <b>Очередь и лимиты</b>\n\n"
        f"• Одновременных смен региона: <b>{workers}</b>\n"
        f"• Таймаут операций: <b>{int(timeout)} сек</b>\n\n"
        "<i>Нажмите на кнопку для изменения:</i>"
    )

def _queue_menu_kb():
    cfg = _load_config()
    workers = cfg.get("max_workers", 3)
    timeout = cfg.get("request_timeout", 45.0)
    rows = [
        [(f"✏️ Число одновременных смен: {workers}", "erc_set_workers")],
        [(f"✏️ Таймаут операций: {int(timeout)}с", "erc_set_timeout")],
        [("◀️ Назад", "erc_mini_settings")],
    ]
    return _make_kb(rows)

def _open_queue_menu(chat_id, message_id=None):
    _waiting.pop(chat_id, None)
    text = _queue_menu_text()
    kb = _queue_menu_kb()
    _tg_edit(chat_id, message_id, text, kb) if message_id else _tg_send(chat_id, text, kb)

def _maint_menu_text():
    pw_ok, pw_info = _get_playwright_status_summary()
    pw_line = (
        f"🟢 готов (<code>{html.escape(pw_info)}</code>)"
        if pw_ok
        else f"🔴 не готов (<code>{html.escape(pw_info[:160])}</code>)"
    )
    return (
        "🧰 <b>Обслуживание плагина</b>\n\n"
        f"• <b>Chromium (Playwright):</b> {pw_line}\n"
        "• <b>Управление конфигурацией</b> — экспорт и импорт файла <code>settings.json</code>\n"
        "• <b>Скачать логи</b> — получить файл <code>erc_plugin.log</code>"
    )

def _maint_menu_kb():
    return _make_kb([
        [("🔄 Проверить / установить Chromium", "erc_pw_reinstall")],
        [("⚙️ Конфигурация (импорт/экспорт)", "erc_maint_cfg_menu")],
        [("📄 Скачать логи", "erc_maint_download_logs")],
        [("◀️ Назад", "erc_mini_settings")],
    ])

def _pw_reinstall_worker(chat_id, message_id=None, back_cb: str = "erc_cat_maint"):
    _tg_edit(
        chat_id,
        message_id,
        "⏳ <b>Проверка и установка браузера Chromium (Playwright)...</b>\n\n"
        "Это может занять 1–2 минуты. Пожалуйста, подождите.",
        _make_kb([[("◀️ Назад", back_cb)]]),
    )
    ok = _ensure_playwright_ready(force=True)
    if ok:
        _, launcher = _get_playwright_status_summary()
        text = (
            "✅ <b>Chromium (Playwright) успешно установлен и проверен!</b>\n\n"
            f"• Режим запуска: <code>{html.escape(launcher or 'chromium')}</code>\n\n"
            "Теперь можно включить плагин и активировать лоты."
        )
        kb = _make_kb([
            [("⚙️ Настройки плагина", "erc_mini_settings")],
            [("⭐ Настройка лотов", "erc_lots_menu")],
            [("◀️ Назад", back_cb)],
        ])
    else:
        _, err = _is_playwright_ready()
        safe_err = html.escape(str(err or "Неизвестная ошибка")[:350])
        text = (
            "⛔ <b>Не удалось установить или запустить Chromium (Playwright).</b>\n\n"
            f"• Причина: <code>{safe_err}</code>\n\n"
            "Запуск плагина и включение лотов остаются заблокированными.\n"
            "Проверьте логи (<code>erc_plugin.log</code>) или установите зависимости вручную:\n"
            f"<code>{html.escape(sys.executable)} -m playwright install chromium</code>"
        )
        kb = _make_kb([
            [("🔄 Повторить установку", "erc_pw_reinstall")],
            [("📄 Скачать логи", "erc_maint_download_logs")],
            [("◀️ Назад", back_cb)],
        ])
    _tg_edit(chat_id, message_id, text, kb)

def _open_maint_menu(chat_id, message_id=None):
    _waiting.pop(chat_id, None)
    text = _maint_menu_text()
    kb = _maint_menu_kb()
    _tg_edit(chat_id, message_id, text, kb) if message_id else _tg_send(chat_id, text, kb)

def _maint_cfg_menu_text():
    return (
        "⚙️ <b>Управление конфигурацией settings.json</b>\n\n"
        "• <b>Скачать конфиг</b> — выгрузить текущие настройки и лоты в файл <code>settings.json</code>\n"
        "• <b>Импортировать конфиг</b> — загрузить ранее сохранённый файл настроек"
    )

def _maint_cfg_menu_kb():
    return _make_kb([
        [("💾 Скачать конфиг (.json)", "erc_maint_export_cfg")],
        [("📥 Импортировать конфиг (.json)", "erc_maint_import_cfg")],
        [("◀️ Назад", "erc_cat_maint")],
    ])

def _open_maint_cfg_menu(chat_id, message_id=None):
    _waiting.pop(chat_id, None)
    text = _maint_cfg_menu_text()
    kb = _maint_cfg_menu_kb()
    _tg_edit(chat_id, message_id, text, kb) if message_id else _tg_send(chat_id, text, kb)

LOTS_PER_PAGE = 5
_lots_page_state: dict[int, int] = {}

def _open_lots_menu(chat_id, message_id=None, page: int | None = None):
    _waiting.pop(chat_id, None)
    cfg = _load_config()
    lots = _get_lots_dict(cfg)
    total_lots = len(lots)
    active_lots = sum(1 for l in lots.values() if l.get("enabled", False))
    lot_items = list(lots.values())
    total_pages = max(1, (total_lots + LOTS_PER_PAGE - 1) // LOTS_PER_PAGE) if total_lots > 0 else 1
    if page is None:
        page = _lots_page_state.get(chat_id, 0)
    page = max(0, min(int(page), total_pages - 1))
    _lots_page_state[chat_id] = page
    page_line = f"\n• Страница: <b>{page + 1} / {total_pages}</b>" if total_pages > 1 else ""
    pw_banner = _playwright_status_banner()
    text = (
        f"⭐ <b>Настройка лотов Epic Games</b>\n\n"
        f"• Всего лотов: <b>{total_lots} шт.</b>\n"
        f"• Активных: <b>🟢 {active_lots}</b> | Выключенных: <b>🔴 {total_lots - active_lots}</b>{page_line}"
        f"{pw_banner}"
    )
    rows: list[list[tuple[str, str]]] = [
        [("🔄 Автодобавление (кат. 2189 и 1229)", "erc_lots_auto"), ("➕ Добавить вручную", "erc_lot_add_wizard")],
    ]
    start = page * LOTS_PER_PAGE
    end = start + LOTS_PER_PAGE
    page_lots = lot_items[start:end]
    for l in page_lots:
        lid = str(l["id"])
        st_ico = "🟢" if l.get("enabled", False) else "🔴"
        cc = l.get("country", "TR")
        px_cnt = len(l.get("proxies") or [])
        lbl = f"{st_ico} #{lid} · {_country_display(cc)} ({px_cnt} px)"
        rows.append([(lbl, f"erc_lot_card:{lid}")])
    if total_pages > 1:
        nav = []
        if page > 0:
            nav.append(("◀️ Пред.", f"erc_lots_page:{page - 1}"))
        nav.append((f"Стр {page + 1}/{total_pages}", "erc_lots_noop"))
        if page < total_pages - 1:
            nav.append(("След. ▶️", f"erc_lots_page:{page + 1}"))
        rows.append(nav)
    rows.append([("◀️ Назад", "erc_settings_panel")])
    kb = _make_kb(rows)
    _tg_edit(chat_id, message_id, text, kb) if message_id else _tg_send(chat_id, text, kb)

def _open_lot_card(chat_id, lot_id: str, message_id=None):
    _waiting.pop(chat_id, None)
    cfg = _load_config()
    lots = _get_lots_dict(cfg)
    lot = lots.get(str(lot_id))
    if not lot:
        _tg_send(chat_id, f"⚠️ Лот #{lot_id} не найден.")
        _open_lots_menu(chat_id, message_id)
        return
    title = html.escape(str(lot.get("title", f"Лот {lot_id}")))
    pw_ok, _ = _is_playwright_ready()
    enabled = bool(lot.get("enabled", True)) and pw_ok
    country = lot.get("country", "TR")
    proxies = lot.get("proxies", [])
    pw_banner = _playwright_status_banner()
    text = (
        f"📦 <b>Настройки лота #{lot_id}</b>\n\n"
        f"• Название: <i>{title}</i>\n"
        f"• Состояние: <b>{'🟢 Включён' if enabled else ('⛔ Заблокирован (нет Chromium)' if not pw_ok else '🔴 Выключен')}</b>\n"
        f"• Целевая страна: <b>{_country_display(country)}</b> (<code>{country}</code>)\n"
        f"• Привязано прокси: <b>{len(proxies)} шт.</b>"
        f"{pw_banner}"
    )
    rows = [
        [(f"🧩 Состояние: {'🟢 ВКЛ' if enabled else '🔴 ВЫКЛ'}", f"erc_lot_tgl:{lot_id}")],
        [(f"🌍 Изменить страну ({country})", f"erc_lot_change_cc:{lot_id}")],
        [(f"🌐 Настройка прокси · {len(proxies)} шт.", f"erc_lot_px_menu:{lot_id}")],
        [("🗑 Удалить лот", f"erc_lot_delete_ask:{lot_id}")],
        [("◀️ К списку лотов", "erc_lots_menu_keep")],
    ]
    kb = _make_kb(rows)
    _tg_edit(chat_id, message_id, text, kb) if message_id else _tg_send(chat_id, text, kb)

def _lot_proxies_menu_text(lot_id: str):
    cfg = _load_config()
    lots = _get_lots_dict(cfg)
    lot = lots.get(str(lot_id)) or {}
    title = lot.get("title", f"Лот {lot_id}")
    country = lot.get("country", "TR")
    proxies = lot.get("proxies", [])
    preview = []
    for i, p in enumerate(proxies[:5], 1):
        preview.append(f"{i}. <code>{_mask_proxy(p)}</code>")
    px_preview = "\n".join(preview) if preview else "<i>(нет привязанных прокси — добавьте для работы смены региона!)</i>"
    if len(proxies) > 5:
        px_preview += f"\n<i>... и ещё {len(proxies) - 5} прокси</i>"
    return (
        f"🌐 <b>Прокси лота #{lot_id}</b>\n\n"
        f"• Лот: <i>{title}</i>\n"
        f"• Страна: <b>{_country_display(country)}</b>\n"
        f"• Всего прокси: <b>{len(proxies)} шт.</b>\n\n"
        f"<b>Привязанные прокси:</b>\n{px_preview}\n\n"
        "💡 Форматы: <code>ip:port</code> или <code>ip:port:user:pass</code>"
    )

def _lot_proxies_menu_kb(lot_id: str):
    cfg = _load_config()
    lots = _get_lots_dict(cfg)
    proxies = (lots.get(str(lot_id)) or {}).get("proxies", [])
    rows = [
        [("➕ Добавить прокси (текст / .txt)", f"erc_lot_add_px:{lot_id}")],
    ]
    if proxies:
        rows.append([("🧪 Тестировать прокси", f"erc_lot_test_px:{lot_id}"), ("💾 Скачать (.txt)", f"erc_lot_export_px:{lot_id}")])
        rows.append([("🗑 Очистить прокси", f"erc_lot_clear_px:{lot_id}")])
    rows.append([("◀️ Назад к лоту", f"erc_lot_card:{lot_id}")])
    return _make_kb(rows)

def _open_lot_proxies_menu(chat_id, lot_id: str, message_id=None):
    _waiting.pop(chat_id, None)
    text = _lot_proxies_menu_text(lot_id)
    kb = _lot_proxies_menu_kb(lot_id)
    _tg_edit(chat_id, message_id, text, kb) if message_id else _tg_send(chat_id, text, kb)

def _open_lot_change_cc(chat_id, lot_id: str, message_id=None):
    _waiting.pop(chat_id, None)
    cfg = _load_config()
    lots = _get_lots_dict(cfg)
    lot = lots.get(str(lot_id)) or {}
    cur_cc = lot.get("country", "TR")
    text = (
        f"🌍 <b>Выбор страны для лота #{lot_id}</b>\n\n"
        f"Текущая страна: <b>{_country_display(cur_cc)}</b> (<code>{cur_cc}</code>)\n\n"
        "Выберите страну из быстрых вариантов или отправьте двухбуквенный код текстом:"
    )
    rows = [
        [("🇹🇷 Турция", f"erc_lot_set_cc:{lot_id}:TR"), ("🇰🇿 Казахстан", f"erc_lot_set_cc:{lot_id}:KZ")],
        [("🇺🇦 Украина", f"erc_lot_set_cc:{lot_id}:UA"), ("🇺🇸 США", f"erc_lot_set_cc:{lot_id}:US")],
        [("🇦🇷 Аргентина", f"erc_lot_set_cc:{lot_id}:AR"), ("🇧🇷 Бразилия", f"erc_lot_set_cc:{lot_id}:BR")],
        [("✍️ Ввести свой код", f"erc_lot_input_cc:{lot_id}")],
        [("◀️ Назад", f"erc_lot_card:{lot_id}")],
    ]
    kb = _make_kb(rows)
    _tg_edit(chat_id, message_id, text, kb) if message_id else _tg_send(chat_id, text, kb)

def _open_stats(chat_id, message_id=None):
    st = _load_stats()
    hist = st.get("history")
    hist_lines = []
    if isinstance(hist, list) and hist:
        for idx, item in enumerate(hist[:5], 1):
            if not isinstance(item, dict):
                continue
            oid = html.escape(str(item.get("order_id") or "?"))
            cc = str(item.get("country") or "").upper()
            st_code = str(item.get("status") or "failed")
            ico = "🟢" if st_code == "ok" else ("ℹ️" if st_code == "already" else ("💸" if st_code == "refunded" else "🔴"))
            tm = html.escape(str(item.get("time") or ""))
            buyer = html.escape(str(item.get("buyer") or item.get("login") or ""))
            cc_lbl = _country_display(cc) if cc else ""
            tail = f" · {buyer}" if buyer else ""
            tm_lbl = f" ({tm})" if tm else ""
            hist_lines.append(f"{idx}. {ico} <code>#{oid}</code> {cc_lbl}{tail}{tm_lbl}")
    hist_block = "\n".join(hist_lines) if hist_lines else "<i>История заказов пока пуста</i>"
    text = (
        "📊 <b>Статистика Epic Region Changer</b>\n\n"
        f"• Всего операций: <b>{st.get('total_operations', 0)}</b>\n"
        f"• Успешно сменено: <b>🟢 {st.get('success', 0)}</b>\n"
        f"• Неудач / отмен: <b>🔴 {st.get('failed', 0)}</b>\n"
        f"• Последняя операция: <code>{st.get('last_operation', 'нет данных')}</code>\n\n"
        f"📜 <b>Последние 5 заказов:</b>\n{hist_block}"
    )
    kb = _make_kb([
        [("🔄 Сбросить статистику", "erc_reset_stats_ask")],
        [("◀️ Назад", "erc_settings_panel")],
    ])
    _tg_edit(chat_id, message_id, text, kb) if message_id else _tg_send(chat_id, text, kb)

def _handle_auto_lots_epic(chat_id, message_id=None):
    if not cardinal_instance or not getattr(cardinal_instance, 'account', None):
        _tg_edit(chat_id, message_id, "⚠️ Аккаунт FunPay в Cardinal не инициализирован.", _make_kb([[("◀️ Назад", "erc_lots_menu")]]))
        return
    _tg_edit(chat_id, message_id, "⏳ <b>Поиск ваших лотов в категориях 2189 и 1229...</b>", _make_kb([[("◀️ Назад", "erc_lots_menu")]]))

    def _worker():
        try:
            account = cardinal_instance.account
            found_lots = []
            for cat_id in (2189, 1229):
                try:
                    c_lots = account.get_my_subcategory_lots(cat_id) or []
                    found_lots.extend(c_lots)
                except Exception as e:
                    logger.warning(f"[{NAME}] get_my_subcategory_lots({cat_id}): {e}")

            if not found_lots and getattr(account, 'id', None):
                try:
                    profile = account.get_user(int(account.id))
                    if profile:
                        for lot in profile.get_lots():
                            sub = getattr(lot, 'subcategory', None)
                            if sub and getattr(sub, 'id', None) in (2189, 1229):
                                found_lots.append(lot)
                except Exception as e:
                    logger.warning(f"[{NAME}] profile.get_lots fallback: {e}")

            if not found_lots:
                _tg_edit(chat_id, message_id, "ℹ️ В категориях 2189 и 1229 не найдено ваших лотов. Добавьте лот вручную по ID.", _make_kb([[("➕ Добавить вручную", "erc_lot_add_wizard"), ("◀️ Назад", "erc_lots_menu")]]))
                return

            cfg = _load_config()
            lots = _get_lots_dict(cfg)
            added_cnt = 0
            already_cnt = 0

            for l in found_lots:
                lid = str(getattr(l, 'id', '') or '')
                if not lid:
                    continue
                if lid in lots:
                    already_cnt += 1
                    continue
                title = str(getattr(l, 'description', None) or getattr(l, 'title', None) or f"Лот {lid}")
                t_low = title.lower()
                cc = "TR"
                if any(k in t_low for k in ["турци", "лир", " tr", "(tr)"]):
                    cc = "TR"
                elif any(k in t_low for k in ["казахстан", "тенге", " kz", "(kz)"]):
                    cc = "KZ"
                elif any(k in t_low for k in ["украин", "гривн", " ua", "(ua)"]):
                    cc = "UA"
                elif any(k in t_low for k in ["росси", "рубл", " ru", "(ru)"]):
                    cc = "RU"
                elif any(k in t_low for k in ["сша", "доллар", " us", "(us)", "usa"]):
                    cc = "US"
                elif any(k in t_low for k in ["аргентин", "песо", " ar", "(ar)"]):
                    cc = "AR"
                elif any(k in t_low for k in ["бразил", " br", "(br)"]):
                    cc = "BR"

                lots[lid] = {
                    "id": lid,
                    "title": title,
                    "enabled": False,
                    "country": cc,
                    "proxies": [],
                }
                added_cnt += 1

            cfg["lots"] = lots
            _save_config(cfg)
            msg = (
                f"✅ <b>Автодобавление лотов (кат. 2189 и 1229) завершено!</b>\n\n"
                f"• Найдено лотов: <b>{len(found_lots)} шт.</b>\n"
                f"• Добавлено новых: <b>{added_cnt} шт.</b>\n"
                f"• Уже было в плагине: <b>{already_cnt} шт.</b>\n\n"
                "<i>Не забудьте добавить рабочие прокси к новым лотам и включить их.</i>"
            )
            _tg_edit(chat_id, message_id, msg, _make_kb([[("⭐ Открыть список лотов", "erc_lots_menu")]]))
        except Exception as e:
            logger.error(f"[{NAME}] Ошибка автодобавления: {e}", exc_info=True)
            _tg_edit(chat_id, message_id, f"❌ Ошибка сканирования: {e}", _make_kb([[("◀️ Назад", "erc_lots_menu")]]))

    threading.Thread(target=_worker, daemon=True).start()

def _start_lot_wizard(chat_id, message_id=None):
    cid = int(chat_id)
    _waiting[cid] = {"action": "wiz_step1_id", "prompt_id": message_id}
    text = (
        "➕ <b>Добавление лота · Шаг 1 из 3</b>\n\n"
        "Введите числовой ID лота FunPay (например: <code>12345678</code>) или ссылку на лот:"
    )
    _tg_edit(cid, message_id, text, _make_kb([[("❌ Отмена", "erc_lots_menu")]]))

def _lot_wizard_ask_country(chat_id, lot_id: str, title: str, message_id=None):
    cid = int(chat_id)
    _waiting[cid] = {"action": "wiz_step2_country", "lot_id": lot_id, "title": title, "prompt_id": message_id}
    safe_title = html.escape(str(title or f"Лот #{lot_id}"))
    text = (
        f"🌍 <b>Добавление лота · Шаг 2 из 3</b>\n\n"
        f"Лот: <code>{html.escape(str(lot_id))}</code>\n"
        f"Название: <i>{safe_title}</i>\n\n"
        "Выберите целевую страну или отправьте её 2-буквенный код текстом (например: <code>TR</code>):"
    )
    rows = [
        [("🇹🇷 Турция", "erc_wiz_cc:TR"), ("🇰🇿 Казахстан", "erc_wiz_cc:KZ")],
        [("🇺🇦 Украина", "erc_wiz_cc:UA"), ("🇺🇸 США", "erc_wiz_cc:US")],
        [("🇦🇷 Аргентина", "erc_wiz_cc:AR"), ("🇧🇷 Бразилия", "erc_wiz_cc:BR")],
        [("❌ Отмена", "erc_lots_menu")],
    ]
    _tg_edit(cid, message_id, text, _make_kb(rows))

def _lot_wizard_ask_proxy(chat_id, lot_id: str, title: str, cc: str, message_id=None):
    cid = int(chat_id)
    _waiting[cid] = {"action": "wiz_step3_proxy", "lot_id": lot_id, "title": title, "country": cc, "prompt_id": message_id}
    text = (
        f"🌐 <b>Добавление лота · Шаг 3 из 3</b>\n\n"
        f"Лот: <code>{html.escape(str(lot_id))}</code> | Страна: <b>{_country_display(cc)}</b>\n\n"
        f"Отправьте список прокси текстом (каждый с новой строки) или загрузите файл <code>.txt</code>:\n\n"
        "<b>Форматы:</b>\n"
        "• <code>ip:port</code>\n"
        "• <code>ip:port:login:password</code>\n"
        "• <code>http://login:password@ip:port</code>\n"
        "• <code>socks5://login:password@ip:port</code>"
    )
    _tg_edit(cid, message_id, text, _make_kb([[("❌ Отмена", "erc_lots_menu")]]))

_last_bad_lot_proxies: dict[str, list[str]] = {}
_pending_rejected_lot_proxies: dict[tuple[int, str], list[str]] = {}

def _run_epic_proxy_batch(proxies: list[str], expected_country: str = "", timeout: float = 12.0) -> list[dict[str, Any]]:
    loop = asyncio.new_event_loop()
    asyncio.set_event_loop(loop)
    async def _go():
        sem = asyncio.Semaphore(5)
        async def _one(p: str):
            async with sem:
                return await check_proxy_for_epic(p, expected_country=expected_country, timeout=timeout)
        return await asyncio.gather(*[_one(p) for p in proxies])
    try:
        return list(loop.run_until_complete(_go()))
    finally:
        loop.close()

def _test_lot_proxies_worker(chat_id, lot_id: str, message_id=None):
    cfg = _load_config()
    lots = _get_lots_dict(cfg)
    lot = lots.get(str(lot_id)) or {}
    proxies = lot.get("proxies", [])
    lot_cc = str(lot.get("country") or "TR").strip().upper()
    if not proxies:
        _tg_edit(chat_id, message_id, f"⚠️ У лота #{lot_id} нет привязанных прокси.", _make_kb([[("◀️ Назад", f"erc_lot_px_menu:{lot_id}")]]))
        return
    _tg_edit(
        chat_id,
        message_id,
        f"⏳ <b>Проверка {len(proxies)} прокси лота #{lot_id} для Epic Games ({_country_display(lot_cc)})...</b>\n"
        "Проверяю доступность Epic, страну IP и риск VPN/хостинга...",
        _make_kb([[("◀️ Назад", f"erc_lot_px_menu:{lot_id}")]]),
    )
    bad_proxies: list[str] = []
    try:
        results = _run_epic_proxy_batch(proxies, expected_country=lot_cc, timeout=12.0)
        good_n = sum(1 for r in results if r["verdict"] == "good")
        warn_n = sum(1 for r in results if r["verdict"] == "warn")
        bad_n = sum(1 for r in results if r["verdict"] == "bad")
        bad_proxies = [r["proxy"] for r in results if r["verdict"] == "bad"]
        _last_bad_lot_proxies[str(lot_id)] = bad_proxies
        lines = [_format_epic_proxy_check_line(r) for r in results]
        det_str = "\n".join(lines[:12])
        if len(lines) > 12:
            det_str += f"\n<i>... и ещё {len(lines) - 12} прокси</i>"
        res_text = (
            f"🧪 <b>Проверка прокси лота #{lot_id} для Epic ({_country_display(lot_cc)}):</b>\n\n"
            f"• Проверено: <b>{len(results)}</b>\n"
            f"• Подходят для Epic: <b>🟢 {good_n}</b>\n"
            f"• С предупреждением (другая страна / DC): <b>🟡 {warn_n}</b>\n"
            f"• Не подходят: <b>🔴 {bad_n}</b>\n\n"
            f"<b>Статус по прокси:</b>\n{det_str}"
        )
    except Exception as e:
        res_text = f"❌ Ошибка проверки: {html.escape(str(e)[:200])}"
    kb_rows: list[list[tuple[str, str]]] = []
    if bad_proxies:
        kb_rows.append([(f"🧹 Удалить неподходящие ({len(bad_proxies)} шт.)", f"erc_lot_prune_bad_px:{lot_id}")])
    kb_rows.append([("🔄 Проверить снова", f"erc_lot_test_px:{lot_id}"), ("◀️ Назад к лоту", f"erc_lot_px_menu:{lot_id}")])
    _tg_edit(chat_id, message_id, res_text, _make_kb(kb_rows))

def _add_lot_proxies_checked_worker(chat_id: int, lot_id: str, new_proxies: list[str], wizard_meta: dict[str, Any] | None = None):
    cfg = _load_config()
    lots = _get_lots_dict(cfg)
    if wizard_meta is not None:
        lot_cc = str(wizard_meta.get("country") or "TR").strip().upper()
        title = str(wizard_meta.get("title") or f"Лот #{lot_id}")
    else:
        if lot_id not in lots:
            _tg_send(chat_id, f"⚠️ Лот #{lot_id} не найден.")
            return
        lot_cc = str(lots[lot_id].get("country") or "TR").strip().upper()
        title = str(lots[lot_id].get("title") or f"Лот #{lot_id}")

    _tg_send(
        chat_id,
        f"⏳ <b>Предварительная проверка {len(new_proxies)} прокси для Epic Games ({_country_display(lot_cc)})...</b>\n"
        "Проверяю страну в Epic, Cloudflare и риск VPN/хостинга...",
    )
    results = _run_epic_proxy_batch(new_proxies, expected_country=lot_cc, timeout=12.0)
    accepted = [r["proxy"] for r in results if r["verdict"] in ("good", "warn")]
    rejected = [r["proxy"] for r in results if r["verdict"] == "bad"]
    good_n = sum(1 for r in results if r["verdict"] == "good")
    warn_n = sum(1 for r in results if r["verdict"] == "warn")
    bad_n = len(rejected)

    if rejected:
        _pending_rejected_lot_proxies[(int(chat_id), str(lot_id))] = rejected
    else:
        _pending_rejected_lot_proxies.pop((int(chat_id), str(lot_id)), None)

    lines = [_format_epic_proxy_check_line(r) for r in results]
    det_str = "\n".join(lines[:10])
    if len(lines) > 10:
        det_str += f"\n<i>... и ещё {len(lines) - 10} прокси</i>"

    cfg = _load_config()
    lots = _get_lots_dict(cfg)
    if wizard_meta is not None:
        pw_ok, _ = _is_playwright_ready()
        lot_enabled = bool(pw_ok) and bool(accepted)
        lots[lot_id] = {
            "id": lot_id,
            "title": title,
            "enabled": lot_enabled,
            "country": lot_cc,
            "proxies": list(dict.fromkeys(accepted)),
        }
        cfg["lots"] = lots
        _save_config(cfg)
        if not pw_ok:
            state_str = "🔴 Выключен (Chromium не установлен)"
        elif not accepted:
            state_str = "🔴 Выключен (нет подходящих прокси)"
        else:
            state_str = "🟢 Включён"
        msg = (
            f"✅ <b>Лот #{html.escape(lot_id)} создан!</b>\n\n"
            f"• Название: <i>{html.escape(title)}</i>\n"
            f"• Целевая страна: <b>{_country_display(lot_cc)}</b> (<code>{html.escape(lot_cc)}</code>)\n"
            f"• Добавлено прокси: <b>{len(accepted)} шт.</b> (🟢 {good_n}, 🟡 {warn_n})\n"
            f"• Отклонено как неподходящие: <b>🔴 {bad_n} шт.</b>\n"
            f"• Состояние: <b>{state_str}</b>\n\n"
            f"<b>Результаты проверки:</b>\n{det_str}"
        )
        kb_rows = []
        if rejected:
            kb_rows.append([(f"➕ Всё равно добавить отклонённые ({bad_n} шт.)", f"erc_lot_force_add_px:{lot_id}")])
        kb_rows.append([("⚙️ Настройки лота", f"erc_lot_card:{lot_id}"), ("⭐ К списку лотов", "erc_lots_menu")])
        _tg_send(chat_id, msg, _make_kb(kb_rows))
        return

    if lot_id not in lots:
        _tg_send(chat_id, f"⚠️ Лот #{lot_id} не найден.")
        return
    cur = list(lots[lot_id].get("proxies") or [])
    comb = list(dict.fromkeys(cur + accepted))
    added_cnt = len(comb) - len(cur)
    lots[lot_id]["proxies"] = comb
    cfg["lots"] = lots
    _save_config(cfg)
    msg = (
        f"🧪 <b>Проверка и добавление прокси к лоту #{html.escape(lot_id)} ({_country_display(lot_cc)}):</b>\n\n"
        f"• Добавлено новых: <b>{added_cnt} шт.</b> (🟢 {good_n}, 🟡 {warn_n})\n"
        f"• Отклонено как неподходящие: <b>🔴 {bad_n} шт.</b>\n"
        f"• Всего прокси у лота: <b>{len(comb)} шт.</b>\n\n"
        f"<b>Результаты проверки:</b>\n{det_str}"
    )
    kb_rows = []
    if rejected:
        kb_rows.append([(f"➕ Всё равно добавить отклонённые ({bad_n} шт.)", f"erc_lot_force_add_px:{lot_id}")])
    kb_rows.append([("🌐 Прокси лота", f"erc_lot_px_menu:{lot_id}"), ("⚙️ К лоту", f"erc_lot_card:{lot_id}")])
    _tg_send(chat_id, msg, _make_kb(kb_rows))

def _cb_router(call):
    try:
        _cb_router_inner(call)
    except Exception as e:
        logger.exception(f"[{NAME}] Ошибка в _cb_router ({getattr(call, 'data', '')}): {e}")
        try:
            cid = getattr(getattr(getattr(call, 'message', None), 'chat', None), 'id', None)
            if cid:
                _tg_send(cid, f"❌ Ошибка обработки кнопки: <code>{html.escape(str(e)[:200])}</code>")
        except Exception:
            pass

def _cb_router_inner(call):
    chat_id = getattr(getattr(getattr(call, 'message', None), 'chat', None), 'id', None)
    mid = getattr(getattr(call, 'message', None), 'message_id', None)
    data = str(getattr(call, 'data', '') or '')

    if not chat_id or not _is_authorized(getattr(call.from_user, 'id', None)):
        try:
            bot_instance.answer_callback_query(call.id, "Доступ ограничен")
        except Exception:
            pass
        return

    chat_id = int(chat_id)

    try:
        bot_instance.answer_callback_query(call.id)
    except Exception:
        pass

    cfg = _load_config()

    if data == "erc_home":
        _open_home(chat_id, mid)
    elif data == "erc_info":
        _open_info(chat_id, mid)
    elif data == "erc_update_menu":
        _open_update_menu(chat_id, mid)
    elif data == "erc_update_local":
        _waiting[chat_id] = {"action": "update_local", "prompt_id": mid}
        text = (
            "📥 <b>Локальное обновление</b>\n\n"
            "Пришлите файл <code>ERC-Plugin.py</code> в этот чат.\n"
            "Плагин проверит файл, сохранит резервную копию и установит обновление."
        )
        _tg_edit(chat_id, mid, text, _make_kb([[("❌ Отмена", "erc_update_menu")]]))
    elif data == "erc_update_online":
        threading.Thread(target=_online_update_worker, args=(chat_id, mid), daemon=True).start()
    elif data == "erc_tgl_auto_update":
        new_val = not bool(cfg.get("auto_update_enabled", False))
        cfg["auto_update_enabled"] = new_val
        _save_config(cfg)
        if new_val:
            _wake_update_watcher.set()
        _open_update_menu(chat_id, mid)
    elif data == "erc_tgl_update_notify":
        new_val = not bool(cfg.get("notify_new_version", False))
        cfg["notify_new_version"] = new_val
        _save_config(cfg)
        if new_val:
            _wake_update_watcher.set()
        _open_update_menu(chat_id, mid)
    elif data == "erc_restart_cardinal":
        _trigger_cardinal_restart(chat_id, mid)
    elif data == "erc_delete_ask":
        text = (
            f"⚠️ <b>Удаление {NAME}</b>\n\n"
            "Вы уверены, что хотите удалить плагин и все его настройки?\n"
            "Действие необратимо!"
        )
        _tg_edit(chat_id, mid, text, _make_kb([[("✅ Да, удалить", "erc_delete_yes"), ("❌ Отмена", "erc_home")]]))
    elif data == "erc_delete_yes":
        _self_delete(chat_id, mid)
    elif data == "erc_settings_panel":
        _open_settings_panel(chat_id, mid)
    elif data == "erc_mini_settings":
        _open_mini_settings(chat_id, mid)
    elif data == "erc_cat_orders":
        _open_orders_menu(chat_id, mid)
    elif data == "erc_cat_notif":
        _open_notif_menu(chat_id, mid)
    elif data == "erc_cat_queue":
        _open_queue_menu(chat_id, mid)
    elif data == "erc_cat_maint":
        _open_maint_menu(chat_id, mid)
    elif data == "erc_pw_reinstall":
        threading.Thread(target=_pw_reinstall_worker, args=(chat_id, mid, "erc_cat_maint"), daemon=True).start()
    elif data == "erc_maint_cfg_menu":
        _open_maint_cfg_menu(chat_id, mid)
    elif data == "erc_maint_export_cfg":
        if os.path.exists(CONFIG_FILE) and bot_instance:
            try:
                with open(CONFIG_FILE, "rb") as f_cfg:
                    bot_instance.send_document(chat_id, f_cfg, caption=f"💾 Конфигурация {NAME} (settings.json)")
            except Exception as e:
                _tg_send(chat_id, f"❌ Ошибка отправки: {e}")
    elif data == "erc_maint_import_cfg":
        _waiting[chat_id] = {"action": "import_config", "prompt_id": mid}
        _tg_edit(chat_id, mid, "📥 <b>Отправьте файл settings.json или текст JSON в этот чат:</b>", _make_kb([[("❌ Отмена", "erc_maint_cfg_menu")]]))
    elif data == "erc_maint_download_logs":
        if os.path.exists(PLUGIN_LOG_FILE) and bot_instance:
            try:
                with open(PLUGIN_LOG_FILE, "rb") as f_log:
                    bot_instance.send_document(chat_id, f_log, caption=f"📄 Лог-файл {NAME}")
            except Exception as e:
                _tg_send(chat_id, f"❌ Ошибка отправки логов: {e}")
        else:
            _tg_send(chat_id, "ℹ️ Лог-файл пока пуст.")
    elif data == "erc_cat_messages":
        _open_messages_menu(chat_id, mid)
    elif data.startswith("erc_msg_view:"):
        k = data.split(":", 1)[1]
        _open_msg_editor(chat_id, k, mid)
    elif data.startswith("erc_msg_reset_one:"):
        k = data.split(":", 1)[1]
        b_msgs = cfg.get("buyer_messages", {})
        if k in b_msgs:
            b_msgs.pop(k, None)
            cfg["buyer_messages"] = b_msgs
            _save_config(cfg)
        _open_msg_editor(chat_id, k, mid)
    elif data == "erc_msg_reset_all":
        cfg["buyer_messages"] = dict(DEFAULT_BUYER_MESSAGES)
        _save_config(cfg)
        _open_messages_menu(chat_id, mid)
    elif data == "erc_lots_menu":
        _open_lots_menu(chat_id, mid, 0)
    elif data == "erc_lots_menu_keep":
        _open_lots_menu(chat_id, mid, None)
    elif data == "erc_lots_noop":
        return
    elif data.startswith("erc_lots_page:"):
        p_num = int(data.split(":")[1])
        _open_lots_menu(chat_id, mid, p_num)
    elif data == "erc_lots_auto":
        _handle_auto_lots_epic(chat_id, mid)
    elif data == "erc_lot_add_wizard":
        _start_lot_wizard(chat_id, mid)
    elif data.startswith("erc_wiz_cc:"):
        cc = data.split(":", 1)[1].upper()
        st = _waiting.get(chat_id) or {}
        lid = str(st.get("lot_id") or "").strip()
        if not lid:
            _start_lot_wizard(chat_id, mid)
            return
        title = st.get("title", f"Лот #{lid}")
        _lot_wizard_ask_proxy(chat_id, lid, title, cc, mid)
    elif data == "erc_stats":
        _open_stats(chat_id, mid)
    elif data == "erc_reset_stats_ask":
        _tg_edit(chat_id, mid, "Сбросить статистику?", _make_kb([[("✅ Да", "erc_reset_stats_yes"), ("❌ Нет", "erc_stats")]]))
    elif data == "erc_reset_stats_yes":
        _save_stats(dict(DEFAULT_STATS))
        _open_stats(chat_id, mid)
    elif data == "erc_tgl_state":
        want_enable = not cfg.get("plugin_enabled", True)
        if want_enable:
            pw_ok, pw_err = _is_playwright_ready()
            if not pw_ok:
                cfg["plugin_enabled"] = False
                _save_config(cfg)
                _tg_edit(
                    chat_id,
                    mid,
                    "⛔ <b>Невозможно включить плагин!</b>\n\n"
                    "Браузер <b>Chromium (Playwright)</b> не установлен или не может запуститься.\n"
                    f"• Причина: <code>{html.escape(pw_err[:320])}</code>\n\n"
                    "Включение плагина заблокировано до успешной установки Chromium.",
                    _make_kb([
                        [("🔄 Установить / проверить Chromium", "erc_pw_reinstall")],
                        [("📄 Скачать логи", "erc_maint_download_logs")],
                        [("◀️ Назад", "erc_mini_settings")],
                    ]),
                )
                return
        cfg["plugin_enabled"] = want_enable
        _save_config(cfg)
        _open_mini_settings(chat_id, mid)
    elif data == "erc_tgl_warn_balance":
        cfg["warn_balance_rewards"] = not cfg.get("warn_balance_rewards", True)
        _save_config(cfg)
        _open_orders_menu(chat_id, mid)
    elif data == "erc_tgl_refund":
        cfg["auto_refund_enabled"] = not cfg.get("auto_refund_enabled", True)
        _save_config(cfg)
        _open_orders_menu(chat_id, mid)
    elif data == "erc_tgl_inact_remind":
        cfg["buyer_inactivity_reminders"] = not cfg.get("buyer_inactivity_reminders", True)
        _save_config(cfg)
        _open_orders_menu(chat_id, mid)
    elif data == "erc_tgl_deact":
        cfg["auto_deactivate_lots"] = not cfg.get("auto_deactivate_lots", True)
        _save_config(cfg)
        _open_orders_menu(chat_id, mid)
    elif data == "erc_tgl_notif_all":
        all_on = (
            bool(cfg.get("notify_tg_orders", True))
            and bool(cfg.get("notify_tg_success", True))
            and bool(cfg.get("notify_tg_errors", True))
        )
        new_val = not all_on
        cfg["notify_tg_orders"] = new_val
        cfg["notify_tg_success"] = new_val
        cfg["notify_tg_errors"] = new_val
        _save_config(cfg)
        _open_notif_menu(chat_id, mid)
    elif data == "erc_tgl_notif_orders":
        cfg["notify_tg_orders"] = not cfg.get("notify_tg_orders", True)
        _save_config(cfg)
        _open_notif_menu(chat_id, mid)
    elif data == "erc_tgl_notif_success":
        cfg["notify_tg_success"] = not cfg.get("notify_tg_success", True)
        _save_config(cfg)
        _open_notif_menu(chat_id, mid)
    elif data == "erc_tgl_notif_errors":
        cfg["notify_tg_errors"] = not cfg.get("notify_tg_errors", True)
        _save_config(cfg)
        _open_notif_menu(chat_id, mid)
    elif data == "erc_set_workers":
        _waiting[chat_id] = {"action": "input_workers", "prompt_id": mid}
        cur = cfg.get("max_workers", 3)
        text = (
            f"⚡ <b>Количество одновременных смен</b>\n\n"
            f"Текущее значение: <b>{cur}</b>\n\n"
            "Введите желаемое число параллельных замен аккаунтов (например: <code>3</code> или <code>5</code>):"
        )
        _tg_edit(chat_id, mid, text, _make_kb([[("❌ Отмена", "erc_cat_queue")]]))
    elif data == "erc_set_timeout":
        _waiting[chat_id] = {"action": "input_timeout", "prompt_id": mid}
        cur = int(cfg.get("request_timeout", 45.0))
        text = (
            f"⏱ <b>Таймаут операций</b>\n\n"
            f"Текущее значение: <b>{cur} сек</b>\n\n"
            "Введите таймаут операций в секундах (например: <code>30</code> или <code>60</code>):"
        )
        _tg_edit(chat_id, mid, text, _make_kb([[("❌ Отмена", "erc_cat_queue")]]))
    elif data.startswith("erc_lot_card:"):
        lid = data.split(":", 1)[1]
        _open_lot_card(chat_id, lid, mid)
    elif data.startswith("erc_lot_tgl:"):
        lid = data.split(":", 1)[1]
        lots = _get_lots_dict(cfg)
        if lid in lots:
            new_st = not lots[lid].get("enabled", True)
            if new_st:
                pw_ok, pw_err = _is_playwright_ready()
                if not pw_ok:
                    lots[lid]["enabled"] = False
                    cfg["lots"] = lots
                    _save_config(cfg)
                    _tg_edit(
                        chat_id,
                        mid,
                        f"⛔ <b>Невозможно включить лот #{html.escape(str(lid))}!</b>\n\n"
                        "Браузер <b>Chromium (Playwright)</b> не установлен или не может запуститься.\n"
                        f"• Причина: <code>{html.escape(pw_err[:320])}</code>\n\n"
                        "Включение лотов заблокировано до успешной установки Chromium.",
                        _make_kb([
                            [("🔄 Установить / проверить Chromium", "erc_pw_reinstall")],
                            [("◀️ Назад к лоту", f"erc_lot_card:{lid}")],
                        ]),
                    )
                    return
            lots[lid]["enabled"] = new_st
            cfg["lots"] = lots
            _save_config(cfg)
            if cfg.get("auto_deactivate_lots", True):
                _set_funpay_lot_active(cardinal_instance, lid, new_st)
        _open_lot_card(chat_id, lid, mid)
    elif data.startswith("erc_lot_change_cc:"):
        lid = data.split(":", 1)[1]
        _open_lot_change_cc(chat_id, lid, mid)
    elif data.startswith("erc_lot_set_cc:"):
        _, lid, cc = data.split(":")
        lots = _get_lots_dict(cfg)
        if lid in lots:
            lots[lid]["country"] = cc.upper()
            cfg["lots"] = lots
            _save_config(cfg)
        _open_lot_card(chat_id, lid, mid)
    elif data.startswith("erc_lot_input_cc:"):
        lid = data.split(":", 1)[1]
        _waiting[chat_id] = {"action": "input_lot_cc", "lot_id": lid, "prompt_id": mid}
        _tg_edit(chat_id, mid, f"Отправьте двухбуквенный код страны для лота #{lid} (например: <code>TR</code>):", _make_kb([[("◀️ Отмена", f"erc_lot_card:{lid}")]]))
    elif data.startswith("erc_lot_px_menu:"):
        lid = data.split(":", 1)[1]
        _open_lot_proxies_menu(chat_id, lid, mid)
    elif data.startswith("erc_lot_add_px:"):
        lid = data.split(":", 1)[1]
        _waiting[chat_id] = {"action": "add_lot_proxies", "lot_id": lid, "prompt_id": mid}
        _tg_edit(chat_id, mid, f"Отправьте список прокси для лота #{lid} (текстом или файлом .txt):", _make_kb([[("◀️ Отмена", f"erc_lot_px_menu:{lid}")]]))
    elif data.startswith("erc_lot_export_px:"):
        lid = data.split(":", 1)[1]
        lots = _get_lots_dict(cfg)
        proxies = (lots.get(str(lid)) or {}).get("proxies", [])
        if not proxies:
            _tg_send(chat_id, f"ℹ️ У лота #{lid} нет привязанных прокси.")
        elif bot_instance:
            try:
                bio = io.BytesIO("\n".join(proxies).encode('utf-8'))
                bio.name = f"proxies_lot_{lid}.txt"
                bot_instance.send_document(chat_id, bio, caption=f"🌐 Прокси лота #{lid} ({len(proxies)} шт.)")
            except Exception as e:
                _tg_send(chat_id, f"❌ Ошибка отправки: {e}")
    elif data.startswith("erc_lot_test_px:"):
        lid = data.split(":", 1)[1]
        threading.Thread(target=_test_lot_proxies_worker, args=(chat_id, lid, mid), daemon=True).start()
    elif data.startswith("erc_lot_prune_bad_px:"):
        lid = data.split(":", 1)[1]
        bad_set = set(_last_bad_lot_proxies.pop(str(lid), []) or [])
        lots = _get_lots_dict(cfg)
        if lid in lots and bad_set:
            cur = list(lots[lid].get("proxies") or [])
            kept = [p for p in cur if p not in bad_set]
            removed_n = len(cur) - len(kept)
            lots[lid]["proxies"] = kept
            if not kept and cfg.get("auto_deactivate_lots", True):
                lots[lid]["enabled"] = False
                _deactivate_funpay_lot(cardinal_instance, lid)
            cfg["lots"] = lots
            _save_config(cfg)
            _tg_send(chat_id, f"🧹 Удалено неподходящих прокси из лота #{lid}: <b>{removed_n} шт.</b> Осталось: <b>{len(kept)} шт.</b>")
        _open_lot_proxies_menu(chat_id, lid, mid)
    elif data.startswith("erc_lot_force_add_px:"):
        lid = data.split(":", 1)[1]
        rej = _pending_rejected_lot_proxies.pop((int(chat_id), str(lid)), []) or []
        lots = _get_lots_dict(cfg)
        if lid in lots and rej:
            cur = list(lots[lid].get("proxies") or [])
            comb = list(dict.fromkeys(cur + rej))
            added_n = len(comb) - len(cur)
            lots[lid]["proxies"] = comb
            cfg["lots"] = lots
            _save_config(cfg)
            _tg_send(chat_id, f"⚠️ Принудительно добавлено <b>{added_n}</b> отклонённых прокси в лот #{lid}. Всего: <b>{len(comb)} шт.</b>")
        else:
            _tg_send(chat_id, "ℹ️ Список отклонённых прокси уже устарел или пуст.")
        _open_lot_proxies_menu(chat_id, lid, mid)
    elif data.startswith("erc_lot_clear_px:"):
        lid = data.split(":", 1)[1]
        lots = _get_lots_dict(cfg)
        if lid in lots:
            lots[lid]["proxies"] = []
            if cfg.get("auto_deactivate_lots", True):
                lots[lid]["enabled"] = False
                _deactivate_funpay_lot(cardinal_instance, lid)
            cfg["lots"] = lots
            _save_config(cfg)
        _open_lot_proxies_menu(chat_id, lid, mid)
    elif data.startswith("erc_lot_delete_ask:"):
        lid = data.split(":", 1)[1]
        text = (
            f"🗑 <b>Удаление лота #{lid}</b>\n\n"
            "Выберите, откуда удалить этот лот:"
        )
        kb = _make_kb([
            [("🧩 Только из плагина", f"erc_lot_delete_plugin:{lid}")],
            [("💥 Из плагина и с FunPay", f"erc_lot_delete_funpay_ask:{lid}")],
            [("❌ Отмена", f"erc_lot_card:{lid}")],
        ])
        _tg_edit(chat_id, mid, text, kb)
    elif data.startswith("erc_lot_delete_plugin:"):
        lid = data.split(":", 1)[1]
        lots = _get_lots_dict(cfg)
        lots.pop(lid, None)
        cfg["lots"] = lots
        _save_config(cfg)
        _open_lots_menu(chat_id, mid, None)
    elif data.startswith("erc_lot_delete_funpay_ask:"):
        lid = data.split(":", 1)[1]
        text = (
            f"⚠️ <b>Подтверждение удаления лота #{lid}</b>\n\n"
            "Лот будет удалён <b>и из плагина, и с площадки FunPay</b>.\n"
            "Восстановить его на FunPay будет невозможно. Продолжить?"
        )
        kb = _make_kb([
            [("💥 Да, удалить отовсюду", f"erc_lot_delete_funpay_yes:{lid}")],
            [("❌ Отмена", f"erc_lot_card:{lid}")],
        ])
        _tg_edit(chat_id, mid, text, kb)
    elif data.startswith("erc_lot_delete_funpay_yes:"):
        lid = data.split(":", 1)[1]
        fp_ok = _delete_funpay_lot(cardinal_instance, lid)
        lots = _get_lots_dict(cfg)
        lots.pop(lid, None)
        cfg["lots"] = lots
        _save_config(cfg)
        res_note = (
            f"✅ Лот <code>#{lid}</code> удалён из плагина и с FunPay."
            if fp_ok
            else f"⚠️ Лот <code>#{lid}</code> удалён из плагина, но удалить его на FunPay не удалось (проверьте логи)."
        )
        _tg_send(chat_id, res_note)
        _open_lots_menu(chat_id, mid, None)

def _handle_waiting_message(message):
    try:
        _handle_waiting_message_inner(message)
    except Exception as e:
        logger.exception(f"[{NAME}] Ошибка в _handle_waiting_message: {e}")
        try:
            cid = getattr(getattr(message, 'chat', None), 'id', None)
            if cid:
                _tg_send(cid, f"❌ Ошибка обработки сообщения: <code>{html.escape(str(e)[:200])}</code>")
        except Exception:
            pass

def _handle_waiting_message_inner(message):
    raw_cid = getattr(getattr(message, 'chat', None), 'id', None)
    if raw_cid is None:
        return
    cid = int(raw_cid)
    if cid not in _waiting:
        return
    if not _is_authorized(getattr(getattr(message, 'from_user', None), 'id', None)):
        return
    state = _waiting.pop(cid, {})
    action = state.get("action")
    cfg = _load_config()

    document = getattr(message, 'document', None)
    raw_text = ""
    file_name = ""

    if document is not None:
        file_name = str(getattr(document, 'file_name', '') or '').strip()
        try:
            f_info = bot_instance.get_file(document.file_id)
            f_bytes = bot_instance.download_file(f_info.file_path)
            raw_text = f_bytes.decode('utf-8-sig', errors='ignore')
        except Exception as e:
            _tg_send(cid, f"❌ Ошибка загрузки файла: {e}")
            return
    else:
        raw_text = getattr(message, 'text', '') or ''

    if action == "update_local" or file_name.endswith('.py'):
        if file_name.endswith('.py') or action == "update_local":
            try:
                source = raw_text
                plugin_file = os.path.abspath(__file__)
                compile(source, plugin_file, 'exec')
                m = re.search(r'(?m)^\s*VERSION\s*=\s*["\']([^"\']+)["\']', source)
                new_ver = m.group(1).strip() if m else 'неизвестно'
                stamp = time.strftime('%Y%m%d-%H%M%S')
                backup_file = plugin_file + f'.pre-local-update.{stamp}.bak'
                shutil.copy2(plugin_file, backup_file)
                with open(plugin_file, "w", encoding="utf-8") as f:
                    f.write(source)
                _tg_send(
                    cid,
                    f"✅ <b>Локальное обновление установлено: v{new_ver}!</b>\n\n"
                    f"Резервная копия: <code>{os.path.basename(backup_file)}</code>\n"
                    f"Напишите /restart или нажмите кнопку ниже для применения.",
                    _make_kb([
                        [("🔄 /restart", "erc_restart_cardinal")],
                        [("◀️ В меню", "erc_home")],
                    ]),
                )
                return
            except Exception as e:
                _tg_send(cid, f"❌ Ошибка проверки/установки файла плагина: {e}")
                return

    if action == "import_config" or file_name.endswith('.json'):
        try:
            data = json.loads(raw_text)
            if isinstance(data, dict):
                stamp = time.strftime('%Y%m%d-%H%M%S')
                if os.path.exists(CONFIG_FILE):
                    shutil.copy2(CONFIG_FILE, CONFIG_FILE + f'.{stamp}.bak')
                pw_ok, _ = _is_playwright_ready()
                pw_note = ""
                if not pw_ok:
                    data["plugin_enabled"] = False
                    if isinstance(data.get("lots"), dict):
                        for _lv in data["lots"].values():
                            if isinstance(_lv, dict):
                                _lv["enabled"] = False
                    elif isinstance(data.get("lots"), list):
                        for _lv in data["lots"]:
                            if isinstance(_lv, dict):
                                _lv["enabled"] = False
                    pw_note = "\n\n⚠️ <i>Chromium (Playwright) не установлен — плагин и лоты оставлены выключенными.</i>"
                _save_config(data)
                _tg_send(cid, f"✅ <b>Конфигурация успешно импортирована!</b>{pw_note}", _make_kb([[("⚙️ В настройки", "erc_mini_settings")]]))
                return
        except Exception as e:
            _tg_send(cid, f"❌ Ошибка импорта конфига: {e}")
            return

    if action == "input_workers":
        val_str = re.sub(r'\D', '', raw_text.strip())
        if val_str and int(val_str) > 0:
            val = min(50, max(1, int(val_str)))
            cfg["max_workers"] = val
            _save_config(cfg)
            _tg_send(cid, f"✅ Установлено одновременных смен: <b>{val}</b>.")
            _open_queue_menu(cid)
        else:
            _tg_send(cid, "⚠️ Введите целое число больше 0 (например: <code>3</code> или <code>5</code>):")
            _waiting[cid] = {"action": "input_workers"}
        return

    if action == "input_timeout":
        val_str = re.sub(r'[^\d.]', '', raw_text.strip())
        try:
            val = float(val_str)
            if 10.0 <= val <= 300.0:
                cfg["request_timeout"] = val
                _save_config(cfg)
                _tg_send(cid, f"✅ Установлен таймаут: <b>{int(val)} сек</b>.")
                _open_queue_menu(cid)
            else:
                _tg_send(cid, "⚠️ Таймаут должен быть в диапазоне от 10 до 300 секунд.")
                _waiting[cid] = {"action": "input_timeout"}
        except Exception:
            _tg_send(cid, "⚠️ Введите число секунд (например: <code>30</code> или <code>45</code>):")
            _waiting[cid] = {"action": "input_timeout"}
        return

    if action == "edit_buyer_message":
        k = state.get("key")
        b_msgs = cfg.get("buyer_messages", {})
        b_msgs[k] = raw_text.strip()
        cfg["buyer_messages"] = b_msgs
        _save_config(cfg)
        _tg_send(cid, "✅ Шаблон успешно сохранён!")
        _open_messages_menu(cid)
        return

    if action == "wiz_step1_id":
        lot_id = re.sub(r'\D', '', raw_text.strip())
        if not lot_id:
            _tg_send(cid, "⚠️ ID лота должен содержать только цифры. Попробуйте ещё раз:")
            _waiting[cid] = {"action": "wiz_step1_id"}
            return
        title = f"Лот #{lot_id}"
        try:
            if cardinal_instance and getattr(cardinal_instance, 'account', None):
                lf = cardinal_instance.account.get_lot_fields(int(lot_id))
                if lf:
                    cand = (
                        getattr(lf, 'title_ru', None)
                        or getattr(lf, 'title_en', None)
                        or getattr(lf, 'description', None)
                        or ""
                    )
                    cand = str(cand).strip().splitlines()[0].strip() if str(cand).strip() else ""
                    if cand:
                        title = cand[:120]
        except Exception:
            pass
        _lot_wizard_ask_country(cid, lot_id, title)
        return

    if action == "wiz_step2_country":
        cc = re.sub(r'[^A-Za-z]', '', raw_text).upper()
        if len(cc) == 2:
            lid = str(state.get("lot_id") or "").strip()
            if not lid:
                _start_lot_wizard(cid)
                return
            title = state.get("title", f"Лот #{lid}")
            _lot_wizard_ask_proxy(cid, lid, title, cc)
        else:
            _tg_send(cid, "⚠️ Код страны должен состоять ровно из 2 букв (например TR, KZ, UA). Попробуйте ещё раз:")
            _waiting[cid] = state
        return

    if action == "wiz_step3_proxy":
        lid = str(state.get("lot_id") or "").strip()
        if not lid:
            _tg_send(cid, "⚠️ Сессия добавления лота устарела. Нажмите «➕ Добавить вручную» ещё раз.", _make_kb([[("⭐ К списку лотов", "erc_lots_menu")]]))
            return
        new_p = parse_proxies(raw_text)
        if not new_p:
            _tg_send(cid, "⚠️ Не удалось распознать прокси. Отправьте список в формате <code>ip:port</code> или <code>ip:port:user:pass</code>:")
            _waiting[cid] = state
            return
        wiz_meta = {
            "title": str(state.get("title") or f"Лот #{lid}"),
            "country": state.get("country", "TR"),
        }
        threading.Thread(target=_add_lot_proxies_checked_worker, args=(cid, lid, new_p, wiz_meta), daemon=True).start()
        return

    if action == "input_lot_cc":
        lid = state.get("lot_id")
        cc = raw_text.strip().upper()[:2]
        lots = _get_lots_dict(cfg)
        if lid in lots:
            lots[lid]["country"] = cc
            cfg["lots"] = lots
            _save_config(cfg)
            _tg_send(cid, f"✅ Страна для лота #{lid} изменена на {cc}!")
            _open_lot_card(cid, lid)
        return

    if action == "add_lot_proxies":
        lid = str(state.get("lot_id") or "").strip()
        new_p = parse_proxies(raw_text)
        if not new_p:
            _tg_send(cid, "⚠️ Не удалось распознать прокси. Отправьте список в формате <code>ip:port</code> или <code>ip:port:user:pass</code>:")
            _waiting[cid] = state
            return
        threading.Thread(target=_add_lot_proxies_checked_worker, args=(cid, lid, new_p, None), daemon=True).start()
        return

def _enforce_playwright_block(cardinal, reason: str, deactivate_funpay_lots: bool = True) -> None:
    cfg = _load_config()
    lots = _get_lots_dict(cfg)
    changed = False
    disabled_lot_ids: list[str] = []

    if cfg.get("plugin_enabled", True):
        cfg["plugin_enabled"] = False
        changed = True

    for lid, lcfg in lots.items():
        if isinstance(lcfg, dict) and lcfg.get("enabled", False):
            lcfg["enabled"] = False
            disabled_lot_ids.append(str(lid))
            changed = True

    if changed:
        cfg["lots"] = lots
        _save_config(cfg)

    with _playwright_state_lock:
        err_code = str(_playwright_state.get("error_code") or "LAUNCH_FAILED")

    logger.error(
        f"{LP} Запуск плагина заблокирован [{err_code}]: браузер Chromium (Playwright) не готов ({reason}). "
        f"Плагин выключен, активных лотов отключено в плагине: {len(disabled_lot_ids)}."
    )

    if disabled_lot_ids and deactivate_funpay_lots and cfg.get("auto_deactivate_lots", True):
        deadline = time.time() + 30.0
        while time.time() < deadline:
            acc = getattr(cardinal, "account", None) if cardinal else None
            if not acc and cardinal_instance:
                acc = getattr(cardinal_instance, "account", None)
            if acc and (getattr(acc, "is_initiated", False) or getattr(acc, "id", None)):
                break
            time.sleep(1.0)
        for lid in disabled_lot_ids:
            try:
                _deactivate_funpay_lot(cardinal, lid)
            except Exception:
                pass

    deadline_tg = time.time() + 15.0
    while time.time() < deadline_tg and not bot_instance:
        time.sleep(0.5)

    safe_reason = html.escape(str(reason or "Неизвестная ошибка")[:300])
    lots_note = (
        f"\n• Отключено активных лотов: <b>{len(disabled_lot_ids)} шт.</b>"
        if disabled_lot_ids
        else ""
    )
    _notify_tg(
        f"⛔ <b>{NAME} не запущен!</b>\n\n"
        f"Не удалось автоматически установить или запустить браузер <b>Chromium (Playwright)</b>.\n"
        f"• Код: <code>{html.escape(err_code)}</code>\n"
        f"• Причина: <code>{safe_reason}</code>"
        f"{lots_note}\n\n"
        f"Плагин автоматически выключен, а включение плагина и лотов заблокировано до установки Chromium.\n"
        f"Откройте <code>/erc</code> → <b>Настройки → Настройки плагина → Обслуживание</b>, чтобы повторить установку или скачать логи.",
        ntype="error",
    )

def init_cardinal(cardinal, *args):
    global cardinal_instance, bot_instance, admin_chat_id
    cardinal_instance = cardinal
    _init_storage()

    _set_playwright_state(checking=True)

    try:
        _stop_inactivity_watcher.clear()
        threading.Thread(target=_inactivity_watcher_loop, args=(cardinal,), daemon=True, name="ERC_InactivityWatcher").start()
    except Exception as e:
        logger.warning(f"[{NAME}] Ошибка запуска таймера: {e}")

    try:
        _stop_update_watcher.clear()
        _wake_update_watcher.clear()
        threading.Thread(target=_update_watcher_loop, daemon=True, name="ERC_UpdateWatcher").start()
    except Exception as e:
        logger.warning(f"[{NAME}] Ошибка запуска проверки обновлений: {e}")

    def _startup_playwright_guard():
        ok = _ensure_playwright_ready(force=False)
        if not ok:
            with _playwright_state_lock:
                err_code = str(_playwright_state.get("error_code") or "")
            if err_code in ("NETWORK_ERROR", "LAUNCH_FAILED"):
                time.sleep(8.0)
                ok = _ensure_playwright_ready(force=False)
        if not ok:
            _, reason = _is_playwright_ready()
            with _playwright_state_lock:
                err_code = str(_playwright_state.get("error_code") or "")
            hard_block = err_code in ("MISSING_PACKAGE", "MISSING_BROWSER", "MISSING_LIBS", "ABI_INCOMPATIBLE", "OUT_OF_MEMORY", "PERMISSION_DENIED")
            _enforce_playwright_block(cardinal, reason, deactivate_funpay_lots=hard_block)

    try:
        threading.Thread(target=_startup_playwright_guard, daemon=True, name="ERC_PlaywrightSetup").start()
    except Exception as e:
        logger.warning(f"[{NAME}] Ошибка запуска фоновой проверки Playwright: {e}")

    bot_obj = getattr(getattr(cardinal, 'telegram', None), 'bot', None)
    globals()['bot_instance'] = bot_obj
    try:
        auth = getattr(getattr(cardinal, 'telegram', None), 'authorized_users', None)
        if isinstance(auth, dict) and auth:
            admin_chat_id = int(list(auth.keys())[0])
    except Exception:
        admin_chat_id = None

    try:
        cardinal.add_telegram_commands(UUID, [('erc', 'Epic Region Changer: меню смены региона Epic Games', True)])
    except Exception as e:
        logger.warning(f"[{NAME}] Ошибка регистрации команд: {e}")

    if bot_obj:
        def _open_plugin_home(call):
            try:
                bot_obj.answer_callback_query(call.id)
            except Exception:
                pass
            cid = getattr(getattr(getattr(call, 'message', None), 'chat', None), 'id', None)
            mid = getattr(getattr(call, 'message', None), 'message_id', None)
            if cid:
                _open_home(cid, mid)

        def _plugin_entry(data):
            data = str(data or '')
            if data in (CBT_SETTINGS, f'{UUID}:0'):
                return True
            edit = getattr(_CBT, 'EDIT_PLUGIN', None)
            settings = getattr(_CBT, 'PLUGIN_SETTINGS', None)
            return bool((edit is not None and data.startswith(f'{edit}:{UUID}')) or
                        (settings is not None and data.startswith(f'{settings}:{UUID}')))

        try:
            cardinal.telegram.cbq_handler(_open_plugin_home, func=lambda call: _plugin_entry(getattr(call, 'data', None)))
        except Exception:
            pass

        try:
            bot_obj.register_callback_query_handler(
                _cb_router,
                func=lambda call: isinstance(getattr(call, 'data', None), str) and call.data.startswith('erc_')
            )
            if hasattr(bot_obj, 'callback_query_handlers') and isinstance(bot_obj.callback_query_handlers, list) and bot_obj.callback_query_handlers:
                h_cb = bot_obj.callback_query_handlers.pop()
                bot_obj.callback_query_handlers.insert(0, h_cb)
        except Exception as e:
            logger.warning(f"[{NAME}] Ошибка регистрации callback handler: {e}")

        def _cmd_erc(message):
            cid = getattr(getattr(message, 'chat', None), 'id', None)
            if cid and _is_authorized(getattr(getattr(message, 'from_user', None), 'id', None)):
                _open_home(int(cid))

        try:
            bot_obj.register_message_handler(_cmd_erc, commands=['erc', 'erc_menu'])
        except Exception as e:
            logger.warning(f"[{NAME}] Ошибка регистрации команды /erc: {e}")

        def _msg_predicate(message):
            cid = getattr(getattr(message, 'chat', None), 'id', None)
            if cid is None:
                return False
            try:
                return int(cid) in _waiting
            except Exception:
                return cid in _waiting

        try:
            bot_obj.register_message_handler(_handle_waiting_message, func=_msg_predicate, content_types=['text', 'document'])
            if hasattr(bot_obj, 'message_handlers') and isinstance(bot_obj.message_handlers, list) and bot_obj.message_handlers:
                h = bot_obj.message_handlers.pop()
                bot_obj.message_handlers.insert(0, h)
        except Exception as e:
            logger.warning(f"[{NAME}] Ошибка регистрации waiting message handler: {e}")

    logger.info(f"[{NAME}] Плагин инициализирован (v{VERSION})")

def order_status_changed_handler(cardinal, event, *args):
    try:
        order = getattr(event, 'order', None)
        order_id = (
            getattr(order, 'id', None)
            or getattr(order, 'order_id', None)
            or getattr(event, 'order_id', None)
        )
        if not order_id:
            return
        oid = str(order_id).strip().lstrip('#')
        status = (
            getattr(order, 'status', None)
            or getattr(event, 'status', None)
            or getattr(event, 'new_status', None)
        )
        status_name = str(getattr(status, 'name', status) or '').upper()
        if status_name in ('CLOSED', 'REFUNDED', 'PARTIALLY_REFUNDED', '1', '2', '3'):
            chat_id = getattr(order, 'chat_id', None) or getattr(event, 'chat_id', None)
            logger.info(f"[{NAME}] Заказ #{oid} сменил статус на {status_name} — завершаем сессию")
            _terminate_buyer_session(oid, reason=f"OrderStatusChanged:{status_name}", chat_id=chat_id)
    except Exception as e:
        logger.exception(f"[{NAME}] Ошибка в order_status_changed_handler: {e}")

def on_delete(cardinal, *args, **kwargs):
    _stop_inactivity_watcher.set()
    _stop_update_watcher.set()
    _wake_update_watcher.set()
    with _sessions_lock:
        for sess in list(_active_sessions):
            sess["canceled"] = True
            for ev_key in ("cancel_event", "check_now_event", "balance_event", "region_code_event"):
                ev = sess.get(ev_key)
                if isinstance(ev, threading.Event):
                    ev.set()
    logger.info(f"[{NAME}] Плагин удален.")

BIND_TO_PRE_INIT = [init_cardinal]
BIND_TO_NEW_ORDER = [handle_new_order]
BIND_TO_NEW_MESSAGE = [handle_new_message]
BIND_TO_LAST_CHAT_MESSAGE_CHANGED = [handle_new_message]
BIND_TO_ORDER_STATUS_CHANGED = [order_status_changed_handler]
BIND_TO_DELETE = on_delete
