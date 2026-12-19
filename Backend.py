# backend.py
# -*- coding: utf-8 -*-
import os
import sys
sys.path.append(os.path.join(os.path.dirname(__file__), 'extra'))

import time
import json
import threading
import queue
from datetime import datetime
from typing import List, Dict, Optional, Any, Tuple
import icmplib
import pymysql

# --- MySQL driver functions (inlined from extra/mysql_driver.py) ---
MYSQL_CONFIG = {
    "host": "localhost",
    "user": "appuser",
    "password": "app@123",
    "database": "projectdb",
}

def get_connection():
    """Create and return a MySQL connection."""
    return pymysql.connect(**MYSQL_CONFIG)

def load_network_from_mysql() -> Optional[Dict[str, Any]]:
    """Load the entire network structure from MySQL normalized tables."""
    try:
        conn = get_connection()
        cursor = conn.cursor(pymysql.cursors.DictCursor)
        try:
            cursor.execute("SELECT name, zoom FROM sheets")
            sheets_rows = cursor.fetchall()
            sheets = [row['name'] for row in sheets_rows]
            if not sheets:
                sheets = ["Main"]

            cursor.execute("""
                SELECT id, name, ip1, ip2, shape, sheet_name, 
                       base_x, base_y, size, starttime, total_down_time,
                       last_active, color, alive, previous_alive,
                       last_status_change, disabled, last_down_time, notes
                FROM nodes
            """)
            nodes_rows = cursor.fetchall()
            nodes_by_id = {}
            nodes_by_name = {}
            nodes = []
            for row in nodes_rows:
                node_dict = {
                    "name": row['name'],
                    "ip1": row['ip1'] or "",
                    "ip2": row['ip2'] or "",
                    "shape": row['shape'] or "circle",
                    "sheet_name": row['sheet_name'] or "Main",
                    "x": row['base_x'] or 100,
                    "y": row['base_y'] or 100,
                    "base_x": row['base_x'] or 100,
                    "base_y": row['base_y'] or 100,
                    "size": row['size'] or 30,
                    "starttime": row['starttime'] or 0,
                    "total_down_time": row['total_down_time'] or 0,
                    "last_active": row['last_active'] or "",
                    "color": row['color'] or "red",
                    "alive": row['alive'],
                    "previous_alive": row['previous_alive'],
                    "last_status_change": row['last_status_change'] or 0,
                    "disabled": row['disabled'],
                    "last_down_time": row['last_down_time'] or 0,
                    "notes": row['notes'] or "",
                    "connections": [],
                    "group": None,
                }
                nodes.append(node_dict)
                nodes_by_id[row['id']] = node_dict
                nodes_by_name[row['name']] = node_dict

            cursor.execute("""
                SELECT n1.name as source_name, n2.name as target_name
                FROM connections c
                JOIN nodes n1 ON c.node_id = n1.id
                JOIN nodes n2 ON c.target_node_id = n2.id
            """)
            connections_rows = cursor.fetchall()
            for conn_row in connections_rows:
                source_name = conn_row['source_name']
                target_name = conn_row['target_name']
                if source_name in nodes_by_name:
                    if target_name not in nodes_by_name[source_name]['connections']:
                        nodes_by_name[source_name]['connections'].append(target_name)

            cursor.execute("SELECT id, name, sheet_name FROM node_groups")
            groups_rows = cursor.fetchall()
            groups_by_id = {}
            groups = []
            for group_row in groups_rows:
                group_dict = {
                    "name": group_row['name'],
                    "sheet_name": group_row['sheet_name'] or "Main",
                    "nodes": [],
                }
                groups.append(group_dict)
                groups_by_id[group_row['id']] = group_dict

            cursor.execute("""
                SELECT gm.group_id, n.name
                FROM group_members gm
                JOIN nodes n ON gm.node_id = n.id
            """)
            group_member_rows = cursor.fetchall()
            for gm_row in group_member_rows:
                group_id = gm_row['group_id']
                node_name = gm_row['name']
                if group_id in groups_by_id:
                    groups_by_id[group_id]['nodes'].append(node_name)
                    if node_name in nodes_by_name:
                        nodes_by_name[node_name]['group'] = groups_by_id[group_id]['name']

            network = {
                "sheets": sheets,
                "current_sheet": "Main",
                "sheet_zoom": {},
                "nodes": nodes,
                "groups": groups,
            }
            return network
        finally:
            cursor.close()
            conn.close()
    except Exception as e:
        print(f"Error loading network from MySQL: {e}")
        return None

def save_network_to_mysql(data: Dict[str, Any]) -> bool:
    """Save the network structure to MySQL normalized tables."""
    try:
        if not data.get("groups"):
            group_map = {}
            for node in data.get("nodes", []):
                group_name = node.get("group")
                if group_name:
                    sheet_name = node.get("sheet_name", "Main")
                    key = (group_name, sheet_name)
                    if key not in group_map:
                        group_map[key] = {"name": group_name, "sheet_name": sheet_name, "nodes": []}
                    group_map[key]["nodes"].append(node["name"])
            data["groups"] = list(group_map.values())
        conn = get_connection()
        cursor = conn.cursor()
        try:
            cursor.execute("SET FOREIGN_KEY_CHECKS=0")
            cursor.execute("SET SQL_SAFE_UPDATES = 0")
            cursor.execute("DELETE FROM connections")
            cursor.execute("DELETE FROM group_members")
            cursor.execute("DELETE FROM nodes")
            cursor.execute("DELETE FROM node_groups")
            cursor.execute("DELETE FROM sheets")
            cursor.execute("SET SQL_SAFE_UPDATES = 1")
            sheets = data.get("sheets", ["Main"])
            for sheet_name in sheets:
                cursor.execute(
                    "INSERT INTO sheets (name, zoom) VALUES (%s, %s)",
                    (sheet_name, 1.0)
                )
            nodes_data = data.get("nodes", [])
            node_name_to_id = {}
            for node in nodes_data:
                node_name = node.get("name")
                cursor.execute("""
                    INSERT INTO nodes (
                        name, ip1, ip2, shape, sheet_name, base_x, base_y,
                        size, starttime, total_down_time, last_active, color,
                        alive, previous_alive, last_status_change, disabled,
                        last_down_time, notes
                    ) VALUES (%s, %s, %s, %s, %s, %s, %s, %s, %s, %s, %s, %s, %s, %s, %s, %s, %s, %s)
                """, (
                    node.get("name"),
                    node.get("ip1", ""),
                    node.get("ip2", ""),
                    node.get("shape", "circle"),
                    node.get("sheet_name", "Main"),
                    node.get("base_x", node.get("x", 100)),
                    node.get("base_y", node.get("y", 100)),
                    node.get("size", 30),
                    node.get("starttime", 0),
                    node.get("total_down_time", 0),
                    node.get("last_active", ""),
                    node.get("color", "red"),
                    node.get("alive", 0),
                    node.get("previous_alive", 0),
                    node.get("last_status_change", 0),
                    node.get("disabled", 0),
                    node.get("last_down_time", 0),
                    node.get("notes", ""),
                ))
                node_name_to_id[node_name] = cursor.lastrowid
            groups_data = data.get("groups", [])
            group_name_to_id = {}
            unique_groups = {}
            for group in groups_data:
                group_name = group.get("name")
                sheet_name = group.get("sheet_name", "Main")
                composite_key = (group_name, sheet_name)
                if composite_key not in unique_groups:
                    unique_groups[composite_key] = group
            for (group_name, sheet_name), group in unique_groups.items():
                cursor.execute(
                    "INSERT INTO node_groups (name, sheet_name) VALUES (%s, %s) ON DUPLICATE KEY UPDATE sheet_name=VALUES(sheet_name)",
                    (group_name, sheet_name)
                )
                cursor.execute("SELECT id FROM node_groups WHERE name=%s AND sheet_name=%s", (group_name, sheet_name))
                result = cursor.fetchone()
                if result:
                    group_id_tuple = result if isinstance(result, tuple) else (result['id'],)
                    group_name_to_id[group_name] = group_id_tuple[0]
            for group in groups_data:
                group_name = group.get("name")
                group_id = group_name_to_id.get(group_name)
                if group_id:
                    for node_name in group.get("nodes", []):
                        node_id = node_name_to_id.get(node_name)
                        if node_id:
                            cursor.execute(
                                "INSERT INTO group_members (group_id, node_id) VALUES (%s, %s)",
                                (group_id, node_id)
                            )
            for node in nodes_data:
                source_node_name = node.get("name")
                source_node_id = node_name_to_id.get(source_node_name)
                if source_node_id:
                    for target_node_name in node.get("connections", []):
                        target_node_id = node_name_to_id.get(target_node_name)
                        if target_node_id:
                            cursor.execute(
                                "INSERT INTO connections (node_id, target_node_id) VALUES (%s, %s)",
                                (source_node_id, target_node_id)
                            )
            cursor.execute("SET FOREIGN_KEY_CHECKS=1")
            conn.commit()
            return True
        except Exception as e:
            conn.rollback()
            print(f"Error saving network to MySQL: {e}")
            return False
        finally:
            cursor.close()
            conn.close()
    except Exception as e:
        print(f"Error connecting to MySQL: {e}")
        return False

from watchdog.observers import Observer
from watchdog.events import FileSystemEventHandler
from concurrent.futures import ThreadPoolExecutor
import functools
import tkinter as tk
from tkinter import ttk

try:
    import cryptography.hazmat.bindings.openssl as _openssl_binding
    _ = _openssl_binding.Binding()
except Exception:
    _openssl_binding = None

# -----------------------------
# Utility helpers
# -----------------------------
def atomic_write_json(filename: str, data: dict):
    import shutil
    temp_filename = f"{filename}.tmp"
    max_retries = 3
    for attempt in range(max_retries):
        try:
            with open(temp_filename, "w", encoding="utf-8") as f:
                json.dump(data, f, ensure_ascii=False, indent=2)
                f.flush()
                try:
                    os.fsync(f.fileno())
                except Exception:
                    pass
            if os.path.exists(filename):
                if sys.platform == 'win32':
                    try:
                        os.remove(filename)
                    except FileNotFoundError:
                        pass
            os.rename(temp_filename, filename)
            return
        except Exception as e:
            if attempt < max_retries - 1:
                time.sleep(0.1 * (attempt + 1))
            else:
                try:
                    os.remove(temp_filename)
                except Exception:
                    pass
                raise

def ping_ip(ip: str, timeout: int = 2) -> bool:
    try:
        host = icmplib.ping(ip, count=1, timeout=timeout, privileged=False)
        return host.is_alive
    except icmplib.NameLookupError:
        return False
    except icmplib.SocketPermissionError:
        try:
            host = icmplib.ping(ip, count=1, timeout=timeout, privileged=False)
            return host.is_alive
        except Exception:
            return False
    except Exception:
        return False

def ping_wrapped(ip: str, timeout: int = 1) -> Tuple[bool, float]:
    """Return (is_alive, rtt_seconds). Robust against all icmplib exceptions."""
    try:
        host = icmplib.ping(ip, count=1, timeout=timeout, privileged=False)
        if host.is_alive:
            rtt_seconds = host.min_rtt / 1000.0
            return True, rtt_seconds
        else:
            return False, 0.0
    except icmplib.NameLookupError:
        return False, 0.0
    except icmplib.SocketPermissionError:
        try:
            host = icmplib.ping(ip, count=1, timeout=timeout, privileged=False)
            if host.is_alive:
                rtt_seconds = host.min_rtt / 1000.0
                return True, rtt_seconds
            return False, 0.0
        except Exception:
            return False, 0.0
    except icmplib.SocketAddressError:
        return False, 0.0
    except icmplib.ICMPError:
        return False, 0.0
    except Exception:
        return False, 0.0

# -----------------------------
# Data classes
# -----------------------------
class NodeData:
    def __init__(self, data: dict):
        self.name: str = data.get("name", "Node")
        self.ip1: str = data.get("ip1", "")
        self.ip2: str = data.get("ip2", "")
        self.shape: str = data.get("shape", "circle")
        self.sheet_name: str = data.get("sheet_name", "Main")
        self.x: int = data.get("x", 100)
        self.y: int = data.get("y", 100)
        # FIX: Add base_x / base_y explicitly so load_data doesn't rely on dynamic attrs
        self.base_x: float = float(data.get("base_x", data.get("x", 100)))
        self.base_y: float = float(data.get("base_y", data.get("y", 100)))
        self.size: int = data.get("size", 35)
        self.starttime: float = data.get("starttime", time.time())
        self.total_down_time: int = data.get("total_down_time", 0)
        self.last_active: str = data.get("last_active", "Never")
        self.color: str = data.get("color", "#e74c3c")
        self.alive: bool = data.get("alive", False)
        self.previous_alive: bool = data.get("previous_alive", False)
        self.last_status_change: float = data.get("last_status_change", time.time())
        self.disabled: bool = data.get("disabled", False)
        self.last_down_time: Optional[float] = data.get("last_down_time", None)
        self.notes: str = data.get("notes", "")
        self.connections: List[str] = data.get("connections", [])
        self.group: Optional[str] = data.get("group", None)
        self.consec_success: int = data.get("consec_success", 0)
        self.consec_fail: int = int(data.get("consec_fail", data.get("consecutive_failures", 0) or 0))
        self.consecutive_failures = self.consec_fail
        self._lock: threading.Lock = threading.Lock()

class GroupData:
    def __init__(self, data: dict):
        self.name: str = data.get("name", "Group")
        self.sheet_name: str = data.get("sheet_name", "Main")
        self.nodes: List[str] = data.get("nodes", [])

# -----------------------------
# File watcher with debounce
# -----------------------------
class MyHandler(FileSystemEventHandler):
    def __init__(self, backend: "Backend"):
        self.backend = backend
        self._debounce_timer = None

    def on_modified(self, event):
        if event.is_directory:
            return
        if os.path.basename(event.src_path) != "network_data.json":
            return
        if getattr(self.backend, "_saving_json", False) or time.time() < getattr(self.backend, "_ignore_fs_events_until", 0):
            return
        if self._debounce_timer:
            self._debounce_timer.cancel()
        self._debounce_timer = threading.Timer(0.3, self.backend.load_data)
        self._debounce_timer.start()

# -----------------------------
# DB update queue worker
# -----------------------------
class DBUpdateWorker(threading.Thread):
    def __init__(self, log_fn):
        super().__init__(daemon=True, name="DBUpdateWorker")
        self._queue: queue.Queue = queue.Queue()
        self._log = log_fn
        self._stop_event = threading.Event()
        self._last_error_log = 0

    def enqueue(self, node_name: str, alive: int, color: str, last_active: str,
                last_status_change: float, total_down_time: int,
                last_down_time: Optional[float], previous_alive: int, disabled: int):
        self._queue.put({
            "node_name": node_name,
            "alive": alive,
            "color": color,
            "last_active": last_active,
            "last_status_change": last_status_change,
            "total_down_time": total_down_time,
            "last_down_time": last_down_time,
            "previous_alive": previous_alive,
            "disabled": disabled,
            "enqueued_at": time.time(),
        })

    def stop(self):
        self._stop_event.set()
        self._queue.put(None)

    def run(self):
        while not self._stop_event.is_set():
            try:
                item = self._queue.get(timeout=2)
            except queue.Empty:
                continue
            if item is None:
                self._drain()
                break
            self._process(item)

    def _drain(self):
        while True:
            try:
                item = self._queue.get_nowait()
                if item is not None:
                    self._process(item)
            except queue.Empty:
                break

    def _process(self, item: dict):
        node_name = item["node_name"]
        max_retries = 3
        sql = """
            UPDATE nodes
            SET alive = %s, color = %s, last_active = %s,
                last_status_change = %s, total_down_time = %s,
                last_down_time = %s, previous_alive = %s,
                disabled = %s
            WHERE name = %s
        """
        params = (
            item["alive"],
            item["color"],
            item["last_active"],
            item["last_status_change"],
            item["total_down_time"],
            item["last_down_time"],
            item["previous_alive"],
            item["disabled"],
            node_name,
        )
        for attempt in range(max_retries):
            conn = None
            cursor = None
            try:
                conn = get_connection()
                cursor = conn.cursor()
                cursor.execute(sql, params)
                conn.commit()
                return
            except pymysql.Error as e:
                err_code = e.args[0] if e.args else None
                if err_code in (1213, 1205):
                    if attempt < max_retries - 1:
                        time.sleep(0.1 * (attempt + 1))
                        continue
                else:
                    if time.time() - self._last_error_log > 5:
                        self._log(f"  DBWorker: MySQL error for {node_name}: {e}")
                        self._last_error_log = time.time()
                    if attempt < max_retries - 1:
                        time.sleep(0.5 * (attempt + 1))
            except Exception as e:
                if time.time() - self._last_error_log > 5:
                    self._log(f"  DBWorker: unexpected error for {node_name}: {e}")
                    self._last_error_log = time.time()
                if attempt < max_retries - 1:
                    time.sleep(0.5 * (attempt + 1))
            finally:
                if cursor:
                    try:
                        cursor.close()
                    except Exception:
                        pass
                if conn:
                    try:
                        conn.close()
                    except Exception:
                        pass

# -----------------------------
# Backend (main class)
# -----------------------------
class Backend:
    def __init__(self):
        self._print = print
        self._shutdown_event = threading.Event()

        try:
            import icmplib
        except ImportError:
            self._print("ERROR: 'icmplib' package is required but not installed.")
            raise ImportError("icmplib package required.")

        self.db_conn = None
        self.db_cursor = None
        try:
            import cryptography
        except Exception:
            crypto_available = False
        else:
            crypto_available = True

        if not crypto_available:
            self._print("Warning: 'cryptography' not found. MySQL may fail for caching_sha2_password.")
        try:
            self.db_conn = pymysql.connect(
                host="localhost",
                user="appuser",
                password="app@123",
                database="projectdb",
            )
            self.db_cursor = self.db_conn.cursor()
            self.init_database()
        except Exception as e:
            self._print(f"Warning: Could not connect to MySQL for event logging: {e}")
            self.db_conn = None
            self.db_cursor = None

        self._db_worker = DBUpdateWorker(self._print)
        self._db_worker.start()

        self.nodes: Dict[str, NodeData] = {}
        self.groups: Dict[str, GroupData] = {}
        self.sheets: List[str] = ["Main"]
        self.current_sheet: str = "Main"
        self.sheet_zoom: Dict[str, float] = {}
        self._saving_json = False
        self._ignore_fs_events_until = 0.0
        self._nodes_lock = threading.Lock()

        self.load_data()
        self._print("Backend initialized. Using icmplib.")

        self.observer = Observer()
        handler = MyHandler(self)
        self.observer.schedule(handler, path=".", recursive=False)
        self.observer.start()

        try:
            cpu = os.cpu_count() or 1
            env_workers = os.environ.get("BACKEND_PING_WORKERS")
            if env_workers and env_workers.isdigit():
                self._worker_count = int(env_workers)
            else:
                self._worker_count = max(50, min(500, cpu * 50))
        except Exception:
            self._worker_count = 200
        self._print(f"Using {self._worker_count} ping workers.")
        self.executor = ThreadPoolExecutor(max_workers=self._worker_count)
        self._result_queue = queue.Queue()
        self._cycle_in_progress = False
        self._pending_nodes = {}
        self._pending_lock = threading.Lock()
        self._node_temp_results = {}
        self._results_lock = threading.Lock()
        self._cycle_changed = False
        self._total_tasks = 0
        try:
            self._monitor_interval_ms = int(os.environ.get("BACKEND_MONITOR_INTERVAL_MS", "1000"))
            if self._monitor_interval_ms < 100:
                self._monitor_interval_ms = 2000
        except Exception:
            self._monitor_interval_ms = 1000
        try:
            self.CONSECUTIVE_FAILURES_THRESHOLD = int(os.environ.get("CONSECUTIVE_FAILURES_THRESHOLD", 3))
        except Exception:
            self.CONSECUTIVE_FAILURES_THRESHOLD = 3

    def init_database(self):
        if self.db_cursor and self.db_conn:
            try:
                self.db_cursor.execute('''
                    CREATE TABLE IF NOT EXISTS node_events (
                        id INT AUTO_INCREMENT PRIMARY KEY,
                        plant_name VARCHAR(255),
                        event_time DATETIME,
                        starttime DATETIME,
                        last_down_time DATETIME,
                        total_down_time INT,
                        uptime INT,
                        disabled BOOLEAN DEFAULT FALSE,
                        user_id INT 
                    )
                ''')
                self.db_conn.commit()
                self._print("Database initialized for events.")
            except Exception as e:
                self._print(f"Event table init error: {e}")

    def setup_gui(self):
        self.root = tk.Tk()
        self.root.title("Network Node Monitor (ICMP)")
        self.root.geometry("900x600")

        log_frame = tk.Frame(self.root)
        log_frame.pack(fill=tk.BOTH, expand=True, padx=5, pady=5)

        self.log_text = tk.Text(log_frame, height=10, wrap=tk.WORD)
        scrollbar_log = tk.Scrollbar(log_frame, orient=tk.VERTICAL, command=self.log_text.yview)
        self.log_text.configure(yscrollcommand=scrollbar_log.set)
        self.log_text.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)
        scrollbar_log.pack(side=tk.RIGHT, fill=tk.Y)

        tree_frame = tk.Frame(self.root)
        tree_frame.pack(fill=tk.BOTH, expand=True, padx=5, pady=5)

        columns = ("ID", "Node", "IP", "Status", "RTT (ms)", "Consecutive Failures")
        self.tree = ttk.Treeview(tree_frame, columns=columns, show="headings", height=10)
        for col in columns:
            self.tree.heading(col, text=col)
            self.tree.column(col, width=120)
        scrollbar_tree = ttk.Scrollbar(tree_frame, orient=tk.VERTICAL, command=self.tree.yview)
        self.tree.configure(yscrollcommand=scrollbar_tree.set)
        self.tree.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)
        scrollbar_tree.pack(side=tk.RIGHT, fill=tk.Y)

        def _log(msg):
            def update_log():
                try:
                    timestamp = datetime.now().strftime("%H:%M:%S")
                    self.log_text.insert(tk.END, f"[{timestamp}] {msg}\n")
                    self.log_text.see(tk.END)
                except Exception:
                    pass
            try:
                if hasattr(self, 'root') and self.root:
                    self.root.after(0, update_log)
                else:
                    print(msg)
            except Exception:
                print(msg)

        self._print = _log
        self._db_worker._log = _log
        self._print("GUI setup complete.")

        top_bar = tk.Frame(self.root)
        top_bar.pack(fill=tk.X, padx=6, pady=(4, 0))
        tk.Frame(top_bar).pack(side=tk.LEFT, fill=tk.X, expand=True)
        self.search_var = tk.StringVar()
        search_entry = tk.Entry(top_bar, textvariable=self.search_var, width=30)
        search_entry.pack(side=tk.RIGHT, padx=(4, 2))
        search_entry.bind('<Return>', lambda _e: self.do_search())
        search_btn = tk.Button(top_bar, text="Search", command=self.do_search)
        search_btn.pack(side=tk.RIGHT, padx=(2, 2))
        clear_btn = tk.Button(top_bar, text="Clear", command=self.clear_search)
        clear_btn.pack(side=tk.RIGHT, padx=(2, 8))
        self._filter_label = tk.Label(top_bar, text="Showing all tasks", anchor="e")
        self._filter_label.pack(side=tk.RIGHT, padx=(4, 8))

        self._task_rows: Dict[str, tuple] = {}
        self._filter_query: str = ""
        self._search_entry = search_entry

    def load_data(self):
        try:
            data = load_network_from_mysql()
        except Exception as e:
            self._print(f"Error loading from MySQL: {e}")
            data = None

        if not data:
            self._print("No data found in MySQL. Starting with empty.")
            data = {
                "sheets": ["Main"],
                "current_sheet": "Main",
                "sheet_zoom": {},
                "nodes": [],
                "groups": [],
            }

        try:
            self.sheets = data.get("sheets", ["Main"])
            self.current_sheet = data.get("current_sheet", getattr(self, "current_sheet", "Main"))
            self.sheet_zoom = data.get("sheet_zoom", getattr(self, "sheet_zoom", {}))

            raw_nodes = [nd for nd in data.get("nodes", []) if "name" in nd]
            self.nodes = {nd["name"]: NodeData(nd) for nd in raw_nodes}
            self.groups = {gd["name"]: GroupData(gd) for gd in data.get("groups", []) if "name" in gd}
            saved_sheet_zoom = data.get("sheet_zoom", {})
            for nd in raw_nodes:
                node = self.nodes[nd["name"]]
                try:
                    if ("base_x" in nd) or ("base_y" in nd):
                        node.base_x = float(nd.get("base_x", nd.get("x", 100)))
                        node.base_y = float(nd.get("base_y", nd.get("y", 100)))
                    else:
                        z = saved_sheet_zoom.get(node.sheet_name)
                        if z:
                            node.base_x = float(nd.get("x", 100)) / float(z)
                            node.base_y = float(nd.get("y", 100)) / float(z)
                        else:
                            node.base_x = float(nd.get("x", 100))
                            node.base_y = float(nd.get("y", 100))
                except Exception:
                    node.base_x = float(nd.get("x", 100))
                    node.base_y = float(nd.get("y", 100))

            for n in self.nodes.values():
                n.connections = [c for c in n.connections if c in self.nodes]
                if n.group:
                    grp = self.groups.get(n.group)
                    if not grp or getattr(grp, 'sheet_name', 'Main') != n.sheet_name:
                        n.group = None
            for g in self.groups.values():
                g.nodes = [n for n in g.nodes if n in self.nodes and self.nodes[n].sheet_name == getattr(g, 'sheet_name', 'Main')]
            self._print(f"Data loaded: {len(self.nodes)} nodes, {len(self.groups)} groups.")
        except json.JSONDecodeError as e:
            self._print(f"JSON decode error: {e}")
        except Exception as e:
            self._print(f"Error loading data: {str(e)}")

    def update_node_status_in_db(self, node_name: str):
        node = self.nodes.get(node_name)
        if not node:
            return
        self._db_worker.enqueue(
            node_name=node_name,
            alive=int(node.alive),
            color=node.color,
            last_active=node.last_active,
            last_status_change=node.last_status_change,
            total_down_time=int(node.total_down_time or 0),
            last_down_time=node.last_down_time,
            previous_alive=int(node.previous_alive),
            disabled=int(node.disabled),
        )

    def save_data(self):
        try:
            self._sync_deleted_nodes_from_db()
        except Exception as e:
            self._print(f"Warning: sync after save failed: {e}")

    def _sync_deleted_nodes_from_db(self):
        try:
            conn = get_connection()
            cursor = conn.cursor()
            try:
                cursor.execute("SELECT name FROM nodes")
                db_names = {row[0] for row in cursor.fetchall()}
            finally:
                cursor.close()
                conn.close()

            stale = [n for n in list(self.nodes.keys()) if n not in db_names]
            for name in stale:
                del self.nodes[name]
                self._print(f"  Sync: removed stale node '{name}'")
        except Exception as e:
            self._print(f"  Warning: _sync_deleted_nodes_from_db error: {e}")

    def reload_from_database(self):
        """Reload node configuration from MySQL WITHOUT touching alive/color state."""
        try:
            db_data = load_network_from_mysql()
            if not db_data:
                return

            db_nodes = {nd["name"]: nd for nd in db_data.get("nodes", [])}

            for node_name, node_obj in list(self.nodes.items()):
                if node_name in db_nodes:
                    db_node = db_nodes[node_name]
                    changed_fields = []
                    for field, attr in [("ip1", "ip1"), ("ip2", "ip2"),
                                        ("shape", "shape"), ("sheet_name", "sheet_name"),
                                        ("size", "size"), ("notes", "notes")]:
                        new_val = db_node.get(field, getattr(node_obj, attr, None))
                        if getattr(node_obj, attr, None) != new_val:
                            setattr(node_obj, attr, new_val)
                            changed_fields.append(field)
                    if changed_fields:
                        self._print(f"Updated node '{node_name}' fields: {changed_fields}")
                else:
                    del self.nodes[node_name]
                    self._print(f"Removed node '{node_name}' (deleted from DB)")

            for node_name, db_node in db_nodes.items():
                if node_name not in self.nodes:
                    self.nodes[node_name] = NodeData(db_node)
                    self._print(f"Added node '{node_name}' from DB")

            self.groups = {
                gd["name"]: GroupData(gd)
                for gd in db_data.get("groups", [])
                if "name" in gd
            }
        except Exception as e:
            self._print(f"Warning: reload_from_database failed: {e}")

    def monitor_all(self) -> None:
        if self._shutdown_event.is_set():
            self._print("Shutdown — stopping monitor loop.")
            return

        self.reload_from_database()

        if self._cycle_in_progress:
            self._print("Previous cycle still running — skipping.")
            return

        self._cycle_in_progress = True

        # FIX: Reset per-node changed flags (not a single shared bool)
        with self._results_lock:
            self._node_temp_results.clear()
        with self._pending_lock:
            self._pending_nodes.clear()
        for node in self.nodes.values():
            node._changed_this_cycle = False

        self._total_tasks  = 0
        self._last_cycle_start = time.time()

        self._print(f"\n--- Cycle {datetime.now().strftime('%H:%M:%S')} ---")

        def _clear_tree():
            for item in self.tree.get_children():
                self.tree.delete(item)
        self.root.after(0, _clear_tree)

        for node_name, node in list(self.nodes.items()):
            self._print(f"\n  Preparing: {node_name} (disabled={node.disabled})")
            if node.disabled:
                with node._lock:
                    if node.color != "#e74c3c" or node.alive:
                        node.previous_alive = node.alive
                        node.color          = "#e74c3c"
                        node.alive          = False
                        node.consec_fail    = 0
                        node._changed_this_cycle = True

                        self._print(f"  {node_name}: forced DOWN (disabled)")
                        self.update_node_status_in_db(node_name)
                continue

            ip_list = [ip for ip in (node.ip1,) if ip]
            if not ip_list:
                continue

            with self._pending_lock:
                self._pending_nodes[node_name] = len(ip_list)

            for ip_idx, ip in enumerate(ip_list, start=1):
                task_id = f"{node_name}_IP{ip_idx}"
                row_id  = self._update_task_row(task_id, node_name, ip,
                                                "Pending", 0,
                                                getattr(node, "consec_fail", 0))
                self._print(f"    Submitting ping IP{ip_idx} '{ip}'")
                try:
                    future = self.executor.submit(ping_wrapped, ip)
                    info   = (node_name, ip_idx, ip, row_id)
                    future.add_done_callback(
                        lambda fut, i=info: self._result_queue.put((i, fut))
                    )
                    self._total_tasks += 1
                except Exception as e:
                    self._print(f"    Submit failed for {ip}: {e}")
                    with self._pending_lock:
                        if node_name in self._pending_nodes:
                            self._pending_nodes[node_name] -= 1

        self._print(f"\n  {self._total_tasks} tasks submitted. Processing asynchronously.")
        self.root.after(50, self._process_ping_queue)
    def _process_ping_queue(self):
        if self._shutdown_event.is_set():
            return

        while True:
            try:
                info, fut = self._result_queue.get_nowait()
            except queue.Empty:
                break

            node_name, ip_idx, ip, row_id = info
            try:
                success, ping_time = fut.result()
            except Exception as e:
                success, ping_time = False, 0.0
                self._print(f"  Ping for {node_name} {ip} exception: {e}")

            node = self.nodes.get(node_name)

            # FIX: Update tree row ONLY here. Do NOT touch node.alive here.
            # All status transitions happen in _finalize_node, after ALL IPs done.
            try:
                status = "SUCCESS" if success else "FAILED"
                rtt_ms = ping_time * 1000
                cur_cf = getattr(node, "consec_fail", 0) if node else 0
                self._update_task_row(row_id, node_name, ip, status, rtt_ms, cur_cf)
            except Exception:
                pass

            with self._results_lock:
                self._node_temp_results.setdefault(node_name, []).append(
                    (bool(success), float(ping_time), ip_idx, ip, row_id)
                )

            finalize_node = False
            with self._pending_lock:
                if node_name in self._pending_nodes:
                    self._pending_nodes[node_name] -= 1
                    if self._pending_nodes[node_name] <= 0:
                        del self._pending_nodes[node_name]
                        finalize_node = True

            if finalize_node:
                try:
                    self._finalize_node(node_name)
                except Exception as e:
                    self._print(f"  finalize error for {node_name}: {e}")

        with self._pending_lock:
            remaining = sum(self._pending_nodes.values()) if self._pending_nodes else 0

        if remaining > 0:
            try:
                self.root.after(50, self._process_ping_queue)
            except Exception:
                pass
            return

        # All pings done
        total_ping_time = time.time() - getattr(self, '_last_cycle_start', time.time())
        self._print(f"All pings processed (cycle time: {total_ping_time:.3f}s)")

        if self._cycle_changed:
            try:
                self.save_data()
            except Exception as e:
                self._print(f"  Save data failed: {e}")

        self._cycle_in_progress = False
        if not self._shutdown_event.is_set():
            try:
                self.root.after(self._monitor_interval_ms, self.monitor_all)
            except Exception:
                try:
                    self.root.after(1000, self.monitor_all)
                except Exception:
                    pass

    def _finalize_node(self, node_name: str):
        """
        Decide final node status based on ALL ping results for this cycle.
        Node is UP if ANY of its IPs responded. DOWN if ALL failed.
        """
        node = self.nodes.get(node_name)
        if not node:
            return

        with self._results_lock:
            results = list(self._node_temp_results.get(node_name, []))

        any_success = any(r[0] for r in results)

        status_changed = False

        with node._lock:
            if getattr(node, "consec_fail", None) is None:
                node.consec_fail = 0

            if any_success:
                node.consec_fail = 0
                now_str = datetime.now().strftime("%d/%m/%Y %H:%M:%S")

                if not node.alive:
                    # Transition: DOWN -> UP
                    if node.last_down_time:
                        downtime = time.time() - node.last_down_time
                        node.total_down_time = int((node.total_down_time or 0) + downtime)
                    node.previous_alive = node.alive  # False
                    node.last_down_time = None
                    node.color = "#01fd6a"
                    node.alive = True
                    node.last_active = now_str
                    node.last_status_change = time.time()
                    status_changed = True
                    self._print(f"  ✅ Node {node_name} is UP (recovered).")
                else:
                    # Already alive: refresh last_active & color
                    node.last_active = now_str
                    if node.color != "#01fd6a":
                        node.color = "#01fd6a"
                        self.update_node_status_in_db(node_name)
            else:
                # All IPs failed this cycle
                node.consec_fail += 1

                if node.consec_fail >= self.CONSECUTIVE_FAILURES_THRESHOLD:
                    if node.alive:
                        # Transition: UP -> DOWN
                        node.previous_alive = node.alive  # True
                        node.alive = False
                        node.color = "#f22009"
                        node.last_down_time = time.time()
                        node.last_status_change = time.time()
                        status_changed = True
                        self._print(f"  ❌ Node {node_name} is DOWN "
                                    f"({node.consec_fail} consecutive failures).")
                    else:
                        # Already down: just refresh color + timestamp
                        if node.color != "#f22009":
                            node.color = "#f22009"
                            self.update_node_status_in_db(node_name)
                        node.last_status_change = time.time()
                else:
                    self._print(f"  ⚠ Node {node_name}: failure "
                                f"{node.consec_fail}/{self.CONSECUTIVE_FAILURES_THRESHOLD} "
                                f"(not marked DOWN yet)")

        if status_changed:
            self._cycle_changed = True
            self.update_node_status_in_db(node_name)
            try:
                self.log_node_event(
                    node.name, node.starttime, node.last_down_time,
                    int(node.total_down_time or 0), node.alive, node.disabled
                )
            except Exception:
                pass

    # ---- Task row cache / filtering ----
    def _update_task_row(self, row_id: str, node_name: str, ip: str, status: str,
                         rtt_ms: float, consec_fail: int) -> str:
        rtt_display = f"{rtt_ms:.2f}" if rtt_ms > 0 else "0.00"
        self._task_rows[row_id] = (row_id, node_name, ip, status, rtt_display, consec_fail)
        q = (self._filter_query or "").strip().lower()
        matches = (not q) or ((node_name and q in node_name.lower()) or (ip and q in ip.lower()))
        try:
            if matches:
                if self.tree.exists(row_id):
                    self.tree.item(row_id, values=(row_id, node_name, ip, status, rtt_display, consec_fail))
                    return row_id
                else:
                    try:
                        self.tree.insert("", "end", iid=row_id,
                                         values=(row_id, node_name, ip, status, rtt_display, consec_fail))
                        return row_id
                    except tk.TclError:
                        alt_id = f"{row_id}_{int(time.time()*1000)}"
                        try:
                            self.tree.insert("", "end", iid=alt_id,
                                             values=(alt_id, node_name, ip, status, rtt_display, consec_fail))
                            self._task_rows[alt_id] = (alt_id, node_name, ip, status, rtt_display, consec_fail)
                            return alt_id
                        except Exception:
                            return row_id
            else:
                try:
                    if self.tree.exists(row_id):
                        self.tree.delete(row_id)
                except Exception:
                    pass
                return row_id
        except Exception:
            return row_id

    def _apply_filter(self):
        q = (self._filter_query or "").strip().lower()
        try:
            for it in self.tree.get_children():
                self.tree.delete(it)
        except Exception:
            pass
        count = 0
        for _rid, (rid, node_name, ip, status, rtt_display, consec) in list(self._task_rows.items()):
            if not q or (node_name and q in node_name.lower()) or (ip and q in ip.lower()):
                try:
                    self.tree.insert("", "end", iid=rid,
                                     values=(rid, node_name, ip, status, rtt_display, consec))
                    count += 1
                except Exception:
                    try:
                        alt_id = f"{rid}_{int(time.time()*1000)}"
                        self.tree.insert("", "end", iid=alt_id,
                                         values=(alt_id, node_name, ip, status, rtt_display, consec))
                        count += 1
                    except Exception:
                        pass
        try:
            if self._filter_query:
                self._filter_label.config(text=f"Filter: '{self._filter_query}' ({count})")
            else:
                self._filter_label.config(text="Showing all tasks")
        except Exception:
            pass

    def do_search(self, event=None):
        self._filter_query = (self.search_var.get() or "").strip()
        self._apply_filter()

    def clear_search(self):
        self.search_var.set("")
        self._filter_query = ""
        self._apply_filter()

    def log_node_event(self, plant_name: str, starttime: float, last_down_time: Optional[float],
                       total_down_time: int, alive: bool, disabled: bool):
        if not self.db_cursor or not self.db_conn:
            return
        event_time = datetime.now()
        starttime_dt = datetime.fromtimestamp(starttime) if starttime else None
        last_down_time_dt = datetime.fromtimestamp(last_down_time) if last_down_time else None
        uptime = int(time.time() - starttime - (total_down_time or 0)) if alive and not disabled else 0
        try:
            self.db_cursor.execute(
                """
                INSERT INTO node_events (plant_name, event_time, starttime, last_down_time,
                                         total_down_time, uptime, disabled, user_id)
                VALUES (%s, %s, %s, %s, %s, %s, %s, %s)
                """,
                (plant_name, event_time, starttime_dt, last_down_time_dt,
                 int(total_down_time or 0), uptime, disabled, None)
            )
            self.db_conn.commit()
        except Exception as e:
            self._print(f"  DB log error: {e}")

    def run(self):
        self.setup_gui()
        def _start_once():
            if not self._shutdown_event.is_set():
                try:
                    self.monitor_all()
                except Exception as e:
                    self._print(f"Failed to start monitoring: {e}")
            else:
                try:
                    self.root.quit()
                except Exception:
                    pass
        self.root.after(1000, _start_once)
        self.root.protocol("WM_DELETE_WINDOW", self.on_closing)
        try:
            self.root.mainloop()
        except Exception as e:
            self._print(f"GUI error: {str(e)}")

    def on_closing(self):
        self._print("Shutting down gracefully...")
        self._shutdown_event.set()
        try:
            self._db_worker.stop()
            self._db_worker.join(timeout=5)
        except Exception as e:
            self._print(f"DB worker shutdown error: {e}")
        try:
            self.observer.stop()
            self.observer.join(timeout=2)
        except Exception as e:
            self._print(f"Observer shutdown error: {str(e)}")
        try:
            self.executor.shutdown(wait=False)
        except Exception as e:
            self._print(f"Executor shutdown error: {e}")
        try:
            if self.db_cursor:
                self.db_cursor.close()
            if self.db_conn:
                self.db_conn.close()
        except Exception as e:
            self._print(f"Database close error: {str(e)}")
        try:
            self.root.destroy()
        except Exception:
            pass
        self._print("Shutdown complete.")

    def __del__(self):
        try:
            if hasattr(self, 'observer'):
                self.observer.stop()
                self.observer.join(timeout=1)
        except Exception:
            pass
        try:
            if hasattr(self, '_db_worker'):
                self._db_worker.stop()
        except Exception:
            pass
        try:
            if hasattr(self, 'db_cursor') and self.db_cursor:
                self.db_cursor.close()
            if hasattr(self, 'db_conn') and self.db_conn:
                self.db_conn.close()
        except Exception:
            pass
        try:
            if hasattr(self, 'executor'):
                self.executor.shutdown(wait=False)
        except Exception:
            pass

if __name__ == "__main__":
    try:
        import icmplib
        be = Backend()
        try:
            be.run()
        except KeyboardInterrupt:
            be._print("\nMonitoring stopped by user.")
    except ImportError:
        print("ERROR: 'icmplib' package is required.")
        print("Install with: pip install icmplib")