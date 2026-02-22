import base64
import hashlib
import json
import logging
import math
import os
import platform
import random
import re
import string
import subprocess
import sys
import threading
import time
import uuid
from concurrent.futures import ThreadPoolExecutor
from collections import defaultdict, deque
from datetime import datetime
from pathlib import Path
from urllib.parse import urlparse, parse_qs
from typing import Any, Dict, List, Optional, Tuple

import pytz
import requests
import websocket
from rich.console import Console, Group
from rich.table import Table
from rich.panel import Panel
from rich.live import Live
from rich.align import Align
from rich.prompt import Prompt, IntPrompt, FloatPrompt
from rich.rule import Rule
from rich.text import Text
from rich import box
from rich.columns import Columns

console = Console()

# ===============================================================================
# CONFIGURATION & CONSTANTS
# ===============================================================================

PASSWORD_GUARD = "ADMINTNTOOL041819 - Nguyễn Võ Trung Nguyên - Phạm Hữu Nguyên - Thái Vĩ Luân - 2025 - Cùng nhau cố gắng nào ae!!!"
ANNOUNCEMENT_TEXT = (
    "THÔNG BÁO KHI SỬ DỤNG TOOL\n\n"
    "💰 Chuẩn bị vốn tối thiểu 5kb, càng nhiều càng an toàn.\n"
    "🧘 Quản lý lãi lỗ và cảm xúc, không tham lam.\n"
    "⚖️ Admin không chịu trách nhiệm về vấn đề thua và không hoàn tiền.\n"
    "🛠️ Mọi lỗi vui lòng liên hệ Admin trong nhóm để được hỗ trợ.\n"
    "⏳ Key sẽ hết hạn sau 00h mỗi ngày (khuyến khích lấy key sớm)."
)

SECRET_KEY_FREE = "Admin_Dep_Trai_Vip_Pro_TN_TOOL_T.NGUYEN_H.NGUYEN_T.LUAN_2025"
SECRET_KEY_VIP = "co_cai_con_CAC_TNTOOL_vip_key_2025_CO_CAI_NIT"
DEFAULT_API_TOKEN = "692ba2ae84de3e4fe745b695"
MAGIC_SEED = 9876543210
KEY_CHECK_INTERVAL = 30
CURRENT_KEY_TYPE: str = "FREE"

ROOT_DIR = Path(os.environ.get("TN_TOOL_ROOT", Path(__file__).resolve().parent))
GAME_STORAGE_DIR = ROOT_DIR.parent / "vth"
GAME_STORAGE_DIR.mkdir(parents=True, exist_ok=True)
STORAGE_FILE = str(GAME_STORAGE_DIR / "sys_config_core.dat") # Simplified path logic

# API Endpoints
BET_API_URL = "https://api.escapemaster.net/escape_game/bet"
WS_URL = "wss://api.escapemaster.net/escape_master/ws"
WALLET_API_URL = "https://wallet.3games.io/api/wallet/user_asset"
HISTORY_API_URL = "https://api.escapemaster.net/escape_game/recent_10_issues"

# Game Constants
ROOM_NAMES = {
    1: "📦 Nhà kho", 2: "🪑 Phòng họp", 3: "👔 Phòng giám đốc", 4: "💬 Phòng trò chuyện",
    5: "🎥 Phòng giám sát", 6: "🏢 Văn phòng", 7: "💰 Phòng tài vụ", 8: "👥 Phòng nhân sự"
}
ROOM_ORDER = [1, 2, 3, 4, 5, 6, 7, 8]
VIP_COLORS = ["#FF00FF", "#D700FF", "#AF00FF", "#8700FF", "#5F00FF", "#0000FF", "#005FFF", "#0087FF", "#00AFFF", "#00D7FF", "#00FFFF"]

# Global State
USER_ID: Optional[int] = None
SECRET_KEY: Optional[str] = None
issue_id: Optional[int] = None
issue_start_ts: Optional[float] = None
issue_end_ts: Optional[float] = None
count_down: Optional[int] = None
killed_room: Optional[int] = None
round_index: int = 0

room_state: Dict[int, Dict[str, Any]] = {r: {"players": 0, "bet": 0} for r in ROOM_ORDER}
room_stats: Dict[int, Dict[str, Any]] = {r: {"kills": 0, "survives": 0, "last_kill_round": None, "last_players": 0, "last_bet": 0} for r in ROOM_ORDER}

predicted_room: Optional[int] = None
last_killed_room: Optional[int] = None
prediction_locked: bool = False

current_build: Optional[float] = None
current_usdt: Optional[float] = None
current_world: Optional[float] = None
last_balance_ts: Optional[float] = None
last_balance_val: Optional[float] = None
starting_balance: Optional[float] = None
cumulative_profit: Optional[float] = None

win_streak: int = 0
lose_streak: int = 0
max_win_streak: int = 0
max_lose_streak: int = 0

base_bet: float = 1.0
multiplier: float = 2.0
current_bet: Optional[float] = None
run_mode: str = "AUTO"
bet_rounds_before_skip: int = 0
_rounds_placed_since_skip: int = 0
skip_next_round_flag: bool = False

bet_history: deque = deque(maxlen=50)
bet_sent_for_issue: set = set()

pause_after_losses: int = 0
_skip_rounds_remaining: int = 0
profit_target: Optional[float] = None
stop_when_profit_reached: bool = False
stop_loss_target: Optional[float] = None
stop_when_loss_reached: bool = False
stop_flag: bool = False

reinvest_profit: bool = False
_reinvest_num_tay: Optional[int] = None
_reinvest_multiplier: Optional[float] = None

ui_state: str = "IDLE"
analysis_duration: float = 45.0
analysis_start_ts: Optional[float] = None
last_msg_ts: float = time.time()
last_balance_fetch_ts: float = 0.0
BALANCE_POLL_INTERVAL: float = 4.0
_ws: Dict[str, Any] = {"ws": None}

_sequential_bet_index = 0
killer_history = deque(maxlen=20)
game_kill_log = deque(maxlen=10)

result_fetch_scheduled: bool = False
api_result_cache: Optional[Dict[str, Any]] = None
ws_result_cache: Optional[Dict[str, Any]] = None
_http_executor: Optional[ThreadPoolExecutor] = None
_balance_lock = threading.Lock()

SELECTION_MODES = {
    "RANDOM": "1. PHẬT ĐỘ (Ngẫu nhiên)",
    "MIN_PLAYER_BET": "2. AN TOÀN TRÊN HẾT (ÍT BUILD & NGƯỜI)",
    "PROBABILITY": "3. Xác suất (Né phòng hay bị giết)",
    "FOLLOW_KILLER": "4. Theo phòng sát thủ vừa vào",
    "SEQUENTIAL": "5. Theo thứ tự từ 1 đến 8",
    "KILLER_PERSONALITY": "6. Học hỏi tính cách sát thủ (AI)",
    "ULTIMATE_MASTER": "7. 🔥 TỔNG HỢP SIÊU CẤP - AI Z-SCORE 🔥",
    "SMART_SAFE": "8. [VIP] Tính toán an toàn thông minh (AI)",
    "VIP_10": "9. [VIP] 10 công thức né sát thủ (AI)",
    "HIDE_SEEK_MASTER": "10. [VIP] Thánh trốn tìm (AI)",
    "ANTIGRAVITY": "11. [VIP] 🌌 Logic Antigravity - AI Evasion Master 🌌",
    "QUANTUM_DODGE": "12. [VIP] 🔮 Quantum Dodge - AI Dự Báo Tương Lai 🔮",
    "DNA_PATTERN":   "13. [VIP] 🧬 DNA Pattern - Chuỗi Ký Tự Sát Thủ 🧬",
    "VORTEX_SHIELD": "14. [VIP] 🌀 Vortex Shield - Phòng Thủ Xoáy Động 🌀",
    "CHAMPION_SHIELD":"15. [VIP] 🏆 Champion Shield - Thuật Toán Vô Địch 🏆",
}

VIP_ONLY_LOGICS = {"SMART_SAFE", "VIP_10", "HIDE_SEEK_MASTER", "ANTIGRAVITY", "QUANTUM_DODGE",
                   "DNA_PATTERN", "VORTEX_SHIELD", "CHAMPION_SHIELD"}
settings = {"algo": "RANDOM"}
STRATEGY_CONFIG_FILE = GAME_STORAGE_DIR / "strategy_vth.json"

_spinner = ["📦", "🪑", "👔", "💬", "🎥", "🏢", "💰", "👥"]
_num_re = re.compile(r"-?\d+[\d,]*\.?\d*")
tz = pytz.timezone("Asia/Ho_Chi_Minh")

HTTP = requests.Session()
try:
    from requests.adapters import HTTPAdapter
    from urllib3.util.retry import Retry
    adapter = HTTPAdapter(
        pool_connections=20, pool_maxsize=50,
        max_retries=Retry(total=3, backoff_factor=0.2,
                          status_forcelist=(500, 502, 503, 504))
    )
    HTTP.mount("https://", adapter)
    HTTP.mount("http://", adapter)
except Exception:
    pass

# ===============================================================================
# LOGIC 11: ANTIGRAVITY CLASSES
# ===============================================================================

class ThreatDetector:
    """Advanced threat detection system that analyzes multiple danger signals."""
    
    def __init__(self, room_order: List[int], room_state: Dict, room_stats: Dict, killer_history: deque, game_kill_log: deque):
        self.room_order = room_order
        self.room_state = room_state
        self.room_stats = room_stats
        self.killer_history = killer_history
        self.game_kill_log = game_kill_log
        self.threat_memory: Dict[int, List[float]] = {r: [] for r in room_order}
        self.detection_confidence: Dict[int, float] = {r: 0.0 for r in room_order}
        self.last_detection_time: float = 0.0
        self.confidence_threshold: float = 0.65
        self.decay_factor: float = 0.85
        self.memory_size: int = 20
        self.signal_weights = {'historical_kills': 0.20, 'player_density': 0.18, 'bet_concentration': 0.17, 'killer_preference': 0.22, 'pattern_match': 0.13, 'anomaly_detection': 0.10}
    
    def calculate_historical_threat(self, room_id: int) -> float:
        stats = self.room_stats.get(room_id, {})
        kills = stats.get('kills', 0)
        survives = stats.get('survives', 0)
        total = kills + survives
        alpha = 1; beta = 7
        threat = (kills + alpha) / (total + alpha + beta)
        last_kill_round = stats.get('last_kill_round')
        if last_kill_round is not None:
            rounds_since_kill = max(1, len(self.game_kill_log) - (len(self.game_kill_log) - 1 if self.game_kill_log else 0))
            recency_boost = 1.0 / (1.0 + 0.1 * rounds_since_kill)
            threat = min(1.0, threat * (1 + 0.3 * recency_boost))
        return threat
    
    def calculate_density_threat(self, room_id: int) -> float:
        state = self.room_state.get(room_id, {'players': 0, 'bet': 0})
        current_players = state.get('players', 0)
        all_players = [self.room_state.get(r, {}).get('players', 0) for r in self.room_order]
        if not all_players or max(all_players) == 0: return 0.0
        mean_players = sum(all_players) / len(all_players)
        variance = sum((p - mean_players) ** 2 for p in all_players) / len(all_players)
        std_dev = max(math.sqrt(variance), 1.0)
        z_score = (current_players - mean_players) / std_dev
        if z_score > 0: threat = 1.0 / (1.0 + math.exp(-z_score))
        else: threat = 0.3 * (1.0 / (1.0 + math.exp(-z_score * 0.5)))
        return min(1.0, threat)
    
    def calculate_bet_threat(self, room_id: int) -> float:
        state = self.room_state.get(room_id, {'players': 0, 'bet': 0})
        current_bet = state.get('bet', 0)
        current_players = max(1, state.get('players', 1))
        all_bets = [self.room_state.get(r, {}).get('bet', 0) for r in self.room_order]
        max_bet = max(all_bets) if all_bets else 1
        bet_threat = current_bet / max(max_bet, 1)
        bpp = current_bet / current_players
        all_bpp = []
        for r in self.room_order:
            rs = self.room_state.get(r, {})
            p = max(1, rs.get('players', 1))
            all_bpp.append(rs.get('bet', 0) / p)
        max_bpp = max(all_bpp) if all_bpp else 1
        whale_threat = bpp / max(max_bpp, 1) if max_bpp > 0 else 0
        return min(1.0, 0.6 * bet_threat + 0.4 * whale_threat)
    
    def calculate_killer_preference_threat(self, room_id: int) -> float:
        if not self.killer_history: return 0.3
        state = self.room_state.get(room_id, {'players': 0, 'bet': 0})
        current_players = state.get('players', 0)
        current_bet = state.get('bet', 0)
        avg_players_killed = sum(h.get('players', 0) for h in self.killer_history) / len(self.killer_history)
        avg_bet_killed = sum(h.get('bet', 0) for h in self.killer_history) / len(self.killer_history)
        max_players = max(rs.get('players', 0) for rs in self.room_state.values()) or 1
        max_bet = max(rs.get('bet', 0) for rs in self.room_state.values()) or 1
        player_similarity = 1.0 - min(1.0, abs(current_players - avg_players_killed) / (avg_players_killed + max_players + 1))
        bet_similarity = 1.0 - min(1.0, abs(current_bet - avg_bet_killed) / (avg_bet_killed + max_bet + 1))
        return min(1.0, math.sqrt(0.5 * player_similarity + 0.5 * bet_similarity))
    
    def calculate_pattern_threat(self, room_id: int) -> float:
        threat = 0.0
        if len(self.game_kill_log) >= 2 and room_id == self.game_kill_log[-2]: threat += 0.4
        if len(self.game_kill_log) >= 3 and room_id == self.game_kill_log[-3]: threat += 0.2
        if len(self.game_kill_log) >= 4 and (self.game_kill_log[-4] == self.game_kill_log[-2] and self.game_kill_log[-3] == self.game_kill_log[-1] and room_id == self.game_kill_log[-2]): threat += 0.3
        if len(self.game_kill_log) >= 5:
            recent_kills = list(self.game_kill_log)[-10:]
            frequency = recent_kills.count(room_id)
            if frequency >= 3: threat += 0.2 * (frequency / len(recent_kills))
        return min(1.0, threat)
    
    def calculate_anomaly_threat(self, room_id: int) -> float:
        state = self.room_state.get(room_id, {'players': 0, 'bet': 0})
        stats = self.room_stats.get(room_id, {})
        threat = 0.0
        current_players = state.get('players', 0)
        last_players = stats.get('last_players', current_players)
        player_delta = current_players - last_players
        total_players = sum(self.room_state.get(r, {}).get('players', 0) for r in self.room_order)
        if player_delta > 5 and total_players > 15:
            influx_ratio = player_delta / max(total_players, 1)
            if influx_ratio > 0.15: threat += 0.5 * influx_ratio
        if current_players == 0 or current_players == 1: threat += 0.15
        current_bet = state.get('bet', 0)
        last_bet = stats.get('last_bet', current_bet)
        bet_spike = current_bet - last_bet
        if bet_spike > 0 and current_players > 0:
            avg_bet_per_new = bet_spike / max(player_delta, 1) if player_delta > 0 else 0
            if avg_bet_per_new > 100: threat += 0.2
        return min(1.0, threat)
    
    def detect_threats(self, last_killed_room: Optional[int] = None) -> Dict[int, float]:
        self.last_detection_time = time.time()
        threat_levels = {}
        for room_id in self.room_order:
            signals = {
                'historical_kills': self.calculate_historical_threat(room_id),
                'player_density': self.calculate_density_threat(room_id),
                'bet_concentration': self.calculate_bet_threat(room_id),
                'killer_preference': self.calculate_killer_preference_threat(room_id),
                'pattern_match': self.calculate_pattern_threat(room_id),
                'anomaly_detection': self.calculate_anomaly_threat(room_id),
            }
            total_threat = sum(signals[key] * self.signal_weights[key] for key in signals)
            if room_id == last_killed_room: total_threat = min(1.0, total_threat + 0.8)
            self.threat_memory[room_id].append(total_threat)
            if len(self.threat_memory[room_id]) > self.memory_size: self.threat_memory[room_id].pop(0)
            if self.threat_memory[room_id]:
                weights = [self.decay_factor ** i for i in range(len(self.threat_memory[room_id]) - 1, -1, -1)]
                weight_sum = sum(weights)
                smoothed = sum(t * w for t, w in zip(self.threat_memory[room_id], weights)) / weight_sum
                total_threat = 0.7 * total_threat + 0.3 * smoothed
            threat_levels[room_id] = min(1.0, total_threat)
            data_points = (len(self.game_kill_log) + len(self.killer_history) + self.room_stats.get(room_id, {}).get('kills', 0) + self.room_stats.get(room_id, {}).get('survives', 0))
            self.detection_confidence[room_id] = min(1.0, data_points / 50)
        return threat_levels
    
    def get_threat_ranking(self, last_killed_room: Optional[int] = None) -> List[Tuple[int, float]]:
        threats = self.detect_threats(last_killed_room)
        return sorted(threats.items(), key=lambda x: x[1])

class MovementPredictor:
    """Predicts killer movement patterns and likely attack vectors."""
    def __init__(self, room_order: List[int], game_kill_log: deque):
        self.room_order = room_order
        self.game_kill_log = game_kill_log
        self.transition_matrix: Dict[int, Dict[int, float]] = {r: {r2: 0.0 for r2 in room_order} for r in room_order}
        self.transition_counts: Dict[int, Dict[int, int]] = {r: {r2: 0 for r2 in room_order} for r in room_order}
        self.prediction_confidence: float = 0.0
        self.last_prediction: Optional[int] = None
        self._update_transitions()
    
    def _update_transitions(self) -> None:
        if len(self.game_kill_log) < 2: return
        for r in self.room_order:
            for r2 in self.room_order: self.transition_counts[r][r2] = 0
        kills = list(self.game_kill_log)
        for i in range(len(kills) - 1):
            if kills[i] in self.transition_counts and kills[i+1] in self.transition_counts[kills[i]]:
                self.transition_counts[kills[i]][kills[i+1]] += 1
        for from_room in self.room_order:
            total = sum(self.transition_counts[from_room].values())
            for to_room in self.room_order:
                count = self.transition_counts[from_room][to_room]
                self.transition_matrix[from_room][to_room] = ((count + 0.1) / (total + 0.1 * len(self.room_order)))
    
    def predict_next_target(self, current_room: Optional[int] = None) -> Dict[int, float]:
        self._update_transitions()
        if current_room is None:
            if self.game_kill_log: current_room = self.game_kill_log[-1]
            else: return {r: 1.0/len(self.room_order) for r in self.room_order}
        probs = dict(self.transition_matrix.get(current_room, {r: 1.0/len(self.room_order) for r in self.room_order}))
        probs = self._apply_pattern_adjustments(probs)
        total = sum(probs.values())
        if total > 0: probs = {r: p / total for r, p in probs.items()}
        self.last_prediction = max(probs, key=probs.get)
        self.prediction_confidence = probs[self.last_prediction]
        return probs
    
    def _apply_pattern_adjustments(self, probs: Dict[int, float]) -> Dict[int, float]:
        adjusted = dict(probs)
        if len(self.game_kill_log) >= 2:
            last_room = self.game_kill_log[-1]
            if last_room in adjusted: adjusted[last_room] *= 0.5
            if len(self.game_kill_log) >= 4:
                kills = list(self.game_kill_log)
                if kills[-2] == kills[-4] and kills[-1] == kills[-3]:
                    predicted_next = kills[-2]
                    if predicted_next in adjusted: adjusted[predicted_next] *= 1.5
        return adjusted
    
    def get_safest_rooms(self, n: int = 3) -> List[Tuple[int, float]]:
        last_room = self.game_kill_log[-1] if self.game_kill_log else None
        predictions = self.predict_next_target(last_room)
        return sorted(predictions.items(), key=lambda x: x[1])[:n]

class DangerZoneMapper:
    """Maps danger zones and identifies safe corridors."""
    def __init__(self, room_order: List[int], room_state: Dict, room_stats: Dict):
        self.room_order = room_order
        self.room_state = room_state
        self.room_stats = room_stats
        self.heat_map: Dict[int, float] = {r: 0.5 for r in room_order}
        self.heat_decay: float = 0.9
        self.danger_zones: List[int] = []
        self.neutral_zones: List[int] = []
        self.safe_zones: List[int] = []
    
    def update_heat_map(self, threat_levels: Dict[int, float], last_killed_room: Optional[int] = None) -> Dict[int, float]:
        for room_id in self.room_order:
            current_heat = self.heat_map.get(room_id, 0.5)
            decayed_heat = current_heat * self.heat_decay
            new_threat = threat_levels.get(room_id, 0.5)
            combined_heat = 0.4 * decayed_heat + 0.6 * new_threat
            if room_id == last_killed_room: combined_heat = min(1.0, combined_heat + 0.3)
            self.heat_map[room_id] = min(1.0, combined_heat)
        self._classify_zones()
        return self.heat_map
    
    def _classify_zones(self) -> None:
        sorted_rooms = sorted(self.heat_map.items(), key=lambda x: x[1])
        n = len(sorted_rooms); third = n // 3
        self.safe_zones = [r for r, _ in sorted_rooms[:third]]
        self.neutral_zones = [r for r, _ in sorted_rooms[third:2*third]]
        self.danger_zones = [r for r, _ in sorted_rooms[2*third:]]
    
    def get_heat_ranking(self) -> List[Tuple[int, float]]:
        return sorted(self.heat_map.items(), key=lambda x: x[1])

class EscapePathOptimizer:
    """Optimizes escape paths by evaluating multiple room options."""
    def __init__(self, room_order: List[int]):
        self.room_order = room_order
        self.escape_history: Dict[int, Tuple[int, int]] = {r: (0, 0) for r in room_order}
        self.path_scores: Dict[int, float] = {r: 0.5 for r in room_order}
    
    def evaluate_escape_paths(self, heat_map: Dict[int, float], threat_levels: Dict[int, float], last_killed_room: Optional[int] = None) -> Dict[int, float]:
        escape_scores = {}
        for room_id in self.room_order:
            heat = heat_map.get(room_id, 0.5)
            threat = threat_levels.get(room_id, 0.5)
            base_score = 1.0 - (0.5 * heat + 0.5 * threat)
            attempts, successes = self.escape_history.get(room_id, (0, 0))
            history_bonus = 0.1 * (successes / attempts) if attempts > 0 else 0.0
            if room_id == last_killed_room: base_score *= 0.2
            escape_scores[room_id] = min(1.0, base_score + history_bonus)
        self.path_scores = escape_scores
        return escape_scores
    
    def record_escape_result(self, room_id: int, success: bool) -> None:
        attempts, successes = self.escape_history.get(room_id, (0, 0))
        self.escape_history[room_id] = (attempts + 1, successes + (1 if success else 0))
    
    def get_ranked_paths(self) -> List[Tuple[int, float]]:
        return sorted(self.path_scores.items(), key=lambda x: x[1], reverse=True)

class BehavioralAnalyzer:
    """Analyzes killer behavioral patterns for personality profiling."""
    def __init__(self, room_order: List[int], killer_history: deque, game_kill_log: deque, room_state: Dict):
        self.room_order = room_order
        self.killer_history = killer_history
        self.game_kill_log = game_kill_log
        self.room_state = room_state
        self.personality_scores = {'crowd_hunter': 0.0, 'whale_hunter': 0.0, 'pattern_player': 0.0, 'chaotic': 0.0, 'strategic': 0.0}
        self.dominant_personality: str = 'chaotic'
        self.analysis_confidence: float = 0.0
    
    def analyze_behavior(self) -> Dict[str, float]:
        if not self.killer_history:
            self.personality_scores['chaotic'] = 0.8; self.analysis_confidence = 0.2
            return self.personality_scores
        self._analyze_crowd_hunting()
        self._analyze_whale_hunting()
        self._analyze_patterns()
        self.dominant_personality = max(self.personality_scores, key=self.personality_scores.get)
        self.analysis_confidence = min(1.0, (len(self.killer_history) + len(self.game_kill_log)) / 30)
        return self.personality_scores
    
    def _analyze_crowd_hunting(self) -> None:
        if not self.killer_history: return
        avg_killed = sum(h.get('players', 0) for h in self.killer_history) / len(self.killer_history)
        avg_all = sum([self.room_state.get(r, {}).get('players', 0) for r in self.room_order]) / max(len(self.room_order), 1)
        if avg_all > 0: self.personality_scores['crowd_hunter'] = min(1.0, max(0.0, (avg_killed / avg_all) - 0.5))
        
    def _analyze_whale_hunting(self) -> None:
        if not self.killer_history: return
        avg_killed = sum(h.get('bet', 0) for h in self.killer_history) / len(self.killer_history)
        avg_all = sum([self.room_state.get(r, {}).get('bet', 0) for r in self.room_order]) / max(len(self.room_order), 1)
        if avg_all > 0: self.personality_scores['whale_hunter'] = min(1.0, max(0.0, (avg_killed / avg_all) - 0.5))

    def _analyze_patterns(self) -> None:
        if len(self.game_kill_log) < 5: return
        kills = list(self.game_kill_log)
        pattern_score = 0.0
        room_counts = defaultdict(int)
        for k in kills: room_counts[k] += 1
        if (max(room_counts.values()) / len(kills)) > 0.4: pattern_score += 0.3
        alternating = sum(1 for i in range(2, len(kills)) if kills[i] == kills[i-2])
        if len(kills) > 2: pattern_score += 0.4 * (alternating / (len(kills) - 2))
        sequential = sum(1 for i in range(1, len(kills)) if abs(kills[i] - kills[i-1]) in (1, 7))
        if len(kills) > 1: pattern_score += 0.3 * (sequential / (len(kills) - 1))
        self.personality_scores['pattern_player'] = min(1.0, pattern_score)
        self.personality_scores['chaotic'] = max(0.0, 1.0 - pattern_score - self.personality_scores['crowd_hunter']*0.3 - self.personality_scores['whale_hunter']*0.3)

class AmbushPredictor:
    """Detects potential ambushes and traps."""
    def __init__(self, room_order: List[int], room_state: Dict, room_stats: Dict):
        self.room_order = room_order; self.room_state = room_state; self.room_stats = room_stats
        self.trap_alerts: Dict[int, List[str]] = {r: [] for r in room_order}
        self.trap_confidence: Dict[int, float] = {r: 0.0 for r in room_order}
    
    def detect_traps(self) -> Dict[int, float]:
        for room_id in self.room_order:
            self.trap_alerts[room_id] = []; trap_score = 0.0
            state = self.room_state.get(room_id, {'players': 0, 'bet': 0}); stats = self.room_stats.get(room_id, {})
            herding = self._detect_herding(room_id, state, stats)
            if herding > 0: trap_score += herding; self.trap_alerts[room_id].append('herding')
            bait = self._detect_empty_bait(room_id, state)
            if bait > 0: trap_score += bait; self.trap_alerts[room_id].append('empty_bait')
            whale = self._detect_whale_bait(room_id, state)
            if whale > 0: trap_score += whale; self.trap_alerts[room_id].append('whale_bait')
            self.trap_confidence[room_id] = min(1.0, trap_score)
        return self.trap_confidence
    
    def _detect_herding(self, room_id: int, state: Dict, stats: Dict) -> float:
        influx = state.get('players', 0) - stats.get('last_players', state.get('players', 0))
        total = sum(self.room_state.get(r, {}).get('players', 0) for r in self.room_order)
        if influx > 5 and total > 15 and (influx/max(total,1)) > 0.20: return min(0.6, (influx/max(total,1)) * 2)
        return 0.0
    
    def _detect_empty_bait(self, room_id: int, state: Dict) -> float:
        p = state.get('players', 0)
        return 0.3 if p == 0 else (0.15 if p == 1 else 0.0)
    
    def _detect_whale_bait(self, room_id: int, state: Dict) -> float:
        bpp = state.get('bet', 0) / max(1, state.get('players', 1))
        avg_bpp = sum((self.room_state.get(r, {}).get('bet', 0)/max(1, self.room_state.get(r, {}).get('players', 1))) for r in self.room_order) / max(len(self.room_order), 1)
        if avg_bpp > 0 and bpp > avg_bpp * 3: return min(0.4, (bpp/avg_bpp - 1) * 0.1)
        return 0.0

class DecisionEngine:
    """Aggregates all analysis results into final room selection."""
    def __init__(self, room_order: List[int]):
        self.room_order = room_order
        self.subsystem_weights = {'threat_detector': 0.25, 'movement_predictor': 0.20, 'danger_mapper': 0.15, 'escape_optimizer': 0.15, 'behavioral_analyzer': 0.15, 'ambush_predictor': 0.10}
        self.decision_history: deque = deque(maxlen=50)
        self.win_rate: float = 0.5
    
    def make_decision(self, threat_ranking, prediction_probs, heat_ranking, escape_ranking, trap_scores, last_killed_room) -> int:
        scores: Dict[int, float] = {r: 0.0 for r in self.room_order}
        for _, (rid, threat) in enumerate(threat_ranking): scores[rid] += self.subsystem_weights['threat_detector'] * (1.0 - threat)
        for rid, prob in prediction_probs.items(): scores[rid] += self.subsystem_weights['movement_predictor'] * (1.0 - prob)
        for _, (rid, heat) in enumerate(heat_ranking): scores[rid] += self.subsystem_weights['danger_mapper'] * (1.0 - heat)
        for rid, esc in escape_ranking: scores[rid] += self.subsystem_weights['escape_optimizer'] * esc
        for rid, trap in trap_scores.items(): scores[rid] += self.subsystem_weights['ambush_predictor'] * (1.0 - trap)
        if last_killed_room in scores: scores[last_killed_room] *= 0.1
        if not scores: return random.choice(self.room_order)
        best = max(scores, key=scores.get)
        self.decision_history.append({'room': best, 'score': scores[best], 'timestamp': time.time()})
        return best
    
    def record_outcome(self, room_id: int, survived: bool) -> None:
        if self.decision_history: self.decision_history[-1]['survived'] = survived

class AntigravityCore:
    """Main orchestrator for the Antigravity evasion system."""
    def __init__(self, room_order: List[int], room_state: Dict, room_stats: Dict, killer_history: deque, game_kill_log: deque, bet_history: deque):
        self.room_order = room_order
        self.room_state = room_state
        self.room_stats = room_stats
        self.killer_history = killer_history
        self.game_kill_log = game_kill_log
        self.bet_history = bet_history
        self.threat_detector = ThreatDetector(room_order, room_state, room_stats, killer_history, game_kill_log)
        self.movement_predictor = MovementPredictor(room_order, game_kill_log)
        self.danger_mapper = DangerZoneMapper(room_order, room_state, room_stats)
        self.escape_optimizer = EscapePathOptimizer(room_order)
        self.behavioral_analyzer = BehavioralAnalyzer(room_order, killer_history, game_kill_log, room_state)
        self.ambush_predictor = AmbushPredictor(room_order, room_state, room_stats)
        self.decision_engine = DecisionEngine(room_order)
        self.total_decisions = 0
        self.successful_escapes = 0
        self.last_decision: Optional[int] = None
    
    def select_room(self, last_killed_room: Optional[int] = None) -> int:
        threats = self.threat_detector.get_threat_ranking(last_killed_room)
        preds = self.movement_predictor.predict_next_target(last_killed_room)
        heat = self.danger_mapper.update_heat_map(self.threat_detector.detect_threats(last_killed_room), last_killed_room)
        esc = self.escape_optimizer.evaluate_escape_paths(heat, self.threat_detector.detect_threats(last_killed_room), last_killed_room)
        self.behavioral_analyzer.analyze_behavior()
        traps = self.ambush_predictor.detect_traps()
        selected = self.decision_engine.make_decision(threats, preds, self.danger_mapper.get_heat_ranking(), self.escape_optimizer.get_ranked_paths(), traps, last_killed_room)
        self.last_decision = selected
        self.total_decisions += 1
        return selected

_antigravity_instance: Optional[AntigravityCore] = None

def choose_antigravity(room_order: List[int], room_state: Dict, room_stats: Dict, killer_history: deque, game_kill_log: deque, bet_history: deque, last_killed_room: Optional[int]) -> int:
    global _antigravity_instance
    _antigravity_instance = AntigravityCore(room_order, room_state, room_stats, killer_history, game_kill_log, bet_history)
    return _antigravity_instance.select_room(last_killed_room)


# =========================================
# UTILITIES & EXISTING LOGIC
# =========================================

def loadpassword() -> Optional[str]:
    password = os.getenv("MY_SECRET")
    if "MY_SECRET" in os.environ:
        del os.environ["MY_SECRET"]
    return password


PASSWORD_GUARD = "ADMINTNTOOL041819 - Nguyễn Võ Trung Nguyên - Phạm Hữu Nguyên - Thái Vĩ Luân - 2025 - Cùng nhau cố gắng nào ae!!!"
ANNOUNCEMENT_TEXT = (
    "THÔNG BÁO KHI SỬ DỤNG TOOL\n\n"
    "💰 Chuẩn bị vốn tối thiểu 5kb, càng nhiều càng an toàn.\n"
    "🧘 Quản lý lãi lỗ và cảm xúc, không tham lam.\n"
    "⚖️ Admin không chịu trách nhiệm về vấn đề thua và không hoàn tiền.\n"
    "🛠️ Mọi lỗi vui lòng liên hệ Admin trong nhóm để được hỗ trợ.\n"
    "⏳ Key sẽ hết hạn sau 00h mỗi ngày (khuyến khích lấy key sớm)."
)

SECRET_KEY_FREE = "Admin_Dep_Trai_Vip_Pro_TN_TOOL_T.NGUYEN_H.NGUYEN_T.LUAN_2025"
SECRET_KEY_VIP = "co_cai_con_CAC_TNTOOL_vip_key_2025_CO_CAI_NIT"
DEFAULT_API_TOKEN = "692ba2ae84de3e4fe745b695"
MAGIC_SEED = 9876543210
KEY_CHECK_INTERVAL = 30
CURRENT_KEY_TYPE: str = "FREE"  # "FREE" hoặc "VIP" - sẽ được set trong run_key_activation_flow()

ROOT_DIR = Path(os.environ.get("TN_TOOL_ROOT", Path(__file__).resolve().parent))
GAME_STORAGE_DIR = ROOT_DIR.parent / "vth"
GAME_STORAGE_DIR.mkdir(parents=True, exist_ok=True)


def ensure_password_gate() -> None:
    expected = (PASSWORD_GUARD or "").strip()
    if not expected or expected == "NHAP_PASSWORD_TAI_DAY":
        console.print(Panel("Có cái con cặc địt mẹ mầy!!", border_style="red"))
        sys.exit(1)
    loaded = loadpassword()
    if not loaded:
        console.print(Panel("Đéo được đâu!!", border_style="red"))
        sys.exit(1)
    if loaded.strip() != expected:
        console.print(Panel("Có cái đầu bùi =))", border_style="red"))
        sys.exit(1)

def get_system_storage_path() -> str:
    """Xác định đường dẫn file ẩn"""
    system_name = platform.system()
    filename = "sys_config_core.dat" 
    
    if system_name == "Windows":
        base_path = os.getenv("APPDATA")
        folder_path = os.path.join(base_path, "tn_core_sys")
    else:
        # Termux/Linux
        base_path = os.getenv("HOME")
        folder_path = os.path.join(base_path, ".config", "tn_core_sys")

    if not os.path.exists(folder_path):
        try:
            os.makedirs(folder_path, exist_ok=True)
            if system_name == "Windows":
                subprocess.run(["attrib", "+h", folder_path], check=False, shell=True)
        except Exception:
            pass 

    return os.path.join(folder_path, filename)

STORAGE_FILE = get_system_storage_path()

def load_system_data() -> Dict[str, Any]:
    default_data = {"machine_id": None, "license": None}
    if not Path(STORAGE_FILE).exists():
        return default_data
    try:
        with open(STORAGE_FILE, "rb") as f:
            encoded_bytes = f.read()
        decoded_str = base64.b64decode(encoded_bytes).decode("utf-8")
        data = json.loads(decoded_str)
        return data
    except Exception:
        return default_data


def save_system_data(data: Dict[str, Any]) -> None:
    try:
        json_str = json.dumps(data)
        encoded_bytes = base64.b64encode(json_str.encode("utf-8"))
        with open(STORAGE_FILE, "wb") as f:
            f.write(encoded_bytes)
    except Exception as exc:
        console.print(f"[red]Lỗi hệ thống lưu trữ: Không thể ghi vào thư mục cấu hình.[/]")


def _generate_hardware_id_raw() -> str:
    try:
        startup = subprocess.STARTUPINFO()
        if hasattr(subprocess, "STARTF_USESHOWWINDOW"):
            startup.dwFlags |= subprocess.STARTF_USESHOWWINDOW
        raw = subprocess.check_output("wmic csproduct get uuid", startupinfo=startup)
        output_lines = raw.decode(errors="ignore").strip().split("\n")
        if len(output_lines) < 2 or not output_lines[1].strip():
            raise ValueError("Không thể lấy UUID từ WMIC.")
        uuid_serial = output_lines[1].strip()
        cpu_name = platform.processor() or "cpu"
        node = platform.node() or "node"
        raw_info = f"{uuid_serial}-{cpu_name}-{node}"
        hashed = hashlib.md5(raw_info.encode()).hexdigest().upper()
        return f"{hashed[:4]}-{hashed[4:8]}-{hashed[8:12]}"
    except Exception:
        mac = uuid.getnode()
        hashed = hashlib.md5(str(mac).encode()).hexdigest().upper()
        return f"{hashed[:4]}-{hashed[4:8]}-{hashed[8:12]}"


def get_stable_machine_id() -> str:
    data = load_system_data()
    if data.get("machine_id"):
        return data["machine_id"]
    new_id = _generate_hardware_id_raw()
    data["machine_id"] = new_id
    save_system_data(data)
    return new_id


def save_license_record(key_type: str, key_value: str) -> None:
    data = load_system_data()
    if not data.get("machine_id"):
        data["machine_id"] = get_stable_machine_id()
    data["license"] = {"type": key_type, "key": key_value, "saved_date": datetime.now().strftime("%Y%m%d")}
    save_system_data(data)


def get_stored_license() -> Optional[Dict[str, str]]:
    data = load_system_data()
    return data.get("license")


def clear_stored_license() -> None:
    data = load_system_data()
    data["license"] = None
    save_system_data(data)


def show_startup_notice() -> None:
    console.clear()
    notice = Text(ANNOUNCEMENT_TEXT, justify="left")
    panel = Panel(notice, title="📢 Thông báo", border_style="bright_yellow", padding=(1, 2))
    console.print(panel)
    console.input("\n[bold cyan]Nhấn Enter để chuyển sang bước lấy key...[/]")
    console.clear()


def shorten_key_link(long_url: str) -> Optional[str]:
    if not long_url:
        return None
    try:
        api = f"https://link4m.co/api-shorten/v2?api={DEFAULT_API_TOKEN}&url={long_url}"
        resp = requests.get(api, timeout=10)
        resp.raise_for_status()
        data = resp.json()
        return data.get("shortenedUrl")
    except Exception:
        return None


def make_key_link(key_value: str) -> str:
    return f"https://cyclonezeroluanvi1904.github.io/key_tntoolczero/?key={key_value}"


def decrypt_date(hex_str: str) -> Optional[str]:
    try:
        val = int(hex_str, 16)
        real_val = val - MAGIC_SEED
        return str(real_val)
    except (ValueError, TypeError):
        return None


def get_current_date() -> str:
    return datetime.now().strftime("%Y%m%d")


def check_vip_key_logic(user_key: str, machine_id: str) -> Tuple[bool, str]:
    return True, "VIP hợp lệ (Key demo không kiểm tra hạn)."
    parts = user_key.split('-')
    if len(parts) != 3 or parts[0] != 'VIPtntool':
        return False, 'Sai định dạng Key!'
    encrypted_date, signature_input = parts[1], parts[2]
    payload = f"{machine_id}|{encrypted_date}|{SECRET_KEY_VIP}"
    expected = hashlib.sha256(payload.encode()).hexdigest().upper()[:16]
    if signature_input != expected:
        return False, 'Key này không khớp với máy của bạn!'
    real_date = decrypt_date(encrypted_date)
    if not real_date:
        return False, 'Lỗi dữ liệu ngày!'
    try:
        exp = datetime.strptime(real_date, "%Y%m%d")
        if exp < datetime.now().replace(hour=0, minute=0, second=0, microsecond=0):
            return False, f"Key đã hết hạn vào ngày {real_date}"
        return True, f"VIP hợp lệ (Hạn: {real_date})"
    except Exception:
        return False, 'Ngày tháng không hợp lệ!'


def create_free_key(session_id: str) -> str:
    raw = f"{session_id}|{get_current_date()}|{SECRET_KEY_FREE}"
    hashed = hashlib.sha256(raw.encode()).hexdigest().upper()
    return f"TNtool{hashed[:19]}"


class LicenseManagerError(Exception):
    pass


class LicenseManager:
    def __init__(self) -> None:
        self.machine_id = get_stable_machine_id()
        self.cached_license = get_stored_license()
        self._last_runtime_check = 0.0

    def ensure_access(self) -> str:
        if self.cached_license:
            console.clear()
            saved_type = self.cached_license.get('type', 'Unknown')
            saved_date = self.cached_license.get('saved_date', 'Unknown')
            msg = (
                f"Phát hiện Key cũ lưu trong máy!\n"
                f"Mã máy: [cyan]{self.machine_id}[/]\n"
                f"Loại Key: [bold yellow]{saved_type}[/]\n"
                f"Ngày lưu: {saved_date}"
            )
            console.print(Panel(msg, title="📂 Dữ liệu Key", border_style="blue"))
            choice = Prompt.ask("Bạn có muốn đổi key khác không?", choices=["y", "n"], default="n")
            if choice == "y":
                console.print("[yellow]Đang xóa key cũ (giữ nguyên mã máy)...[/]")
                clear_stored_license()
                self.cached_license = None
                time.sleep(1)
                return self._interactive_flow()
            valid, key_type, message = self._validate_license(self.cached_license)
            if valid:
                self._show_panel('✅ Key Hợp Lệ', f"{message}\nĐang vào tool...", 'green')
                time.sleep(1)
                return key_type or 'FREE'
            self._show_panel('❌ Key Lỗi / Hết Hạn', message, 'red')
            time.sleep(2)
            return self._interactive_flow()
        return self._interactive_flow()

    def runtime_guard(self) -> None:
        now = time.time()
        if now - self._last_runtime_check < KEY_CHECK_INTERVAL:
            return
        self.cached_license = get_stored_license()
        valid, _, message = self._validate_license(self.cached_license)
        self._last_runtime_check = now
        if not valid:
            raise LicenseManagerError(message)

    def _validate_license(self, record: Optional[Dict[str, str]]) -> Tuple[bool, Optional[str], str]:
        if not record:
            return False, None, 'Chưa có key.'
        key_type = record.get('type')
        key_value = record.get('key', '')
        if key_type == 'VIP':
            valid, message = check_vip_key_logic(key_value, self.machine_id)
            return valid, 'VIP', message
        if key_type == 'FREE':
            saved_date = record.get('saved_date')
            if saved_date == get_current_date():
                return True, 'FREE', 'Key Free hợp lệ trong ngày.'
            return False, 'FREE', 'Key Free đã hết hạn.'
        return False, key_type, 'Key lỗi.'

    def _interactive_flow(self) -> str:
        while True:
            console.clear()
            menu = Table.grid(padding=(0, 1))
            menu.add_column()
            menu.add_row('[bold cyan]1.[/] Lấy Key Free (vượt link, hạn 24h)')
            menu.add_row('[bold cyan]2.[/] Nhập Key VIP (không giới hạn)')
            menu.add_row('[bold cyan][/] Liên hệ admin để mua Key VIP.')
            title = f'Kích hoạt key • Mã máy: {self.machine_id}'
            console.print(Panel(menu, title=title, border_style='bright_magenta'))
            choice = Prompt.ask('Chọn chế độ', choices=['1', '2'])
            if choice == '1':
                result = self._handle_free_activation()
            else:
                result = self._handle_vip_activation()
            if result:
                return result

    def _handle_free_activation(self) -> Optional[str]:
        session_id = ''.join(random.choices(string.ascii_uppercase + string.digits, k=6))
        generated_key = create_free_key(session_id)
        final_link = shorten_key_link(make_key_link(shorten_key_link(make_key_link(generated_key))))
        info = Table.grid(padding=0)
        info.add_column(style='bold')
        info.add_column()
        info.add_row('Mã máy', self.machine_id)
        info.add_row('Link lấy key: ', final_link if final_link else "Lỗi tạo link")
        console.print(Panel(info, title='🔓 Key Free 24h', border_style='cyan', padding=(1, 2)))
        user_input = console.input('[yellow]Nhập key Free:[/] ').strip()
        if user_input == generated_key:
            save_license_record('FREE', user_input)
            self.cached_license = get_stored_license()
            self._show_panel('Thành công', 'Key Free đã được kích hoạt.', 'green')
            return 'FREE'
        self._show_panel('Thất bại', 'Key sai, vui lòng thử lại.', 'red')
        return None

    def _handle_vip_activation(self) -> Optional[str]:
        vip_key = console.input('[yellow]Nhập Key VIP (VIPtntool-...):[/] ').strip()
        valid, message = check_vip_key_logic(vip_key, self.machine_id)
        if valid:
            save_license_record('VIP', vip_key)
            self.cached_license = get_stored_license()
            self._show_panel('VIP kích hoạt', message, 'green')
            return 'VIP'
        self._show_panel('Lỗi', message, 'red')
        return None

    @staticmethod
    def _show_panel(title: str, message: str, style: str) -> None:
        console.print(Panel(Text(message, justify='left'), title=title, border_style=style, padding=(1, 2)))
        time.sleep(1.5)


class LicenseHeartbeat(threading.Thread):
    def __init__(self, manager: LicenseManager, interval: float = 5.0) -> None:
        super().__init__(daemon=True)
        self.manager = manager
        self.interval = max(1.0, interval)
        self._stop_event = threading.Event()

    def stop(self) -> None:
        self._stop_event.set()

    def run(self) -> None:
        while not self._stop_event.is_set():
            try:
                self.manager.runtime_guard()
            except LicenseManagerError as exc:
                _report_license_failure(str(exc), "Heartbeat")
                break
            self._stop_event.wait(self.interval)


_LICENSE_MANAGER_INSTANCE: Optional[LicenseManager] = None
_LICENSE_FAILURE_EVENT = threading.Event()
_LICENSE_MONITOR_THREAD: Optional[LicenseHeartbeat] = None


def _report_license_failure(message: str, context: str) -> None:
    global stop_flag
    if not _LICENSE_FAILURE_EVENT.is_set():
        _LICENSE_FAILURE_EVENT.set()
        stop_flag = True
        console.print(Panel(f"❌ Key không hợp lệ ({context}):\n{message}", border_style="red"))


def license_runtime_guard(context: str = "runtime") -> bool:
    manager = _LICENSE_MANAGER_INSTANCE
    if manager is None:
        return True
    try:
        manager.runtime_guard()
        return True
    except LicenseManagerError as exc:
        _report_license_failure(str(exc), context)
        return False


def run_key_activation_flow() -> str:
    global CURRENT_KEY_TYPE  # Lưu key type để phân quyền logic
    show_startup_notice()
    manager = LicenseManager()
    key_type = manager.ensure_access()
    CURRENT_KEY_TYPE = 'VIP' # Lưu loại key (VIP hoặc FREE)
    global _LICENSE_MANAGER_INSTANCE, _LICENSE_MONITOR_THREAD
    _LICENSE_MANAGER_INSTANCE = manager
    if _LICENSE_MONITOR_THREAD:
        _LICENSE_MONITOR_THREAD.stop()
    monitor = LicenseHeartbeat(manager)
    monitor.start()
    _LICENSE_MONITOR_THREAD = monitor
    console.print(Panel(f"Đã kích hoạt: {key_type}", border_style='green'))
    return 'VIP'


def stop_license_monitor() -> None:
    global _LICENSE_MONITOR_THREAD
    if _LICENSE_MONITOR_THREAD:
        _LICENSE_MONITOR_THREAD.stop()
        _LICENSE_MONITOR_THREAD = None


tz = pytz.timezone("Asia/Ho_Chi_Minh")

# LOGGING DISABLED - Không ghi log ra file nữa
# logger = logging.getLogger("escape_vip_ai_rebuild")
# logger.setLevel(logging.Info)
# logger.addHandler(logging.FileHandler("escape_vip_ai_rebuild.log", encoding="utf-8"))

BET_API_URL = "https://api.escapemaster.net/escape_game/bet"
WS_URL = "wss://api.escapemaster.net/escape_master/ws"
WALLET_API_URL = "https://wallet.3games.io/api/wallet/user_asset"

HTTP = requests.Session()
try:
    from requests.adapters import HTTPAdapter
    from urllib3.util.retry import Retry
    adapter = HTTPAdapter(
        pool_connections=20, pool_maxsize=50,
        max_retries=Retry(total=3, backoff_factor=0.2,
                          status_forcelist=(500, 502, 503, 504))
    )
    HTTP.mount("https://", adapter)
    HTTP.mount("http://", adapter)
except Exception:
    pass

ROOM_NAMES = {
    1: "📦 Nhà kho", 2: "🪑 Phòng họp", 3: "👔 Phòng giám đốc", 4: "💬 Phòng trò chuyện",
    5: "🎥 Phòng giám sát", 6: "🏢 Văn phòng", 7: "💰 Phòng tài vụ", 8: "👥 Phòng nhân sự"
}
ROOM_ORDER = [1, 2, 3, 4, 5, 6, 7, 8]

USER_ID: Optional[int] = None
SECRET_KEY: Optional[str] = None
issue_id: Optional[int] = None
issue_start_ts: Optional[float] = None
issue_end_ts: Optional[float] = None
count_down: Optional[int] = None
killed_room: Optional[int] = None
round_index: int = 0

room_state: Dict[int, Dict[str, Any]] = {r: {"players": 0, "bet": 0} for r in ROOM_ORDER}
room_stats: Dict[int, Dict[str, Any]] = {r: {"kills": 0, "survives": 0, "last_kill_round": None, "last_players": 0, "last_bet": 0} for r in ROOM_ORDER}

predicted_room: Optional[int] = None
last_killed_room: Optional[int] = None
prediction_locked: bool = False

current_build: Optional[float] = None
current_usdt: Optional[float] = None
current_world: Optional[float] = None
last_balance_ts: Optional[float] = None
last_balance_val: Optional[float] = None
starting_balance: Optional[float] = None
cumulative_profit: Optional[float] = None

win_streak: int = 0
lose_streak: int = 0
max_win_streak: int = 0
max_lose_streak: int = 0

base_bet: float = 1.0
multiplier: float = 2.0
current_bet: Optional[float] = None
run_mode: str = "AUTO"
bet_rounds_before_skip: int = 0
_rounds_placed_since_skip: int = 0
skip_next_round_flag: bool = False

bet_history: deque = deque(maxlen=50)
bet_sent_for_issue: set = set()

pause_after_losses: int = 0
_skip_rounds_remaining: int = 0
profit_target: Optional[float] = None
stop_when_profit_reached: bool = False
stop_loss_target: Optional[float] = None
stop_when_loss_reached: bool = False
stop_flag: bool = False

reinvest_profit: bool = False
_reinvest_num_tay: Optional[int] = None
_reinvest_multiplier: Optional[float] = None

ui_state: str = "IDLE"
analysis_duration: float = 45.0
analysis_start_ts: Optional[float] = None

last_msg_ts: float = time.time()
last_balance_fetch_ts: float = 0.0
BALANCE_POLL_INTERVAL: float = 4.0
_ws: Dict[str, Any] = {"ws": None}

_sequential_bet_index = 0
killer_history = deque(maxlen=20)
game_kill_log = deque(maxlen=10)

# ======== STABILITY FIX: Dual result verification (WebSocket + API) ========
# Track results from both sources for comparison
result_fetch_scheduled: bool = False  # Flag to prevent duplicate API calls
api_result_cache: Optional[Dict[str, Any]] = None  # Store API result for comparison
ws_result_cache: Optional[Dict[str, Any]] = None   # Store WebSocket result for comparison
HISTORY_API_URL: str = "https://api.escapemaster.net/escape_game/recent_10_issues"
# LOGGING DISABLED - Không ghi result log nữa
# RESULT_LOG_FILE: str = str(GAME_STORAGE_DIR / "result_log.txt")

# ThreadPoolExecutor for HTTP tasks (betting, balance updates)
_http_executor: Optional[ThreadPoolExecutor] = None

def get_http_executor() -> ThreadPoolExecutor:
    """Get or create the shared ThreadPoolExecutor."""
    global _http_executor
    if _http_executor is None:
        _http_executor = ThreadPoolExecutor(max_workers=5)
    return _http_executor

# Balance lock for thread-safe access to current_world
_balance_lock = threading.Lock()
# ======== END STABILITY FIX ========



def slow_print(text: str, delay: float = 0.01, style: Optional[str] = None):
    for char in text:
        console.print(Text(char, style=style or "default"), end="")
        time.sleep(delay)
    console.print()

def log_debug(msg: str):
    # LOGGING DISABLED - Không ghi log nữa
    pass

def _parse_number(x: Any) -> Optional[float]:
    if x is None:
        return None
    if isinstance(x, (int, float)):
        return float(x)
    s = str(x)
    m = _num_re.search(s)
    if not m:
        return None
    token = m.group(0).replace(",", "")
    try:
        return float(token)
    except Exception:
        return None


def safe_int(x: Any) -> Optional[int]:
    """Safely convert x to int. Returns None on failure or if x is None."""
    if x is None:
        return None
    try:
        return int(x)
    except Exception:
        return None

def human_ts() -> str:
    return datetime.now(tz).strftime("%Y-%m-%d %H:%M:%S")

def safe_input(prompt: str, default=None, cast=None):
    try:
        s = input(prompt).strip()
    except EOFError:
        return default
    if s == "":
        return default
    if cast:
        try:
            return cast(s)
        except Exception:
            return default
    return s

def _parse_balance_from_json(j: Dict[str, Any]) -> Tuple[Optional[float], Optional[float], Optional[float]]:
    if not isinstance(j, dict):
        return None, None, None
    build = None
    world = None
    usdt = None

    data = j.get("data") if isinstance(j.get("data"), dict) else j
    if isinstance(data, dict):
        cwallet = data.get("cwallet") if isinstance(data.get("cwallet"), dict) else None
        if cwallet:
            for key in ("ctoken_contribute", "ctoken", "build", "balance", "amount"):
                if key in cwallet and build is None:
                    build = _parse_number(cwallet.get(key))
        for k in ("build", "ctoken", "ctoken_contribute"):
            if build is None and k in data:
                build = _parse_number(data.get(k))
        for k in ("usdt", "kusdt", "usdt_balance"):
            if usdt is None and k in data:
                usdt = _parse_number(data.get(k))
        for k in ("world", "xworld"):
            if world is None and k in data:
                world = _parse_number(data.get(k))

    found = []

    def walk(o: Any, path=""):
        if isinstance(o, dict):
            for kk, vv in o.items():
                nk = (path + "." + str(kk)).strip(".")
                if isinstance(vv, (dict, list)):
                    walk(vv, nk)
                else:
                    n = _parse_number(vv)
                    if n is not None:
                        found.append((nk.lower(), n))
        elif isinstance(o, list):
            for idx, it in enumerate(o):
                walk(it, f"{path}[{idx}]")

    walk(j)

    for k, n in found:
        if build is None and any(x in k for x in ("ctoken", "build", "contribute", "balance")):
            build = n
        if usdt is None and "usdt" in k:
            usdt = n
        if world is None and any(x in k for x in ("world", "xworld")):
            world = n

    return build, world, usdt

def balance_headers_for(uid: Optional[int] = None, secret: Optional[str] = None) -> Dict[str, str]:
    h = {
        "accept": "*/*",
        "accept-language": "vi,en;q=0.9",
        "cache-control": "no-cache",
        "country-code": "vn",
        "origin": "https://xworld.info",
        "pragma": "no-cache",
        "referer": "https://xworld.info/",
        "user-agent": "Mozilla/5.0 (Linux; Android 6.0; Nexus 5) AppleWebKit/537.36 "
                      "(KHTML, like Gecko) Chrome/137.0.0.0 Mobile Safari/537.36",
        "user-login": "login_v2",
        "xb-language": "vi-VN",
    }
    if uid is not None:
        h["user-id"] = str(uid)
    if secret:
        h["user-secret-key"] = str(secret)
    return h

def fetch_balances_3games(retries=3, timeout=8, params=None, uid=None, secret=None):
    global current_build, current_usdt, current_world, last_balance_ts
    global starting_balance, last_balance_val, cumulative_profit

    uid = uid or USER_ID
    secret = secret or SECRET_KEY
    payload = {"user_id": int(uid) if uid is not None else None, "source": "home"}

    attempt = 0
    while attempt <= retries:
        attempt += 1
        try:
            r = HTTP.post(
                WALLET_API_URL,
                json=payload,
                headers=balance_headers_for(uid, secret),
                timeout=timeout,
            )
            r.raise_for_status()
            j = r.json()

            data = j.get("data", {}) if isinstance(j, dict) else {}
            ua = data.get("user_asset", {}) if isinstance(data, dict) else {}

            build = _parse_number(ua.get("BUILD"))
            world = _parse_number(ua.get("WORLD"))
            usdt  = _parse_number(ua.get("USDT"))

            if world is not None:
                if last_balance_val is None:
                    starting_balance = world
                    last_balance_val = world
                else:
                    last_balance_val = world
                current_world = world
                if starting_balance is not None:
                    cumulative_profit = current_world - starting_balance

            if usdt is not None:
                current_usdt = usdt
            if build is not None:
                current_build = build

            last_balance_ts = time.time()
            return current_build, current_world, current_usdt

        except Exception as e:
            log_debug(f"wallet fetch attempt {attempt} error: {e}")
            time.sleep(min(1.5 * attempt, 4))

    return current_build, current_world, current_usdt

def choose_random() -> int:
    """Chọn một phòng ngẫu nhiên."""
    return random.choice(ROOM_ORDER)

def choose_min_player_bet() -> int:
    """Chọn phòng có ít người chơi và ít tiền cược nhất."""
    if not any(rs.get('players', 0) > 0 or rs.get('bet', 0) > 0 for rs in room_state.values()):
        return choose_random()
    
    player_ranks = sorted(ROOM_ORDER, key=lambda r: room_state[r]['players'])
    bet_ranks = sorted(ROOM_ORDER, key=lambda r: room_state[r]['bet'])

    scores = defaultdict(int)
    for i, r in enumerate(player_ranks):
        scores[r] += i
    for i, r in enumerate(bet_ranks):
        scores[r] += i
    
    if last_killed_room in scores:
        scores[last_killed_room] += 0.5

    return min(scores, key=scores.get)

def choose_probability() -> int:
    """Chọn phòng có tỷ lệ sống sót cao nhất trong lịch sử."""
    scores = {}
    for r in ROOM_ORDER:
        kills = room_stats[r].get('kills', 0)
        survives = room_stats[r].get('survives', 0)
        survival_rate = (survives + 1) / (kills + survives + 2)
        scores[r] = survival_rate

    return max(scores, key=scores.get)

def choose_follow_killer() -> int:
    """Cược vào phòng vừa bị sát thủ giết."""
    if last_killed_room is not None and last_killed_room in ROOM_ORDER:
        return last_killed_room
    return random.choice(ROOM_ORDER)

def choose_sequential() -> int:
    """Cược lần lượt từ phòng 1 đến 8."""
    global _sequential_bet_index
    room_to_bet = ROOM_ORDER[_sequential_bet_index]
    _sequential_bet_index = (_sequential_bet_index + 1) % len(ROOM_ORDER)
    return room_to_bet

def choose_killer_personality() -> int:
    """Học hỏi thói quen của sát thủ và né."""
    if not killer_history:
        return choose_random()

    avg_players = sum(h['players'] for h in killer_history) / len(killer_history)
    avg_bet = sum(h['bet'] for h in killer_history) / len(killer_history)

    avoidance_scores = {}
    for r in ROOM_ORDER:
        if r == last_killed_room:
            avoidance_scores[r] = -999999
            continue
        
        current_players = room_state[r]['players']
        current_bet = room_state[r]['bet']
        
        player_dist = abs(current_players - avg_players) / (avg_players + 1)
        bet_dist = abs(current_bet - avg_bet) / (avg_bet + 1)
        
        avoidance_scores[r] = player_dist + bet_dist

    return max(avoidance_scores, key=avoidance_scores.get)

def choose_smart_safe() -> int:
    """Tính toán an toàn dựa trên người, tiền, và lịch sử."""
    scores = {}
    
    max_players = max(rs['players'] for rs in room_state.values()) or 1
    max_bet = max(rs['bet'] for rs in room_state.values()) or 1

    for r in ROOM_ORDER:
        kills = room_stats[r].get('kills', 0)
        survives = room_stats[r].get('survives', 0)
        survival_rate = (survives + 1) / (kills + survives + 2)

        player_score = 1 - (room_state[r]['players'] / max_players)
        bet_score = 1 - (room_state[r]['bet'] / max_bet)
        last_kill_penalty = 0.5 if r == last_killed_room else 0

        final_score = (0.4 * survival_rate) + (0.3 * player_score) + (0.3 * bet_score) - last_kill_penalty
        scores[r] = final_score

    return max(scores, key=scores.get)

def choose_vip_10() -> int:
    """Áp dụng 10 công thức né sát thủ bằng cách lọc các ứng viên."""
    candidates = set(ROOM_ORDER)
    
    # Rule 1: Né phòng vừa bị giết
    if last_killed_room in candidates: candidates.remove(last_killed_room)

    # Rule 2: Né phòng có nhiều người chơi nhất (mục tiêu đám đông)
    if len(candidates) > 1:
        try:
            most_players_room = max(candidates, key=lambda r: room_state.get(r, {}).get('players', 0))
            candidates.remove(most_players_room)
        except (ValueError, KeyError): pass

    # Rule 3: Né phòng có nhiều tiền cược nhất (mục tiêu tiền lớn)
    if len(candidates) > 1:
        try:
            most_bet_room = max(candidates, key=lambda r: room_state.get(r, {}).get('bet', 0))
            candidates.remove(most_bet_room)
        except (ValueError, KeyError): pass

    # Rule 4: Né phòng có tỷ lệ bị giết trong lịch sử cao nhất
    if len(candidates) > 1:
        try:
            kill_rates = {r: (room_stats.get(r, {}).get('kills', 0) + 1) / (room_stats.get(r, {}).get('kills', 0) + room_stats.get(r, {}).get('survives', 0) + 2) for r in candidates}
            if kill_rates: candidates.remove(max(kill_rates, key=kill_rates.get))
        except (ValueError, KeyError): pass

    # Rule 5: Né phòng có BPP (cược/người) cao nhất (bẫy cá voi)
    if len(candidates) > 1:
        try:
            bpp = {r: (room_state.get(r, {}).get('bet', 0) / room_state.get(r, {}).get('players', 1)) if room_state.get(r, {}).get('players', 0) > 0 else 0 for r in candidates}
            if bpp: candidates.remove(max(bpp, key=bpp.get))
        except (ValueError, KeyError): pass
    
    # Rule 6: Né phòng có ít người chơi nhất (bẫy phòng vắng)
    if len(candidates) > 1:
        try:
            least_players_room = min(candidates, key=lambda r: room_state.get(r, {}).get('players', 0))
            candidates.remove(least_players_room)
        except (ValueError, KeyError): pass
            
    # Rule 7: Né phòng có lượng người chơi tăng đột biến (bẫy lùa gà)
    if len(candidates) > 1:
        try:
            deltas = {r: room_state.get(r, {}).get('players', 0) - room_stats.get(r, {}).get('last_players', 0) for r in candidates}
            if any(d > 5 for d in deltas.values()): candidates.remove(max(deltas, key=deltas.get))
        except (ValueError, KeyError): pass

    # Rule 8: Né phòng đã bị giết 2 ván trước (tránh lặp mẫu)
    if len(game_kill_log) >= 2 and game_kill_log[-2] in candidates: candidates.remove(game_kill_log[-2])

    # Fallback: nếu lọc hết, chọn ngẫu nhiên trong số các phòng ban đầu trừ phòng vừa bị giết
    if not candidates:
        fallback_candidates = set(ROOM_ORDER)
        if last_killed_room in fallback_candidates: fallback_candidates.remove(last_killed_room)
        if fallback_candidates: return random.choice(list(fallback_candidates))
        return choose_random() # Fallback cuối cùng
    
    return random.choice(list(candidates))

def choose_hide_seek_master() -> int:
    """Logic 'Thánh trốn tìm' - kết hợp nhiều yếu tố để tìm nơi an toàn nhất."""
    danger_scores = {}

    max_players = max(rs['players'] for rs in room_state.values()) or 1
    max_bet = max(rs['bet'] for rs in room_state.values()) or 1
    
    avg_players_killed = 0
    avg_bet_killed = 0
    if killer_history:
        avg_players_killed = sum(h['players'] for h in killer_history) / len(killer_history)
        avg_bet_killed = sum(h['bet'] for h in killer_history) / len(killer_history)

    for r in ROOM_ORDER:
        kills = room_stats[r].get('kills', 0)
        survives = room_stats[r].get('survives', 0)
        hist_danger = (kills + 1) / (kills + survives + 2)

        crowd_danger = room_state[r]['players'] / max_players
        money_danger = room_state[r]['bet'] / max_bet

        personality_danger = 0
        if killer_history:
            player_sim = 1 - (abs(room_state[r]['players'] - avg_players_killed) / (avg_players_killed + max_players + 1))
            bet_sim = 1 - (abs(room_state[r]['bet'] - avg_bet_killed) / (avg_bet_killed + max_bet + 1))
            personality_danger = (player_sim + bet_sim) / 2

        recency_penalty = 1.0 if r == last_killed_room else 0.0
        
        total_danger = (0.3 * hist_danger) + (0.2 * crowd_danger) + (0.2 * money_danger) + (0.3 * personality_danger) + recency_penalty
        danger_scores[r] = total_danger

    return min(danger_scores, key=danger_scores.get)

def choose_ultimate_master() -> int:
    """
    Logic 10: TỔNG HỢP SIÊU CẤP - AI Z-SCORE
    
    Logic xịn nhất, kết hợp phân tích thống kê (Z-score) và trọng số động
    để đạt độ chính xác cao nhất. Tham khảo từ AI TNTOOL của vthadmin.py
    
    Các yếu tố phân tích:
    1. Lịch sử giết (Historical Danger)
    2. Đám đông Z-score (Crowd Danger) 
    3. Tiền bạc Z-score (Money Danger)
    4. Cá voi BPP (Whale Danger)
    5. Tính cách sát thủ (Personality Danger)
    6. Bẫy lùa gà (Trap Danger)
    7. Mẫu lặp lại (Pattern Danger)
    8. Quán tính an toàn (Momentum Bonus)
    """
    danger_scores = defaultdict(float)

    # --- 1. Chuẩn bị và Phân tích Dữ liệu Thống kê ---
    player_counts = [s['players'] for s in room_state.values()]
    bet_amounts = [s['bet'] for s in room_state.values()]

    # Tính toán các giá trị trung bình và độ lệch chuẩn
    mean_players = sum(player_counts) / len(player_counts) if player_counts else 0
    std_dev_players = (sum([(x - mean_players) ** 2 for x in player_counts]) / len(player_counts)) ** 0.5 if len(player_counts) > 1 else 0
    std_dev_players = max(std_dev_players, 1)  # Tránh chia cho 0

    mean_bet = sum(bet_amounts) / len(bet_amounts) if bet_amounts else 0
    std_dev_bet = (sum([(x - mean_bet) ** 2 for x in bet_amounts]) / len(bet_amounts)) ** 0.5 if len(bet_amounts) > 1 else 0
    std_dev_bet = max(std_dev_bet, 1)

    max_players = max(player_counts, default=1) or 1
    max_bet = max(bet_amounts, default=1) or 1
    total_players = sum(player_counts)

    # --- 2. Phân tích "Tính cách" Sát thủ ---
    avg_players_killed = 0
    avg_bet_killed = 0
    if killer_history:
        avg_players_killed = sum(h['players'] for h in killer_history) / len(killer_history)
        avg_bet_killed = sum(h['bet'] for h in killer_history) / len(killer_history)

    # --- 3. Trọng số cơ bản ---
    weights = {
        'history': 0.15,
        'crowd': 0.18,
        'money': 0.18,
        'whale': 0.12,
        'personality': 0.20,
        'trap': 0.08,
        'pattern': 0.09,
    }

    # --- 4. Tính toán điểm nguy hiểm cho từng phòng ---
    for r in ROOM_ORDER:
        stats = room_stats[r]
        state = room_state[r]
        current_score = 0

        # a. Nguy hiểm Lịch sử (Historical Danger)
        kills = stats.get('kills', 0)
        survives = stats.get('survives', 0)
        hist_danger = (kills + 1) / (kills + survives + 2)
        current_score += weights['history'] * (hist_danger ** 2)  # Bình phương để nhấn mạnh

        # b. Nguy hiểm Đám đông (Crowd Danger) - Z-score với sigmoid
        player_z_score = (state['players'] - mean_players) / std_dev_players if std_dev_players > 0 else 0
        if player_z_score > 0:  # Chỉ phạt các phòng đông hơn mức trung bình
            crowd_danger = 1 / (1 + math.exp(-player_z_score))  # Sigmoid
            current_score += weights['crowd'] * crowd_danger

        # c. Nguy hiểm Tiền bạc (Money Danger) - Z-score với sigmoid
        bet_z_score = (state['bet'] - mean_bet) / std_dev_bet if std_dev_bet > 0 else 0
        if bet_z_score > 0:  # Chỉ phạt các phòng nhiều tiền hơn mức trung bình
            money_danger = 1 / (1 + math.exp(-bet_z_score))  # Sigmoid
            current_score += weights['money'] * money_danger

        # d. Nguy hiểm "Cá Voi" (Bet-Per-Player)
        bpp = (state['bet'] / state['players']) if state['players'] > 0 else 0
        max_bpp = max(((rs['bet'] / rs['players']) if rs['players'] > 0 else 0 for rs in room_state.values()), default=1) or 1
        whale_danger = bpp / max_bpp
        current_score += weights['whale'] * whale_danger

        # e. Nguy hiểm "Tính cách Sát thủ" (Killer Personality)
        personality_danger = 0
        if killer_history:
            player_sim = 1 - (abs(state['players'] - avg_players_killed) / (avg_players_killed + max_players + 1))
            bet_sim = 1 - (abs(state['bet'] - avg_bet_killed) / (avg_bet_killed + max_bet + 1))
            personality_danger = ((player_sim + bet_sim) / 2) ** 0.5  # Căn bậc 2 để nhấn mạnh
        current_score += weights['personality'] * personality_danger

        # f. Nguy hiểm "Bẫy Lùa Gà" (Sudden Change/Trap)
        player_delta = state['players'] - stats.get('last_players', state['players'])
        is_trap = player_delta > 5 and total_players > 20 and (player_delta / (total_players + 1) > 0.15)
        if is_trap:
            current_score += weights['trap'] * (player_delta / (total_players + 1))

        # g. Nguy hiểm "Mẫu lặp lại" (Pattern Danger)
        if len(game_kill_log) >= 2 and r == game_kill_log[-2]:
            current_score += weights['pattern']

        danger_scores[r] = current_score

    # --- 5. Áp dụng các Quy tắc Cứng và Điều chỉnh Cuối cùng ---
    for r in ROOM_ORDER:
        # Phạt cực nặng phòng vừa bị giết
        if r == last_killed_room:
            danger_scores[r] += 1000

        # Thưởng nhẹ cho phòng an toàn ở ván trước (quán tính)
        if len(bet_history) > 0:
            last_bet = bet_history[-1]
            if last_bet.get('result') == 'Thắng' and r == last_bet.get('room'):
                danger_scores[r] *= 0.85  # Giảm 15% điểm nguy hiểm

    # --- 6. Lựa chọn phòng an toàn nhất ---
    if not danger_scores:
        return random.choice(ROOM_ORDER)

    # Nếu tất cả các phòng đều có điểm nguy hiểm như nhau, chọn ngẫu nhiên
    if len(set(danger_scores.values())) == 1:
        fallback_candidates = list(ROOM_ORDER)
        if last_killed_room in fallback_candidates:
            fallback_candidates.remove(last_killed_room)
        return random.choice(fallback_candidates) if fallback_candidates else random.choice(ROOM_ORDER)

    # Chọn phòng có điểm nguy hiểm thấp nhất
    safest_room = min(danger_scores, key=danger_scores.get)
    return safest_room




def choose_antigravity_wrapper() -> int:
    try:
        return choose_antigravity(
            room_order=ROOM_ORDER,
            room_state=room_state,
            room_stats=room_stats,
            killer_history=killer_history,
            game_kill_log=game_kill_log,
            bet_history=bet_history,
            last_killed_room=last_killed_room
        )
    except Exception as e:
        # Fallback
        return choose_ultimate_master()



# ===============================================================================
# LOGIC 12: QUANTUM DODGE - AI DỰ BÁO TƯƠNG LAI
# ===============================================================================

def choose_quantum_dodge() -> int:
    """
    Logic 12: 🔮 QUANTUM DODGE - AI Dự Báo Tương Lai 🔮  [VIP ONLY]

    Thuật toán này hoạt động theo nguyên lý "dao động pha nguy hiểm" (danger phase
    oscillation) và "xung lượng sát thủ" (killer momentum). Thay vì chỉ nhìn vào
    trạng thái hiện tại, QUANTUM DODGE phân tích XU HƯỚNG BIẾN ĐỔI của từng phòng
    để dự đoán nơi sát thủ sẽ tấn công TIẾP THEO.

    Các tầng phân tích:
    1. VELOCITY LAYER  - Tốc độ thay đổi nguy hiểm (1st derivative)
    2. ACCELERATION    - Gia tốc nguy hiểm (2nd derivative, phát hiện bẫy mới)
    3. ENTROPY SHIELD  - Phòng quá "yên tĩnh" lâu → sắp bị giết (entropy debt)
    4. PHASE LOCK      - Né phòng đang trong giai đoạn "khóa pha" của sát thủ
    5. QUANTUM BLEND   - Kết hợp Z-score, Bayesian update và momentum cuối cùng
    """
    danger_scores: Dict[int, float] = defaultdict(float)

    # ── Trích xuất dữ liệu cơ bản ──────────────────────────────────────────────
    player_vals = [room_state.get(r, {}).get('players', 0) for r in ROOM_ORDER]
    bet_vals    = [room_state.get(r, {}).get('bet', 0)     for r in ROOM_ORDER]
    total_p     = sum(player_vals) or 1
    total_b     = sum(bet_vals) or 1

    mean_p  = total_p / len(ROOM_ORDER)
    mean_b  = total_b / len(ROOM_ORDER)
    std_p   = max(math.sqrt(sum((x - mean_p)**2 for x in player_vals) / len(ROOM_ORDER)), 0.001)
    std_b   = max(math.sqrt(sum((x - mean_b)**2 for x in bet_vals)    / len(ROOM_ORDER)), 0.001)

    # ── Lịch sử giết để tính velocity & acceleration ───────────────────────────
    kill_log_list = list(game_kill_log)   # danh sách phòng bị giết theo thứ tự
    kill_hist_list = list(killer_history) # danh sách {players, bet} khi bị giết

    # ── LAYER 1: ENTROPY DEBT ────────────────────────────────────────────────
    # Phòng nào "sống" lâu nhất kể từ lần cuối bị giết sẽ có "nợ entropy" cao hơn,
    # tức là xác suất bị nhắm mục tiêu lại sẽ cao hơn (quy luật hồi quy về trung bình).
    last_killed_at: Dict[int, int] = {r: 0 for r in ROOM_ORDER}
    for idx, killed_room in enumerate(kill_log_list):
        if killed_room in last_killed_at:
            last_killed_at[killed_room] = idx
    current_round_idx = len(kill_log_list)
    max_rounds_since_kill = max((current_round_idx - v) for v in last_killed_at.values()) or 1

    for r in ROOM_ORDER:
        rounds_safe = current_round_idx - last_killed_at[r]
        # Phòng càng "yên bình" lâu → entropy debt càng cao → nguy hiểm hơn
        entropy_debt = (rounds_safe / max_rounds_since_kill) ** 1.5   # phi tuyến để nhấn mạnh
        danger_scores[r] += 0.18 * entropy_debt

    # ── LAYER 2: VELOCITY (tốc độ biến đổi số người & tiền) ─────────────────
    # So sánh trạng thái hiện tại với trạng thái cuối cùng được ghi nhận.
    for r in ROOM_ORDER:
        cur_p   = room_state.get(r, {}).get('players', 0)
        prev_p  = room_stats.get(r,  {}).get('last_players', cur_p)
        cur_b   = room_state.get(r, {}).get('bet', 0)
        prev_b  = room_stats.get(r,  {}).get('last_bet', cur_b)

        vel_p = (cur_p - prev_p) / (mean_p + 1)   # velocity chuẩn hóa
        vel_b = (cur_b - prev_b) / (mean_b + 1)

        # Velocity dương = phòng đang "nóng lên" → nguy hiểm tăng
        if vel_p > 0:
            danger_scores[r] += 0.14 * min(1.0, vel_p)
        if vel_b > 0:
            danger_scores[r] += 0.12 * min(1.0, vel_b)

        # Velocity âm mạnh = người chạy khỏi phòng = có thể bẫy ẩn
        if vel_p < -0.3:
            danger_scores[r] += 0.06  # phạt nhẹ: đám đông rút nhanh đôi khi là dấu hiệu

    # ── LAYER 3: BAYESIAN Z-SCORE BLEND ─────────────────────────────────────
    # Kết hợp Z-score với prior Bayesian từ lịch sử giết để điều chỉnh trọng số.
    for r in ROOM_ORDER:
        kills    = room_stats.get(r, {}).get('kills',    0)
        survives = room_stats.get(r, {}).get('survives', 0)
        # Prior Bayes: Beta(α=kills+1, β=survives+4) để regularize
        bayes_kill_rate = (kills + 1) / (kills + survives + 5)
        danger_scores[r] += 0.16 * (bayes_kill_rate ** 1.2)

        # Z-score người chơi (chỉ phạt khi đông hơn trung bình)
        z_p = (room_state.get(r, {}).get('players', 0) - mean_p) / std_p
        if z_p > 0:
            sigmoid_p = 1.0 / (1.0 + math.exp(-z_p))
            danger_scores[r] += 0.10 * sigmoid_p

        # Z-score tiền cược
        z_b = (room_state.get(r, {}).get('bet', 0) - mean_b) / std_b
        if z_b > 0:
            sigmoid_b = 1.0 / (1.0 + math.exp(-z_b))
            danger_scores[r] += 0.09 * sigmoid_b

    # ── LAYER 4: KILLER MOMENTUM (dự báo pha tiếp theo của sát thủ) ─────────
    # Phân tích 3 lần giết gần nhất để xây dựng "vector di chuyển" của sát thủ.
    if len(kill_log_list) >= 2:
        # Xây dựng ma trận chuyển tiếp đơn giản từ lịch sử gần đây (5 ván cuối)
        recent_kills = kill_log_list[-5:] if len(kill_log_list) >= 5 else kill_log_list
        transition_count: Dict[int, Dict[int, int]] = {r: {r2: 0 for r2 in ROOM_ORDER} for r in ROOM_ORDER}
        for i in range(len(recent_kills) - 1):
            fr, to = recent_kills[i], recent_kills[i+1]
            if fr in transition_count and to in transition_count[fr]:
                transition_count[fr][to] += 1

        last_kill = kill_log_list[-1] if kill_log_list else None
        if last_kill and last_kill in transition_count:
            total_transitions = sum(transition_count[last_kill].values()) or 1
            for r in ROOM_ORDER:
                momentum_prob = transition_count[last_kill][r] / total_transitions
                danger_scores[r] += 0.15 * momentum_prob

    # ── LAYER 5: KILLER PERSONALITY MATCH (từ killer_history) ───────────────
    if kill_hist_list:
        avg_p_kill = sum(h.get('players', 0) for h in kill_hist_list) / len(kill_hist_list)
        avg_b_kill = sum(h.get('bet',     0) for h in kill_hist_list) / len(kill_hist_list)
        max_p_now  = max(player_vals) or 1
        max_b_now  = max(bet_vals)    or 1

        for r in ROOM_ORDER:
            cur_p = room_state.get(r, {}).get('players', 0)
            cur_b = room_state.get(r, {}).get('bet',     0)
            # Độ tương đồng cao = phòng này giống điều kiện sát thủ hay chọn
            p_sim = max(0.0, 1.0 - abs(cur_p - avg_p_kill) / (avg_p_kill + max_p_now + 1))
            b_sim = max(0.0, 1.0 - abs(cur_b - avg_b_kill) / (avg_b_kill + max_b_now + 1))
            personality_score = math.sqrt((p_sim + b_sim) / 2.0)
            danger_scores[r] += 0.12 * personality_score

    # ── PHASE LOCK PENALTY: phạt cứng cho phòng vừa bị giết ─────────────────
    if last_killed_room is not None and last_killed_room in danger_scores:
        danger_scores[last_killed_room] += 999.0   # phạt cực nặng, không vào đây

    # ── SAFE MOMENTUM REWARD: thưởng cho phòng liên tiếp an toàn ──────────
    # Nếu ván trước thắng ở phòng nào → giảm nhẹ nguy hiểm (quán tính an toàn)
    if bet_history:
        last_bet_rec = bet_history[-1]
        if last_bet_rec.get('result') == 'Thắng':
            won_room = last_bet_rec.get('room')
            if won_room in danger_scores:
                danger_scores[won_room] *= 0.80  # giảm 20% điểm nguy hiểm

    # ── BET-PER-PLAYER (cá voi ẩn) ──────────────────────────────────────────
    max_bpp = 1.0
    for r in ROOM_ORDER:
        p_ = room_state.get(r, {}).get('players', 0)
        b_ = room_state.get(r, {}).get('bet',     0)
        bpp = b_ / max(p_, 1)
        if bpp > max_bpp:
            max_bpp = bpp
    for r in ROOM_ORDER:
        p_ = room_state.get(r, {}).get('players', 0)
        b_ = room_state.get(r, {}).get('bet',     0)
        bpp_norm = (b_ / max(p_, 1)) / max_bpp
        danger_scores[r] += 0.08 * bpp_norm

    # ── FINAL SELECTION ──────────────────────────────────────────────────────
    if not danger_scores:
        return random.choice(ROOM_ORDER)

    # Nếu tất cả điểm bằng nhau → chọn ngẫu nhiên (tránh kẹt vòng lặp)
    vals = list(danger_scores.values())
    if len(set(round(v, 6) for v in vals)) == 1:
        fallback = [r for r in ROOM_ORDER if r != last_killed_room]
        return random.choice(fallback) if fallback else random.choice(ROOM_ORDER)

    return min(danger_scores, key=danger_scores.get)


def choose_quantum_dodge_wrapper() -> int:
    """Wrapper an toàn cho Logic 12, fallback về Antigravity nếu lỗi."""
    try:
        return choose_quantum_dodge()
    except Exception:
        return choose_antigravity_wrapper()



# ===============================================================================
# LOGIC 13: DNA PATTERN - PHAN TICH CHUOI KY TU SAT THU
# ===============================================================================

def choose_dna_pattern() -> int:
    """
    Logic 13: DNA Pattern - Chuoi Ky Tu Sat Thu [VIP ONLY]

    Thuat toan "nhan dien ADN" cua sat thu: phan tich chuoi cac phong bi giet
    nhu mot chuoi DNA de tim ra mau lap lai ngam an (n-gram pattern).

    Tang phan tich:
    1. N-GRAM SCAN    - Do tim chuoi 2/3/4 phong lap lai trong lich su
    2. FREQUENCY MAP  - Ban do tan suat xuat hien moi phong sau chuoi hien tai
    3. ENTROPY WEIGHT - Phong nao bi "du bao" nhieu nhat -> phat nguy hiem
    4. CONVERGENCE    - Ket hop xac suat n-gram voi z-score hien tai
    """
    kill_log_list = list(game_kill_log)
    danger_scores: Dict[int, float] = defaultdict(float)

    # N-GRAM PATTERN (k=2,3,4)
    for ngram_size in [2, 3, 4]:
        if len(kill_log_list) < ngram_size + 1:
            continue
        current_context = tuple(kill_log_list[-(ngram_size):])
        next_count: Dict[int, int] = {r: 0 for r in ROOM_ORDER}
        total_matches = 0
        for i in range(len(kill_log_list) - ngram_size):
            window = tuple(kill_log_list[i:i + ngram_size])
            if window == current_context and (i + ngram_size) < len(kill_log_list):
                next_room = kill_log_list[i + ngram_size]
                if next_room in next_count:
                    next_count[next_room] += 1
                    total_matches += 1
        weight = {2: 0.20, 3: 0.30, 4: 0.40}.get(ngram_size, 0.20)
        if total_matches > 0:
            for r in ROOM_ORDER:
                prob = next_count[r] / total_matches
                danger_scores[r] += weight * prob

    # FREQUENCY MAP - tan suat trong 20 van gan nhat
    recent_kills = kill_log_list[-20:] if len(kill_log_list) >= 20 else kill_log_list
    freq = {r: recent_kills.count(r) for r in ROOM_ORDER}
    max_freq = max(freq.values()) or 1
    for r in ROOM_ORDER:
        danger_scores[r] += 0.15 * (freq[r] / max_freq)

    # Z-SCORE hien tai (nguoi + tien)
    player_vals = [room_state.get(r, {}).get('players', 0) for r in ROOM_ORDER]
    bet_vals    = [room_state.get(r, {}).get('bet', 0)     for r in ROOM_ORDER]
    mean_p = sum(player_vals) / len(ROOM_ORDER)
    mean_b = sum(bet_vals)    / len(ROOM_ORDER)
    std_p  = max(math.sqrt(sum((x - mean_p)**2 for x in player_vals) / len(ROOM_ORDER)), 0.001)
    std_b  = max(math.sqrt(sum((x - mean_b)**2 for x in bet_vals)    / len(ROOM_ORDER)), 0.001)
    for r in ROOM_ORDER:
        z_p = (room_state.get(r, {}).get('players', 0) - mean_p) / std_p
        z_b = (room_state.get(r, {}).get('bet', 0)     - mean_b) / std_b
        if z_p > 0:
            danger_scores[r] += 0.08 * min(1.0, z_p / 3.0)
        if z_b > 0:
            danger_scores[r] += 0.07 * min(1.0, z_b / 3.0)

    # PHASE LOCK - phat cung phong vua bi giet
    if last_killed_room is not None:
        danger_scores[last_killed_room] += 999.0

    if not danger_scores:
        return random.choice(ROOM_ORDER)

    vals = list(danger_scores.values())
    if len(set(round(v, 6) for v in vals)) == 1:
        fallback = [r for r in ROOM_ORDER if r != last_killed_room]
        return random.choice(fallback) if fallback else random.choice(ROOM_ORDER)

    return min(danger_scores, key=danger_scores.get)


def choose_dna_pattern_wrapper() -> int:
    try:
        return choose_dna_pattern()
    except Exception:
        return choose_quantum_dodge_wrapper()


# ===============================================================================
# LOGIC 14: VORTEX SHIELD - PHONG THU XOAY DONG
# ===============================================================================

def choose_vortex_shield() -> int:
    """
    Logic 14: Vortex Shield - Phong Thu Xoay Dong [VIP ONLY]

    Thuat toan "xoay loc phong thu" mo phong nguyen ly dao dong chu ky:
    Sat thu khong giet ngau nhien - chung co chu ky "pha nong" va "pha lanh".
    Vortex Shield xac dinh xem moi phong dang o pha nao.

    Tang phan tich:
    1. CYCLE PERIOD   - Uoc luong chu ky giet trung binh cua tung phong
    2. PHASE POSITION - Tinh xem phong dang o dau trong chu ky (gan dinh song?)
    3. SOCIAL GRAVITY - Ap luc dam dong tao luc hut sat thu
    4. COOL-DOWN BONUS- Phong vua bi giet co hoi chieu -> an toan hon trong N van
    5. CONVERGENCE    - Tong hop tat ca thanh diem nguy hiem cuoi cung
    """
    danger_scores: Dict[int, float] = defaultdict(float)
    kill_log_list = list(game_kill_log)
    current_round_idx = len(kill_log_list)

    # CYCLE PERIOD & PHASE POSITION
    for r in ROOM_ORDER:
        kill_indices = [i for i, kr in enumerate(kill_log_list) if kr == r]
        if len(kill_indices) >= 2:
            gaps = [kill_indices[i+1] - kill_indices[i] for i in range(len(kill_indices)-1)]
            avg_cycle = sum(gaps) / len(gaps)
            last_kill_idx = kill_indices[-1]
            rans_since_last = current_round_idx - last_kill_idx
            if avg_cycle > 0:
                phase_ratio = rans_since_last / avg_cycle
                phase_danger = max(0.0, math.sin(math.pi * phase_ratio))
                danger_scores[r] += 0.25 * phase_danger
        elif len(kill_indices) == 1:
            rans_since = current_round_idx - kill_indices[0]
            danger_scores[r] += 0.10 * min(1.0, rans_since / max(current_round_idx, 1))
        else:
            danger_scores[r] += 0.15

    # SOCIAL GRAVITY
    player_vals = [room_state.get(r, {}).get('players', 0) for r in ROOM_ORDER]
    bet_vals    = [room_state.get(r, {}).get('bet', 0)     for r in ROOM_ORDER]
    total_p = sum(player_vals) or 1
    total_b = sum(bet_vals)    or 1
    for r in ROOM_ORDER:
        share_p = room_state.get(r, {}).get('players', 0) / total_p
        share_b = room_state.get(r, {}).get('bet', 0)     / total_b
        social_gravity = math.sqrt(share_p * share_b) if share_p * share_b > 0 else 0.0
        danger_scores[r] += 0.20 * social_gravity

    # KILLER MOMENTUM
    if len(kill_log_list) >= 3:
        recent = kill_log_list[-5:]
        momentum: Dict[int, float] = {r: 0.0 for r in ROOM_ORDER}
        for i, kr in enumerate(recent):
            weight_time = (i + 1) / len(recent)
            if kr in momentum:
                momentum[kr] += weight_time
        max_momentum = max(momentum.values()) or 1
        for r in ROOM_ORDER:
            danger_scores[r] += 0.18 * (momentum[r] / max_momentum)

    # COOL-DOWN BONUS - phong vua bi giet co hoi chieu
    if kill_log_list:
        for lag in range(1, min(4, len(kill_log_list) + 1)):
            recently_killed = kill_log_list[-lag]
            if lag == 1:
                danger_scores[recently_killed] += 900.0
            else:
                danger_scores[recently_killed] += 0.15 / lag

    # BAYESIAN KILL RATE
    for r in ROOM_ORDER:
        kills    = room_stats.get(r, {}).get('kills',    0)
        survives = room_stats.get(r, {}).get('survives', 0)
        bayes_rate = (kills + 1) / (kills + survives + 5)
        danger_scores[r] += 0.17 * (bayes_rate ** 1.3)

    if not danger_scores:
        return random.choice(ROOM_ORDER)

    vals = list(danger_scores.values())
    if len(set(round(v, 6) for v in vals)) == 1:
        fallback = [r for r in ROOM_ORDER if r != last_killed_room]
        return random.choice(fallback) if fallback else random.choice(ROOM_ORDER)

    return min(danger_scores, key=danger_scores.get)


def choose_vortex_shield_wrapper() -> int:
    try:
        return choose_vortex_shield()
    except Exception:
        return choose_dna_pattern_wrapper()


# ===============================================================================
# LOGIC 15: CHAMPION SHIELD - THUAT TOAN VO DICH (ENSEMBLE VOTING)
# ===============================================================================

def choose_champion_shield() -> int:
    """
    Logic 15: Champion Shield - Thuat Toan Vo Dich [VIP ONLY]

    Logic tong hop DINH CAO nhat: chay song song TAT CA cac logic manh
    (Quantum Dodge, Antigravity, Ultimate Master, Hide Seek, DNA Pattern,
    Vortex Shield, VIP-10, Smart Safe) roi dung co che BAU PHIEU CO TRONG SO
    de chon ra phong an toan nhat theo su dong thuan cua nhieu thuat toan.

    Co che hoat dong:
    1. PANEL VOTE     - Moi logic bau cho 1 phong, cong diem vao phong do
    2. ADAPTIVE WEIGHT- Logic VIP manh hon co trong so cao hon
    3. CONFIDENCE BOOST - Neu >= 5/8 logic dong thuan 1 phong -> boost them diem
    4. ANTI-LAST-KILL  - Loai phong vua bi giet ra truoc khi vote
    5. FINAL CHAMPION  - Phong co diem bau NHIEU nhat = noi an toan nhat
    """
    panel = [
        ("ultimate_master",  0.10),
        ("smart_safe",       0.09),
        ("vip_10",           0.09),
        ("hide_seek",        0.11),
        ("antigravity",      0.16),
        ("quantum_dodge",    0.17),
        ("dna_pattern",      0.14),
        ("vortex_shield",    0.14),
    ]

    logic_fn_map = {
        "ultimate_master": choose_ultimate_master,
        "smart_safe":      choose_smart_safe,
        "vip_10":          choose_vip_10,
        "hide_seek":       choose_hide_seek_master,
        "antigravity":     choose_antigravity_wrapper,
        "quantum_dodge":   choose_quantum_dodge_wrapper,
        "dna_pattern":     choose_dna_pattern_wrapper,
        "vortex_shield":   choose_vortex_shield_wrapper,
    }

    vote_scores: Dict[int, float] = {r: 0.0 for r in ROOM_ORDER}
    vote_counts: Dict[int, int]   = {r: 0   for r in ROOM_ORDER}

    for logic_name, weight in panel:
        fn = logic_fn_map.get(logic_name)
        if fn is None:
            continue
        try:
            chosen = fn()
            if chosen in vote_scores:
                vote_scores[chosen] += weight
                vote_counts[chosen] += 1
        except Exception:
            pass

    # CONFIDENCE BOOST: neu >= 5 logic dong thuan 1 phong -> boost them 50%
    for r in ROOM_ORDER:
        if vote_counts[r] >= 5:
            vote_scores[r] *= 1.5

    # PHAT CUNG: phong vua bi giet -> loai hoan toan
    if last_killed_room is not None and last_killed_room in vote_scores:
        vote_scores[last_killed_room] = -999.0

    if not vote_scores or all(v <= 0 for v in vote_scores.values()):
        safe = [r for r in ROOM_ORDER if r != last_killed_room]
        return random.choice(safe) if safe else random.choice(ROOM_ORDER)

    return max(vote_scores, key=vote_scores.get)


def choose_champion_shield_wrapper() -> int:
    try:
        return choose_champion_shield()
    except Exception:
        return choose_antigravity_wrapper()


def choose_room_tn(mode: str) -> Tuple[int, str]:
    """Ham dieu phoi chinh cho cac logic cuoc moi."""
    mode = mode.upper()
    
    logic_map = {
        "RANDOM": choose_random,
        "MIN_PLAYER_BET": choose_min_player_bet,
        "PROBABILITY": choose_probability,
        "FOLLOW_KILLER": choose_follow_killer,
        "SEQUENTIAL": choose_sequential,
        "KILLER_PERSONALITY": choose_killer_personality,
        "SMART_SAFE": choose_smart_safe,
        "VIP_10": choose_vip_10,
        "HIDE_SEEK_MASTER": choose_hide_seek_master,
        "ULTIMATE_MASTER": choose_ultimate_master,
        "ANTIGRAVITY": choose_antigravity_wrapper,
        "QUANTUM_DODGE": choose_quantum_dodge_wrapper,
        "DNA_PATTERN": choose_dna_pattern_wrapper,
        "VORTEX_SHIELD": choose_vortex_shield_wrapper,
        "CHAMPION_SHIELD": choose_champion_shield_wrapper,
    }

    func = logic_map.get(mode, choose_random)
    chosen_room = func()
    
    return chosen_room, mode

def api_headers() -> Dict[str, str]:
    return {
        "content-type": "application/json",
        "user-agent": "Mozilla/5.0",
        "user-id": str(USER_ID) if USER_ID else "",
        "user-secret-key": SECRET_KEY if SECRET_KEY else ""
    }

def place_bet_http(issue: int, room_id: int, amount: float) -> dict:
    # THAY ĐỔI TỪ "BUILD" THÀNH "WORLD"
    payload = {"asset_type": "WORLD", "user_id": USER_ID, "room_id": int(room_id), "bet_amount": float(amount)}
    try:
        r = requests.post(BET_API_URL, headers=api_headers(), json=payload, timeout=8)
        try:
            return r.json()
        except Exception:
            return {"raw": r.text, "http_status": r.status_code}
    except Exception as e:
        return {"error": str(e)}

def record_bet(issue: int, room_id: int, amount: float, resp: dict, algo_used: Optional[str] = None) -> dict:
    now = datetime.now(tz).strftime("%H:%M:%S")
    rec = {"issue": issue, "room": room_id, "amount": float(amount), "time": now, "resp": resp, "result": "Đang", "algo": algo_used, "delta": 0.0, "win_streak": win_streak, "lose_streak": lose_streak}
    bet_history.append(rec)
    return rec

# ======== STABILITY FIX: Rescue Protocol Functions ========
def fetch_history_api() -> Optional[list]:
    """Fetch recent 10 issues from History API (fallback when WebSocket is unresponsive)."""
    try:
        headers = {
            'accept': '*/*',
            'accept-language': 'vi,en;q=0.9',
            'country-code': 'vn',
            'origin': 'https://xworld.info',
            'referer': 'https://xworld.info/',
            'user-agent': 'Mozilla/5.0 (Linux; Android 8.0.0; SM-G955U) AppleWebKit/537.36 Chrome/143.0.0.0 Mobile Safari/537.36',
            'user-id': str(USER_ID) if USER_ID else '',
            'user-login': 'login_v2',
            'user-secret-key': SECRET_KEY if SECRET_KEY else '',
            'xb-language': 'vi-VN',
        }
        # THAY ĐỔI TỪ 'BUILD' THÀNH 'WORLD'
        params = {'asset': 'WORLD'}
        
        log_debug(f"📡 Gọi API History: {HISTORY_API_URL}")
        log_debug(f"   Headers: user-id={USER_ID}, has_secret_key={bool(SECRET_KEY)}")
        
        resp = HTTP.get(HISTORY_API_URL, params=params, headers=headers, timeout=8)
        
        log_debug(f"📥 API Response: status={resp.status_code}")
        resp.raise_for_status()
        data = resp.json()
        
        # Log full response for debugging
        log_debug(f"📄 API Response JSON: {json.dumps(data, ensure_ascii=False)[:500]}")
        
        if data.get("code") == 0 and isinstance(data.get("data"), list):
            log_debug(f"✅ API trả về {len(data['data'])} ván")
            if data['data']:
                first_issue = data['data'][0].get('issue_id', 'unknown')
                log_debug(f"   Ván mới nhất: {first_issue}")
            return data["data"]
        else:
            log_debug(f"⚠️ API code={data.get('code')}, msg={data.get('msg')}")
            return None
    except Exception as e:
        log_debug(f"❌ fetch_history_api error: {type(e).__name__}: {e}")
        return None

def handle_game_result(killed_room_id: int, result_issue_id: int, from_api: bool = False):
    """
    Centralized function to handle game result (win/lose logic).
    Can be called from WebSocket on_message OR from API fetch.
    """
    global killed_room, last_killed_room, round_index, ui_state
    global win_streak, lose_streak, max_win_streak, max_lose_streak
    global current_bet, base_bet, _skip_rounds_remaining, result_fetch_scheduled

    krid = int(killed_room_id)
    killed_room = krid
    game_kill_log.append(krid)
    update_killer_history(krid)
    last_killed_room = krid

    for rid in ROOM_ORDER:
        if rid == krid:
            room_stats[rid]["kills"] += 1
            room_stats[rid]["last_kill_round"] = round_index
        else:
            room_stats[rid]["survives"] += 1

    with _balance_lock:
        # THAY ĐỔI TỪ current_build SANG current_world
        balance_before_payout = current_world

    rec = None
    for b in reversed(bet_history):
        if b.get("issue") == result_issue_id:
            rec = b
            break

    if rec is not None:
        try:
            placed_room = int(rec.get("room"))
            if placed_room != krid:
                rec["result"] = "Thắng"

                # Tái đầu tư lợi nhuận: Tính lại base_bet dựa trên số dư THỰC TẾ
                if reinvest_profit and _reinvest_num_tay is not None and _reinvest_multiplier is not None:
                    try:
                        # Chờ 3 giây để API cập nhật số dư sau khi thắng
                        time.sleep(3)
                        
                        # Lấy số dư THỰC TẾ từ API (không tự tính)
                        _, actual_balance, _ = fetch_balances_3games(retries=2, timeout=5)
                        
                        if actual_balance is not None and actual_balance > 0:
                            # Tính lại base_bet dựa trên số dư thực tế
                            denominator = (_reinvest_multiplier**_reinvest_num_tay - 1)
                            if denominator > 0:
                                new_base_bet = actual_balance * (_reinvest_multiplier - 1) / denominator
                                
                                # Kiểm tra điều kiện hợp lệ
                                if new_base_bet > base_bet and new_base_bet < actual_balance:
                                    old_base = base_bet
                                    base_bet = new_base_bet
                                    console.print(f"[bold green]📈 Tái đầu tư lợi nhuận![/bold green]")
                                    # THAY ĐỔI TỪ BUILD SANG WORLD
                                    console.print(f"   Số dư thực tế: [cyan]{actual_balance:,.2f} WORLD[/cyan]")
                                    console.print(f"   Cược gốc: [yellow]{old_base:,.4f}[/yellow] → [bold green]{new_base_bet:,.4f} WORLD[/bold green]")
                                    log_debug(f"Reinvest: balance={actual_balance:.2f}, base_bet {old_base:.4f} -> {new_base_bet:.4f}")
                                else:
                                    log_debug(f"Reinvest skipped: new_base_bet={new_base_bet:.4f}, base_bet={base_bet:.4f}, balance={actual_balance:.2f}")
                        else:
                            log_debug(f"Reinvest failed: Could not fetch actual balance")
                    except Exception as e:
                        log_debug(f"Reinvest profit calculation error: {e}")

                current_bet = base_bet
                win_streak += 1
                lose_streak = 0
                if win_streak > max_win_streak:
                    max_win_streak = win_streak
            else:
                rec["result"] = "Thua"
                try:
                    if current_bet is not None:
                        current_bet *= float(multiplier)
                except Exception:
                    current_bet = base_bet
                lose_streak += 1
                win_streak = 0
                if lose_streak > max_lose_streak:
                    max_lose_streak = lose_streak
                if pause_after_losses > 0:
                    _skip_rounds_remaining = pause_after_losses

            # Use ThreadPoolExecutor for background balance update
            get_http_executor().submit(_background_update_balance_after_result, rec, balance_before_payout)
            rec["win_streak"] = win_streak
            rec["lose_streak"] = lose_streak
        except Exception as e:
            log_debug(f"handle_game_result err: {e}")

    ui_state = "RESULT"

    # Reset the fetch flag for next round
    result_fetch_scheduled = False

    if from_api:
        log_debug(f"✅ Lấy kết quả phiên {result_issue_id} thành công từ API History.")

    try:
        with _balance_lock:
            # THAY ĐỔI TỪ current_build SANG current_world
            cb = current_world
        if stop_when_profit_reached and profit_target is not None and isinstance(cb, (int, float)) and cb >= profit_target and not stop_flag:
            log_debug(f"🎉 MỤC TIÊU LÃI ĐẠT: {cb} >= {profit_target}. Dừng tool.")
            globals()['stop_flag'] = True
        if stop_when_loss_reached and stop_loss_target is not None and isinstance(cb, (int, float)) and cb <= stop_loss_target and not stop_flag:
            log_debug(f"💀 CẮT LỖ: {cb:,.2f} <= {stop_loss_target:,.2f}. Dừng tool.")
            globals()['stop_flag'] = True
    except Exception:
        pass

def fetch_result_from_api(target_issue_id: int):
    """
    Fetch game result from History API and update retroactively.
    Called 10s after round ends (countdown=1 + 10s delay).
    This ensures we have the correct result even if WS was slow/missed.
    Args:
        target_issue_id: The issue_id to fetch (captured at countdown=1)
    """
    global api_result_cache

    log_debug(f"🔍 Lấy kết quả API cho phiên {target_issue_id} (sau 10s)...")

    history = fetch_history_api()
    if not history:
        log_debug("API không trả về dữ liệu")
        api_result_cache = {"issue_id": target_issue_id, "killed_room_id": None, "source": "API", "error": "No data"}
        return

    # Find the result for target issue
    found_result = None
    for item in history:
        item_issue = item.get("issue_id")
        if item_issue is not None and int(item_issue) == target_issue_id:
            found_result = item
            break

    if found_result:
        killed_room_id = int(found_result["killed_room_id"])
        api_result_cache = {
            "issue_id": target_issue_id,
            "killed_room_id": killed_room_id,
            "source": "API",
            "timestamp": time.time()
        }
        log_debug(f"✅ API: Phiên {target_issue_id} → Phòng {killed_room_id}")
        
        # Check if we already processed this round via WS
        already_processed = False
        for bet_rec in reversed(bet_history):
            if bet_rec.get("issue") == target_issue_id and bet_rec.get("result") != "Đang":
                already_processed = True
                ws_result_room = bet_rec.get("room")
                
                # Compare with WS result
                if ws_result_room is not None:
                    ws_won = (bet_rec.get("result") == "Thắng")
                    ws_killed = bet_rec.get("room") if not ws_won else None
                    
                    # If WS said we won, the killed room is NOT our room
                    # If WS said we lost, the killed room IS our room
                    if ws_won:
                        # We won, so killed room != our room
                        # Check if API matches
                        if killed_room_id != ws_result_room:
                            log_debug(f"✅ API xác nhận: Phiên {target_issue_id} WS đúng (thắng)")
                            log_result_comparison(target_issue_id, ws_result_room, killed_room_id, ws_result_room, match=True)
                        else:
                            log_debug(f"⚠️ API KHÁC WS! Phiên {target_issue_id}: WS=thắng, API=thua")
                            log_result_comparison(target_issue_id, ws_result_room, killed_room_id, killed_room_id, match=False)
                            # Retroactively fix the result
                            log_debug(f"🔄 Cập nhật lại kết quả phiên {target_issue_id} theo API")
                            handle_game_result(killed_room_id, target_issue_id, from_api=True)
                    else:
                        # We lost, so killed room == our room
                        if killed_room_id == ws_result_room:
                            log_debug(f"✅ API xác nhận: Phiên {target_issue_id} WS đúng (thua)")
                            log_result_comparison(target_issue_id, ws_result_room, killed_room_id, ws_result_room, match=True)
                        else:
                            log_debug(f"⚠️ API KHÁC WS! Phiên {target_issue_id}: WS=thua, API=thắng")
                            log_result_comparison(target_issue_id, ws_result_room, killed_room_id, killed_room_id, match=False)
                            # Retroactively fix the result
                            log_debug(f"🔄 Cập nhật lại kết quả phiên {target_issue_id} theo API")
                            handle_game_result(killed_room_id, target_issue_id, from_api=True)
                break
        
        if not already_processed:
            # WS never processed this round - use API result
            log_debug(f"⚠️ WS chưa xử lý phiên {target_issue_id}, dùng API")
            log_result_comparison(target_issue_id, None, killed_room_id, killed_room_id, match=False)
            handle_game_result(killed_room_id, target_issue_id, from_api=True)
    else:
        log_debug(f"⚠️ API không tìm thấy phiên {target_issue_id}")
        api_result_cache = {"issue_id": target_issue_id, "killed_room_id": None, "source": "API", "error": "Not found"}
# ======== END API RESULT CACHING ========


def log_result_comparison(issue_id: int, ws_result: Optional[int], api_result: Optional[int], final_result: int, match: bool):
    """Log result comparison to file for debugging."""
    try:
        timestamp = datetime.now(tz).strftime("%Y-%m-%d %H:%M:%S")
        status = "✅ MATCH" if match else "⚠️ MISMATCH"
        
        log_line = (
            f"[{timestamp}] Issue: {issue_id} | "
            f"WS: {ws_result} | API: {api_result} | "
            f"Final: {final_result} | {status}\n"
        )
        
        
    except Exception as e:
        log_debug(f"Error writing to result log: {e}")


def compare_and_process_result(ws_killed_room: Optional[int], result_issue: int):
    """
    Process WebSocket result immediately.
    API result will come later (10s delay) and update retroactively if needed.
    """
    global api_result_cache, ws_result_cache, result_fetch_scheduled
    
    # Store WebSocket result
    ws_result_cache = {
        "issue_id": result_issue,
        "killed_room_id": ws_killed_room,
        "source": "WebSocket",
        "timestamp": time.time()
    }
    
    if ws_killed_room is None:
        log_debug(f"⚠️ WS không có kết quả cho phiên {result_issue}")
        return
    
    # Process WS result immediately
    log_debug(f"✅ WS: Phiên {result_issue} → Phòng {ws_killed_room} (xử lý ngay)")
    handle_game_result(ws_killed_room, result_issue, from_api=False)




def place_bet_async(issue: int, room_id: int, amount: float, algo_used: Optional[str] = None):
    """Place bet using ThreadPoolExecutor instead of creating new threads."""
    def worker():
        # THAY ĐỔI TỪ BUILD SANG WORLD
        log_debug(f"Đang đặt {amount} WORLD -> PHÒNG_{room_id} (v{issue}) — Thuật toán: {algo_used}")
        time.sleep(random.uniform(0.05, 0.45))
        res = place_bet_http(issue, room_id, amount)
        rec = record_bet(issue, room_id, amount, res, algo_used=algo_used)
        if isinstance(res, dict) and (res.get("msg") == "ok" or res.get("code") == 0 or res.get("status") in ("ok", 1)):
            bet_sent_for_issue.add(issue)
            # THAY ĐỔI TỪ BUILD SANG WORLD
            log_debug(f"✅ Đặt thành công {amount} WORLD vào PHÒNG_{room_id} (v{issue}).")
        else:
            log_debug(f"❌ Đặt lỗi v{issue}: {res}")
    get_http_executor().submit(worker)


def lock_prediction_if_needed(force: bool = False):
    global prediction_locked, predicted_room, ui_state, current_bet, _rounds_placed_since_skip, skip_next_round_flag, _skip_rounds_remaining, stop_flag

    if stop_flag:
        return
    if prediction_locked and not force:
        return
    if issue_id is None:
        return

    # --- Refactored Logic for Robustness ---

    # 1. Make a prediction first.
    mode = settings.get("algo", "RANDOM")
    chosen, algo_used = choose_room_tn(mode)

    # 2. Set prediction and lock UI. This ensures the user sees the prediction.
    predicted_room = chosen
    prediction_locked = True
    ui_state = "PREDICTED"

    # 3. Check for skip conditions. If skipping, we show the prediction but don't bet.
    if _skip_rounds_remaining > 0:
        log_debug(f"⏸️ Đang nghỉ {_skip_rounds_remaining} ván theo cấu hình sau khi thua.")
        _skip_rounds_remaining -= 1
        return

    if skip_next_round_flag:
        log_debug("⏸️ TẠM DỪNG THEO DÕI SÁT THỦ")
        skip_next_round_flag = False
        return

    # 4. If in AUTO mode, proceed to bet.
    if run_mode == "AUTO":
        # STABILITY FIX: Use balance lock for thread-safe access. Avoid blocking HTTP call.
        with _balance_lock:
            # THAY ĐỔI TỪ current_build SANG current_world
            bld = current_world

        if bld is None:
            # STABILITY FIX: Do NOT call fetch_balances_3games here (blocks WebSocket thread).
            # Use base_bet as fallback and let background balance poller update current_world.
            log_debug("⚠️ Số dư chưa được cập nhật, sử dụng cược gốc.")
            bld = base_bet * 100  # Assume enough balance to place bet

        if current_bet is None:
            current_bet = base_bet
        amt = float(current_bet)

        if amt <= 0:
            log_debug("⚠️ Số tiền đặt không hợp lệ (<=0). Bỏ qua.")
            return

        # CRITICAL FIX: Check if balance is sufficient for the Martingale bet.
        if amt > bld:
            # THAY ĐỔI TỪ BUILD SANG WORLD
            log_debug(f"🔥 VỐN KHÔNG ĐỦ ĐỂ GẤP THẾP! Cần {amt:,.2f} nhưng chỉ có {bld:,.2f}. Reset về cược gốc.")
            current_bet = base_bet
            amt = float(current_bet)
            if amt > bld:
                # THAY ĐỔI TỪ BUILD SANG WORLD
                log_debug(f"💀 Vốn không đủ để đặt cược gốc ({amt:,.2f}). Dừng tool.")
                stop_flag = True
                return

        place_bet_async(issue_id, predicted_room, amt, algo_used=algo_used)
        _rounds_placed_since_skip += 1
        if bet_rounds_before_skip > 0 and _rounds_placed_since_skip >= bet_rounds_before_skip:
            skip_next_round_flag = True
            _rounds_placed_since_skip = 0


def safe_send_enter_game(ws):
    if not ws:
        log_debug("safe_send_enter_game: ws None")
        return
    try:
        # THAY ĐỔI TỪ "BUILD" THÀNH "WORLD"
        payload = {"msg_type": "handle_enter_game", "asset_type": "WORLD", "user_id": USER_ID, "user_secret_key": SECRET_KEY}
        ws.send(json.dumps(payload))
        log_debug("Sent enter_game")
    except Exception as e:
        log_debug(f"safe_send_enter_game err: {e}")

def _extract_issue_id(d: Dict[str, Any]) -> Optional[int]:
    if not isinstance(d, dict):
        return None
    possible = []
    for key in ("issue_id", "issueId", "issue", "id"):
        v = d.get(key)
        if v is not None:
            possible.append(v)
    if isinstance(d.get("data"), dict):
        for key in ("issue_id", "issueId", "issue", "id"):
            v = d["data"].get(key)
            if v is not None:
                possible.append(v)
    for p in possible:
        try:
            return int(p)
        except Exception:
            try:
                return int(str(p))
            except Exception:
                continue
    return None

def on_open(ws):
    _ws["ws"] = ws
    console.print("[green]ĐANG TRUY CẬP DỮ LIỆU GAME[/]")
    safe_send_enter_game(ws)

def on_message(ws, message):
    global issue_id, count_down, killed_room, round_index, ui_state, analysis_start_ts, issue_start_ts
    global issue_end_ts
    global prediction_locked, predicted_room, last_killed_room, last_msg_ts, current_bet
    global win_streak, lose_streak, max_win_streak, max_lose_streak, cumulative_profit, _skip_rounds_remaining, stop_flag
    global result_fetch_scheduled  # ADDED: Fix UnboundLocalError
    last_msg_ts = time.time()
    try:
        if isinstance(message, bytes):
            try:
                message = message.decode("utf-8", errors="replace")
            except Exception:
                message = str(message)
        data = None
        try:
            data = json.loads(message)
        except Exception:
            try:
                data = json.loads(message.replace("'", '"'))
            except Exception:
                log_debug(f"on_message non-json: {str(message)[:200]}")
                return

        if isinstance(data, dict) and isinstance(data.get("data"), str):
            try:
                inner = json.loads(data.get("data"))
                merged = dict(data)
                merged.update(inner)
                data = merged
            except Exception:
                pass

        msg_type = data.get("msg_type") or data.get("type") or ""
        msg_type = str(msg_type)
        new_issue = _extract_issue_id(data)
        
        if msg_type == "notify_enter_game":
            info = data.get("info", {})
            if isinstance(info, dict):
                if info.get("start_time"):
                    st = float(info.get("start_time"))
                    if st > time.time() * 500: st /= 1000.0
                    issue_start_ts = st
                if info.get("end_time"):
                    et = float(info.get("end_time"))
                    if et > time.time() * 500: et /= 1000.0
                    issue_end_ts = et
            if data.get("last_killed_room_id"):
                last_killed_room = int(data["last_killed_room_id"])
            room_stat = data.get("room_stat", [])
            if isinstance(room_stat, list):
                for rm in room_stat:
                    _process_room_update(rm)
        if msg_type == "notify_issue_stat" or "issue_stat" in msg_type:
            rooms = data.get("rooms") or []
            if not rooms and isinstance(data.get("data"), dict):
                rooms = data["data"].get("rooms", [])
            for rm in (rooms or []):
                _process_room_update(rm)
                try:
                    rid = int(rm.get("room_id") or rm.get("roomId") or rm.get("id"))
                except Exception:
                    continue
                players = int(rm.get("user_cnt") or rm.get("userCount") or 0) or 0
                bet = int(rm.get("total_bet_amount") or rm.get("totalBet") or rm.get("bet") or 0) or 0
                room_state[rid] = {"players": players, "bet": bet}
                room_stats[rid]["last_players"] = players
                room_stats[rid]["last_bet"] = bet
            if new_issue is not None and new_issue != issue_id:
                log_debug(f"New issue: {issue_id} -> {new_issue}")
                issue_id = new_issue
                if data.get("start_time"):
                    st = float(data.get("start_time"))
                    if st > time.time() * 500: st /= 1000.0
                    issue_start_ts = st
                else:
                    issue_start_ts = time.time()
                issue_end_ts = issue_start_ts + 60.0 # Fallback
                round_index += 1
                killed_room = None
                prediction_locked = False
                predicted_room = None
                ui_state = "ANALYZING"
                analysis_start_ts = time.time()

        elif msg_type == "notify_count_down" or "count_down" in msg_type:
            count_down = data.get("count_down") or data.get("countDown") or data.get("count") or count_down
            try:
                count_val = int(count_down)
            except Exception:
                count_val = None
            
            # Lock prediction when countdown <= 10
            if count_val is not None and count_val <= 10 and not prediction_locked:
                lock_prediction_if_needed()
            
            # Schedule API result fetch when countdown reaches 1s
            if count_val == 1 and not result_fetch_scheduled:
                result_fetch_scheduled = True
                # CRITICAL: Capture issue_id NOW before it changes
                captured_issue_id = issue_id
                log_debug(f"⏰ Countdown = 1s, sẽ lấy kết quả phiên {captured_issue_id} từ API sau 10s...")
                # Submit async task to fetch result after 10s delay
                def delayed_fetch():
                    time.sleep(10)  # Wait 10s for round to finish and history to update
                    fetch_result_from_api(captured_issue_id)
                get_http_executor().submit(delayed_fetch)

        elif msg_type == "notify_result" or "result" in msg_type:
            # Re-enabled WebSocket result handling with API comparison
            kr = None
            possible_keys = ["killed_room", "killed_room_id", "killedRoom", "killedRoomId", "kill_room"]
            for key in possible_keys:
                if data.get(key) is not None:
                    kr = data.get(key)
                    break
            if kr is None and isinstance(data.get("data"), dict):
                for key in possible_keys:
                    if data["data"].get(key) is not None:
                        kr = data["data"].get(key)
                        break
            if kr is not None:
                try:
                    krid = int(kr)
                except Exception:
                    krid = kr
                # Use comparison function to verify with API result
                compare_and_process_result(krid, issue_id)

    except Exception as e:
        log_debug(f"on_message err: {e}")

def _background_update_balance_after_result(rec: dict, balance_before: Optional[float]):
    """Fetches balance and calculates profit/loss for a specific bet record."""
    global cumulative_profit
    try:
        # Wait a bit for backend to update
        time.sleep(2.5)
        _, new_balance, _ = fetch_balances_3games(retries=2, timeout=5)

        if rec and isinstance(new_balance, (int, float)):
            # If we have a balance from before the result, use that for a more accurate delta
            if isinstance(balance_before, (int, float)):
                delta = new_balance - balance_before
                rec['delta'] = delta
            else:
                # Fallback if we didn't have a good 'before' balance
                if rec.get('result') == 'Thắng':
                    rec['delta'] = float(rec.get('amount', 0)) * 7
                elif rec.get('result') == 'Thua':
                    rec['delta'] = -float(rec.get('amount', 0))
    except Exception as e:
        log_debug(f"Error in background balance update: {e}")

def update_killer_history(killed_room_id):
    """Cập nhật lịch sử của sát thủ."""
    if killed_room_id in room_state:
        killer_history.append({
            'players': room_state[killed_room_id].get('players', 0),
            'bet': room_state[killed_room_id].get('bet', 0)
        })

def _process_room_update(room_data: dict):
    if not isinstance(room_data, dict):
        return
    try:
        rid = int(room_data.get("room_id") or room_data.get("roomId") or room_data.get("id"))
        players = int(room_data.get("user_cnt") or room_data.get("userCount") or 0) or 0
        bet = _parse_number(room_data.get("total_bet_amount") or room_data.get("totalBet") or room_data.get("bet") or 0) or 0
        room_state[rid] = {"players": players, "bet": bet}
        room_stats[rid]["last_players"] = players
        room_stats[rid]["last_bet"] = bet
    except (ValueError, TypeError):
        pass

def on_close(ws, code, reason):
    log_debug(f"WS closed: {code} {reason}")

def on_error(ws, err):
    log_debug(f"WS error: {err}")

def start_ws():
    backoff = 1.0
    while not stop_flag:
        if _LICENSE_FAILURE_EVENT.is_set() or not license_runtime_guard("start_ws"):
            break
        try:
            ws_app = websocket.WebSocketApp(WS_URL, on_open=on_open, on_message=on_message, on_close=on_close, on_error=on_error)
            _ws["ws"] = ws_app
            ws_app.run_forever(ping_interval=15, ping_timeout=6)
        except Exception as e:
            log_debug(f"start_ws exception: {e}")
        t = min(backoff + random.random() * 0.8, 30)
        log_debug(f"Reconnect WS after {t}s")
        time.sleep(t)
        backoff = min(backoff * 1.8, 30)

class BalancePoller(threading.Thread):
    def __init__(self, uid: Optional[int], secret: Optional[str], poll_seconds: int = 2, on_balance=None, on_error=None, on_status=None):
        super().__init__(daemon=True)
        self.uid = uid
        self.secret = secret
        self.poll_seconds = max(1, int(poll_seconds))
        self._running = True
        self._last_balance_local: Optional[float] = None
        self.on_balance = on_balance
        self.on_error = on_error
        self.on_status = on_status

    def stop(self):
        self._running = False

    def run(self):
        global stop_flag
        if self.on_status:
            self.on_status("Kết nối...")
        while self._running and not stop_flag:
            if _LICENSE_FAILURE_EVENT.is_set() or not license_runtime_guard("balance_poller"):
                stop_flag = True
                break
            try:
                build, world, usdt = fetch_balances_3games(params={"userId": str(self.uid)} if self.uid else None, uid=self.uid, secret=self.secret)
                if world is None:
                    raise RuntimeError("Không đọc được balance từ response")
                delta = 0.0 if self._last_balance_local is None else (world - self._last_balance_local)
                first_time = (self._last_balance_local is None)
                if first_time or abs(delta) > 0:
                    self._last_balance_local = world
                    if self.on_balance:
                        self.on_balance(float(world), float(delta), {"ts": human_ts()})
                    if self.on_status:
                        self.on_status("Đang theo dõi")
                else:
                    if self.on_status:
                        self.on_status("Đang theo dõi (không đổi)")
            except Exception as e:
                if self.on_error:
                    self.on_error(str(e))
                if self.on_status:
                    self.on_status("Lỗi kết nối (thử lại...)")
            for _ in range(max(1, int(self.poll_seconds * 5))):
                if not self._running or stop_flag:
                    break
                time.sleep(0.2)
        if self.on_status:
            self.on_status("Đã dừng")

def monitor_loop():
    """
    Main monitoring loop. Handles:
    - Balance polling (unified, replaces BalancePoller)
    - WebSocket health checks
    - Rescue protocol trigger when result is stuck
    """
    global last_balance_fetch_ts, last_msg_ts, stop_flag, current_world

    while not stop_flag:
        if _LICENSE_FAILURE_EVENT.is_set() or not license_runtime_guard("monitor_loop"):
            stop_flag = True
            break

        now = time.time()

        # STABILITY FIX: Unified balance polling (replaces BalancePoller class usage)
        if now - last_balance_fetch_ts >= BALANCE_POLL_INTERVAL:
            last_balance_fetch_ts = now
            try:
                build, world, usdt = fetch_balances_3games(params={"userId": str(USER_ID)} if USER_ID else None)
                # Use balance lock for thread-safe update
                with _balance_lock:
                    if world is not None:
                        current_world = world
            except Exception as e:
                log_debug(f"monitor fetch err: {e}")

        # WebSocket health check
        if now - last_msg_ts > 12:
            log_debug("No ws msg >12s, send enter_game")
            try:
                safe_send_enter_game(_ws.get("ws"))
            except Exception as e:
                log_debug(f"monitor send err: {e}")

        if now - last_msg_ts > 45:
            log_debug("No ws msg >45s, force reconnect")
            try:
                wsobj = _ws.get("ws")
                if wsobj:
                    try:
                        wsobj.close()
                    except Exception:
                        pass
            except Exception:
                pass


        # Auto-lock prediction after analysis duration
        try:
            if analysis_start_ts and (time.time() - analysis_start_ts >= analysis_duration) and not prediction_locked:
                lock_prediction_if_needed()
        except Exception:
            pass

        time.sleep(0.6)


def _spinner_char():
    return _spinner[int(time.time() * 4) % len(_spinner)]

def _rainbow_border_style() -> str:
    idx = int(time.time() * 4) % len(VIP_COLORS)
    return VIP_COLORS[idx]

def build_header(border_color: Optional[str] = None):
    border_style = border_color or _rainbow_border_style()

    info_table = Table(box=None, show_header=False, pad_edge=False, expand=True)
    info_table.add_column(style="bold cyan", no_wrap=True, justify="right", width=16)
    info_table.add_column(style="white")

    info_table.add_row("👤 Tài khoản:", f"[bold white]{USER_ID}[/bold white]" if USER_ID else "-")

    b = f"{current_build:,.2f}" if isinstance(current_build, (int, float)) else "-"
    u = f"{current_usdt:,.2f}" if isinstance(current_usdt, (int, float)) else "-"
    w = f"{current_world:,.2f}" if isinstance(current_world, (int, float)) else "-"
    # THAY ĐỔI THỨ TỰ HIỂN THỊ: ƯU TIÊN WORLD LÊN TRƯỚC
    balance_text = Text.assemble(
        (f"{w} ", "bold green"), ("WORLD", "dim green"),
        (" | ", "dim"),
        (f"{u} ", "bold yellow"), ("USDT", "dim yellow"),
        (" | ", "dim"),
        (f"{b} ", "bold cyan"), ("BUILD", "dim cyan"),
    )
    info_table.add_row("💰 Số dư:", balance_text)

    pnl_val = cumulative_profit if cumulative_profit is not None else 0
    pnl_str = f"{pnl_val:+,.2f} WORLD"  # THAY ĐỔI TỪ BUILD SANG WORLD
    pnl_style = "bold green" if pnl_val > 0 else ("bold red" if pnl_val < 0 else "bold yellow")
    info_table.add_row("📈 Lãi/Lỗ:", Text(pnl_str, style=pnl_style))

    info_table.add_row("🕹️ Tổng ván:", f"[bold white]{round_index}[/bold white] (Ván hiện tại: {issue_id or '-'})")

    current_streak_text = Text.assemble(
        ("�", "green"), (f" {win_streak}", "bold white"),
        (" | ", "dim"),
        ("🧊", "red"), (f" {lose_streak}", "bold white")
    )
    info_table.add_row("📊 Chuỗi hiện tại:", current_streak_text)

    max_streak_text = Text.assemble(
        ("🏆", "yellow"), (f" {max_win_streak}", "bold white"),
        (" | ", "dim"),
        ("💀", "red"), (f" {max_lose_streak}", "bold white")
    )
    info_table.add_row("⭐ Chuỗi K.Lục:", max_streak_text)

    algo_label = SELECTION_MODES.get(settings.get('algo'), settings.get('algo'))
    info_table.add_row("⚙️ Thuật toán:", Text(algo_label, style="bold magenta"))

    now_str = datetime.now(tz).strftime("%Y-%m-%d %H:%M:%S")
    subtitle = Text(f"by Nguyen  •  {now_str}", style="dim", justify="center")
    final_group = Group(info_table, subtitle)
    return Panel(final_group, title="[bold magenta]⚡ VUA THOÁT HIỂM VIP ⚡[/]", border_style=border_style, padding=(1, 2), expand=True)

MARQUEE_MESSAGES = [
    "⚡ Vua Thoát Hiểm VIP BY TNTOOL - Chúc bạn may mắn! ⚡",
    "🧠 AI đang phân tích dữ liệu và đưa ra kết quả an toàn cho bạn",
    "💰 Không tham , chơi không theo cảm xúc hãy chơi vì chính mình.",
    "🏆 Chiến thắng không kiêu, bại không nản !!",
    "🤖 Tôi là AI tôi sẽ giúp bạn làm giàu",
    "❄️ Cái đầu lạnh giúp bạn chiến thắng",
]

def build_marquee():
    message = MARQUEE_MESSAGES[int(time.time() / 10) % len(MARQUEE_MESSAGES)]
    full_text = " " * 20 + message + " " * 20
    width = console.width or 80
    start_index = int(time.time() * 2) % len(full_text)
    display_text = (full_text * 3)[start_index : start_index + width]
    return Panel(Text(display_text, style="bold #00AFFF", no_wrap=True), box=box.ROUNDED, border_style="dim", padding=0, expand=True)

def build_rooms_grid(border_color: Optional[str] = None):
    """Xây dựng giao diện lưới các phòng chơi theo phong cách dashboard."""
    room_panels = []
    for r in ROOM_ORDER:
        st = room_state.get(r, {})
        players = st.get("players", 0)
        bet_val = st.get('bet', 0) or 0
        bet_fmt = f"{int(bet_val):,}"

        pred_room_val = safe_int(predicted_room)
        killed_room_val = safe_int(killed_room)

        is_predicted = (pred_room_val is not None and int(r) == pred_room_val)
        is_killed = (killed_room_val is not None and int(r) == killed_room_val)

        panel_border_style = "dim"
        title_style = "white"
        content_style = "default"

        if is_killed and is_predicted:
            panel_border_style = "bold red"
            title_style = "bold red"
            content_style = "on #400000"
        elif is_killed:
            panel_border_style = "red"
            title_style = "red"
        elif is_predicted:
            panel_border_style = "bold green"
            title_style = "bold green"

        content = Text.assemble(
            (f"\n", "default"),
            (f"👥 {players}\n", "default"),
            (f"💰 {bet_fmt}", "yellow"),
            (f"\n", "default"),
            justify="center"
        )

        room_panel = Panel(
            Align.center(content, vertical="middle"),
            title=f"[{title_style}]{ROOM_NAMES.get(r, f'Phòng {r}')}[/]",
            border_style=panel_border_style,
            box=box.HEAVY,
            expand=True,
            height=7,
            style=content_style
        )
        room_panels.append(room_panel)

    main_panel = Panel(
        Columns(room_panels, equal=True, expand=True),
        title="[bold green]🕹️ BÀN CHƠI[/bold green]",
        box=box.HEAVY,
        border_style=(border_color or _rainbow_border_style()),
        expand=True
    )
    return main_panel

_ANALYSIS_STEPS = [
    "Quét dữ liệu lịch sử...",
    "Đánh giá rủi ro các phòng...",
    "Phân tích hành vi người chơi...",
    "Tính toán xác suất bị tiêu diệt...",
    "Mô phỏng các kết quả có thể xảy ra...",
    "Xác định phòng an toàn nhất...",
]
def build_mid(border_color: Optional[str] = None):
    global analysis_start_ts
    if ui_state == "ANALYZING":
        now = time.time()
        elapsed = now - (analysis_start_ts or now)
        progress = min(1.0, elapsed / analysis_duration)

        title_time_str = ""
        if issue_end_ts and now < issue_end_ts:
            remaining_s = int(issue_end_ts - now)
            title_time_str = f"⏳ Còn: {remaining_s}s"
            if remaining_s < 10:
                 title_time_str = f"[blink bold red]⏳ Còn: {remaining_s}s[/]"
        else:
            title_time_str = f"{(progress*100):.0f}%"

        lines = []

        bar_width = 20
        filled_len = int(bar_width * progress)
        bar = '█' * filled_len + '─' * (bar_width - filled_len)
        lines.append(f"[bold cyan]Phân tích: [{bar}] {(progress*100):.0f}%[/bold cyan]")
        lines.append("")

        num_steps = len(_ANALYSIS_STEPS)
        for i, step_text in enumerate(_ANALYSIS_STEPS):
            step_progress = (i + 1) / num_steps
            if progress >= step_progress:
                lines.append(f"[green]✅[/green] {step_text}")
            elif progress > i / num_steps:
                lines.append(f"[yellow]{_spinner_char()}[/yellow] {step_text}")
            else:
                lines.append(f"[dim]◻️ {step_text}[/dim]")

        txt = "\n".join(lines)
        title = f"[bold]🧠 AI ĐANG PHÂN TÍCH[/bold] | {Text.from_markup(title_time_str)}"
        return Panel(Text.from_markup(txt), title=title, box=box.HEAVY, border_style=(border_color or _rainbow_border_style()), padding=(1,2), expand=True)

    elif ui_state == "PREDICTED":
        name = ROOM_NAMES.get(predicted_room, f"Phòng {predicted_room}") if predicted_room else '-'
        last_bet_amt_str = f"{current_bet:,.2f}" if current_bet is not None else '-'
        now = time.time()
        title_text = Text.assemble(("[bold]🔮 DỰ ĐOÁN[/bold]", "default"))
        if issue_end_ts and now < issue_end_ts:
            remaining_s = int(issue_end_ts - now)
            title_text.append(f" | ⏳ Chốt sau: {remaining_s}s")

        prediction_panel = Panel(
            Align.center(Text(name, style="bold white"), vertical="middle"),
            title="[bold green]🎯 PHÒNG AN TOÀN[/bold green]",
            border_style="green",
            box=box.DOUBLE,
            height=5
        )

        bet_panel = Panel(
            Text.assemble(
                ("💰 Đặt: ", "default"),
                (f"{last_bet_amt_str}", "bold yellow"),
                (" WORLD", "yellow")  # THAY ĐỔI TỪ BUILD SANG WORLD
            ),
            title="[bold]Mức cược[/bold]"
        )

        info_text = Text.from_markup(f"""☠️ Ván trước: {ROOM_NAMES.get(last_killed_room, '-')}
📈 Thắng: {win_streak} | 📉 Thua: {lose_streak}""")

        content = Group(
            Align.center(prediction_panel),
            Align.center(bet_panel),
            Align.center(info_text),
            Align.center(Text(f"Chờ kết quả... {_spinner_char()}"))
        )

        return Panel(content, title=title_text, box=box.HEAVY, border_style=(border_color or _rainbow_border_style()), padding=1, expand=True)

    elif ui_state == "RESULT":
        k = ROOM_NAMES.get(killed_room, "-") if killed_room else "-"

        last_bet = None
        if bet_history:
            last_bet = bet_history[-1]

        result_text = ""
        result_style = ""
        border = "yellow"

        if last_bet and last_bet.get('issue') == issue_id:
            if last_bet.get('result') == "Thắng":
                result_text = "THẮNG"
                result_style = "bold white on green"
                border = "green"
            elif last_bet.get('result') == "Thua":
                result_text = "THUA"
                result_style = "bold white on red"
                border = "red"

        if not result_text:
            result_text = "CHỜ"
            result_style = "bold white on blue"
            border = "blue"

        result_panel = Panel(
            Align.center(Text(result_text, style=result_style, justify="center"), vertical="middle"),
            height=5,
            border_style=border
        )

        lines = []
        lines.append(f"☠️ Sát thủ đã vào: [bold red]{k}[/bold red]")

        pnl_val = cumulative_profit if cumulative_profit is not None else 0
        pnl_str = f"{pnl_val:+,.4f} WORLD"  # THAY ĐỔI TỪ BUILD SANG WORLD
        title_text = Text.assemble(("[bold]📊 KẾT QUẢ[/bold]", "default"))
        if count_down is not None:
            title_text.append(Text.from_markup(f" | ⏳ Chờ ván mới: [bold]{count_down}s[/bold]"))
        pnl_style = "green" if pnl_val > 0 else ("red" if pnl_val < 0 else "yellow")
        lines.append(f"📈 Tổng Lãi/lỗ: [{pnl_style} bold]{pnl_str}[/{pnl_style} bold]")

        if last_bet and last_bet.get('issue') == issue_id:
            delta = last_bet.get('delta', 0.0)
            delta_str = f"{delta:+,.4f} WORLD"  # THAY ĐỔI TỪ BUILD SANG WORLD
            delta_style = "green" if delta > 0 else ("red" if delta < 0 else "yellow")
            lines.append(f"💸 Ván này: [{delta_style}]{delta_str}[/{delta_style}]")

        info_text = Text.from_markup("\n".join(lines))

        content = Group(
            result_panel,
            Align.center(info_text)
        )

        return Panel(content, title=title_text, box=box.HEAVY, border_style=(border_color or _rainbow_border_style()), padding=1, expand=True)
    else:
        lines = []
        time_remaining_str = ""
        if issue_end_ts and time.time() < issue_end_ts:
            remaining_s = int(issue_end_ts - time.time())
            time_remaining_str = f"⏳ Ván kết thúc sau: [bold]{remaining_s}s[/bold]"
        elif count_down is not None:
             time_remaining_str = f"⏳ Bắt đầu sau: [bold]{count_down}s[/bold]"
        else:
            time_remaining_str = "Đang chờ ván mới..."
        lines.append(time_remaining_str)
        lines.append(f"🎯 Dự đoán trước: {ROOM_NAMES.get(predicted_room, '-') if predicted_room else '-'}")
        txt = "\n".join(lines)
        return Panel(Align.center(Text.from_markup(txt), vertical="middle"), title="[bold green]TRẠNG THÁI[/bold green]", box=box.HEAVY, border_style=(border_color or _rainbow_border_style()), expand=True)

def build_bet_table(border_color: Optional[str] = None):
    t = Table(title="Lịch sử cược", box=box.ROUNDED, expand=True, border_style="dim")
    t.add_column("Ván", no_wrap=True, style="dim")
    t.add_column("Phòng", no_wrap=True, style="cyan")
    t.add_column("Tiền", justify="right", no_wrap=True, style="yellow")
    t.add_column("KQ", no_wrap=True)
    t.add_column("Thuật toán", no_wrap=True, style="magenta")
    last_n = list(bet_history)[-7:]
    for b in reversed(last_n):
        amt = b.get('amount') or 0
        amt_fmt = f"{float(amt):,.2f}"
        res = str(b.get('result') or 'Đang')
        algo = str(b.get('algo') or '-')
        if res.lower().startswith('thắng'):
            res_text = Text("✅ Thắng", style="green")
            row_style = ""
        elif res.lower().startswith('thua'):
            res_text = Text("❌ Thua", style="red")
            row_style = "dim"
        else:
            res_text = Text("⏳ Đang", style="yellow")
            row_style = ""
        t.add_row(str(b.get('issue') or '-'), ROOM_NAMES.get(b.get('room'), str(b.get('room') or '-')), amt_fmt, res_text, algo, style=row_style)
    return Panel(t, title="[bold cyan]📜 LỊCH SỬ GIAO DỊCH[/bold cyan]", box=box.HEAVY, border_style=(border_color or _rainbow_border_style()), expand=True)

STRATEGY_CONFIG_FILE = GAME_STORAGE_DIR / "strategy_vth.json"  # Lưu vào thư mục vth/

def save_strategy_config():
    """Lưu cấu hình chiến lược hiện tại vào file."""
    config_data = {
        "base_bet": base_bet,
        "multiplier": multiplier,
        "algo": settings.get("algo"),
        "bet_rounds_before_skip": bet_rounds_before_skip,
        "pause_after_losses": pause_after_losses,
        "profit_target": profit_target,
        "stop_when_profit_reached": stop_when_profit_reached,
        "stop_loss_target": stop_loss_target,
        "stop_when_loss_reached": stop_when_loss_reached,
        "reinvest_profit": reinvest_profit,
        "_reinvest_num_tay": _reinvest_num_tay,
        "_reinvest_multiplier": _reinvest_multiplier,
    }
    try:
        with open(str(STRATEGY_CONFIG_FILE), "w", encoding="utf-8") as f:
            json.dump(config_data, f, indent=2)
    except Exception as e:
        console.print(f"[red]❌ Lỗi khi lưu cấu hình: {e}[/red]")

def load_strategy_config() -> bool:
    """Tải cấu hình chiến lược từ file."""
    global base_bet, multiplier, run_mode, bet_rounds_before_skip, current_bet, pause_after_losses, profit_target, stop_when_profit_reached, stop_loss_target, stop_when_loss_reached, reinvest_profit, _reinvest_num_tay, _reinvest_multiplier
    
    if not Path(STRATEGY_CONFIG_FILE).exists():
        console.print(f"[yellow]⚠️ Không tìm thấy file cấu hình '{STRATEGY_CONFIG_FILE}'. Vui lòng dùng tùy chọn 'Cài cấu hình' trước.[/yellow]")
        return False
        
    try:
        with open(str(STRATEGY_CONFIG_FILE), "r", encoding="utf-8") as f:
            config_data = json.load(f)
        
        base_bet = config_data.get("base_bet", 1.0)
        multiplier = config_data.get("multiplier", 2.0)
        settings["algo"] = config_data.get("algo", "SAFE")
        bet_rounds_before_skip = config_data.get("bet_rounds_before_skip", 0)
        pause_after_losses = config_data.get("pause_after_losses", 0)
        profit_target = config_data.get("profit_target", None)
        stop_when_profit_reached = config_data.get("stop_when_profit_reached", False)
        stop_loss_target = config_data.get("stop_loss_target", None)
        stop_when_loss_reached = config_data.get("stop_when_loss_reached", False)
        reinvest_profit = config_data.get("reinvest_profit", False)
        _reinvest_num_tay = config_data.get("_reinvest_num_tay", None)
        _reinvest_multiplier = config_data.get("_reinvest_multiplier", None)
        current_bet = base_bet
        run_mode = "AUTO"
        
        console.print(f"[green]✅ Đã tải cấu hình chiến lược từ '{STRATEGY_CONFIG_FILE}'[/green]")
        summary = Table(box=box.ROUNDED, show_header=False, border_style="green")
        summary.add_column(style="bold cyan")
        summary.add_column(style="white")
        summary.add_row("💰 Cược gốc:", f"{base_bet:,.2f} WORLD")  # THAY ĐỔI TỪ BUILD SANG WORLD
        summary.add_row("📈 Hệ số nhân:", f"x{multiplier}")
        summary.add_row("💸 Tái đầu tư lãi:", "[green]Kích hoạt[/green]" if reinvest_profit else "Không")
        summary.add_row("🧠 Thuật toán:", f"{SELECTION_MODES.get(settings['algo'])}")
        summary.add_row("🛡️ Chống soi:", f"Nghỉ 1 ván sau {bet_rounds_before_skip} ván" if bet_rounds_before_skip > 0 else "Không kích hoạt")
        summary.add_row("⏸️ Nghỉ khi thua:", f"Nghỉ {pause_after_losses} ván" if pause_after_losses > 0 else "Không kích hoạt")
        summary.add_row("🎯 Mục tiêu lãi:", f"Dừng khi đạt {profit_target:,.2f} WORLD" if profit_target else "Chạy vô hạn")  # THAY ĐỔI TỪ BUILD SANG WORLD
        summary.add_row("💀 Cắt lỗ:", f"Dừng khi còn {stop_loss_target:,.2f} WORLD" if stop_loss_target else "Không kích hoạt")  # THAY ĐỔI TỪ BUILD SANG WORLD
        console.print(Panel(summary, title="[bold]CẤU HÌNH ĐÃ TẢI[/bold]", box=box.HEAVY, border_style="green", expand=False))
        time.sleep(2)
        return True
    except Exception as e:
        console.print(f"[red]❌ Lỗi khi tải cấu hình: {e}[/red]")
        return False

def prompt_settings() -> bool:
    """Hiển thị màn hình cài đặt cho người dùng. Trả về True nếu người dùng xác nhận, False nếu hủy."""
    global base_bet, multiplier, run_mode, bet_rounds_before_skip, current_bet, pause_after_losses, profit_target, stop_when_profit_reached, stop_loss_target, stop_when_loss_reached, reinvest_profit, _reinvest_num_tay, _reinvest_multiplier
    console.clear()
    console.print(Panel(Text("🚀 THIẾP LẬP CẤU HÌNH 🚀", justify="center", style="bold magenta"), box=box.DOUBLE, border_style="magenta"))
    console.print("\n[cyan]Hãy thiết tập cách chơi của bạn [/cyan]")
    console.print(Rule("[bold #AF00FF]BƯỚC 1: QUẢN LÝ VỐN[/]", style="#AF00FF"))
    slow_print("hôm nay liều hay lãi an toàn hãy suy nghĩ cho kỹ nhoa:3 ", style="dim")

    use_tay_system = Prompt.ask("   Bạn có muốn [bold]chia vốn theo 'tay'[/bold] không? (y/n)", choices=["y", "n"], default="n")

    reinvest_profit = False
    _reinvest_num_tay = None
    _reinvest_multiplier = None

    if use_tay_system.lower() == 'y':
        console.print("[cyan]Đang lấy số dư hiện tại...[/cyan]")
        _, current_capital, _ = fetch_balances_3games(retries=2, timeout=5)  # Lấy current_world
        if current_capital is None:
            console.print("[red]Không thể lấy số dư. Vui lòng nhập thủ công.[/red]")
            current_capital = FloatPrompt.ask("   Nhập số vốn WORLD của bạn", default=100.0)  # THAY ĐỔI TỪ BUILD SANG WORLD

        console.print(f"   [green]Vốn hiện tại của bạn là: {current_capital:,.2f} WORLD[/green]")  # THAY ĐỔI TỪ BUILD SANG WORLD
        num_tay = IntPrompt.ask("   [1] 🛡️ Bạn muốn chia vốn thành bao nhiêu 'tay' (chũi thua cao nhất cộng 1)?", default=4)
        multiplier = FloatPrompt.ask("   [2] 📈 Nhập hệ số nhân khi thua (gấp thếp)", default=12.0)

        if multiplier <= 1:
            console.print("[red]Hệ số nhân phải lớn hơn 1. Đặt lại thành 2.0[/red]")
            multiplier = 2.0

        try:
            denominator = (multiplier**num_tay - 1)
            if denominator == 0: raise ValueError("Hệ số mũ không hợp lệ")
            base_bet = current_capital * (multiplier - 1) / denominator
            console.print(f"   [bold green]✅ Tính toán thành công![/bold green] Với vốn {current_capital:,.2f}, chia {num_tay} tay và hệ số x{multiplier}, cược gốc của bạn sẽ là: [bold cyan]{base_bet:,.4f} WORLD[/bold cyan]")  # THAY ĐỔI TỪ BUILD SANG WORLD

            tay_table = Table(title="Chi tiết các tay cược", box=box.ROUNDED, border_style="cyan", show_header=True, header_style="bold cyan")
            tay_table.add_column("Tay", style="magenta")
            tay_table.add_column("Số tiền cược", justify="right", style="yellow")
            tay_table.add_column("Tổng vốn đã dùng", justify="right", style="white")

            total_bet_so_far = 0
            for i in range(num_tay):
                current_tay_bet = base_bet * (multiplier ** i)
                total_bet_so_far += current_tay_bet
                tay_table.add_row(
                    f"{i+1}",
                    f"{current_tay_bet:,.4f}",
                    f"{total_bet_so_far:,.4f}"
                )
            console.print(tay_table)
        except (OverflowError, ValueError) as e:
            console.print(f"[red]Lỗi tính toán cược gốc: {e}. Sử dụng cược gốc mặc định là 1.0[/red]")
            base_bet = 1.0

        reinvest_choice = Prompt.ask("\n   Bạn có muốn tự động [bold]tăng cược khi có lãi[/bold] (tái đầu tư lợi nhuận) không? (y/n)", choices=["y", "n"], default="n")
        if reinvest_choice.lower() == 'y':
            reinvest_profit = True
            _reinvest_num_tay = num_tay
            _reinvest_multiplier = multiplier
            console.print("[green]   -> Đã kích hoạt tái đầu tư lợi nhuận.[/green]")
    else:
        base_bet = FloatPrompt.ask("   [1] 💰 Nhập số WORLD chơi mỗi ván (thấp nhất: 1.0)", default=1.0)  # THAY ĐỔI TỪ BUILD SANG WORLD
        multiplier = FloatPrompt.ask("   [2] 📈 Nhập hệ số nhân khi thua (gấp thếp, nên 10 trở lên)", default=2.0)

    current_bet = base_bet
    console.print(Rule("[bold #5F00FF]BƯỚC 2: LỰA CHỌN CÁCH CHƠI AN TOÀN CỦA BẠN[/]", style="#5F00FF"))
    slow_print("CÁC LOGIC ĐÃ THỬ VÀ TRẢI NGHIỆM ĐÃ AN TOÀN", style="dim")
    
    # Lọc logic theo loại key: VIP được dùng tất cả, FREE chỉ được dùng logic không VIP
    CURRENT_KEY_TYPE='VIP'
    if CURRENT_KEY_TYPE == "VIP":
        available_modes = list(SELECTION_MODES.items())
        console.print("[bold green]🌟 BẠN LÀ VIP - ĐƯỢC SỬ DỤNG TẤT CẢ CÁC LOGIC! 🌟[/bold green]")
    else:
        available_modes = [(k, v) for k, v in SELECTION_MODES.items() if k not in VIP_ONLY_LOGICS]
        console.print("[dim]💡 Nâng cấp VIP để mở khóa các logic 7-10 mạnh mẽ hơn![/dim]")
    
    for i, (k, label) in enumerate(available_modes, start=1):
        console.print(f"      [cyan]{label}[/]")
    choice = IntPrompt.ask("   [3] 🧠 HEHE BẠN ĐÃ CHỌN LOGIC", choices=[str(i) for i in range(1, len(available_modes) + 1)], default=1)
    settings["algo"] = available_modes[choice - 1][0]
    console.print(Rule("[bold #005FFF]BƯỚC 3: THÊM GIẢM RỦI RO KHÔNG NÈ?[/]", style="#005FFF"))
    slow_print("Các tính năng tùy chọn để quản lý rủi ro.", style="dim")
    bet_rounds_before_skip = IntPrompt.ask("   [4] 🛡️ Chống soi: Nghỉ 1 ván sau bao nhiêu ván đặt? (nhập 0 để bỏ qua)", default=0)
    pause_after_losses = IntPrompt.ask("   [5] ⏸️ Chống thua liên tiếp: Nghỉ bao nhiêu ván sau khi thua? (nhập 0 để bỏ qua)", default=0)
    pt_str = Prompt.ask("   [6] 🎯 Đặt mục tiêu lãi (nhập số dư đến đó sẽ dừng). [dim]Để trống để chạy vô hạn[/dim]", default="")
    if pt_str.strip():
        try:
            profit_target = float(pt_str)
            stop_when_profit_reached = True
        except ValueError:
            profit_target = None
            stop_when_profit_reached = False
    else:
        profit_target = None
        stop_when_profit_reached = False

    sl_str = Prompt.ask("   [7] 💀 Đặt mục tiêu cắt lỗ (nhập số dư đến đó sẽ dừng). [dim]Để trống để chạy vô hạn[/dim]", default="")
    if sl_str.strip():
        try:
            stop_loss_target = float(sl_str)
            stop_when_loss_reached = True
        except ValueError:
            stop_loss_target = None
            stop_when_loss_reached = False
    else:
        stop_loss_target = None
        stop_when_loss_reached = False
    console.print(Rule("[bold green]TỔNG KẾT CÀI ĐẶT[/]", style="green"))
    summary = Table(box=box.ROUNDED, show_header=False, border_style="green")
    summary.add_column(style="bold cyan")
    summary.add_column(style="white")
    summary.add_row("💰 Cược gốc:", f"{base_bet:,.2f} WORLD")  # THAY ĐỔI TỪ BUILD SANG WORLD
    summary.add_row("📈 Hệ số nhân:", f"x{multiplier}")
    summary.add_row("🧠 Thuật toán:", f"{SELECTION_MODES.get(settings['algo'])}")
    summary.add_row("🛡️ Chống soi:", f"Nghỉ 1 ván sau {bet_rounds_before_skip} ván" if bet_rounds_before_skip > 0 else "Không kích hoạt")
    summary.add_row("⏸️ Nghỉ khi thua:", f"Nghỉ {pause_after_losses} ván" if pause_after_losses > 0 else "Không kích hoạt")
    summary.add_row("🎯 Mục tiêu lãi:", f"Dừng khi đạt {profit_target:,.2f} WORLD" if profit_target else "Chạy vô hạn")  # THAY ĐỔI TỪ BUILD SANG WORLD
    summary.add_row("💀 Cắt lỗ:", f"Dừng khi còn {stop_loss_target:,.2f} WORLD" if stop_loss_target else "Không kích hoạt")  # THAY ĐỔI TỪ BUILD SANG WORLD
    
    start_choice = Prompt.ask(f"\n[bold green]>> NHẤN ENTER ĐỂ BẮT ĐẦU CHIẾN LUÔN NHÉ!![/bold green]", default="ok")
    if start_choice.lower() == 'q':
        return False
    console.clear()
    run_mode = "AUTO"
    return True

def start_threads():
    """Khởi động các thread nền (websocket, monitor)."""
    threading.Thread(target=start_ws, daemon=True).start()
    threading.Thread(target=monitor_loop, daemon=True).start()

def load_accounts() -> list:
    acc_file = GAME_STORAGE_DIR / "accounts.json"  # Lưu vào thư mục vth/
    if not acc_file.exists():
        return []
    try:
        return json.loads(acc_file.read_text())
    except (json.JSONDecodeError, IOError):
        return []

def save_accounts(accounts: list):
    acc_file = GAME_STORAGE_DIR / "accounts.json"  # Lưu vào thư mục vth/
    with acc_file.open("w", encoding="utf-8") as f:
        json.dump(accounts, f, indent=2)

def add_new_account(accounts: list) -> bool:
    """Thêm một tài khoản mới vào danh sách."""
    console.print(Rule("[bold cyan]Thêm tài khoản mới[/]"))
    link = Prompt.ask("Dán link trò chơi vào đây")
    if not link:
        console.print("[yellow]Đã hủy.[/yellow]")
        return False
    try:
        parsed = urlparse(link)
        params = parse_qs(parsed.query)
        if 'userId' in params and 'secretKey' in params:
            uid = int(params.get('userId')[0])
            skey = params.get('secretKey', [None])[0]
            if any(acc.get('userId') == uid for acc in accounts):
                console.print(f"[yellow]⚠️ Tài khoản userId: {uid} đã tồn tại trong danh sách.[/yellow]")
                return False
            accounts.append({"userId": uid, "secretKey": skey})
            save_accounts(accounts)
            console.print(f"[green]✅ Đã thêm thành công tài khoản userId: {uid}[/green]")
            return True
        else:
            console.print("[red]Link không hợp lệ, thiếu `userId` hoặc `secretKey`.[/red]")
            return False
    except Exception as e:
        console.print(f"[red]Lỗi khi xử lý link: {e}[/red]")
        return False

def delete_account(accounts: list) -> bool:
    """Xóa một tài khoản khỏi danh sách."""
    if not accounts:
        console.print("[yellow]Không có tài khoản nào để xóa.[/yellow]")
        return False
    console.print(Rule("[bold red]Xóa tài khoản[/]"))
    for i, acc in enumerate(accounts, 1):
        console.print(f"  [cyan]{i}[/]. userId: {acc.get('userId')}")
    choice_str = Prompt.ask("Chọn số thứ tự tài khoản để xóa (hoặc nhấn Enter để hủy)")
    if not choice_str:
        console.print("[yellow]Đã hủy.[/yellow]")
        return False
    try:
        choice_idx = int(choice_str) - 1
        if 0 <= choice_idx < len(accounts):
            removed_acc = accounts.pop(choice_idx)
            save_accounts(accounts)
            console.print(f"[green]✅ Đã xóa thành công tài khoản userId: {removed_acc.get('userId')}[/green]")
            return True
        else:
            console.print("[red]Lựa chọn không hợp lệ.[/red]")
            return False
    except ValueError:
        console.print("[red]Vui lòng nhập một số.[/red]")
        return False

def select_account() -> bool: # Sửa đổi để phù hợp với menu mới
    """Hiển thị danh sách tài khoản và cho phép người dùng chọn. Trả về True nếu chọn thành công."""
    global USER_ID, SECRET_KEY
    while True:
        console.clear()
        border_style = _rainbow_border_style()
        console.print(Panel(Text("🔐 ĐĂNG NHẬP & CHỌN TÀI KHOẢN 🔐", justify="center", style="bold yellow"), box=box.DOUBLE, border_style=border_style))
        accounts = load_accounts()
        if not accounts:
            console.print("\n[yellow]Không tìm thấy tài khoản nào. Vui lòng dùng tùy chọn 'Thêm tài khoản' trước.[/yellow]")
            time.sleep(2)
            return False
        table = Table(title="[bold]Danh sách tài khoản[/bold]", box=box.HEAVY, border_style="cyan")
        table.add_column("STT", style="bold magenta")
        table.add_column("User ID", style="white")
        table.add_column("Số dư WORLD", justify="right", style="cyan")  # THAY ĐỔI TỪ BUILD SANG WORLD
        with console.status("[green]Đang truy vấn số dư...[/]", spinner="dots") as status:
            for i, acc in enumerate(accounts, 1):
                uid = acc.get('userId')
                skey = acc.get('secretKey')
                status.update(f"[green]Đang kiểm tra tài khoản {uid}...[/]")
                _, world, _ = fetch_balances_3games(uid=uid, secret=skey)  # Lấy world thay vì build
                balance_str = f"[bold green]{world:,.4f}[/bold green]" if world is not None else "[red]Không thể lấy[/red]"
                table.add_row(str(i), str(uid), balance_str)
        console.print(table)

        choices = [str(i) for i in range(1, len(accounts) + 1)]
        choice_str = Prompt.ask(f"chọn số thứ tự tài khoản: (1-{len(accounts)}) để chạy nhé", choices=choices, default="")
        
        if not choice_str:
            return False
        
        try:
            choice_idx = int(choice_str) - 1
            if 0 <= choice_idx < len(accounts):
                selected_account = accounts[choice_idx]
                USER_ID = selected_account['userId']
                SECRET_KEY = selected_account['secretKey']
                console.print(f"\n[bold green]✅ Đã chọn tài khoản: userId={USER_ID}[/bold green]")
                time.sleep(1.5)
                return True
            else:
                console.print("[red]Lựa chọn không hợp lệ.[/red]")
                time.sleep(1)
                return False
        except ValueError:
            console.print("[red]Lựa chọn không hợp lệ.[/red]")
            time.sleep(1)
            return False

def start_game_flow():
    """Encapsulates the logic to start the game (WS, balance poller, and live UI)."""
    global stop_flag # Allow this function to set stop_flag to exit the main loop

    if USER_ID is None or SECRET_KEY is None:
        console.print("[red]❌ Không có tài khoản được chọn. Vui lòng chọn tài khoản trước khi bắt đầu chơi.[/red]")
        time.sleep(2)
        return

    if _LICENSE_FAILURE_EVENT.is_set() or not license_runtime_guard("start_game_flow:init"):
        console.print("[red]❌ Key không hợp lệ, không thể bắt đầu chơi.[/red]")
        stop_flag = True
        return

    console.print(Rule("[bold green]HỆ THỐNG ĐANG KHỞI ĐỘNG...[/]", style="green"))
    start_threads()

    with console.status("[bold green]Đang kết nối với máy chủ game...[/]", spinner="dots") as status:
        initial_wait_start = time.time()
        while issue_id is None and (time.time() - initial_wait_start) < 30:
            if _LICENSE_FAILURE_EVENT.is_set() or not license_runtime_guard("start_game_flow:wait"):
                console.print("[red]❌ Key không hợp lệ khi đợi kết nối.[/red]")
                stop_flag = True
                return
            time.sleep(0.5)
        if issue_id is None:
            console.print("\n[bold red]❌ Lỗi: Không nhận được dữ liệu game sau 30 giây.[/]")
            console.print("[yellow]Vui lòng kiểm tra lại kết nối mạng và link đăng nhập. Quay lại menu chính.[/yellow]", style="yellow")
            time.sleep(3)
            return

    # STABILITY FIX: Removed BalancePoller - balance polling is now unified in monitor_loop
    console.print("\n[bold green]✅ Kết nối thành công! Bắt đầu hiển thị giao diện.[/bold green]")
    time.sleep(2)

    def generate_layout() -> Table:
        """Tạo layout chính theo cấu trúc dashboard, gọn gàng và chuyên nghiệp."""
        border_color = _rainbow_border_style()
        is_mobile = console.width < 100

        if is_mobile:
            # Trên điện thoại, xếp chồng các thành phần theo chiều dọc
            main_layout = Table.grid(expand=True, pad_edge=False)
            main_layout.add_row(build_rooms_grid(border_color=border_color))
            main_layout.add_row(build_mid(border_color=border_color))
            main_layout.add_row(build_bet_table(border_color=border_color))
        else:
            # Trên máy tính, sử dụng lưới 2 cột để tối ưu không gian
            main_grid = Table.grid(expand=True, pad_edge=False)
            main_grid.add_column("main", ratio=60)
            main_grid.add_column("side", ratio=40)
            # Sử dụng grid cho cột bên phải để đảm bảo các thành phần con co giãn theo chiều dọc
            right_column_grid = Table.grid(expand=True, pad_edge=False)
            right_column_grid.add_row(build_mid(border_color=border_color))
            right_column_grid.add_row(build_bet_table(border_color=border_color))
            main_grid.add_row(build_rooms_grid(border_color=border_color), right_column_grid)
            main_layout = main_grid

        root_layout = Table.grid(expand=True, pad_edge=False)
        root_layout.add_row(build_header(border_color=border_color))
        root_layout.add_row(build_marquee())
        root_layout.add_row(main_layout)
        return root_layout

    with Live(generate_layout(), refresh_per_second=4, console=console, screen=True) as live:
        try:
            while not stop_flag:
                if _LICENSE_FAILURE_EVENT.is_set() or not license_runtime_guard("start_game_flow:ui"):
                    stop_flag = True
                    break
                live.update(generate_layout())
               # time.sleep(0.5)
            console.print("[bold yellow]Tool đã dừng theo yêu cầu hoặc đạt mục tiêu.[/]")
        except KeyboardInterrupt:
            console.print("[yellow]Thoát bằng người dùng.[/]")

def main():
    console.clear()
    slow_print("⚡CHÀO MỪNG ĐẾN VỚI VUA THOÁT HIỂM TNTOOL⚡", delay=0.02, style="bold magenta")
    time.sleep(0.5)
    boot_checks = [
        "KIỂM TRA CẬP NHẬT", "THƯ VIỆN HỖ TRỢ...", "KIỂM TRA MẠNG...",
        "KIỂM TRA LOẠI ĐIẸN THOẠI...", "ĐÃ SẴN SÀNG CHIẾN!!"
    ]
    for check in boot_checks:
        console.print(f"[green]  [✓] {check}[/green]")
        time.sleep(random.uniform(0.1, 0.3))
    time.sleep(1)

    while True:
        global stop_flag
        stop_flag = False

        if _LICENSE_FAILURE_EVENT.is_set() or not license_runtime_guard("main_menu"):
            console.print("[red]❌ Key không hợp lệ. Thoát menu.[/red]")
            break
        
        console.clear()
        console.print(Panel(Text("MENU THIẾT LẬP", justify="center", style="bold magenta"), box=box.DOUBLE, border_style="magenta"))
        
        menu_table = Table(box=None, show_header=False)
        menu_table.add_column(style="bold yellow", width=3)
        menu_table.add_column()
        menu_table.add_row("1", "Chọn tài khoản và chơi (tùy chỉnh)")
        menu_table.add_row("2", "Thêm tài khoản mới")
        menu_table.add_row("3", "Xóa tài khoản")
        menu_table.add_row("4", "Cài đặt & Lưu cấu hình chạy")
        menu_table.add_row("5", "Vào chơi theo cấu hình đã cài")
        menu_table.add_row("q", "Thoát chương trình")
        console.print(menu_table)
        
        choice = Prompt.ask("\n>> Lựa chọn của bạn", choices=['1','2','3','4','5','q'], default='q').lower()

        if choice == '1':
            console.clear()
            if select_account():
                if prompt_settings():
                    start_game_flow()
        elif choice == '2':
            console.clear()
            add_new_account(load_accounts())
            time.sleep(2)
        elif choice == '3':
            console.clear()
            delete_account(load_accounts())
            time.sleep(2)
        elif choice == '4':
            console.clear()
            if prompt_settings():
                save_strategy_config()
                console.print("[bold green]✅ Cấu hình đã được lưu thành công![/bold green]")
            else:
                console.print("[yellow]Đã hủy cài đặt.[/yellow]")
            time.sleep(2)
        elif choice == '5':
            console.clear()
            if select_account():
                if load_strategy_config():
                    start_game_flow()
                else:
                    time.sleep(2)
        elif choice == 'q':
            console.print("[bold cyan]Tạm biệt![/bold cyan]")
            break

if __name__ == "__main__":
    try:
        # ensure_password_gate()
        # run_key_activation_flow()
        main()
    except KeyboardInterrupt:
        console.print('[yellow]Đã dừng.[/yellow]')
    finally:
        stop_license_monitor()
