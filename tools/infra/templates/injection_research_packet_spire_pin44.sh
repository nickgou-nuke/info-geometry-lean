#!/usr/bin/env bash
set -euo pipefail

# Spire Pin(4,4) research packet cycle template.
# Usage:
#   PACKET_ID=EXT-... TOPIC="..." RAW_TEXT_FILE=/path/raw.txt bash tools/infra/templates/injection_research_packet_spire_pin44.sh
#
# Optional env vars:
#   PACKET_ID           explicit packet id (default: auto)
#   TOPIC               research topic
#   TITLE               packet title
#   RAW_TEXT_FILE       path to intake text file (default: none)
#   MAX_CHARS           chunk size (default: 650)
#   MAX_SEGMENTS        max chunk count for first pass (default: 3)
#   GEMINI_BIN          gemini binary (default: gemini)
#   GEMINI_SLEEP_SEC    pacing delay between Gemini calls (default: 2.0)
#   LANE                initial lane (default: raw)

TOPIC="${TOPIC:-Pin(4,4) spin connection and spectral spinor transport}"
TITLE="${TITLE:-Spire Pin(4,4) creative->verification cycle}"
MAX_CHARS="${MAX_CHARS:-650}"
MAX_SEGMENTS="${MAX_SEGMENTS:-3}"
GEMINI_BIN="${GEMINI_BIN:-gemini}"
GEMINI_SLEEP_SEC="${GEMINI_SLEEP_SEC:-2.0}"
LANE="${LANE:-raw}"

RAW_TEXT=""
if [[ -n "${RAW_TEXT_FILE:-}" && -f "${RAW_TEXT_FILE}" ]]; then
  RAW_TEXT="$(cat "${RAW_TEXT_FILE}")"
fi

CREATE_ARGS=(
  python3 tools/infra/injection_research_packet.py
  --topic "$TOPIC"
  --title "$TITLE"
  --workflow-mode gemini-hermes-codex
  --creative-provider gemini_cli
  --verification-provider hermes
  --coding-provider codex
  --question "How does Pin(4,4) orient/reflect transport in doubled-real lanes?"
  --question "Which claims are direct observations vs inferred spectral-spinor hypotheses?"
  --source-note "Creative Spin (P_D) hypothesis packet"
  --source-note "Hermes Contradiction Check (Q_0) required before translation"
  --lane "$LANE"
)

if [[ -n "${PACKET_ID:-}" ]]; then
  CREATE_ARGS+=(--id "$PACKET_ID")
fi

if [[ -n "$RAW_TEXT" ]]; then
  CREATE_ARGS+=(--raw-text "$RAW_TEXT")
fi

PACKET_PATH="$("${CREATE_ARGS[@]}")"
PACKET_ID_REAL="$(basename "$PACKET_PATH" .json)"

echo "[spire-template] packet: $PACKET_ID_REAL"

python3 tools/infra/injection_chunk_ideate.py "$PACKET_ID_REAL" \
  --max-chars "$MAX_CHARS" \
  --max-segments "$MAX_SEGMENTS" \
  --set-workflow-mode gemini-hermes-codex \
  --note "stageA: Creative Spin (P_D) chunking"

python3 tools/infra/injection_capture_gemini_cli.py "$PACKET_ID_REAL" \
  --gemini-bin "$GEMINI_BIN" \
  --input-mode stdin \
  --max-segments "$MAX_SEGMENTS" \
  --sleep-sec "$GEMINI_SLEEP_SEC" \
  --mark-creative-complete \
  --note "stageA: Creative Spin (P_D) capture"

cat <<MSG
[spire-template] Stage A complete for packet: $PACKET_ID_REAL
Next (Hermes Stage B contradiction check, Q_0):
  python3 tools/infra/injection_enrich_segment.py $PACKET_ID_REAL --segment-id S1 \\
    --enriched-context "Hermes contradiction check notes" \\
    --evidence-url "https://..." --evidence-summary "..." \\
    --mark-verification-complete --note "stageB: Contradiction Check (Q_0)"
MSG
