#!/usr/bin/env python3
"""Deterministically assemble a token-budgeted, provenance-bound Hive context.

This tool is local/offline by default: it selects supplied packet/source items,
records why each was included or excluded, and writes a context artifact plus a
navigation-only ContextAssemblyPacket. It does not query or write ArangoDB and
never stores raw prompts or provider credentials.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import re
import sys
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

from tools.infra.hive_packet_validate import SCHEMA_BY_KIND, build_store, validate_packet

ROOT = Path(__file__).resolve().parents[2]
SCHEMA_ID = "info_geometry.hive.context_assembly.v1"
POLICY_VERSION = "context-budget-priority-v1"
TOKEN_ESTIMATOR = "utf8-bytes-div-4-ceil-v1"
AUTHORITY_RANK = {
    "promoted": 7,
    "audit_checked": 6,
    "build_checked": 5,
    "lean_checked": 4,
    "execution_intent": 3,
    "proposal": 2,
    "semantic": 1,
    "navigation": 0,
}
ROLE_RANK = {
    "ground_truth_contract": 7,
    "owner_source": 6,
    "lean_diagnostic": 5,
    "pantograph_evidence": 4,
    "semantic_retrieval": 2,
    "graph_candidate": 1,
    "other": 0,
}
PINNED_ROLES = {"ground_truth_contract", "owner_source", "lean_diagnostic"}
ROLES = set(ROLE_RANK)
AUTHORITIES = set(AUTHORITY_RANK)
HEX64 = re.compile(r"^[0-9a-f]{64}$")


def sha256_text(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def canonical_json(value: Any) -> str:
    return json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=False)


def estimate_tokens(text: str) -> int:
    """Conservative, explicitly heuristic estimate; not a provider tokenizer."""
    return math.ceil(len(text.encode("utf-8")) / 4)


def _validate_bindings(bindings: Any) -> dict[str, Any]:
    if not isinstance(bindings, dict):
        raise ValueError("source_bindings must be an object")
    required = ("source_snapshot_sha256", "environment_fingerprint")
    for field in required:
        value = bindings.get(field)
        if not isinstance(value, str) or not HEX64.fullmatch(value):
            raise ValueError(f"source_bindings.{field} must be a lowercase SHA-256 digest")
    for field in ("ground_truth_contract_sha256",):
        value = bindings.get(field)
        if value is not None and (not isinstance(value, str) or not HEX64.fullmatch(value)):
            raise ValueError(f"source_bindings.{field} must be a lowercase SHA-256 digest")
    build_fingerprint = bindings.get("build_fingerprint")
    if build_fingerprint is not None and (not isinstance(build_fingerprint, str) or not build_fingerprint.strip()):
        raise ValueError("source_bindings.build_fingerprint must be a non-empty string")
    return {key: value for key, value in bindings.items() if value is not None}


def _validate_item(raw: Any, index: int) -> dict[str, Any]:
    if not isinstance(raw, dict):
        raise ValueError(f"items[{index}] must be an object")
    ref = raw.get("ref")
    content = raw.get("content")
    role = raw.get("role")
    authority = raw.get("authority")
    if not isinstance(ref, str) or not ref.strip():
        raise ValueError(f"items[{index}].ref must be non-empty")
    if not isinstance(content, str):
        raise ValueError(f"items[{index}].content must be a string")
    if role not in ROLES:
        raise ValueError(f"items[{index}].role must be one of {sorted(ROLES)}")
    if authority not in AUTHORITIES:
        raise ValueError(f"items[{index}].authority must be one of {sorted(AUTHORITIES)}")
    priority = raw.get("priority", 0.0)
    if isinstance(priority, bool) or not isinstance(priority, (int, float)) or not 0 <= priority <= 1:
        raise ValueError(f"items[{index}].priority must be a number in [0, 1]")
    return {
        "ref": ref.strip(),
        "content": content,
        "role": role,
        "authority": authority,
        "required": bool(raw.get("required", False)) or role in PINNED_ROLES,
        "priority": float(priority),
        "estimated_tokens": estimate_tokens(content),
        "content_sha256": sha256_text(content),
    }


def select_context(items: list[dict[str, Any]], budget_tokens: int) -> tuple[list[dict[str, Any]], list[dict[str, Any]], str, int]:
    """Select whole items deterministically; required items are never truncated."""
    if isinstance(budget_tokens, bool) or not isinstance(budget_tokens, int) or budget_tokens < 1:
        raise ValueError("context budget must be a positive integer")
    refs = [item["ref"] for item in items]
    if len(refs) != len(set(refs)):
        raise ValueError("context item refs must be unique")

    required = sorted(
        (item for item in items if item["required"]),
        key=lambda item: (-ROLE_RANK[item["role"]], item["ref"]),
    )
    required_cost = sum(item["estimated_tokens"] for item in required)
    if required_cost > budget_tokens:
        raise ValueError(
            f"required context needs {required_cost} estimated tokens, exceeding budget {budget_tokens}"
        )

    optional = sorted(
        (item for item in items if not item["required"]),
        key=lambda item: (
            -ROLE_RANK[item["role"]],
            -AUTHORITY_RANK[item["authority"]],
            -item["priority"],
            item["estimated_tokens"],
            item["ref"],
        ),
    )
    selected = list(required)
    excluded: list[dict[str, Any]] = []
    remaining = budget_tokens - required_cost
    for item in optional:
        if item["estimated_tokens"] <= remaining:
            selected.append(item)
            remaining -= item["estimated_tokens"]
        else:
            excluded.append(item)

    selected_refs = {item["ref"] for item in selected}
    included_records = [
        {
            "ref": item["ref"], "role": item["role"], "authority": item["authority"],
            "estimated_tokens": item["estimated_tokens"], "content_sha256": item["content_sha256"],
            "selection_reason": "required source/contract/diagnostic" if item["required"]
                else f"ranked role={item['role']} authority={item['authority']} priority={item['priority']:.3f}",
        }
        for item in selected
    ]
    excluded_records = [
        {
            "ref": item["ref"], "role": item["role"], "authority": item["authority"],
            "estimated_tokens": item["estimated_tokens"], "content_sha256": item["content_sha256"],
            "exclusion_reason": "does_not_fit_remaining_budget",
        }
        for item in excluded
    ]
    block_texts = [f"[context-ref: {item['ref']} | role: {item['role']} | authority: {item['authority']}]\n{item['content']}"
                   for item in selected]
    assembled = "\n\n".join(block_texts)
    return included_records, excluded_records, assembled, sum(item["estimated_tokens"] for item in selected)


def build_context_assembly_packet(payload: dict[str, Any]) -> tuple[dict[str, Any], str]:
    if not isinstance(payload, dict):
        raise ValueError("input must be a JSON object")
    budget = payload.get("context_budget_tokens")
    bindings = _validate_bindings(payload.get("source_bindings"))
    provider_id = payload.get("provider_id")
    model_id = payload.get("model_id")
    prompt_hash = payload.get("prompt_template_sha256")
    if not isinstance(provider_id, str) or not provider_id.strip():
        raise ValueError("provider_id must be a non-empty redacted identifier")
    if not isinstance(model_id, str) or not model_id.strip():
        raise ValueError("model_id must be a non-empty redacted identifier")
    if not isinstance(prompt_hash, str) or not HEX64.fullmatch(prompt_hash):
        raise ValueError("prompt_template_sha256 must be a lowercase SHA-256 digest")
    raw_items = payload.get("items")
    if not isinstance(raw_items, list):
        raise ValueError("items must be an array")
    items = [_validate_item(item, index) for index, item in enumerate(raw_items)]
    included, excluded, assembled, estimate = select_context(items, budget)
    if estimate > budget:
        raise AssertionError("context selector exceeded its budget")

    now = datetime.now(timezone.utc).replace(microsecond=0).isoformat().replace("+00:00", "Z")
    packet: dict[str, Any] = {
        "schema": SCHEMA_ID,
        "kind": "ContextAssemblyPacket",
        "status": "assembled",
        "lineage_id": str(payload.get("lineage_id", "")).strip(),
        "revision": int(payload.get("revision", 1)),
        "origin_run_id": str(payload.get("origin_run_id", "")).strip(),
        "created_at": now,
        "updated_at": now,
        "authority": "navigation",
        "promotion_allowed": False,
        "packet_version": "1.0.0",
        "selection_policy_version": POLICY_VERSION,
        "context_budget_tokens": budget,
        "estimated_input_tokens": estimate,
        "token_estimator": TOKEN_ESTIMATOR,
        "included_items": included,
        "excluded_items": excluded,
        "assembled_context_sha256": sha256_text(assembled),
        "source_bindings": bindings,
        "provider_id": provider_id.strip(),
        "model_id": model_id.strip(),
        "prompt_template_sha256": prompt_hash,
        "actual_input_tokens": payload.get("actual_input_tokens"),
        "actual_output_tokens": payload.get("actual_output_tokens"),
        "usage_observation_ref": payload.get("usage_observation_ref"),
        "created_by_agent": str(payload.get("created_by_agent", "context_assembler")),
        "agent_role": str(payload.get("agent_role", "context_builder")),
        "backend": provider_id.strip(),
        "source_hashes": ["sha256:" + bindings["source_snapshot_sha256"]],
    }
    if not packet["lineage_id"] or not packet["origin_run_id"]:
        raise ValueError("lineage_id and origin_run_id are required")
    for field in ("actual_input_tokens", "actual_output_tokens"):
        value = packet[field]
        if value is not None and (isinstance(value, bool) or not isinstance(value, int) or value < 0):
            raise ValueError(f"{field} must be a non-negative integer or null")
    usage_ref = packet["usage_observation_ref"]
    if usage_ref is not None and not isinstance(usage_ref, str):
        raise ValueError("usage_observation_ref must be a string or null")
    hash_material = {key: value for key, value in packet.items() if key not in {"id", "packet_hash", "created_at", "updated_at"}}
    digest = hashlib.sha256(canonical_json(hash_material).encode("utf-8")).hexdigest()
    packet["id"] = "context_assembly_" + digest[:24]
    packet["packet_hash"] = "sha256:" + digest

    schema_path = SCHEMA_BY_KIND["ContextAssemblyPacket"]
    errors = validate_packet(packet, schema_path, build_store())
    if errors:
        raise ValueError("ContextAssemblyPacket schema validation failed: " + "; ".join(errors))
    return packet, assembled


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input", required=True, type=Path, help="JSON input manifest; never a raw provider prompt")
    parser.add_argument("--packet-out", required=True, type=Path)
    parser.add_argument("--context-out", required=True, type=Path)
    args = parser.parse_args()
    try:
        payload = json.loads(args.input.read_text(encoding="utf-8"))
        packet, assembled = build_context_assembly_packet(payload)
        args.packet_out.parent.mkdir(parents=True, exist_ok=True)
        args.context_out.parent.mkdir(parents=True, exist_ok=True)
        args.packet_out.write_text(json.dumps(packet, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
        args.context_out.write_text(assembled, encoding="utf-8")
    except (OSError, json.JSONDecodeError, ValueError, KeyError) as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 2
    print(json.dumps({"packet_id": packet["id"], "included": len(packet["included_items"]),
                      "excluded": len(packet["excluded_items"]), "estimated_input_tokens": packet["estimated_input_tokens"],
                      "budget_tokens": packet["context_budget_tokens"], "actual_input_tokens": packet["actual_input_tokens"]},
                     sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
