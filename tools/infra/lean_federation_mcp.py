#!/usr/bin/env python3
"""Read-only stdio MCP adapter for federation and existing local DAG memory.

No arbitrary shell, build, database mutation, agent scheduler or Git write tools
are exposed. The index is an existing exported DAG; this server never refreshes
it or upgrades its authority. Transport: MCP 2025-11-25, newline JSON-RPC.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import subprocess
import sys
from typing import Any

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from tools.infra.lean_federation import DEFAULT_CATALOG, compare, load_catalog, module_report, snapshot

PROTOCOL = "2025-11-25"
MAX_MESSAGE = 1024 * 1024


def tool(name: str, description: str, properties: dict, required: list[str] | None = None) -> dict:
    return {"name": name, "description": description,
            "inputSchema": {"type": "object", "properties": properties,
                            "required": required or [], "additionalProperties": False},
            "annotations": {"readOnlyHint": True, "destructiveHint": False,
                            "idempotentHint": True, "openWorldHint": False}}


STRING = {"type": "string", "minLength": 1, "maxLength": 1000}
LIMIT = {"type": "integer", "minimum": 1, "maximum": 100}
TOOLS = [
    tool("workspace_inventory", "Read local version/config identity; does not execute Lean.", {}),
    tool("compare_pins", "Compare immutable catalog snapshots; matching pins are only a candidate.",
         {"left": STRING, "right": STRING}, ["left", "right"]),
    tool("module_inventory", "Read committed lean/ import inventory, not compiler declaration closure.",
         {"module": STRING}, ["module"]),
    tool("audit_trace", "Audit a capture below the configured trace root; never certifies a proof.",
         {"capture": STRING}, ["capture"]),
    tool("search_declarations", "Search the existing local declaration DAG; freshness is unchecked.",
         {"query": STRING, "limit": LIMIT}, ["query"]),
    tool("query_declaration_graph", "Read bounded import/proof-constant graph neighborhood from existing owner.",
         {"name": STRING, "depth": {"type": "integer", "minimum": 1, "maximum": 3}, "limit": LIMIT},
         ["name"]),
]


class ProtocolError(ValueError):
    def __init__(self, code: int, message: str):
        super().__init__(message)
        self.code = code


class Server:
    def __init__(self, repo: Path, catalog: Path = DEFAULT_CATALOG,
                 index_dir: Path | None = None, trace_root: Path | None = None):
        self.repo = repo.resolve()
        self.catalog = load_catalog(catalog)
        self.index_dir = (index_dir or self.repo / "artifacts/dag/index").resolve()
        self.trace_root = trace_root.resolve() if trace_root else None
        self.initialized = False
        self.ready = False

    @staticmethod
    def validate_args(name: str, args: Any) -> None:
        spec = next((t["inputSchema"] for t in TOOLS if t["name"] == name), None)
        if spec is None:
            raise ProtocolError(-32602, "Unknown tool")
        if not isinstance(args, dict) or set(args) - spec["properties"].keys():
            raise ProtocolError(-32602, "Invalid tool argument names")
        if any(key not in args for key in spec["required"]):
            raise ProtocolError(-32602, "Required tool argument missing")
        for key, value in args.items():
            field = spec["properties"][key]
            if field["type"] == "string" and (not isinstance(value, str) or not 1 <= len(value) <= 1000):
                raise ProtocolError(-32602, "Expected a bounded nonempty string")
            if field["type"] == "integer" and (type(value) is not int or
                    not field["minimum"] <= value <= field["maximum"]):
                raise ProtocolError(-32602, "Integer argument outside supported bounds")

    def call(self, name: str, args: dict) -> dict:
        if name == "workspace_inventory":
            return snapshot(self.repo)
        if name == "compare_pins":
            rows = {r["id"]: r for r in self.catalog["repositories"]}
            return compare(rows[args["left"]], rows[args["right"]])
        if name == "module_inventory":
            return module_report(self.repo, args["module"])
        if name == "audit_trace":
            if self.trace_root is None:
                raise ValueError("Configure --trace-root to enable capture access")
            capture = (self.trace_root / args["capture"]).resolve()
            if not capture.is_relative_to(self.trace_root):
                raise ValueError("Capture must stay within the configured trace root")
            from tools.infra.lean_trace_admission import audit_trace
            return audit_trace(capture, self.repo)
        required = ["decls.jsonl"] + (["edges.jsonl"] if name == "query_declaration_graph" else [])
        if not all((self.index_dir / f).is_file() for f in required):
            raise ValueError("Required local DAG files are unavailable; no refresh was attempted")
        # Reuse the maintained memory owner rather than introducing another graph.
        from tools.infra.arango_causal_memory import local_neighborhood, local_search
        if name == "search_declarations":
            result = local_search(args["query"], index_dir=self.index_dir, limit=args.get("limit", 20))
        else:
            result = local_neighborhood(args["name"], index_dir=self.index_dir,
                                        depth=args.get("depth", 1), limit=args.get("limit", 20))
        return {"result": result, "index_dir": str(self.index_dir),
                "source_freshness": "not_verified", "authority": "retrieval_only",
                "proof_authority": "none"}

    def handle(self, request: Any) -> dict | None:
        incoming_id = request.get("id") if isinstance(request, dict) else None
        identity = incoming_id if type(incoming_id) in (str, int) else None
        try:
            if (not isinstance(request, dict) or request.get("jsonrpc") != "2.0" or
                    not isinstance(request.get("method"), str)):
                raise ProtocolError(-32600, "Invalid JSON-RPC request")
            if "id" in request and (type(incoming_id) not in (str, int)):
                raise ProtocolError(-32600, "Request id must be a string or integer")
            method, params = request["method"], request.get("params", {})
            if not isinstance(params, dict):
                raise ProtocolError(-32602, "params must be an object")
            if "id" not in request:
                if method == "notifications/initialized" and self.initialized:
                    self.ready = True
                return None
            if method == "initialize":
                if self.initialized:
                    raise ProtocolError(-32600, "Session already initialized")
                if not isinstance(params.get("protocolVersion"), str):
                    raise ProtocolError(-32602, "protocolVersion is required")
                self.initialized = True
                result = {"protocolVersion": PROTOCOL, "capabilities": {"tools": {"listChanged": False}},
                          "serverInfo": {"name": "infogeometry-federation", "version": "0.1.0"},
                          "instructions": "All outputs are inventory or retrieval evidence. No proof promotion."}
            elif method == "ping":
                result = {}
            elif not self.ready:
                raise ProtocolError(-32002, "Initialize the MCP session first")
            elif method == "tools/list":
                if params.get("cursor"):
                    raise ProtocolError(-32602, "No pagination cursor is supported")
                result = {"tools": TOOLS}
            elif method == "tools/call":
                name, arguments = params.get("name"), params.get("arguments", {})
                self.validate_args(name, arguments)
                try:
                    value = self.call(name, arguments)
                    result = {"content": [{"type": "text", "text": json.dumps(value, ensure_ascii=False)}],
                              "structuredContent": value, "isError": False}
                except (ValueError, KeyError, TypeError, OSError, ImportError, AttributeError,
                        RuntimeError, RecursionError, subprocess.TimeoutExpired) as exc:
                    result = {"content": [{"type": "text", "text": str(exc)}], "isError": True}
            else:
                raise ProtocolError(-32601, "Method not found")
            return {"jsonrpc": "2.0", "id": identity, "result": result}
        except ProtocolError as exc:
            if isinstance(request, dict) and "id" not in request and request.get("jsonrpc") == "2.0":
                return None
            return {"jsonrpc": "2.0", "id": identity,
                    "error": {"code": exc.code, "message": str(exc)}}


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=ROOT)
    parser.add_argument("--catalog", type=Path, default=DEFAULT_CATALOG)
    parser.add_argument("--index-dir", type=Path)
    parser.add_argument("--trace-root", type=Path)
    args = parser.parse_args()
    try:
        server = Server(args.repo, args.catalog, args.index_dir, args.trace_root)
    except (ValueError, KeyError, TypeError, OSError) as exc:
        print(str(exc), file=sys.stderr)
        return 2
    while raw := sys.stdin.buffer.readline(MAX_MESSAGE + 1):
        if len(raw) > MAX_MESSAGE:
            print(json.dumps({"jsonrpc": "2.0", "id": None,
                              "error": {"code": -32600, "message": "Message exceeds 1 MiB"}}), flush=True)
            return 2
        try:
            response = server.handle(json.loads(raw))
        except (json.JSONDecodeError, UnicodeDecodeError, RecursionError):
            response = {"jsonrpc": "2.0", "id": None,
                        "error": {"code": -32700, "message": "Invalid JSON"}}
        if response is not None:
            print(json.dumps(response, ensure_ascii=False), flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
