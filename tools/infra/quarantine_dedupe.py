#!/usr/bin/env python3
"""Deduplicate the Hermes skill quarantine and preserve unique representatives.

The evolution worker historically wrote a timestamped snapshot on every run,
including runs whose output was byte-identical to the previous snapshot. The
result is a quarantine tree with hundreds of thousands of duplicate files.

This tool is deliberately conservative:

* it groups markdown files by content hash across all skill lanes;
* it copies one representative per unique hash into ``docs/quarantine/``;
* it records every hash and deletion count in a manifest;
* it only removes markdown files inside the selected quarantine roots;
* it leaves caches, JSON state, prompts, and research packets untouched.

Usage:
    python3 tools/infra/quarantine_dedupe.py --dry-run
    python3 tools/infra/quarantine_dedupe.py --apply
"""
from __future__ import annotations

import argparse
import hashlib
import json
import re
import shutil
import tarfile
from collections import defaultdict
from datetime import datetime, timezone
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
QUARANTINE = ROOT / "quarantine" / "hermes_skills"
OUTPUT = ROOT / "docs" / "quarantine"
REPRESENTATIVES = OUTPUT / "representatives"
MANIFEST = OUTPUT / "manifest.json"
README = OUTPUT / "README.md"
BACKUP_DIR = Path.home() / ".trash-auto"

# Lanes that contain skill documents. Caches, prompts, reviews, and memory
# packets are intentionally outside this pass.
LANES = ("evolved", "archive", "generated")
LANE_PRIORITY = {lane: index for index, lane in enumerate(LANES)}

CANONICAL = {
    "closure-debt-proof": ROOT / "skills" / "closure-debt-proof" / "SKILL.md",
    "lean-proof": ROOT / "skills" / "lean-proof" / "SKILL.md",
    "audit-proof": ROOT / "skills" / "audit-proof" / "SKILL.md",
    "categorical-infrastructure-projection": (
        ROOT / "skills" / "categorical-infrastructure-projection" / "SKILL.md"
    ),
}


def sha256(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        for chunk in iter(lambda: handle.read(1 << 20), b""):
            digest.update(chunk)
    return digest.hexdigest()


def headings(text: str) -> set[str]:
    return set(re.findall(r"^#{1,3} (.+)$", text, re.MULTILINE))


def family_root(relative: Path) -> str:
    parts = relative.parts
    if parts and parts[0] == "generated":
        return "socratic-hypotheses"
    return parts[1] if len(parts) > 1 else parts[0]


def safe_name(value: str) -> str:
    value = re.sub(r"[^A-Za-z0-9._-]+", "_", value)
    return value[:96] or "document"


def choose_representative(paths: list[Path]) -> Path:
    nonempty = [path for path in paths if path.stat().st_size > 0]
    candidates = nonempty or paths
    return max(candidates, key=lambda path: path.stat().st_mtime)


def collect() -> list[dict]:
    groups: dict[str, list[Path]] = defaultdict(list)
    for lane in LANES:
        lane_root = QUARANTINE / lane
        if not lane_root.is_dir():
            continue
        for path in lane_root.rglob("*.md"):
            if path.is_file():
                groups[sha256(path)].append(path)

    records: list[dict] = []
    for digest, paths in sorted(groups.items()):
        lanes = sorted(
            {path.relative_to(QUARANTINE).parts[0] for path in paths},
            key=lambda lane: LANE_PRIORITY.get(lane, 99),
        )
        families = sorted({family_root(path.relative_to(QUARANTINE)) for path in paths})
        primary_lane = lanes[0]
        primary_family = next(
            (family for family in CANONICAL if family in families), families[0]
        )
        representative = choose_representative(paths)
        text = representative.read_text(encoding="utf-8", errors="replace")
        canonical = CANONICAL.get(primary_family)
        canonical_headings = (
            headings(canonical.read_text(encoding="utf-8", errors="replace"))
            if canonical and canonical.is_file()
            else set()
        )
        unique = sorted(headings(text) - canonical_headings)
        if representative.stat().st_size == 0:
            decision = "empty"
        elif "hermes --resume" in text or "Resume this session with" in text:
            decision = "transcript"
        elif canonical is None:
            decision = "pending-classification"
        elif unique:
            decision = "candidate-merge"
        else:
            decision = "superseded"

        relative_name = Path(primary_lane) / primary_family / (
            f"{digest[:12]}_{safe_name(representative.name)}"
        )
        records.append({
            "lanes": lanes,
            "families": families,
            "family": primary_family,
            "sha256": digest,
            "count": len(paths),
            "bytes_each": representative.stat().st_size,
            "duplicate_bytes": representative.stat().st_size * max(0, len(paths) - 1),
            "representative_source": str(representative.relative_to(ROOT)),
            "representative_archive": str((REPRESENTATIVES / relative_name).relative_to(ROOT)),
            "canonical": str(canonical.relative_to(ROOT)) if canonical else None,
            "decision": decision,
            "unique_headings": unique,
            "sample_paths": [str(path.relative_to(ROOT)) for path in paths[:3]],
        })
    return records


def summarize(records: list[dict]) -> dict:
    return {
        "schema": "info_geometry.dequarantine_manifest.v1",
        "generated_at": datetime.now(timezone.utc).isoformat(timespec="seconds"),
        "source_root": "quarantine/hermes_skills",
        "lanes": list(LANES),
        "totals": {
            "files": sum(record["count"] for record in records),
            "unique_documents": len(records),
            "duplicate_files": sum(max(0, record["count"] - 1) for record in records),
            "duplicate_bytes": sum(record["duplicate_bytes"] for record in records),
        },
        "items": records,
    }


def write_readme(manifest: dict, applied: bool) -> None:
    totals = manifest["totals"]
    lines = [
        "# Quarantine dequarantine log",
        "",
        f"Generated: `{manifest['generated_at']}`",
        f"Mode: `{'applied' if applied else 'dry-run'}`",
        "",
        "## Scope",
        "",
        "This pass covers the Hermes skill document lanes:",
        "",
        "```text",
        "quarantine/hermes_skills/evolved/",
        "quarantine/hermes_skills/archive/",
        "quarantine/hermes_skills/generated/",
        "```",
        "",
        "It does not touch `hermes_memory`, `proof_seeker`, `oracle_prompt_gepa`, or",
        "`agent_message_reviews`. Those are caches, prompt archives, reviews, or",
        "already-tracked research packets, not skill documents.",
        "",
        "## Result",
        "",
        f"- Files inventoried: **{totals['files']:,}**",
        f"- Unique documents: **{totals['unique_documents']}**",
        f"- Duplicate files: **{totals['duplicate_files']:,}**",
        f"- Duplicate bytes: **{totals['duplicate_bytes']:,}**",
        "",
        "One representative per content hash is preserved under",
        "`docs/quarantine/representatives/`. Representatives are archival evidence;",
        "they are not active skills. Active skills remain under `skills/`.",
        "",
        "## Decisions",
        "",
        "| Decision | Meaning |",
        "|---|---|",
        "| `superseded` | The checked-in skill contains every heading in this variant. |",
        "| `candidate-merge` | The variant has headings absent from the checked-in skill. |",
        "| `pending-classification` | No canonical skill; keep for review. |",
        "| `transcript` | Pasted agent-session transcript; not a skill. |",
        "| `empty` | Zero-byte artifact; preserved only for provenance. |",
        "",
        "## Inventory",
        "",
        "| Family | Files | SHA-256 | Decision | Canonical |",
        "|---|---:|---|---|---|",
    ]
    for item in manifest["items"]:
        canonical = f"`{item['canonical']}`" if item["canonical"] else "—"
        lines.append(
            f"| `{item['family']}` | {item['count']:,} | "
            f"`{item['sha256'][:12]}` | {item['decision']} | {canonical} |"
        )
    lines += [
        "",
        "## Regeneration",
        "",
        "```bash",
        "python3 tools/infra/quarantine_dedupe.py --dry-run",
        "python3 tools/infra/quarantine_dedupe.py --apply",
        "```",
        "",
        "`--apply` copies representatives first, verifies their hashes, writes this",
        "manifest and README, then removes only the reviewed markdown duplicates.",
        "",
        "## Retention",
        "",
        "`tools/infra/evolution_worker.py` now skips byte-identical snapshots and",
        "keeps a bounded history per skill (`INFOGEOMETRY_EVOLVED_HISTORY_LIMIT`,",
        "default `20`). This prevents the quarantine from regrowing.",
        "",
    ]
    README.write_text("\n".join(lines), encoding="utf-8")


def backup(records: list[dict], manifest: dict) -> Path:
    BACKUP_DIR.mkdir(parents=True, exist_ok=True)
    stamp = datetime.now().strftime("%Y%m%dT%H%M%S")
    target = BACKUP_DIR / f"info-geometry-quarantine-representatives-{stamp}.tar.gz"
    with tarfile.open(target, "w:gz") as archive:
        for record in records:
            path = ROOT / record["representative_archive"]
            archive.add(path, arcname=record["representative_archive"])
        payload = json.dumps(manifest, indent=2).encode("utf-8")
        info = tarfile.TarInfo("docs/quarantine/manifest.json")
        info.size = len(payload)
        import io
        archive.addfile(info, io.BytesIO(payload))
    return target


def apply(records: list[dict], manifest: dict) -> None:
    REPRESENTATIVES.mkdir(parents=True, exist_ok=True)

    copied: list[Path] = []
    for record in records:
        source = ROOT / record["representative_source"]
        target = ROOT / record["representative_archive"]
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(source, target)
        if sha256(target) != record["sha256"]:
            raise RuntimeError(f"representative hash mismatch: {target}")
        copied.append(target)

    if len(copied) != len(records):
        raise RuntimeError("representative count does not match unique groups")

    MANIFEST.parent.mkdir(parents=True, exist_ok=True)
    MANIFEST.write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
    write_readme(manifest, applied=True)
    backup_path = backup(records, manifest)

    removed = 0
    for lane in LANES:
        lane_root = (QUARANTINE / lane).resolve()
        if not lane_root.is_dir():
            continue
        for path in lane_root.rglob("*.md"):
            resolved = path.resolve()
            if not resolved.is_relative_to(lane_root):
                raise RuntimeError(f"refusing to remove path outside lane: {resolved}")
            path.unlink()
            removed += 1

    remaining = sum(1 for lane in LANES for _ in (QUARANTINE / lane).rglob("*.md"))
    if remaining:
        raise RuntimeError(f"markdown files remain after cleanup: {remaining}")

    print(f"preserved {len(copied)} unique representatives")
    print(f"removed {removed:,} markdown files")
    print(f"manifest {MANIFEST.relative_to(ROOT)}")
    print(f"backup {backup_path}")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--dry-run", action="store_true", help="inventory only (default)")
    mode.add_argument("--apply", action="store_true", help="copy representatives and remove duplicates")
    args = parser.parse_args()

    records = collect()
    if not records:
        print("no quarantine markdown found; nothing to do")
        return 0

    manifest = summarize(records)
    totals = manifest["totals"]
    print(
        f"inventoried {totals['files']:,} files -> {totals['unique_documents']} unique documents "
        f"({totals['duplicate_files']:,} duplicates, {totals['duplicate_bytes']:,} duplicate bytes)"
    )
    for item in manifest["items"]:
        print(
            f"  {item['family']}: {item['count']:,} files, {item['bytes_each']} B, "
            f"{item['decision']}, {item['sha256'][:12]} [{','.join(item['lanes'])}]"
        )

    if args.apply:
        apply(records, manifest)
    else:
        OUTPUT.mkdir(parents=True, exist_ok=True)
        MANIFEST.write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
        write_readme(manifest, applied=False)
        print(f"dry-run wrote {MANIFEST.relative_to(ROOT)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
