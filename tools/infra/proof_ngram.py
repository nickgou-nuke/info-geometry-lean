#!/usr/bin/env python3
"""Offline next-tactic head counts for Lean. Suggestions always require Lean replay.

Benchmark adjacent source lines at a fixed Git revision. Optional Pantograph
data supplies separate, exact pre-state matches from a training-only export.
"""
from __future__ import annotations

import argparse
import json
import re
import subprocess
import tarfile
from collections import Counter, defaultdict, deque
from collections.abc import Iterable, Iterator, Mapping
from hashlib import sha256
from pathlib import Path

History = tuple[str, ...]
Table = Mapping[History, Mapping[str, int]]
Window = tuple[History, str, bytes, str]
SCHEMA = "tactic-heads.v1"
HEADS = frozenset("""
    intro intros rintro constructor exact apply refine cases rcases induction
    have obtain specialize revert generalize subst use exists left right exfalso
    contradiction assumption trivial rfl decide funext ext congr congr_arg
    simp simp_all simpa dsimp simp_rw rw rwa rw_mod_cast nth_rw nth_rewrite
    unfold change convert suffices push_neg push_cast norm_cast exact_mod_cast
    norm_num ring ring_nf field_simp linarith nlinarith linear_combination
    omega positivity aesop grind tauto abel noncomm_ring gcongr split split_ifs
    by_cases by_contra contrapose classical filter_upwards clear rename_i
    calc erw casesm fin_cases apply_fun
""".split())
LINE = re.compile(r"^( +)([A-Za-z_]+)(?:\s|$)")
MARK = re.compile(r'/-|-/|--|"')


def examples(source: str) -> Iterator[tuple[History, str, bytes]]:
    """Lexical triples only. The digest of full lines is for overlap diagnostics."""
    depth = 0
    indent = None
    window = deque(maxlen=3)
    for raw in source.splitlines():
        marked = bool(depth)
        for match in MARK.finditer(raw):
            marked = True
            symbol = match.group()
            if depth:
                depth += int(symbol == "/-") - int(symbol == "-/")
            elif symbol == "/-":
                depth = 1
            else:
                break
        line = LINE.match(raw)
        if (marked or not line or line[2] not in HEADS
                or any(token in raw for token in (";", "·", "=>", " := by", " | "))):
            window.clear()
            continue
        if indent != line[1]:
            window.clear()
            indent = line[1]
        window.append((line[2], " ".join(raw.split())))
        if len(window) == 3:
            a, b, c = window
            digest = sha256("\n".join(row[1] for row in window).encode()).digest()
            yield (a[0], b[0]), c[0], digest


def sources(repo: Path, commit: str) -> Iterator[tuple[str, str]]:
    """Stream the committed tree without extracting it or reading working edits."""
    cmd = ["git", "-C", str(repo), "archive", "--format=tar", commit, "lean/InfoGeometry"]
    with subprocess.Popen(cmd, stdout=subprocess.PIPE) as proc:
        with tarfile.open(fileobj=proc.stdout, mode="r|") as archive:
            for item in archive:
                if item.isfile() and item.name.endswith(".lean"):
                    with archive.extractfile(item) as stream:
                        yield item.name, stream.read().decode("utf-8")
        proc.stdout.read()  # drain tar padding before waiting for Git
        if proc.wait():
            raise ValueError("Git archive failed")


def heldout(path: str, topic: bool) -> bool:
    relative = path.removeprefix("lean/InfoGeometry/")
    group = (relative.split("/")[0] if "/" in relative else "(root)") if topic else path
    return int.from_bytes(sha256(group.encode()).digest(), "big") % 5 == 0


def ranked(freq: Mapping[str, int]) -> list[str]:
    return sorted(freq, key=lambda head: (-freq[head], head))


def ranking(table: Table, history: History) -> list[str]:
    """Use the last two heads, then shorter suffixes, with no repeated suggestions."""
    tail = history[-2:]
    return list(dict.fromkeys(
        h for i in range(len(tail) + 1) for h in ranked(table.get(tail[i:], {}))
    ))


def score(rows: list[Window], table: Table) -> dict:
    if not rows:
        return {"n": 0}
    result = {"n": len(rows), "files": len({row[3] for row in rows})}
    for length, title in enumerate(("global", "one_previous", "two_previous")):
        totals = Counter()
        cache = {}
        for history, label, _, _ in rows:
            key = history[2 - length:]
            if key not in cache:
                cache[key] = ranking(table, key)
            totals["seen_context"] += key in table
            totals["in_context_support"] += label in table.get(key, {})
            for k in (1, 3, 5):
                totals[f"top_{k}"] += label in cache[key][:k]
        result[title] = {
            name: {"hits": n, "pct": round(100 * n / len(rows), 3)} for name, n in totals.items()
        }
    return result


def benchmark(files: Iterable[tuple[str, str]], commit: str, topic: bool = False) -> tuple[dict, dict]:
    """Fit on training files only. All three rankers predict the same third positions."""
    counts = defaultdict(Counter)
    file_counts, contributing = Counter(), Counter()
    train_digests = set()
    test = []
    for path, source in files:
        split = "test" if heldout(path, topic) else "train"
        file_counts[split] += 1
        found = False
        for history, label, digest in examples(source):
            found = True
            if split == "test":
                test.append((history, label, digest, path))
            else:
                train_digests.add(digest)
                for i in range(3):
                    counts[history[i:]][label] += 1
        contributing[split] += found
    if not counts:
        raise ValueError("No eligible training triples under lean/InfoGeometry")
    meta = {"commit": commit, "split": "topic" if topic else "file"}
    index = {
        **meta, "schema": SCHEMA,
        "entries": [{"history": key, "counts": v} for key, v in sorted(counts.items())],
    }
    widths = {}
    for length in range(3):
        sizes = [len(v) for key, v in counts.items() if len(key) == length]
        widths[str(length)] = {
            "keys": len(sizes), "distinct_labels_max": max(sizes),
            "keys_over_3_labels": sum(n > 3 for n in sizes),
        }
    pairs = sorted((key for key in counts if len(key) == 2), key=lambda h: (-counts[h].total(), h))
    report = {
        **meta, "vocabulary_size": len(HEADS), "files": file_counts, "files_with_windows": contributing,
        "train_windows": counts[()].total(), "train_support": widths,
        "examples_from_train": [
            {"history": h, "count": counts[h].total(),
             "top5": [[a, counts[h][a]] for a in ranked(counts[h])[:5]]}
            for h in pairs[:12]
        ],
        "heldout": score(test, counts),
        "heldout_without_exact_train_triples": score([r for r in test if r[2] not in train_digests], counts),
        "heldout_next_differs_from_previous": score([r for r in test if r[0][-1] != r[1]], counts),
    }
    return report, index


def canonical(goals: list) -> str:
    if not isinstance(goals, list) or not goals:
        raise ValueError("Expected a nonempty pre-state goals array")
    return json.dumps(goals, sort_keys=True, allow_nan=False, separators=(",", ":"))


def first_word(text: str) -> str:
    if not isinstance(text, str) or not text.strip():
        raise ValueError("Expected a nonempty tactic string")
    return text.split()[0]


def trace_counts(rows: list, env: str, build: str, goals: list, history: History) -> Counter:
    """Match a training export on context only. Never dispatch retrieved text."""
    if not isinstance(rows, list) or not env or not build or len(history) != 2:
        raise ValueError("Need a trace array, both fingerprints and two prior heads")
    before = canonical(goals)
    seen = {}
    labels = Counter()
    for row in rows:
        src, meta = row["input"], row["provenance"]
        if meta["environmentFingerprint"] != env or meta["buildFingerprint"] != build:
            continue
        if canonical(src["goalsBefore"]) != before:
            continue
        prior = src["history"]
        if not isinstance(prior, list) or len(prior) != 2:
            raise ValueError("Expected two previous tactic requests")
        if tuple(map(first_word, prior)) != history:
            continue
        edges = meta["edgeKeys"]
        session = meta["sessionId"]
        if (not isinstance(session, str) or not session.strip()
                or not isinstance(edges, list) or len(edges) != 3
                or not all(isinstance(e, str) and e.strip() for e in edges)
                or len(set(edges)) != 3):
            raise ValueError("Expected three distinct transition keys and a session ID")
        identity = (session, tuple(edges))
        head = first_word(row["label"])
        if identity in seen:
            if seen[identity] != row["label"]:
                raise ValueError("Conflicting labels for the same transition triple")
            continue
        seen[identity] = row["label"]
        labels[head] += 1
    return labels


def load_table(path: Path) -> tuple[str, Table]:
    index = json.loads(path.read_text(encoding="utf-8"))
    if index["schema"] != SCHEMA:
        raise ValueError("Unknown index format")
    return index["commit"], {tuple(row["history"]): row["counts"] for row in index["entries"]}


def suggest(args: argparse.Namespace) -> dict:
    if args.k < 1:
        raise ValueError("k must be positive")
    commit, table = load_table(args.index)
    history = tuple(args.history[-2:])
    fields = (args.traces, args.goals, args.environment, args.build)
    traces = Counter()
    if any(v is not None for v in fields):
        if not all(fields):
            raise ValueError("Provide --traces, --goals, --environment and --build together")
        traces = trace_counts(
            json.loads(args.traces.read_text(encoding="utf-8")), args.environment, args.build,
            json.loads(args.goals.read_text(encoding="utf-8")), history,
        )
    direct = table.get(history, {})
    return {
        "source_commit": commit, "query": history, "source_window_count": sum(direct.values()),
        "distinct_source_labels": len(direct), "source_ranking_with_backoff": ranking(table, history)[:args.k],
        "direct_source_counts": [[h, direct[h]] for h in ranked(direct)[:args.k]],
        "observed_trace_heads": [[h, traces[h]] for h in ranked(traces)[:args.k]],
        "requires_lean_replay": True,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    bench = commands.add_parser("benchmark", help="Measure source-level recall")
    bench.add_argument("--repo", type=Path, default=Path.cwd())
    bench.add_argument("--rev", default="HEAD")
    bench.add_argument("--topic", action="store_true", help="Hold out whole first-level directories")
    bench.add_argument("--index", type=Path, help="Write the training-only table")
    query = commands.add_parser("suggest", help="Rank candidate heads without executing them")
    query.add_argument("--index", type=Path, required=True)
    query.add_argument("history", nargs="*", help="Previous tactic heads, oldest first")
    query.add_argument("-k", type=int, default=5)
    query.add_argument("--traces", type=Path, help="Training-only JSON array from ArangoDB")
    query.add_argument("--goals", type=Path, help="Current pre-state goals in a JSON array")
    query.add_argument("--environment")
    query.add_argument("--build")
    args = parser.parse_args(argv)
    try:
        if args.command == "benchmark":
            commit = subprocess.check_output([
                "git", "-C", str(args.repo), "rev-parse", "--verify", "--end-of-options", args.rev + "^{commit}"
            ], text=True).strip()
            result, index = benchmark(sources(args.repo, commit), commit, args.topic)
            if args.index:
                data = json.dumps(index, sort_keys=True, separators=(",", ":"))
                args.index.write_text(data + "\n", encoding="utf-8")
        else:
            result = suggest(args)
    except (OSError, ValueError, TypeError, KeyError, subprocess.CalledProcessError, tarfile.TarError) as err:
        parser.error(str(err))
    print(json.dumps(result, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
