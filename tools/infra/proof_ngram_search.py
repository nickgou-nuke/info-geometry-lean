"""Replay a fixed microbenchmark on Pantograph, then certify with Lean.

Only a fixed, reviewed set of tactics may execute. Index keys affect their
order only. No source snippets, retrieved labels or database text are run.
"""
from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import tempfile
from collections import Counter
from contextlib import contextmanager
from pathlib import Path

from tools.build_lock import BuildLock, DEFAULT_BUILD_LOCK_PATH
from tools.infra.proof_ngram import load_index
from tools.infra.proof_ngram_balance import BUDGETS, POLICIES, fit
from tools.infra.proof_ngram_pantograph import profile
from tools.infra.run_locked_lean import resolve_cached_lean_env

IMPORTS = (
    "Mathlib.Analysis.SpecialFunctions.Log.Basic",
    "Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic",
    "Mathlib.Tactic.Linarith", "Mathlib.Tactic.Ring", "Mathlib.Tactic.Positivity",
    "Mathlib.Tactic.NormNum", "Mathlib.Tactic.Tauto", "Mathlib.Tactic.Abel",
)
# Each tuple has a statement, a prefix and a reference next step for the
# support diagnostic. The reference is never used to rank or instantiate.
# First four goals reconstruct prefixes from the file holdout (see the note).
SOURCE = (
    ("∀ θ : ℝ, Real.cos (θ/2) * Real.cos (θ/2) - Real.sin (θ/2) * Real.sin (θ/2) = Real.cos θ",
     ("intro θ", "have h := Real.cos_add (θ / 2) (θ / 2)",
      "have ht : θ / 2 + θ / 2 = θ := add_halves θ"), "rw [ht] at h"),
    ("∀ θ : ℝ, Real.sin (θ/2) * Real.cos (θ/2) + Real.cos (θ/2) * Real.sin (θ/2) = Real.sin θ",
     ("intro θ", "have h := Real.sin_add (θ / 2) (θ / 2)",
      "have ht : θ / 2 + θ / 2 = θ := add_halves θ"), "rw [ht] at h"),
    ("∀ a b : ℝ, 0 ≤ a ^ 2 + b ^ 2",
     ("intro a b", "have ha : 0 ≤ a ^ 2 := sq_nonneg a", "have hb : 0 ≤ b ^ 2 := sq_nonneg b"),
     "exact add_nonneg ha hb"),
    ("∀ x : ℝ, 0 < x → 1 - x⁻¹ ≤ Real.log x",
     ("intro x hx", "have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)",
      "rw [Real.log_inv] at h"), "linarith"),
)
CONTROL = (
    ("∀ n : ℕ, n ≤ n + 2",
     ("intro n", "have ha := Nat.le_succ n", "have hb := Nat.le_succ (n + 1)"), "omega"),
    ("∀ p q : Prop, p ∧ q → q ∧ p",
     ("intro p q h", "have ha := h.1", "have hb := h.2"), "constructor"),
    ("∀ x y : ℤ, x + y = y + x",
     ("intro x y", "have ha := add_zero x", "have hb := add_zero y"), "ring"),
    ("∀ p : Prop, p → (p ↔ True)",
     ("intro p h", "have ha := h", "have hb := ha"), "simp [h]"),
    ("∀ p q : Prop, p → q → p", ("intro p q hp", "intro hq"), "exact hp"),
    ("∀ p q : Prop, p → q → q", ("intro p q hp", "intro hq"), "exact hq"),
    ("∀ a b : ℕ, a + b = b + a", ("intro a", "intro b"), "omega"),
    ("∀ a b : ℤ, (a + b)^2 = a^2 + 2*a*b + b^2", ("intro a", "intro b"), "ring"),
    ("∀ a b : ℝ, 0 ≤ a^2 + b^2 + 1", ("intro a", "intro b"), "positivity"),
    ("∀ n : ℕ, n ≤ 4 → 2*n ≤ 8", ("intro n", "intro h"), "omega"),
    ("∀ n : ℕ, n = 0 → n + 1 = 1", ("intro n", "intro h"), "rw [h]"),
    ("∀ p q : Prop, p → q → p ∧ q", ("intro p q hp", "intro hq"), "constructor"),
    ("∀ n : ℕ, n + 0 + 1 = 1 + n", ("intro n", "rw [Nat.add_zero]"), "omega"),
    ("∀ n : ℕ, 0 + n + 2 = 2 + n", ("intro n", "rw [Nat.zero_add]"), "omega"),
    ("∀ a b : ℕ, 0 + a + (b + 0) = b + a",
     ("intro a b", "rw [Nat.zero_add]", "rw [Nat.add_zero]"), "omega"),
    ("∀ a b : ℤ, a + b + 0 = b + (a + 0)",
     ("intro a b", "rw [add_zero]", "rw [add_zero]"), "ring"),
    ("∀ a b : ℕ, a ≤ b → a < b + 1",
     ("intro a b h", "have ha := Nat.lt_succ_of_le h"), "exact ha"),
    ("∀ n : ℕ, n ≤ n + 3",
     ("intro n", "have ha := Nat.le_succ n"), "omega"),
    ("∀ p q : Prop, p ∧ q → p", ("intro p q", "rintro ⟨hp, hq⟩"), "exact hp"),
    ("∀ p q : Prop, p ∧ q → q ∨ p", ("intro p q", "rintro ⟨hp, hq⟩"), "tauto"),
)
BARE = frozenset("""
    intro constructor contradiction assumption trivial rfl left right exfalso
    simp simp_all dsimp norm_num ring ring_nf linarith nlinarith omega positivity
    tauto abel congr
""".split())
# A fixed continuation for checking open steps. A continuation never earns
# one-step closure credit, even if it solves the whole theorem.
FINISH = ("all_goals first | assumption | rfl | (simp_all <;> done) | (omega <;> done) "
          "| (ring1 <;> done) | (tauto <;> done) | (linarith <;> done) "
          "| (positivity <;> done) | (nlinarith <;> done)")


def templates(goals: list) -> dict[str, str]:
    """Give each allowed head at most one concrete candidate from the pre-state."""
    actions = {h: h for h in BARE}
    # Match Mathlib's alternatives without editor-only TryThis suggestions.
    # The Pantograph command stream has no corresponding editor source range.
    actions.update(ring="first | ring1 | ring_nf", abel="first | abel1 | abel_nf")
    for var in reversed(goals[0]["vars"]):
        name = var["userName"]
        if var.get("isInaccessible") or not re.fullmatch(r"h[\w']*", name):
            continue
        actions.setdefault("exact", f"exact {name}")
        actions.setdefault("apply", f"apply {name}")
        ty = var.get("type", var.get("type?")) or {}
        if ty.get("sexp", ty.get("sexp?", "")).startswith(("((:c Eq) ", "((:c Iff) ")):
            actions.setdefault("rw", f"rw [{name}]")
    return actions


def success(reply: dict) -> bool:
    return (isinstance(reply.get("goals"), list) and type(reply.get("nextStateId")) is int
            and not reply.get("error") and not reply.get("parseError")
            and reply.get("hasSorry") is False and reply.get("hasUnsafe") is False
            and not any(m["severity"] == "error" for m in reply.get("messages", [])))


def shape(goals: list) -> list:
    """Compare visible sequents, disregarding fresh internal goal/variable IDs."""
    def pp(expr):
        return (expr or {}).get("pp")
    return [(pp(g["target"]), [(v["userName"], pp(v.get("type")), pp(v.get("value")))
                               for v in g["vars"]]) for g in goals]


@contextmanager
def pantograph(root: Path, lean_env: dict):
    env = dict(lean_env)
    env["LEAN_PATH"] = str(root / ".lake/build/lib/lean") + os.pathsep + env["LEAN_PATH"]
    command = ["lean", "--run", str(root / "Main.lean"), *IMPORTS]
    with tempfile.TemporaryFile(mode="w+", encoding="utf-8") as errors, subprocess.Popen(
            command, env=env, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
            stderr=errors, text=True, encoding="utf-8") as proc:
        def request(cmd, **kwargs):
            print(cmd, json.dumps(kwargs, ensure_ascii=False), file=proc.stdin, flush=True)
            response = json.loads(proc.stdout.readline())
            if response.get("error"):
                raise RuntimeError(f"{cmd}: {response}")
            return response
        try:
            line = proc.stdout.readline().strip()
            if line != "ready.":
                raise RuntimeError(f"Pantograph startup failed: {line}")
            request("options.set", printExprAST=True)
            yield request
        finally:
            proc.stdin.close()
            proc.wait()
        errors.seek(0)
        diagnostics = errors.read()
        if proc.returncode or "PANIC" in diagnostics:
            raise RuntimeError(f"Pantograph exit {proc.returncode}: {diagnostics[:1000]}")


def replay(request, model, tasks):
    proofs, records, rows = [], [], []
    for i, (expr, prefix, reference) in enumerate(tasks):
        state = request("goal.start", expr=expr)["stateId"]
        for step in prefix:
            out = request("goal.tactic", stateId=state, tactic=step)
            if not success(out) or not out["goals"]:
                raise ValueError(f"Bad prefix at {i}, {step}: {out}")
            state = out["nextStateId"]
        goals = out["goals"]
        history = tuple(s.split()[0] for s in prefix[-2:])
        actions = templates(goals)
        orders = {p: [actions[h] for h in model.rank(history, p) if h in actions][:max(BUDGETS)]
                  for p in POLICIES}
        tested = {}
        for tactic in sorted(set().union(*orders.values())):
            answer = request("goal.tactic", stateId=state, tactic=tactic)
            if not success(answer) or shape(goals) == shape(answer["goals"]):
                tested[tactic] = "rejected"
                continue
            closed = not answer["goals"]
            script = [*prefix, tactic]
            if not closed:
                end = request("goal.tactic", stateId=answer["nextStateId"], tactic=FINISH)
                if not success(end) or end["goals"]:
                    tested[tactic] = "open"
                    continue
                script.append(FINISH)
            tested[tactic] = "closed" if closed else "completed"
            proofs.append((expr, script))
        ref = request("goal.tactic", stateId=state, tactic=reference)
        if not success(ref):
            raise ValueError(f"Bad reference at {i}: {ref}")
        rows.append({"input": {"history": list(prefix[-2:]), "goalsBefore": goals},
                     "label": reference, "provenance": {
                         "sessionId": "fixtures", "edgeKeys": [f"{i}.{j}" for j in range(3)],
                         "environmentFingerprint": "local", "buildFingerprint": "microbenchmark"}})
        records.append((history in model.empirical, orders, tested))
    return proofs, records, profile(rows)


def check_audit(output: str, count: int) -> None:
    allowed = {"propext", "Quot.sound", "Classical.choice"}
    checked = set()
    for name, axioms in re.findall(
            r"'(ngramReplay\d+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
            output):
        if any(a.strip() not in allowed for a in axioms.split(",") if a.strip()):
            raise ValueError(f"Unexpected axioms for {name}: {axioms}")
        checked.add(name)
    if not count or checked != {f"ngramReplay{i}" for i in range(count)}:
        raise ValueError(f"Incomplete kernel audit: {len(checked)}/{count}")


def certify(proofs, env: dict) -> None:
    lines = [f"import {module}" for module in IMPORTS]
    for i, (expr, script) in enumerate(proofs):
        name = f"ngramReplay{i}"
        lines.append(f"theorem {name} : {expr} := by")
        lines.extend("  " + tactic for tactic in script)
        lines.append(f"#print axioms {name}")
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "Replay.lean"
        path.write_text("\n".join(lines) + "\n", encoding="utf-8")
        proc = subprocess.run(["lean", str(path)], text=True, env=env,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if proc.returncode or "PANIC" in proc.stdout:
            raise RuntimeError(proc.stdout)
        check_audit(proc.stdout, len(proofs))


def metrics(records: list) -> dict:
    """Every policy gets k independent first steps from each original state."""
    result = {"states": len(records), "seen_histories": sum(row[0] for row in records)}
    for policy in POLICIES:
        result[policy] = {}
        for k in BUDGETS:
            counts = Counter()
            solved = 0
            for _, orders, tested in records:
                if len(orders[policy]) < k:
                    raise ValueError("Not enough concrete candidates for an equal budget")
                outcomes = [tested[tactic] for tactic in orders[policy][:k]]
                counts.update(outcomes)
                solved += "closed" in outcomes
            result[policy][k] = {
                "attempts": counts.total(), "progress": counts.total() - counts["rejected"],
                "verified": counts["completed"] + counts["closed"],
                "closed": counts["closed"], "states_closed": solved,
            }
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--index", type=Path, required=True)
    parser.add_argument("--pantograph", type=Path, required=True)
    args = parser.parse_args()
    commit, split, table = load_index(args.index)
    if split != "file" or commit != "e2aa23c786c63c8992e8936346ed5f7782e4e164":
        parser.error("Use the reference file split")
    model = fit(table)
    with BuildLock(DEFAULT_BUILD_LOCK_PATH, "proof-ngram-search"):
        cached = resolve_cached_lean_env(Path(__file__).resolve().parents[2])
        if not cached:
            raise RuntimeError("Could not resolve the pinned Lake environment")
        env = {**os.environ, **{k: cached[k] for k in ("PATH", "LEAN_PATH", "LD_LIBRARY_PATH")}}
        with pantograph(args.pantograph.resolve(), env) as request:
            proofs, records, support = replay(request, model, SOURCE + CONTROL)
        certify(proofs, env)
    print(json.dumps({"source_commit": commit, "kernel_checked": len(proofs),
                      "support": support, "overall": metrics(records),
                      "source": metrics(records[:len(SOURCE)]),
                      "controls": metrics(records[len(SOURCE):])}, indent=2))


if __name__ == "__main__":
    main()
