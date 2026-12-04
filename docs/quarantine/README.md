# Quarantine dequarantine log

Generated: `2026-12-04T05:21:34+00:00`
Mode: `applied`

## Scope

This pass covers the Hermes skill document lanes:

```text
quarantine/hermes_skills/evolved/
quarantine/hermes_skills/archive/
quarantine/hermes_skills/generated/
```

It does not touch `hermes_memory`, `proof_seeker`, or `oracle_prompt_gepa`.
Those are caches, prompt archives, or already-tracked research packets, not
skill documents. The `agent_message_reviews` lane was handled separately; see
[`docs/agent_message_reviews/`](../agent_message_reviews/README.md).

## Result

- Files inventoried: **167,097**
- Unique documents: **15**
- Duplicate files: **167,082**
- Duplicate bytes: **717,390,555**

One representative per content hash is preserved under
`docs/quarantine/representatives/`. Representatives are archival evidence;
they are not active skills. Active skills remain under `skills/`.

## Decisions

| Decision | Meaning |
|---|---|
| `superseded` | The checked-in skill contains every heading in this variant. |
| `candidate-merge` | The variant has headings absent from the checked-in skill. |
| `merged` | A unique section was merged into the checked-in skill before dedupe. |
| `pending-classification` | No canonical skill; keep for review. |
| `transcript` | Pasted agent-session transcript; not a skill. |
| `empty` | Zero-byte artifact; preserved only for provenance. |

## Inventory

| Family | Files | SHA-256 | Decision | Canonical |
|---|---:|---|---|---|
| `audit-proof` | 9 | `1db85fe698b3` | merged | `skills/audit-proof/SKILL.md` |
| `closure-debt-proof` | 8 | `2793dae21d5c` | superseded | `skills/closure-debt-proof/SKILL.md` |
| `lean-proof` | 4 | `28ae1e0cd1e4` | superseded | `skills/lean-proof/SKILL.md` |
| `socratic-hypotheses` | 1 | `3fbf294b83c2` | pending-classification | — |
| `socratic-hypotheses` | 1 | `4880d08025d7` | pending-classification | — |
| `closure-debt-proof` | 166,994 | `6fc3a143c3be` | superseded | `skills/closure-debt-proof/SKILL.md` |
| `closure-debt-proof` | 28 | `8cdfbb6482a4` | superseded | `skills/closure-debt-proof/SKILL.md` |
| `closure-debt-proof` | 30 | `92aefbc970d7` | superseded | `skills/closure-debt-proof/SKILL.md` |
| `audit-proof` | 5 | `a71d34d6c316` | superseded | `skills/audit-proof/SKILL.md` |
| `categorical-infrastructure-projection` | 2 | `af330dc6fab5` | superseded | `skills/categorical-infrastructure-projection/SKILL.md` |
| `lean-proof` | 2 | `b5e1cb68bbd3` | transcript | `skills/lean-proof/SKILL.md` |
| `audit-proof` | 1 | `b980683ba91b` | superseded | `skills/audit-proof/SKILL.md` |
| `audit-proof` | 5 | `c751e4a9bc0e` | superseded | `skills/audit-proof/SKILL.md` |
| `closure-debt-proof` | 5 | `e3b0c44298fc` | empty | `skills/closure-debt-proof/SKILL.md` |
| `lean-proof` | 2 | `f665f348b903` | superseded | `skills/lean-proof/SKILL.md` |

`1db85fe698b3` contributed its `Evolution Pipeline` section to
`skills/audit-proof/SKILL.md` before the duplicate removal.

## Follow-up artifacts

| Artifact | SHA-256 | Decision |
|---|---|---|
| `docs/agent_message_reviews/20260607T053037Z_message_review.md` | `f084c7955000` | moved to review-only docs |
| `docs/agent_message_reviews/20260808T172052Z_message_review.md` | `08108403a4f7` | moved to review-only docs |

## Regeneration

```bash
python3 tools/infra/quarantine_dedupe.py --dry-run
python3 tools/infra/quarantine_dedupe.py --apply
```

`--apply` copies representatives first, verifies their hashes, writes this
manifest and README, then removes only the reviewed markdown duplicates.

## Retention

`tools/infra/evolution_worker.py` now skips byte-identical snapshots and
keeps a bounded history per skill (`INFOGEOMETRY_EVOLVED_HISTORY_LIMIT`,
default `20`). This prevents the quarantine from regrowing.
