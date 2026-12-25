# Prerequisites Check — Formal Math / Lean 4 (LEMMA)

**Verdict:** `MISSING`

## Summary

All `leap-tools` binaries, GNU `timeout`, and the local Lean verifier/search backend are installed and operational. However, the `Formal Math / Lean 4 (LEMMA)` (`teamwork_lean`) route requires explicit per-run inputs (`folder`, `problem`, `root`), and the current request does not supply valid `folder` or `root` inputs for a LEMMA run.

No software or packages were installed or modified.

## Missing Items (User Inputs Required)

1. **`root` (plain theorem name)**
   - **Check output:** `missing: root: the theorem needs a plain name ([A-Za-z_][A-Za-z0-9_]*); ask the user to rename it`
   - **Cause:** No single theorem name matching `[A-Za-z_][A-Za-z0-9_]*` was specified for the LEMMA run. The request names multiple declarations across `/home/goutev/.gemini/antigravity-cli/brain/426aef52-2294-4a4b-8b4c-18157d4c6037/scratch/ColorSuperconductingChiralGluonBall_user_draft.txt` for integration into `InfoGeometry`.
   - **Action needed:** Specify a single plain theorem name (`[A-Za-z_][A-Za-z0-9_]*`) declared in a standalone `.lean` problem file (if using the LEMMA route).

2. **`folder` (dedicated LEMMA run folder)**
   - **Check output:** `missing: folder: /home/goutev/repos/info-geometry-lean-v4.36.0 holds a run of another problem or theorem, or of an edited file; name a new or empty folder`
   - **Cause:** `/home/goutev/repos/info-geometry-lean-v4.36.0` is an existing repository checkout rather than a new/empty LEMMA run folder (or a matching earlier LEMMA run folder with `problem.orig.lean` and `root_id.txt`).
   - **Action needed:** Provide a new or empty writable folder path dedicated to the LEMMA run (separate from the problem file's folder and repository files).

*(Note: `/home/goutev/.gemini/antigravity-cli/brain/426aef52-2294-4a4b-8b4c-18157d4c6037/scratch/ColorSuperconductingChiralGluonBall_user_draft.txt` is readable, though it is currently a `.txt` draft wrapped in `<USER_REQUEST>`/`<ADDITIONAL_METADATA>` tags rather than a standalone `.lean` problem file.)*

## Environment & Service Probe Results (All Operational)

- **Commands & `timeout`:** `leap`, `state_manager_bin`, `lean_verifier_tool_bin`, `lean_search_tool_bin`, and GNU `timeout` all found on `PATH`.
- **Pinned `leap-tools` check:** Verified commit `f81ebec994884aba7dd78f903e403e3716b3787c` (`https://github.com/billkunghappy/LEAP-CLI`, `subdirectory=packaging/leap-tools`); no conflicting `leap-cli` distribution (`False`).
- **`timeout 900s leap doctor`:** Exit code `0`. Local Lean (`leanprover/lean4:v4.34.0`) at `/home/goutev/.leap/leap_lean` via `/home/goutev/.elan/bin/lake` passed verifier probe (`axioms ['propext', 'Classical.choice', 'Quot.sound']`); `mathlib search` reported `[warn]` (`leansearch.net` down, Loogle used).
- **`lean_verifier_tool_bin` smoke test:** Exit code `0`, `is_valid: true`, `is_infra_failure: false`, `backend: "local"`.
- **`lean_search_tool_bin` smoke test:** Exit code `0`, `success: true` (via Loogle fallback; `leansearch` returned HTTP 500).
