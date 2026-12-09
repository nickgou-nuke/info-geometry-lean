# Alpöge-41 intake: net-source audit and compilation addendum

> **Role.** This is an independent verification-and-compilation pass over the
> intake frozen at
> [`docs/intake/2026-12-09-alpoge-41-cross-repository-assessment-original.md`](intake/2026-12-09-alpoge-41-cross-repository-assessment-original.md).
> It **complements, and does not replace or amend**, the concurrently staged
> source-contract document
> [`docs/ALPOGE_RECURRENCE_AND_REPRESENTATION_EPISTEMIC_COMPILATION.md`](ALPOGE_RECURRENCE_AND_REPRESENTATION_EPISTEMIC_COMPILATION.md)
> (git status `A`, authored by a parallel worker during the same session; that
> document remains the canonical contract for the recurrence, Drazin-periodicity,
> and subgroup-defect targets it covers). This addendum supplies what that
> document explicitly deferred — "The archive's exact file contents and the
> stated `sorry` status have not been independently audited in this task" —
> plus corrections, an extended ledger, and working-tree observations.
>
> **Governing policies:** [`skills/epistemic-compilation/SKILL.md`](../skills/epistemic-compilation/SKILL.md),
> [`docs/EPISTEMIC_COMPILER_FIELD_PROTOCOL.md`](EPISTEMIC_COMPILER_FIELD_PROTOCOL.md), `AGENTS.md`.

## 0. Disposition and verification scope

```text
Disposition: source-level compilation. No Lean file was changed by this pass;
             no kernel check or Lake build was run in this session.
Lean proposition proved: none (documentation artifact only).
Kernel/build command and result: none run. A locked Lake build for the
             PrimeCircleSieve modules (run_locked_lake_build.py, PID 1930990,
             started ~16:40 local) held the shared build lock throughout.
Assumptions and axiom footprint: none added; no new declarations.
Verification basis: (1) current checkout 0bdc89e8da1de335b7317001c46e99bd18cfff25
             (2026-12-09 15:50:46 +0200); e2aa23c786c... (the intake's reference
             commit) IS an ancestor of HEAD, and `git diff --stat e2aa23c HEAD`
             over the twelve cited lean files is EMPTY — every citation in the
             intake resolves byte-identically in the current checkout;
             (2) pinned Mathlib d13f23b723b... at .lake/packages/mathlib
             (toolchain leanprover/lean4:v4.34.1, matching AGENTS.md);
             (3) net sources fetched at pinned refs (Section 2).
Interpretations not established: all physical/geometric interpretations, the
             archive's truth, and every analytic continuation obligation.
Remaining debt: Sections 6–8 below.
```

Consequences of this scope: **no `[kernel_verified]` label is claimed by this
pass.** Existing theorems are labeled `owner-backed` (statement and proof body
read at the cited file/line; their compilation history belongs to the commits
that introduced them, not to this session). Candidates are hand-checked
mathematics at source level, not proof artifacts.

## 1. Intake provenance

1. The intake is a third-party generated assessment pasted by the user on
   2026-12-09; its cited URLs carry `utm_source=chatgpt.com` tracking
   parameters. It is treated as intake, not authority: every load-bearing
   claim below was re-verified against primary sources (checkout, pinned
   Mathlib, fetched net pages). The frozen verbatim copy lives at
   `docs/intake/2026-12-09-alpoge-41-cross-repository-assessment-original.md`
   and is deliberately left **untracked**: `.gitignore` excludes `docs/**`
   subdirectories (line 30) and re-includes only `.md` files directly under
   `docs/`, so new files under `docs/intake/` are ignored; the 123 tracked
   files there predate or were forced past that rule, and this pass does not
   force-add against it.
2. The intake's own closing caveat is accurate and is preserved: it was a
   source-level assessment, no files were changed, no fresh Lean build was run,
   and its proposed extensions are formalization targets.
3. Verification outcome summary: **all repository-side citations in the intake
   are accurate** (Section 3); **all net-side citations are accurate**
   (Section 2); two intake proposals are **already owned or being concurrently
   implemented** (Section 4); one proposed Mathlib dependency **does not exist
   in the pinned Mathlib** (Section 5.3).

## 2. Net-source audit (the earlier document's deferred item)

### 2.1 Waterloo status page

Fetched `https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/`
(132,511 bytes HTML; page header: "Draft 0.5, 7 December 2026"). Verified
verbatim facts:

- "In December 2026 L. Alpöge released an archive, `statements_only.tar.gz`, of
  **forty-one files** in the Lean language. Each file states one theorem and
  leaves the proof out." Total: 41 files, 7,424 lines of Lean 4.
- Every file "builds up a proposition, always called `Statement`, and closes
  with the line `theorem statement : Statement := sorry`."
- "The archive contains statements only: in every file the proof is replaced by
  Lean's placeholder `sorry`. **Nothing on this page is evidence that the
  statements are true.**"
- The notes' authors state: "We have not compiled the files, so we have not
  checked that they are accepted by Lean," and that the descriptions "were
  written by Claude (Anthropic) from the Lean files", audited three times by
  Codex and Gemini. The notes are themselves LLM-generated and not
  compile-audited — a second unverified layer on top of the archive.
- The archive announcement (as reported by the page) lists claimed results
  "heavily using Claude", with proofs "released later" and the archive
  containing "some garbage"; item 6 ("absolute shtuki") has no file.
- `SkolemProblem` is item 40 and `SkolemPositivity` item 41 of the page's
  at-a-glance list (anchor fragments `SkolemProblem">40`,
  `SkolemPositivity">41`).

**Verdict:** the intake's claim "the 41 headline statements end with `sorry`"
and "the Waterloo page explicitly describes that status" are both confirmed.

### 2.2 Pinned mirror (HarleyCoops/Math-To-Manim @ `67c3b4e3299...`)

- GitHub contents API at the pinned ref lists **exactly 41 `.lean` files** in
  `explorations/alpoge-statements/statements/` — independent confirmation of
  the count.
- Nine files fetched and read in full: `SkolemProblem`, `SkolemPositivity`,
  `ArtinHolomorphy`, `DedekindConjecture`, `ZilberPinkConjecture`,
  `ExtendedRiemannHypothesis`, `EffectiveRoth`, `EffectiveSubspace`,
  `ErdosSzemeredi`.
- Each carries a 6-line Math-To-Manim header: source bundle URL, retrieval date
  2026-12-07, `UNLICENSED: no license was granted; all rights remain with the
  author`, "Statement only (ends in sorry), UNVERIFIED; the author says some
  files are garbage", an `Original file sha256`, and "Header added by
  Math-To-Manim; body unchanged."
- **Body-hash verification:** for all nine files, the sha256 of the body
  (everything after the 6-line header) equals the recorded original hash:

  | File | Original sha256 (body match confirmed) |
  |---|---|
  | SkolemProblem.lean | `5f819c7d08826e7ef3391ecaaf0547d56b1f05c4b093e170213f497bba86a19b` |
  | SkolemPositivity.lean | `f161819761171e2896a388ac30e9165dc46c8e72fcbc70c5ffc856c143c32fe7` |
  | ArtinHolomorphy.lean | `0f3662f92a496ac5a3160d0ab792dd4fe074c522c1ee615af0efd84c99349e84` |
  | DedekindConjecture.lean | `80db17aecf9496427e1672ecf6c01e87902702bce0fa041bde4010b33d59dfd4` |
  | ZilberPinkConjecture.lean | `5f195ecbe9696f46b7e5f3d3a29296116d61c6ecaa4e0591ff724a464e274749` |
  | ExtendedRiemannHypothesis.lean | `babfb014ca22748a77c0146d93eb6f8bcc41b66f978052f0078a31bb8d8c477f` |
  | EffectiveRoth.lean | `c7f5da17aac794d893f722db38bf2534de79d57581eecdd2e53d6f3cf576f548` |
  | EffectiveSubspace.lean | `6d271723b79148490511871b0ed17a80e140cb0d3eb852500be2bca2546fc6a7` |
  | ErdosSzemeredi.lean | `2d5088decf56c641885be63a178bd882cf7690d654696a39921437ce50d12384` |

  (Method: `tail -n +7 <file> | sha256sum`; the header's hash string carries a
  trailing period in the rendered line, which an initial `awk` extraction
  included — the hashes are identical.)

**Verdict:** the intake's claim about the mirror ("headers record the original
hashes and state that the bodies are unchanged") is confirmed, now with
positive hash evidence.

### 2.3 Archive statement contents (the nine fetched files)

All nine end with `theorem statement : Statement := sorry` and define their
`Statement` by hand. Verified content relevant to the intake:

- **SkolemProblem.lean**: `SkolemBound` (if a zero exists among
  `recSeq N c u0 k`, one exists with `k ≤ B N M`), `SkolemDecidable`,
  `SkolemZeroSet` (zeros = finite list ∪ arithmetic progressions), explicit
  tower-based `skolemExplicit` bound, `skolemZerosPeriodic_explicit`,
  `positivityDecision` (computable `f` with `f (a,init) = true ↔ ∀ m, 0 ≤
  listRecurrence a init m`), and `PositivityFiniteWith`/`PositivityThresholdWith`.
  Recurrence convention: `IsLinearRecurrence a u := ∀ m, u (m+k) = ∑ i, a i * u (m+i)`
  with `recurrenceCharPoly a = X^k - ∑ C(a i) X^i` — i.e. its coefficients are
  the **plus** signs relative to the monic characteristic polynomial, matching
  the intake's note that the repo convention yields recurrence coefficients
  `-c_j`.
- **SkolemPositivity.lean**: exponential-polynomial class form
  `IsClassForm` (`u (L*m + r) = expPolySum β Q m` with `L = skolemPeriod k`),
  dominant-modulus classification (`IsStableClass`, `IsOscillatingClass`,
  `IsCriticalClass`, `IsTameClass`), `SignThresholdEffective`, and separate
  decision propositions `positivitySimple` (∀ m, 0 ≤ …) and
  `ultimatePositivitySimple` (∀ᶠ atTop, 0 ≤ …) — the intake's distinction
  between positivity at every index and ultimate positivity is exactly the
  archive's own distinction.
- **ArtinHolomorphy.lean**: `inertiaInvariants ρ Q =
  Representation.invariants (ρ.comp (Q.inertia …).subtype)` (native
  `Representation.invariants` ✓); `IsEulerFactor` requires
  `P z = LinearMap.det (1 - z • A)` with `A` the restriction of `ρ σ` to the
  inertia-invariants submodule (native `LinearMap.det` ✓, matching the intake's
  displayed local factor); `ArtinConjecture` = per-place Euler-factor existence
  **plus** `HasProd` convergence of the infinite product to a
  `Differentiable ℂ` function. The analytic continuation obligation is part of
  the statement, exactly as the intake frames it.
- **DedekindConjecture.lean**: `Quotient` (∃ entire `g` with `g s *
  dedekindZeta k s = dedekindZeta K s` for `1 < s.re`) and `Compositum`
  (∃ entire `g` with `g s * (ζ_K s * ζ_M s) = ζ_{K⊔M} s * ζ_{K⊓} s` for
  `1 < s.re`) — equivalent to the intake's displayed entire continuation of
  `ζ_{KM} ζ_{K∩M} / (ζ_K ζ_M)` ✓.
- **ZilberPinkConjecture.lean**: `LieLattice n` = integer structure constants
  `c : Fin n → Matrix (Fin n) (Fin n) ℤ` with `alt : c i k j = -c j k i` and
  `jac : c i * c j - c j * c i = ∑ k, c i k j • c k` ✓; `adjointMatrix`,
  `killingMatrix` ✓; `periodPoints` = `{J | adjointMatrix L ℝ J ^ 3 =
  -adjointMatrix L ℝ J ∧ (-(killingMatrix L ℝ * (1 + 2 •
  adjointMatrix L ℝ J ^ 2))).PosDef}` ✓ — verbatim the intake's
  `A = ad(J), A³ = -A` plus positive definiteness of `-B(I + 2A²)`.
  `Statement` = pure Shimura ZP ∧ mixed Shimura ZP ∧ pure effective bound
  (`ack 22`) ∧ mixed effective bound (`ack 26`); the global finiteness/well-
  definedness machinery (frames, automorphic forms, special subvarieties,
  Krull dimension, defects) is all defined by hand in the file ✓ the intake's
  "substantial further arithmetic and geometric constructions" caveat.
- **ExtendedRiemannHypothesis.lean**: `Statement` = `∀ F [NumberField F], ∃ Z,
  Differentiable ℂ Z ∧ (∀ s, 1 < s.re → Z s = (s-1) * dedekindZeta F s) ∧
  (∀ s, 0 < s.re → Z s = 0 → s.re = 1/2)` — verbatim the intake's display ✓.
- **EffectiveRoth / EffectiveSubspace / ErdosSzemeredi**: each closes with a
  `Statement` conjunction over explicit-bound propositions (e.g.
  `rpow_lt_abs_sub_of_rothExplicitThreshold`,
  `exists_hyperplane_of_singleBound`,
  `SumProduct.ExplicitConstantsForm.ThreeSets ∧ ManyTerms`) and `sorry` ✓ the
  intake's lower-tier characterization.

### 2.4 Ouaknine–Worrell citation

Fetched `people.mpi-sws.org/~joel/publications/ultimate_positivity14abs.html`:
"Ultimate Positivity is decidable for simple linear recurrence sequences",
Joël Ouaknine and James Worrell; abstract states decidability for simple LRS
(no repeated roots). The intake's citation and its distinction from
index-wise positivity are confirmed. The archive's `ultimatePositivitySimple`
mirrors this known result; `positivitySimple` (all indices) is stronger.

### 2.5 Mathlib at the pinned revision `d13f23b723b...`

- `Mathlib/Algebra/LinearRecurrence.lean` exists and contains all four
  declarations the intake lists: `IsSolution` (line 70), `mkSol` (75),
  `toInit` (130), `eq_iff_eqOn_range_order` (161) ✓.
- `Submodule.finrank_sup_add_finrank_inf_eq` exists
  (`Mathlib/LinearAlgebra/FiniteDimensional/Lemmas.lean:53`) ✓ — the intake's
  proposed tool for the subgroup-defect invariant is available.
- **Gap:** a bounded content search (case-insensitive `frobeniusReciprocity` /
  `frobenius_reciprocity` across the pinned Mathlib) found **no
  representation-theoretic Frobenius-reciprocity declaration**; the only hit is
  an unrelated comment in `Mathlib/CategoryTheory/RegularCategory/Basic.lean:213`.
  The intake's permutation-multiplicity target therefore has a named Mathlib
  gap (Section 5.3, ledger row P2f).

## 3. Repository-side citation audit (all confirmed)

Every declaration the intake names was located and read in the current
checkout (identical to `e2aa23c` for these files):

| Intake citation | Location (current checkout) | Exact content verified |
|---|---|---|
| `Omega.Zeta.paper_zeta_syntax_trace_linear_recurrence` | `lean/Omega/Zeta/SyntaxTraceLinearRecurrence.lean:16` (working tree; `:9` at `e2aa23c`) | `∃ c : Fin d → ℂ, ∀ n, (A^(n+d)).trace + ∑ i, c i * (A^(n+i.val)).trace = 0`; proof via `Matrix.aeval_self_charpoly`, left-multiplication by `A^n`, trace — exactly as described |
| `IsDrazinInverse.pow_mul_complementaryProjection_eq_zero_of_le` | `lean/InfoGeometry/Canonical/DrazinCoreFlow.lean:78` | `k ≤ m → a^m * complementaryProjection a b = 0` for a general `Ring R` Drazin witness; also `nilpotent_pow_succ_eq_zero_of_le:125` and certified readout `A_pow_mul_nilpotentProj_eq_zero_of_index_le:343` |
| `masterP25`, factorization | `lean/InfoGeometry/Canonical/CyclotomicOperatorSpine.lean:104,126` | `masterP25 T = T * (T^24 - 1)`; `masterP25_factorization : masterP25 T = T * divisorProduct24 T`; `divisorProduct24_eq` cyclotomic product |
| masterP25 finite zero search | same file `:140` | `masterP25_observation_eq_zero_iff_exists_lt_25` (see correction C2) |
| eventually-periodic zero mechanism | same file `:36` | `exists_eq_zero_iff_exists_lt_of_eventually_periodic` (general, `[Zero α]`) |
| rank-decreasing nilpotence | `lean/InfoGeometry/Algebra/RankedMatrixPowers.lean:15,48,66` | `pow_entry_eq_zero_of_rank_lt`, `pow_eq_zero_of_rank_bound`, `pow_rankHorizon_eq_zero`; hypothesis `∀ i j, K i j ≠ 0 → rank j < rank i` |
| projector surface | `lean/InfoGeometry/Algebra/FiniteGroupCharacterProjection.lean:76,80,84,89,114` | `projector_isProj`, `projector_idempotent`, `range_projector`, `projector_natural`, `map_projector_eq_inf` — all five named declarations exist, via Mathlib `Representation.averageMap`; trivial character specializes `sector` to `Representation.invariants` |
| trace decomposition | `lean/InfoGeometry/Arithmetic/DeligneAlpogeSection8Passage.lean:58` | `trace_pow_eq_kernel_add_codomain_of_equivariant_surjection`, full proof from a surjective intertwiner via quotient conjugation; no diagonalizability assumed |
| cubic supports | `lean/InfoGeometry/OperatorAlgebra/PeirceSpine/KantorCornerAnomaly.lean:271,273,310` | `quaternionSupport Ω = -(Ω*Ω)`, `anisotropicSupport Ω = 1 + Ω*Ω`; `skewTripotent_orthogonal_supports` proves idempotence, mutual annihilation, and `P + Q = 1` from `Ω³ = -Ω` |
| horizon cubic | `lean/InfoGeometry/Canonical/LoxodromicHorizonThreeProjectorFlow.lean:107` | `spin_algebra : J3 * J3 = -P0 ∧ J3 * J3 * J3 = -J3` (notation `J3`/`P0`; intake writes `J_3`/`P_0`) |
| adjoint-cubic danger | `lean/InfoGeometry/Physics/TripotentAdjointCubicCounterexample.lean:62` | `tripotent_does_not_imply_adjoint_cubic` with explicit `Matrix (Fin 2) (Fin 2) ℝ` witnesses |
| GRH contracts | `lean/InfoGeometry/Arithmetic/GeneralizedRiemannHypothesisContracts.lean:34,43` | `DedekindZetaZerosOnLine`, `HeckeLZerosOnLine`: quantify over **any** meromorphic continuation agreeing on `1 < s.re`, zero location via `0 < meromorphicOrderAt f s` in the open strip; file docstring: contracts, not proofs; adapted from `mccorvie/riemann-masullo@be5d4cb` |
| Dedekind Euler product | `lean/InfoGeometry/Arithmetic/NumberFieldDedekindZetaEulerProduct.lean:39,161` | `dedekindZeta_LSeriesSummable`, `dedekindZeta_hasProd` for `1 < s.re` |
| Hecke–Dedekind identification | `lean/InfoGeometry/Arithmetic/NumberFieldHeckeLFunction.lean:344` | `heckeLSeries_one_eq_dedekindZeta : (1 : HeckeCharacter (𝓞 F) F).LSeries s = dedekindZeta F s` for `1 < s.re`, proved via `HasProd.unique` (not `sorry`); consumers cite it as `NumberField.heckeLSeries_one_eq_dedekindZeta` |

**Bounded-search note:** repository searches were confined to `lean/`,
`.lake/packages/mathlib`, and the fetched net sources, per the deep-search
protocol. Absence statements below are absence *within that bounded search*.

## 4. Corrections to the intake (and to the staged document's ledger)

**C1 — the `LinearRecurrence.IsSolution` bridge is no longer an open target
(concurrent work observed, not authored or verified here).** The intake and the
staged document (row 2, implementation order item 1) present the trace-recurrence
bridge as future work. During this session a parallel worker modified and
**staged** `lean/Omega/Zeta/SyntaxTraceLinearRecurrence.lean` (git status `M `,
mtime 2026-12-09 17:01:19 +0200), adding
`paper_zeta_syntax_trace_isLinearRecurrence` (working-tree lines 43–60):
`∃ E : LinearRecurrence ℂ, E.IsSolution (fun n => (A^n).trace)` with
coefficients `-c i`, matching the staged document's contract. This addendum
**observed** the change; it did not author it, and it makes **no verification
claim** about it (uncommitted, and no build was run this session — build lock
held). Any later work on this bridge must start from the staged state, not
re-derive it.

**C2 — the masterP25 "first 25 values" zero search is already owned.** The
intake presents "the first 25 observable values determine whether that
observable ever vanishes" as a first addition; the staged document (row 5,
implementation order item 2) likewise proposes proving the period law. But
`masterP25_observation_eq_zero_iff_exists_lt_25`
(`CyclotomicOperatorSpine.lean:140–161`, present already at `e2aa23c`) proves
exactly `(∃ n, observe (T^n v) = 0) ↔ ∃ n < 25, observe (T^n v) = 0` for
`masterP25 T = 0`, internally deriving `T^25 = T` (lines 145–150) and the
period-24 law `∀ n ≥ 1, T^(n+24) = T^n` (lines 151–158), with an explicit
docstring ruling out any diagonalizability/eigenvalue-only assumption. So:
(i) a standalone named period law would be a refactor, not new mathematics;
(ii) the genuinely open parts are the **real-valued sign variant** and the
**Drazin `k+r` instantiation** (Sections 5–6), not the complex zero search.

**C3 — the repository already consumes `LinearRecurrence.IsSolution`.** The
intake's table introduces the Mathlib API as a new destination; in fact
`lean/Omega/Zeta/XiTimePart60abOddModesRecurrenceCounterexample.lean` and
`lean/Omega/Folding/FoldBinGaugeConstantRecurrenceCounterexample.lean` already
use `LinearRecurrence.IsSolution` (bounded search). The API is established in
this checkout; what remains open is the *general observable* bridge (P1d), not
API discovery.

**C4 — Frobenius reciprocity is not in the pinned Mathlib.** See Section 2.5.
The intake's multiplicity target (P2f) must either carry its own proof of the
needed reciprocity instance or stay open debt; it cannot be discharged by
naming a Mathlib theorem.

**C5 — archive status is doubly unverified.** Beyond the archive's own `sorry`s:
the Waterloo notes that describe the statements were LLM-generated and their
authors did not compile the files; the mirror headers mark the bundle
UNLICENSED and quote the author's "some files are garbage" warning. Nothing in
the collection is evidence of truth or even of Lean acceptance. This does not
block using the statements as *targets* (their mathematics is checked
independently here), but no target may inherit credibility from the archive.

## 5. Extended claim ledger (whole intake)

Statuses: `owner-backed` = declaration located and read at the cited file/line
in this checkout; `candidate` = mathematically hand-checked, provable from
existing owners + pinned Mathlib, not yet proved here; `conditional` = depends
on named hypotheses that are inputs; `open debt` = exceeds current owners or
has a named missing dependency; `external-unverified` = archive/intake claim
without local or kernel evidence; `interpretation-only` = narrative, excluded
from theorem types.

### 5.1 Skolem / positivity / recurrence (intake §1)

| ID | Claim | Evidence | Status |
|---|---|---|---|
| P1a | Trace recurrence `tr(A^{n+d}) + Σ c_i tr(A^{n+i}) = 0` | `SyntaxTraceLinearRecurrence.lean:16`, proof body read | owner-backed |
| P1b | General observable recurrence: `p(A)=0` monic degree `d`, `u_n = ℓ(A^n v)` ⇒ `u_{n+d} = -Σ_{j<d} c_j u_{n+j}` | hand-check: apply `ℓ` to `A^n p(A) v = 0`; sign convention matches archive (`IsLinearRecurrence` uses `+a_i` with charpoly `X^k - Σ a_i X^i`) | candidate |
| P1c | P1a packaged as `LinearRecurrence.IsSolution` with coefficients `-c` | staged concurrent theorem (C1); observed, unverified | observed-concurrent |
| P1d | P1b packaged as `LinearRecurrence.IsSolution` for general observations (`mkSol`/`toInit`/`eq_iff_eqOn_range_order` available, Section 2.5) | no owner in bounded search | candidate (open) |
| P1e | Drazin transient: `k ≤ m ⇒ A^m * Q = 0`, `Q = 1 - A*D` | `DrazinCoreFlow.lean:78` (+ certified readout `:343`) | owner-backed |
| P1f | `n ≥ k ⇒ ℓ(A^n v) = ℓ(A^n P v)` | one-line corollary of P1e (`A^n v = A^n P v + A^n Q v`) | candidate |
| P1g | Period certificate `r > 0, A^r P = P` ⇒ `A^{n+r} = A^n` for `n ≥ k`; equivalently from `A^k(A^r - 1) = 0` | hand-check: `A^{n+r} = A^{n}A^r = A^n(P+Q)`… more directly `A^{n+r}P = A^n(A^rP) = A^nP`, `A^{n+r}Q = 0`, and `A^n = A^nP` for `n ≥ k`; the polynomial form: `A^{n+r} - A^n = A^{n-k}·A^k(A^r-1) = 0` for `n ≥ k` | candidate (certificate is an explicit hypothesis, not a Drazin consequence — agrees with staged document) |
| P1h | Zero-search equivalence below `k+r` | mechanism owned: `exists_eq_zero_iff_exists_lt_of_eventually_periodic` (`CyclotomicOperatorSpine.lean:36`, strong-induction reduction); Drazin instantiation absent (bounded search: no consumers of the mechanism outside that file) | mechanism owner-backed; Drazin instance candidate |
| P1i | Sign equivalence `(∀ n, u_n ≥ 0) ↔ (∀ n < k+r, u_n ≥ 0)` for real-valued observations | same tail-reduction, but the owned mechanism is `[Zero α]`-only; no ordered variant found | candidate (no owner); intake's decidability caveat correct: the equivalences are mathematical, and executable checking over ℝ needs exact rational/integer/certified inputs — no general decision procedure follows (agrees with staged document) |
| P1j | masterP25 instance: `masterP25 T = 0` ⇒ zero search over indices `< 25` (ℂ-observations); period 24 from index 1 | `CyclotomicOperatorSpine.lean:140–161` (C2) | owner-backed (complex zero search); real-sign extension open |
| P1k | Rank-decreasing support ⇒ nilpotence with computable exponent `rankHorizon` | `RankedMatrixPowers.lean:15–70`, full proofs | owner-backed; "cascade models" framing is interpretation-only until a concrete rank function is supplied |
| P1l | Jordan caution: `A = I+N`, `N²=0`, `N≠0` ⇒ `A^n = I + nN` (char 0), only eigenvalue 1, yet unbounded | hand-check: binomial theorem, `I` and `N` commute | verified-by-hand; supports "the certificate is essential" (correct as stated) |
| X1 | Archive's unconditional effective Skolem bounds (`skolemExplicit` tower bound, `SkolemZeroSet`, decision procedures) | archive statements only; announced proofs "released later"; Waterloo notes did not compile them | external-unverified; **distinct from P1h/P1i**: those are conditional on operator certificates (Drazin index, period), X1 is unconditional number-theoretic effectiveness. Do not conflate. |

### 5.2 Artin / Dedekind finite algebra (intake §2)

| ID | Claim | Evidence | Status |
|---|---|---|---|
| P2a | Archive local-factor shape `P_p(z) = det(I - z F|_{V^{I_p}})` via `Representation.invariants` + `LinearMap.det` | `ArtinHolomorphy.lean:33–46` read; `ArtinConjecture` includes the `HasProd` analytic obligation | external-unverified (target only) |
| P2b | Averaging projector `E_I`: idempotent, range = invariants, when `|I|` invertible | `FiniteGroupCharacterProjection.lean:76–86` (`projector_isProj`, `projector_idempotent`, `range_projector`) via `Representation.averageMap`; trivial character gives the invariant sector | owner-backed |
| P2c | Normalizer commutation: `gIg⁻¹ = I ⇒ ρ(g)E_I = E_Iρ(g)` | hand-check: reindex `ρ(g)·Σ_h ρ(h) = Σ_h ρ(h' g)` with `h' = g⁻¹hg`; no owner found (bounded search; agrees with staged document row 6) | candidate (hypotheses: normalization + `|I|` unit — intake states both correctly) |
| P2d | `δ_V(H,K) = dim V^{H∩K} + dim V^{⟨H,K⟩} - dim V^H - dim V^K ≥ 0`, and `= dim V^{H∩K} - dim(V^H + V^K)` | hand-check: `V^H ∩ V^K = V^{⟨H,K⟩}` (fixed by generators ⇔ fixed by generated group), `V^H + V^K ≤ V^{H∩K}`, then `finrank_sup_add_finrank_inf_eq` (exists, Section 2.5); no owner found | candidate |
| P2e | `C₂×C₂` example: coordinate subgroups `H,K`, 1-dim character nontrivial on each ⇒ `V^H = V^K = 0`, `V^{H∩K} = V`, `δ = 1`, both averaging projectors zero and commuting | hand-check: character `χ(a,b) = (-1)^{a+b}` realizes it; `V^G = 0` since `χ` nontrivial on `G = ⟨H,K⟩` | verified-by-hand example; distinctness of δ from projector-commutator defect (interpretation supported, not a theorem about the repo) |
| P2f | Frobenius-reciprocity multiplicities in `Ind_{H∩K}^G 1 + Ind_{⟨H,K⟩}^G 1 - Ind_H^G 1 - Ind_K^G 1` | pinned Mathlib lacks the declaration (C4) | open debt (named Mathlib gap) |
| P2g | Trace additivity from a surjective intertwiner (kernel + codomain), no diagonalizability | `DeligneAlpogeSection8Passage.lean:58–100`, full proof | owner-backed |

### 5.3 Zilber–Pink geometry (intake §3)

| ID | Claim | Evidence | Status |
|---|---|---|---|
| P3a | Archive construction: `LieLattice` integer structure constants (alt + jac), `adjointMatrix`, `killingMatrix`, real `periodPoints` with `A³ = -A` and `-B(I+2A²)` PosDef | `ZilberPinkConjecture.lean:21–35` read verbatim | external-unverified (definitions audited; `Statement` unproved and uncompiled) |
| P3b | Cubic projector algebra: `P = -A²`, `Q = 1+A²` satisfy `P²=P`, `Q²=Q`, `PQ=QP=0`, `P+Q=1`; `AP=PA=A`, `AQ=QA=0`, `A²=-P`; `Θ = Q-P = 1+2A²`, `Θ²=1` | all hand-checked from `A³=-A` (e.g. `P² = A⁴ = A·A³ = -A² = P`; `Θ² = 1+4A²+4A⁴ = 1`); partial owner: `skewTripotent_orthogonal_supports` proves the projector identities in a general ring from `Ω³=-Ω` (`KantorCornerAnomaly.lean:310–336`); the cross identities `AP=PA=A`, `AQ=QA=0`, and `Θ²=1` are **not** found as named owners in the bounded search (derivable one-liners) | candidate (hand-verified; owner surface partial) |
| P3c | Horizon cubic: `J3² = -P0`, `J3³ = -J3` | `LoxodromicHorizonThreeProjectorFlow.lean:107` | owner-backed |
| P3d | Lie bridge: identify the archive's `adjointMatrix` carrier with a native Lie-algebra adjoint representation; transport Killing/positivity; connect to the ℝ⁴ horizon cubic | intake itself requires "an explicit representation map and compatible normalization"; `TripotentAdjointCubicCounterexample.lean:62` documents the element→commutator transfer danger | open debt (the map and compatibility laws do not exist yet) |
| P3e | Positivity `-BΘ ≻ 0` is additional data, not a consequence of `A³=-A` | archive definition requires `.PosDef` as a conjunct; hand-check finds no derivation | confirmed as intake states (correct caveat) |
| X2 | Global ZP finiteness/well-definedness/effective bounds (archive `Statement`) | `sorry`; hand-defined frames/forms/defects; Waterloo notes uncompiled | external-unverified; exceeds all current owners |

### 5.4 Extended RH / arithmetic interfaces (intake §4)

| ID | Claim | Evidence | Status |
|---|---|---|---|
| P4a | Archive ERH statement as displayed | `ExtendedRiemannHypothesis.lean:14–20` read verbatim | external-unverified (target only) |
| P4b | Repo contracts quantify over **any** continuation; zero location via positive meromorphic order in the open strip | `GeneralizedRiemannHypothesisContracts.lean:34–50` read; docstring: contracts, not proofs | owner-backed (as definitions) |
| P4c | `HeckeLZerosOnLine ⇒ DedekindZetaZerosOnLine` | `heckeLSeries_one_eq_dedekindZeta` (`NumberFieldHeckeLFunction.lean:344`, proved, `1 < s.re`); route: trivial character is unitary (`‖(1 : HeckeCharacter …) x‖ = 1`), so any continuation `f` of `dedekindZeta K` is a continuation of `(1).LSeries`, and `meromorphicOrderAt` transfers unchanged; no owner for the implication found | candidate (small; obligations explicit) |
| P4d | Archive-ERH ⇒ repo contract direction | needs (i) uniqueness of meromorphic continuation on connected `ℂ` (two continuations agreeing on `1 < s.re` agree wherever holomorphic), (ii) `meromorphicOrderAt` relation between `f` and `Z_F/(s-1)` away from `s=1` (multiplication by non-vanishing `(s-1)` preserves order), (iii) `s=1` excluded automatically since a pole has non-positive order; existence obligation stays explicit — a `∀`-continuation contract does not construct a continuation | candidate with named obligations (intake's caveat correct) |
| P4e | Archive ERH supplies "no operator construction or spectral correspondence" | file read: purely analytic `Prop` | confirmed |

### 5.5 Lower tier (intake §5)

| ID | Claim | Evidence | Status |
|---|---|---|---|
| P5a | EffectiveRoth / EffectiveSubspace / ErdosSzemeredi statement shapes | fetched files read; `Statement` conjunctions + `sorry` | external-unverified; intake's "condition for relevance" table is interpretation-only until concrete arithmetic carriers are specified |

## 6. Causal DAG (proved/established dependencies only)

Edges mark real proof dependencies; no edge rests on vocabulary similarity.
Conjectural/external nodes sit outside the DAG.

```text
Recurrence lane
  N1  charpoly trace recurrence                    [owner-backed P1a]
  N2  general observable recurrence u_{n+d}        [candidate P1b]      depends on an annihilating-polynomial hypothesis (input)
  N3  IsSolution packaging (trace case)            [observed-concurrent P1c]  depends on N1
  N4  IsSolution packaging (general case)          [candidate P1d]      depends on N2

Drazin / finite-search lane
  N5  Drazin complementary annihilation A^m Q = 0  [owner-backed P1e]
  N6  period certificate A^r P = P                 [explicit hypothesis P1g]
  N7  operator periodicity A^{n+r} = A^n, n ≥ k    [candidate P1g]      depends on N5, N6
  N8  observable periodicity / transient equality  [candidate P1f]      depends on N5 (and N7 for periodicity)
  N9  finite zero search below k+r                 [candidate P1h]      depends on N7, N8; mechanism owned (CyclotomicOperatorSpine.lean:36)
  N10 sign test below k+r (ordered codomain)       [candidate P1i]      depends on N8; NOT downstream of N9 (separate order-theoretic argument)

masterP25 lane (independent)
  M1  masterP25 factorization                      [owner-backed]
  M2  T^25 = T and period-24 law                   [owner-backed, internal to M3's proof]
  M3  observable zero search < 25 (ℂ)              [owner-backed P1j]  depends on M2

Representation lane
  R1  averaging-projector surface                  [owner-backed P2b]
  R2  normalizer commutation                       [candidate P2c]      depends on R1 (reindexing), normalization hypothesis
  R3  invariant restriction / determinant factors  [open]               depends on R2
  R4  δ_V(H,K) ≥ 0                                 [candidate P2d]      independent of R1–R3 (pure submodule dimension argument)
  R5  Frobenius multiplicities                     [open debt P2f]      blocked by pinned-Mathlib gap

Geometry lane
  G1  skew-tripotent supports P, Q                 [owner-backed P3b partial]
  G2  cross identities AP=PA=A, AQ=QA=0, Θ²=1      [candidate P3b]      depends on G1 (one-line ring derivations)
  G3  native Lie-algebra bridge + positivity       [open debt P3d]      requires explicit representation map; outside the proved DAG until it exists
  G4  horizon cubic J3³ = -J3                      [owner-backed P3c]   separate carrier (ℝ⁴); no edge to G1–G3 without G3

Arithmetic-interface lane
  A1  heckeLSeries_one_eq_dedekindZeta (Re s > 1)  [owner-backed P4c]
  A2  Hecke ⇒ Dedekind GRH contracts               [candidate P4c]      depends on A1
  A3  ERH contracts (definitions)                  [owner-backed P4b]
  A4  continuation-uniqueness bridge               [candidate P4d]      obligations: uniqueness on ℂ, order transfer, pole exclusion

External-unverified (outside DAG; no edges from analogy)
  E1  archive Skolem unconditional bounds (X1)
  E2  Artin/Dedekind conjectures (P2a target)
  E3  ERH existence (P4a)
  E4  ZP global statements (X2)
  E5  effective Roth/subspace/Szemerédi (P5a)
```

The intake's mermaid sketch (Drazin → periodicity → zero/sign search) is
consistent with this DAG, with one correction: the sign test (N10) is **not**
downstream of the zero-search result (N9); both descend from observable
periodicity (N8) but need separate arguments.

## 7. Ground-truth contracts for the remaining targets

The staged document owns the recurrence, Drazin-periodicity, and subgroup-defect
contracts; they remain valid and are not duplicated here. The addendum
supplies the contracts it does not cover.

### 7.1 Sign/nonnegativity finite-search variant (P1i)

```text
Claim ID(s): P1i (intake §1, second boxed equivalence)
Source and exact passage: frozen intake §1, "for real-valued observations" box.
Carrier and typeclass assumptions: T : Module.End ℝ V (or a field K with a
  linear observation into an ordered codomain); observation u : ℕ → ℝ of the
  form u n = ℓ (T^n v); hypotheses: k ≤ m tail annihilation and a positive
  period r with u (n+r) = u n for n ≥ k (derived from P1g, not assumed).
Operations and conventions: pointwise order on ℝ; indices are ℕ.
Exact candidate Lean proposition:
  (∀ n, 0 ≤ u n) ↔ ∃ bound, ∀ n < bound, 0 ≤ u n  with bound = k + r,
  stated via the periodicity hypothesis in the same shape as
  exists_eq_zero_iff_exists_lt_of_eventually_periodic.
Existing owner declarations: the zero-only mechanism at
  CyclotomicOperatorSpine.lean:36 ([Zero α] only) is the structural template;
  no ordered variant exists in the bounded search.
Required hypotheses not supplied by the source: the period certificate and the
  Drazin index bound are inputs; the real-valued observation structure.
Smallest owner-aligned gap: an ordered analogue of the periodicity lemma
  (candidate home: the CyclotomicOperatorSpine owner or a new focused owner),
  then the Drazin instantiation.
Interpretations or stronger claims explicitly excluded: any decision procedure
  over ℝ; any claim that the equivalence is executable without exact/certified
  inputs; any connection to the archive's unconditional Skolem bounds (X1).
Verification target: focused owner + locked single-file check.
```

### 7.2 Hecke ⇒ Dedekind GRH contract specialization (P4c)

```text
Claim ID(s): P4c (intake §4, boxed implication)
Source and exact passage: frozen intake §4 "Second: specialize Hecke GRH".
Carrier and typeclass assumptions: F : Type* [Field F] [NumberField F];
  contracts from GeneralizedRiemannHypothesisContracts.lean.
Operations and conventions: HeckeCharacter.LSeries, dedekindZeta,
  meromorphicOrderAt; agreement domains 1 < s.re.
Exact candidate Lean proposition:
  HeckeLZerosOnLine → DedekindZetaZerosOnLine, by taking χ = 1 and citing
  heckeLSeries_one_eq_dedekindZeta (NumberFieldHeckeLFunction.lean:344) for
  the agreement domain, unitarity of the trivial character for the contract
  hypothesis ∀ x, ‖χ x‖ = 1, and identity of meromorphicOrderAt under f = f.
Existing owner declarations: heckeLSeries_one_eq_dedekindZeta (proved);
  trivial-character facts in the same file (heckeCharacter_one_isUnramifiedAt_and_localValue
  and neighbors).
Required hypotheses not supplied by the source: none beyond the contract
  definitions; no analytic input is added.
Smallest owner-aligned gap: the implication itself; home
  GeneralizedRiemannHypothesisContracts.lean or its consumer
  RiemannMasulloInfoGeometryCrossPollinationBridge.lean.
Interpretations or stronger claims explicitly excluded: GRH itself; any
  unconditional continuation; the archive's ERH file contributes nothing here.
Verification target: locked single-file check of the contracts owner.
```

### 7.3 ERH continuation-uniqueness bridge (P4d)

```text
Claim ID(s): P4d (intake §4, "precise normalization implication")
Source and exact passage: frozen intake §4 "First: a precise normalization implication".
Carrier and typeclass assumptions: number field F; Z : ℂ → ℂ entire with
  Z s = (s-1) * dedekindZeta F s on 1 < s.re and zeros on the line in 0 < re;
  f any MeromorphicOn-continuation of dedekindZeta F.
Operations and conventions: meromorphicOrderAt; multiplication by (s-1).
Exact candidate Lean proposition:
  archive-ERH data ⇒ DedekindZetaZerosOnLine F, under explicit hypotheses
  (i) two meromorphic continuations agreeing on 1 < s.re agree off their poles
  (uniqueness on connected ℂ — identify the Mathlib identity-theorem surface
  or prove the instance), (ii) meromorphicOrderAt f s = meromorphicOrderAt
  (Z/(s-1)) s for 0 < s.re < 1, s ≠ 1, (iii) s = 1 excluded because a pole has
  non-positive order (hypothesis 0 < meromorphicOrderAt fails there).
Existing owner declarations: DedekindZetaZerosOnLine (contract); no owner for
  the uniqueness/order-transfer steps in the bounded search.
Required hypotheses not supplied by the source: the existence of Z is an INPUT
  hypothesis here; the implication never constructs a continuation.
Smallest owner-aligned gap: the uniqueness + order-transfer lemma pair.
Interpretations or stronger claims explicitly excluded: proving ERH; asserting
  the archive's Z exists; boundary/pole information for the reverse direction
  (intake notes it separately and correctly).
Verification target: focused arithmetic owner + locked check.
```

### 7.4 Zilber–Pink Lie bridge (P3d) — open debt, map obligations

```text
Claim ID(s): P3d (intake §3 "What the additional bridge should establish")
Source and exact passage: frozen intake §3, numbered formalization list.
Carrier and typeclass assumptions: native Lie algebra carrier (Mathlib Lie
  infrastructure) vs the archive's Fin n → Matrix (Fin n) (Fin n) ℤ structure
  constants; the horizon carrier ℝ⁴ with J3 (separate).
Operations and conventions: adjoint representation; Killing form; PosDef.
Exact candidate Lean proposition: NOT YET STATABLE — the candidate is a bridge,
  and per the skill a bridge requires the map and compatibility laws first:
  (1) a LieAlgebra instance on the structure-constant carrier;
  (2) a proof that adjointMatrix L R x is the matrix of the adjoint action of x
      in the chosen basis (the archive's jac/alt fields are the candidate
      source of the Lie axioms);
  (3) transport of the cubic relation and the -B(I+2A²) PosDef condition into
      that carrier;
  (4) a separate explicit map to the ℝ⁴ horizon cubic, with normalization —
      TripotentAdjointCubicCounterexample.lean:62 documents that element
      cubics do not transfer to commutator actions without such data.
Existing owner declarations: quaternionSupport/anisotropicSupport/
  skewTripotent_orthogonal_supports (KantorCornerAnomaly.lean:271–336);
  spin_algebra (LoxodromicHorizonThreeProjectorFlow.lean:107).
Required hypotheses not supplied by the source: the representation map;
  basis/normalization conventions; positivity is data, not a consequence.
Smallest owner-aligned gap: items (1)–(2) above; until then the claim stays
  bucket_3_open_debt and must not be encoded as a theorem.
Interpretations or stronger claims explicitly excluded: any ZP finiteness
  statement; any metric/positivity conclusion from A³ = -A alone.
Verification target: deferred until the map exists; no Lean target yet.
```

## 8. Working-tree conditions observed during this pass

Recorded for auditability; none of it was created by this pass:

1. `lean/Omega/Zeta/SyntaxTraceLinearRecurrence.lean` — modified and staged
   (`M `) during the session (mtime 2026-12-09 17:01:19 +0200); adds
   `paper_zeta_syntax_trace_isLinearRecurrence` (C1). The file at `e2aa23c`/
   HEAD is the 32-line original; the working tree is the 62-line version.
2. `docs/ALPOGE_RECURRENCE_AND_REPRESENTATION_EPISTEMIC_COMPILATION.md` —
   staged addition (`A`) during the session by a parallel worker; uncommitted.
   This addendum complements it and amends none of its content.
3. A locked Lake build (`tools/infra/run_locked_lake_build.py`, PID 1930990,
   started ~16:40) covering `PrimeCircleSieve*`, `PrimeLeeYang*`,
   `InfoGeometry.All`, `InfoGeometryTestSuite` held the shared build lock for
   the duration of this session. Consequently **no Lean check was run here**;
   per AGENTS.md, builds/tests/compilation are serialized and running Lake
   processes are not disturbed.
4. The checkout carries many other pre-existing dirty/staged entries
   (PrimeCircleSieve owners, docs, quarantine archive). This pass created
   exactly two new documentation files: the addendum itself (staged) and the
   frozen intake copy (untracked by policy, Section 1 item 1). Nothing else
   was staged, modified, or reverted.

## 9. Verification log (commands and results)

| Step | Command (abridged) | Result |
|---|---|---|
| Checkout identity | `git rev-parse --show-toplevel`; `git log -1`; `git remote -v`; `git status --short` | `0bdc89e8da1...` at `/home/goutev/repos/info-geometry-lean`; dirty tree (50+ entries, truncated view) |
| Reference commit | `git cat-file -t e2aa23c786c...`; `git merge-base --is-ancestor e2aa23c HEAD` | `commit`; **ancestor** |
| Citation drift | `git diff --stat e2aa23c HEAD -- <12 cited lean files>` | **empty** (no drift) |
| Toolchain / Mathlib | `cat lean-toolchain`; `git -C .lake/packages/mathlib rev-parse HEAD`; `ls .../Mathlib/Algebra/LinearRecurrence.lean` | `v4.34.1`; `d13f23b723b...`; file present |
| Mathlib API | `grep -n` for `IsSolution`/`mkSol`/`toInit`/`eq_iff_eqOn_range_order` in `LinearRecurrence.lean` | lines 70/75/130/161 |
| Dimension identity | `grep -n finrank_sup_add_finrank_inf_eq` in pinned Mathlib | `LinearAlgebra/FiniteDimensional/Lemmas.lean:53` |
| Frobenius gap | case-insensitive content search for `frobeniusReciprocity`/`frobenius_reciprocity` in pinned Mathlib | no representation-theoretic declaration; only `CategoryTheory/RegularCategory/Basic.lean:213` comment |
| Net fetch (mirror) | `curl` raw files at ref `67c3b4e3299...` | 9/9 fetched (189/221/68/32/321/22/35/83/71 lines) |
| Net fetch (Waterloo) | `curl` the status page | 132,511 bytes; text extracted |
| File count | GitHub contents API at the pinned ref | 41 `.lean` files |
| Body hashes | `tail -n +7 <file> \| sha256sum` vs header hashes | 9/9 match (Section 2.2) |
| Ouaknine–Worrell | `curl` the MPI-SWS page | title/abstract confirmed |
| Owner reads | `read`/`grep`/`sed` over the twelve owners + Mathlib files | Section 3 table |
| Concurrency | `stat`, `git status --short -- <file>`, `ps aux` | Section 8 items 1–3 |

## 10. Explicitly excluded / open debt summary

1. **No promotion** of any archive statement; all remain
   `[bucket_3_open_debt]` / `external-unverified`. The collection is
   UNLICENSED, statement-only, uncompiled by its describers, and flagged by
   its author as partly garbage.
2. **Analytic obligations** stay open regardless of the algebraic bridges:
   Artin entireness (`HasProd` continuation), Dedekind entireness, ERH
   existence, ZP finiteness/effectiveness.
3. **Named gaps:** pinned Mathlib lacks representation-theoretic Frobenius
   reciprocity (P2f); no ordered periodicity lemma (P1i); no Drazin
   instantiation of the periodicity mechanism (P1h); no Lie bridge map (P3d).
4. **No decidability claim:** finite-prefix equivalences are mathematical;
   real equality is not classically decidable, so executable checks need exact
   rational/integer/certified carriers.
5. **This document claims no kernel verification.** It reads source; it does
   not compile source. The `[kernel_verified]` label is reserved for Lean
   checks actually run, and none were run in this session.

## 11. Implementation status for §7.1 and §7.2 (same-day pass)

### 11.1 Target 1 — Hecke ⇒ Dedekind GRH (§7.2, P4c): implemented, verification queued

Declaration: `heckeLZerosOnLine_implies_dedekindZetaZerosOnLine` in
`lean/InfoGeometry/Arithmetic/GeneralizedRiemannHypothesisContracts.lean`
(uncommitted working-tree edit by a parallel worker; reviewed here).

The shape matches §7.2 exactly: `HeckeLZerosOnLine → DedekindZetaZerosOnLine`
via `χ = 1`, unitarity of the trivial character by `simp`
(`MonoidHom.one_apply`, `norm_one`), and agreement on `1 < s.re` via
`heckeLSeries_one_eq_dedekindZeta`. No analytic input is added; the
implication never constructs a continuation.

Review correction applied in this pass: the worker's proof cited
`InfoGeometry.Arithmetic.NumberFieldHeckeLFunction.heckeLSeries_one_eq_dedekindZeta`.
That constant does not exist: the theorem sits at the root namespace
(`NumberFieldHeckeLFunction.lean:344`, after `end NumberField` at `:146`,
with no further namespace opened in the file), and the committed, compiled
`RiemannMasulloInfoGeometryCrossPollinationBridge.lean:131` cites the
unqualified root name. The citation was corrected to the unqualified form.

### 11.2 Target 2 — sign/nonnegativity finite search (§7.1, P1i): implemented beyond contract

Periodicity family (`CyclotomicOperatorSpine.lean`, uncommitted worker edit):
`exists_lt_add_eq_of_eventually_periodic`,
`exists_iff_exists_lt_add_of_eventually_periodic`,
`forall_iff_forall_lt_add_of_eventually_periodic`, and
`exists_eq_zero_iff_exists_lt_of_eventually_periodic`. §7.1 had recorded the
zero-only variant as the structural template; the worker generalized it, so
the ordered/sign case needs no order assumption on the predicate's codomain.

Ordered/sign specializations (ring-general, any `CommRing R` with `LE R`):
`masterP25_pow_add_24_eq_pow` (periodicity for `A * (A^24 - 1) = 0` at
`1 ≤ n`), `masterP25_observation_eq_zero_iff_exists_lt_25_of_commRing`, and
`masterP25_observation_nonneg_iff_forall_lt_25`.

Drazin instantiation (the §10 item 3 P1h gap; `DrazinCoreFlow.lean`):
`pow_add_eq_pow_of_projection_period` (transient plus core period makes
powers periodic after the Drazin index; the period is an explicit
hypothesis and is correctly not derived from the Drazin equations alone),
`pow_mul_pow_sub_one_eq_zero_of_projection_period` (period implies the
polynomial certificate `a^k * (a^r - 1) = 0`), the ring-general reverse
bridges `pow_add_eq_pow_of_pow_mul_pow_sub_one_eq_zero` and
`pow_add_mul_eq_pow_of_pow_mul_pow_sub_one_eq_zero`, the constructive
`isDrazinInverse_of_pow_mul_pow_sub_one_eq_zero`, and
`isDrazinInverse_of_mul_pow24_sub_one_eq_zero` (masterP25 gives a certified
Drazin inverse `a^23` at index `1` with core period `24`).

Mathlib `LinearRecurrence` bridge (staged worker edits in
`CyclotomicOperatorSpine.lean` and `Omega/Zeta/SyntaxTraceLinearRecurrence.lean`):
`recurrenceOfPoly`, `isSolution_of_aeval_monic_eq_zero`,
`powerReadout_isSolution_of_aeval_monic_eq_zero`,
`matrix_powerReadout_isSolution`, `matrix_entry_isSolution`,
`masterP25Poly`/`masterP25Poly_monic`, `masterP25_observation_isSolution`,
`nilpotent_rotation_block_pow_six_eq_pow_two` (a genuine transient/period
witness `A^6 = A^2 ∧ A^5 ≠ A` on a `4 × 4` integer matrix, by `decide`),
`matI_mul_matJ_ne_matJ_mul_matI`, and
`Omega.Zeta.paper_zeta_syntax_trace_isLinearRecurrence`.

The §7.1 requirement that the period be derived rather than assumed is
honored on both routes: the Drazin route derives periodicity from the
polynomial certificate, and the spine route takes the certificate
`masterP25 T = 0` as the contract's explicit input.

### 11.3 Verification status (chained, results pending)

The shared build lock was held at this writing by a large `lake build`
(PrimeCircleSieve lane plus `InfoGeometry.All` and `InfoGeometryTestSuite`,
started 16:40 +0200; not owned by this pass and left running). The
verification chain queued behind it through the fair FIFO build queue
(`--wait-for-build-lock`), using incremental operations only:

- Phase A — per-owner incremental single-file elaboration
  (`tools/infra/run_locked_lean.py`, shared lock, no artifact writes) for
  the four owners: `GeneralizedRiemannHypothesisContracts`,
  `DrazinCoreFlow`, `CyclotomicOperatorSpine`,
  `Omega.Zeta.SyntaxTraceLinearRecurrence`.
- Phase B — incremental changed-owner build
  (`tools/infra/build_changed_lean.py --prefix ""` scoped to exactly those
  four files; dry-run verified the selection is the four target modules and
  nothing else), refreshing their oleans for the audit without touching any
  umbrella target.
- Phase C — the `#print axioms` audit
  `tools/quality/Alpoge41TargetAxiomAudit.lean` as a single-file
  elaboration over every declaration listed above.

Results will be appended here when the chain completes. Until then every
declaration listed in this section is `[implemented-unverified]`; none is
`[kernel_verified]`, and §10 item 5 remains in force.

### 11.4 Gap-ledger updates (pending kernel verification)

- P1i (ordered periodicity lemma): implemented —
  `forall_iff_forall_lt_add_of_eventually_periodic` and
  `masterP25_observation_nonneg_iff_forall_lt_25`; verification pending.
- P1h (Drazin instantiation of the periodicity mechanism): implemented —
  `pow_add_eq_pow_of_projection_period` plus the certificate bridges;
  verification pending.
- P4c (Hecke ⇒ Dedekind GRH): implemented and review-corrected (§11.1);
  verification pending.
- The parallel worker was still iterating on `CyclotomicOperatorSpine.lean`
  at this writing; the declaration inventory above is bounded by the diff
  against HEAD at the time of this pass and must be re-derived before any
  commit.
