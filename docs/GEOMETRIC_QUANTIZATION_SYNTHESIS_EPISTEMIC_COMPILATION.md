# Epistemic Compilation: Geometric Quantization Synthesis (`SOLVE ET COAGULA`)

> **Epistemic Status:** `[coagula_gate1_passed]` — Complete Solve, Coniunctio, Causal Poset, and Gate-1-verified Coagula compilation across all seven synthesis themes (`ORIGINAL_REQUEST.md:12-18`) and Milestones 2–5 (`SPEC.md` §3). All 8 Gate 1 checks passed cleanly (`9915 jobs`, `axiom_check.py`: `4 passed, 0 failed`, `#print axioms`: `[propext, Classical.choice, Quot.sound]` across all 39 exported declarations, `vacuity-linter.py`: `Honesty score: 1.00 / Vacuity score: 0.00`, `opengauss_screener.py`: `0 traps detected`, `proof_proxy_diff_gate: ok`, `proof_proxy_staged_gate: ok`, `rg`: `NO_MATCHES`).
> **Governing Protocols:** [`skills/epistemic-compilation/SKILL.md`](../skills/epistemic-compilation/SKILL.md), [`docs/EPISTEMIC_COMPILER_FIELD_PROTOCOL.md`](EPISTEMIC_COMPILER_FIELD_PROTOCOL.md), [`AGENTS.md`](../AGENTS.md).
> **Integrity Mode:** `demo` — Zero definitions, proofs, or references copied or inspected from external Lean/math projects outside `/home/goutev/repos/info-geometry-lean`. Every cited Lean module, declaration, signature, and scope boundary below was directly observed in `/home/goutev/repos/info-geometry-lean/lean/InfoGeometry/` at `HEAD` `481ffdb39e`.

---

## 0. Header, Baseline & Worktree Isolation

- **Checkout root:** `/home/goutev/repos/info-geometry-lean`
- **Target commit (`HEAD`):** `481ffdb39ee11ebf61aa48580b7754fb7f2a0039` (`"Register LatticeChannel in InfoGeometry"`, parent `007386be80` `"Add LatticeChannel for L24 Voronoi bottleneck, bit-threshold decoder, and Cartan sign flips"`)
- **Toolchain & dependencies** (`lean-toolchain`, `lake-manifest.json`):
  - Lean: `leanprover/lean4:v4.34.1`
  - Mathlib: `d13f23b723b8a846827a245b89c10fc7d3f11612`
  - Policy: `lake update`, `lake clean`, and deletion of `.lake/` are prohibited.
- **Sibling worktree isolation (`b816b04c-0ecc-4da2-b195-d3c7a8a5dd33`):**
  - Another `teamwork` run (`b816b04c-0ecc-4da2-b195-d3c7a8a5dd33`) is concurrently active in this checkout.
  - All Lean/Lake validation commands serialize cleanly on `/tmp/info-geometry-build.lock` via `python3 tools/infra/run_locked_lean.py` and `python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock`.
  - **Explicit separation of `HEAD`-tracked owners from untracked sibling files:** The dirty/untracked Lean modules belonging to sibling run `b816b04c` are **excluded** from `HEAD`-tracked owner citations, imports, and staging:
    - Modified (sibling-owned): `lean/InfoGeometry.lean` (imports the 18 untracked modules below).
    - Untracked (`??` in `git status`, 18 sibling files):
      1. `lean/InfoGeometry/Canonical/CartanCylinderWalk.lean`
      2. `lean/InfoGeometry/Canonical/GolayProtectedWalk.lean`
      3. `lean/InfoGeometry/Combinatorics/GolayLookup.lean`
      4. `lean/InfoGeometry/Combinatorics/GolayOctads.lean`
      5. `lean/InfoGeometry/Combinatorics/GolayPuncture.lean`
      6. `lean/InfoGeometry/Combinatorics/GolaySextets.lean`
      7. `lean/InfoGeometry/Combinatorics/GolaySystematic.lean`
      8. `lean/InfoGeometry/Combinatorics/LeechBall.lean`
      9. `lean/InfoGeometry/Nuclear/GolayPairTransfer.lean`
      10. `lean/InfoGeometry/Nuclear/GolayPairTransferAudit.lean`
      11. `lean/InfoGeometry/Nuclear/PairContactFeshbachBridge.lean`
      12. `lean/InfoGeometry/Nuclear/PairContactLeechGeometry.lean`
      13. `lean/InfoGeometry/Nuclear/PairContactOperator.lean`
      14. `lean/InfoGeometry/Quantum/GolayCartan.lean`
      15. `lean/InfoGeometry/Quantum/GolayLogical.lean`
      16. `lean/InfoGeometry/Quantum/GolayPauli.lean`
      17. `lean/InfoGeometry/Routing/EngramSyndrome.lean`
      18. `lean/InfoGeometry/Routing/EngramSyndromeAudit.lean`
  - **Lake discovery rule:** `lakefile.lean` configures `lean_lib InfoGeometry` with `globs := #[.andSubmodules \`InfoGeometry]` (discovered automatically by Lake under `lean/InfoGeometry/`), so Milestones 2–5 build cleanly as `InfoGeometry.Path.To.Module` without modifying `lean/InfoGeometry.lean`.

---

## 1. Frozen Verbatim Source Intake (`ORIGINAL_REQUEST.md:12-18`)

All seven themes are preserved verbatim below from `.agents/teamwork/ORIGINAL_REQUEST.md` lines 12–18 (initial request timestamp `2026-12-12T12:54:10Z`):

1. **Theme 1 (`ORIGINAL_REQUEST.md:12`) — Souriau Dynamics, Entropy Leaves, Mass as Casimirs, Cartan Grading & Discrete Lattice Substrate:**
   > Souriau Lie-group thermodynamics (generalized Gibbs/KMS states parameterized by \(\beta \in \mathfrak{g}\)), isentropic leaves = coadjoint orbits \(\mathcal{O}_\mu \subset \mathfrak{g}^*\), mass/spin as Casimirs (Kirillov–Kostant–Souriau), Cartan involution \(\mathfrak{g} = \mathfrak{k} \oplus \mathfrak{p}\), Cartan subalgebra \(\mathfrak{h}\), arithmetic quotient \(G(\mathbb{Z}) \backslash G / K\) over \(E_8\) or Leech lattice \(\Lambda_{24}\), and 63-bit canonical Engram Router Table addresses with Voronoi erasure boundaries.

2. **Theme 2 (`ORIGINAL_REQUEST.md:13`) — Multi-Sheeted Punctured Spheres & Infinity Twistor:**
   > Infinity twistor \(I_{\alpha\beta}\) breaking \(SU(2,2)\) to Poincaré, punctured Riemann spheres (\(\mathbb{CP}^1 \setminus \{z_1, \dots, z_n\}\), \(\mathcal{M}_{0,n}\)), branched covers / multi-sheeted shells, monodromy linking distinct Casimir leaves.

3. **Theme 3 (`ORIGINAL_REQUEST.md:14`) — Cayley & Cayley–Penrose Transforms, Twisted Hopf Fibration & Bohr–Sommerfeld Loop Indices:**
   > Non-compact dilatation \(D \in \mathfrak{p}\) conjugated via Cayley transform to compact \(U(1)\) generator \(J \in \mathfrak{k}\); Cayley–Penrose map \(U = (X - iI)(X + iI)^{-1} \in U(2)\) mapping Minkowski events to \(\mathbb{CP}^1 \cong S^2\) and open light rays to closed \(S^1\) loops; Robinson congruence / twisted Hopf fibration \(S^1 \hookrightarrow S^3 \to S^2\) with Chern class / Maslov index; Bohr–Sommerfeld quantization \(\frac{1}{2\pi}\oint_\gamma \vartheta = n + \frac{\mu}{4}\); CRT modular residues (\(d_{\min} = 6\)), \(\mathrm{Spin}(24)/Co_0\), and Extended Golay code (\(\mathcal{G}_{24}\)).

4. **Theme 4 (`ORIGINAL_REQUEST.md:15`) — Squashing Logit, Para-Kähler Structure & Super-Grassmannians:**
   > Squashing logit \(\tanh(z/2) = 2\sigma(z) - 1\) as relativistic rapidity-to-velocity boost / Harish-Chandra bounded realization; LogSumExp \(\Phi(z)\) as Kähler potential (moment map and Fubini–Study / Fisher metric); para-Kähler split \(TM = L_+ \oplus L_-\) with \(j^2 = +1\); \(\mathbb{Z}_2\)-graded Lie superalgebra \(\mathfrak{g}_0 \oplus \mathfrak{g}_1\) (bosonic logits \(z_B\), nilpotent Grassmann \(\theta_F\) with \(\theta^2 = 0\)), super-Grassmannian \(\mathrm{Gr}(m\vert n, M\vert N)\), and Berezinian super-partition function \(\mathcal{Z} = \mathrm{Sdet}(I + e^{\hat{Z}})\).

5. **Theme 5 (`ORIGINAL_REQUEST.md:16`) — Bisognano–Wichmann Theorem & Unruh KMS Equivalence:**
   > Rindler wedges \(W_R, W_L\), Tomita–Takesaki modular operator \(\Delta^{it} = e^{-i 2\pi t K_1}\) (boost generator \(K_1\)), KMS condition at \(\beta = 2\pi\), modular conjugation \(J_W\) as CPT + \(\pi\)-rotation swapping \(\mathcal{A}(W_R)\) and \(\mathcal{A}(W_L)\), and local context-window KMS restriction quantized onto \(\Lambda_{24}\).

6. **Theme 6 (`ORIGINAL_REQUEST.md:17`) — Peirce / DeWitt Split, Klein-Bottle Orientifold & Fock Homogeneous Coordinates:**
   > Peirce decomposition \(e\mathcal{A}e \oplus e\mathcal{A}(1-e) \oplus (1-e)\mathcal{A}e \oplus (1-e)\mathcal{A}(1-e)\), DeWitt supertrace \(\mathrm{Str}\) and Koszul sign rule \((-1)^{|a||b|}\), Klein-bottle orientifold \(\mathbb{T}^2 / \Omega_{\mathrm{CPT}}\) with CPT-compatible real structure \(J A J^{-1} = \pm A^\dagger\), unnormalized Fock vectors as homogeneous projective coordinates \([Z_0 : \dots : Z_n]\), and graded partition denominator \(\mathcal{Z}(z) = \mathrm{Str}(e^{\hat{N}\cdot z})\).

7. **Theme 7 (`ORIGINAL_REQUEST.md:18`) — Souriau Partition Function as Lie Algebra Character & Leech Theta Series:**
   > \(Z(\beta) = \int_{\mathcal{O}_\mu} e^{-\langle \xi, \beta \rangle} d\lambda_{\mathcal{O}}(\xi) = \mathrm{Str}_{\mathcal{H}_\mu}(e^{-\hat{J}(\beta)}) = \chi_\mu(e^{-\beta})\) via Kirillov / Weyl–Kac character formulas, Massieu potential \(\Psi(\beta) = -\ln Z(\beta)\), and Leech lattice theta series \(\Theta_{\Lambda_{24}}(\beta) = \sum_{\lambda \in \Lambda_{24}} e^{-\pi \beta \|\lambda\|^2} = 1 + 196{,}560\,e^{-4\pi\beta} + 16{,}773{,}120\,e^{-6\pi\beta} + \dots\) (VOA \(V_{\Lambda_{24}}\), \(Co_0\), Monster \(\mathbb{M}\)).

---

## 2. Stage 1 — Solve: Source-Linked Atomic Claim Ledger

Each atomic statement across Themes 1–7 is classified using one **field-protocol status** (`owner-backed`, `candidate`, `conditional`, `counterexample`, `open debt`, `interpretation-only` per `docs/EPISTEMIC_COMPILER_FIELD_PROTOCOL.md`) and one **epistemic disposition label** (`[kernel_verified]`, `[accepted_limited_scope]`, `[bucket_2_conditional]`, `[bucket_3_open_debt]`, `[countermodel_found]` per `skills/epistemic-compilation/SKILL.md`). Narrative and physical interpretations are isolated in `interpretation-only` rows and never promoted as Lean theorems.

### Theme 1: Souriau Dynamics, Entropy Leaves, Mass as Casimirs, Cartan Grading & Discrete Lattice Substrate

| ID | Theme | Source Ref | Candidate Statement | Carrier & Required Hypotheses | Kind | Status | Disposition | Owner / Debt |
|---|---|---|---|---|---|---|---|---|
| `GQ-1.1` | T1 | `ORIGINAL_REQUEST.md:12` | Souriau state $(\beta, Q)$ with $\beta \in \mathfrak{g}$, $Q \in \mathfrak{g}^*$, algebraic KKS skew form $\omega_{\mathrm{KKS}}(X,Y) = \langle Q, [X,Y]\rangle$, diagonal conservation $\omega_{\mathrm{KKS}}(dH, dH) = 0$, and metriplectic diagonal reduction | `[Ring R] [LieRing g] [Module R g]`; `SouriauState`, `QuantumMomentMap`, `SouriauFisherMetric` | algebraic definition + theorem | `owner-backed` | `[accepted_limited_scope]` | `lean/InfoGeometry/Physics/SouriauLieThermodynamics.lean` (`kks_antisymm`, `kks_skew`, `first_law_coadjoint_conservation`, `metriplectic_diagonal`). Finite/algebraic dual pairing only; no smooth manifold. |
| `GQ-1.2` | T1 | `ORIGINAL_REQUEST.md:12` | Affine coadjoint cocycle $\theta(gh) = \theta(g) + \mathrm{Ad}^*_g \theta(h)$ and equivariant affine moment map canceling $\theta$ on charge differences | `[Group G] [AddCommGroup M]`, `Datum`, `AffineMomentMap` | algebraic theorem | `owner-backed` | `[accepted_limited_scope]` | `lean/InfoGeometry/Algebraic/CartanSouriauAffineCocycle.lean` (`theta_cocycle`, `affineAction_mul`, `moment_sub_eq_dualAction`). Purely group-additive; no Lie differentiability. |
| `GQ-1.3` | T1 | `ORIGINAL_REQUEST.md:12` | Metriplectic second law on arbitrary orbit carrier (`totalEntropyRate ≥ 0`, reversible leg = 0) under explicit Casimir/Onsager/orbit-closure hypotheses or constructive square dissipation | `Orbit`, `LieAlg`, `LieCoalg`, `InfiniteCoadjointOrbitMetriplecticContext` | conditional interface | `conditional` | `[bucket_2_conditional]` | `lean/InfoGeometry/Canonical/SouriauCoadjointOrbitMetriplecticTheorem.lean` (`ofMomentImage`, `ofMomentImageSquareDissipation`, `full_square_dissipation_metriplectic_theorem`). |
| `GQ-1.4` | T1 | `ORIGINAL_REQUEST.md:12` | Smooth Lie-group coadjoint orbit manifold $\mathcal{O}_\mu \subset \mathfrak{g}^*$ as isentropic symplectic leaf with global closed KKS 2-form and smooth generalized Gibbs/KMS states | Smooth Lie group $G$, $\mathcal{O}_\mu \subset \mathfrak{g}^*$, KKS symplectic manifold | analytic / geometric gap | `open debt` | `[bucket_3_open_debt]` | `Quantum/SouriauFoliation/SymplecticLeaf.lean` provides only a data-carrying sidecar (`entropyReadout`, `weylScaleReadout`), explicitly disclaiming coadjoint orbit / symplectic form construction. |
| `GQ-1.5` | T1 | `ORIGINAL_REQUEST.md:12` | Higher Casimir charges $I_k(\theta) = 2\sum_i \theta_i^{2k}$ ($k=1,2$ quadratic/quartic), finite-stage embedding invariance, and commuting doubled Cartan diagonal matrices $[H(\theta_1), H(\theta_2)] = 0$ | `Fin n → R` over `[CommRing R]`, `Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R` | finite-stage theorem | `owner-backed` | `[accepted_limited_scope]` | `lean/InfoGeometry/Integrable/SatoCasimirColimitHierarchy.lean` (`casimirCharge`, `casimirTwo_eq`, `casimirFour_eq`, `casimirCharge_embedChain`, `cartanDiagonal_comm`, `cartan_bracket_zero`). Finite stage only; physical mass/spin identification excluded. |
| `GQ-1.6` | T1 | `ORIGINAL_REQUEST.md:12` | Physical identification "mass/spin as Casimirs" of Poincaré group representations | Poincaré group $\mathrm{ISO}(1,3)$ unitary irreps, Pauli–Lubanski $W^2$ | physical interpretation | `interpretation-only` | `[bucket_3_open_debt]` | Narrative physical identification; `SatoCasimirColimitHierarchy` proves finite-matrix invariants only. |
| `GQ-1.7` | T1 | `ORIGINAL_REQUEST.md:12` | Cartan involution $\theta(A) = J \circ A \circ J$ on Krein neutral-space endomorphisms preserving Lie bracket and Hessian orthogonal group | `[NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]`, `NeutralSpace E` | operator theorem | `owner-backed` | `[kernel_verified]` | `lean/InfoGeometry/Krein/CartanDecomposition.lean` (`cartanInvolution`, `cartanInvolution_involutive`, `cartanInvolution_lie`, `cartanInvolutionGroup`). |
| `GQ-1.8` | T1 | `ORIGINAL_REQUEST.md:12` | 8D split Cartan subalgebra $\mathfrak{h} \subset \mathfrak{e}_8(8)$ (`finrank = 8`, `IsCartanSubalgebra`), 240 roots, Chevalley basis matching `CartanMatrix.E 8` | `SplitE8Lie` (248D Magic Square Lie algebra over `ℝ`) | Lie algebra theorem | `owner-backed` | `[kernel_verified]` | `lean/InfoGeometry/Algebra/SplitE8RootSystem.lean` (`splitE8Cartan`, `cartan8`, `e8RootVec`, `e8ChevalleyBasis`, `e8RootEquiv`). |
| `GQ-1.9` | T1 | `ORIGINAL_REQUEST.md:12` | Doubled $E_8$ lattice (`240` roots), orthogonal $3 \times \sqrt{2} E_8 \hookrightarrow \Lambda_{24}$ embedding, and `numerator` carrier ($2c+4z$ / $1+2c+4z$) | `Fin 8 → ℤ`, `IntegerWord24 := Fin 24 → ℤ`, `codeSubmodule` | lattice theorem | `owner-backed` | `[accepted_limited_scope]` | `Combinatorics/LeechLattice.lean` (`evenNumerator`, `oddNumerator`, `numerator`, `wordLift_add_carry`, `wordCarry_sum_even`); `Canonical/LeechTurynCRTAndFiveGradedClosure.lean` (`e8Lattice`, `e8Roots`, `e8TripleEmbed`, `leechCRTQuotientEquiv`, `leechGarnerRecover`). |
| `GQ-1.10` | T1 | `ORIGINAL_REQUEST.md:12` | Arithmetic locally symmetric quotient manifold $G(\mathbb{Z}) \backslash G / K$ over $E_8$ or $\Lambda_{24}$ | Real Lie group $G$, maximal compact $K$, arithmetic subgroup $G(\mathbb{Z})$ | manifold / arithmetic gap | `open debt` | `[bucket_3_open_debt]` | No tracked owner constructs $G(\mathbb{Z}) \backslash G / K$; `LeechTurynCRTAndFiveGradedClosure` constructs finite quotient $\Lambda_{24}/M\Lambda_{24}$ and lattice embeddings only. |
| `GQ-1.11` | T1 | `ORIGINAL_REQUEST.md:12` | Voronoi nearest-plane bottleneck channel on `Latent24 := EuclideanSpace ℝ (Fin 24)` with `leechVec_min_dist` ($\ge 2$), drift immunity ($\tau < 1$), sharpness at midpoint ($\tau \ge 1$), erasure brake, and Cartan sign-flip invariance | `EuclideanSpace ℝ (Fin 24)`, `LeechLattice.numerator`, `codeSubmodule` | Euclidean lattice channel theorem | `owner-backed` | `[kernel_verified]` | `lean/InfoGeometry/Canonical/LatticeChannel.lean` (`leechVec_min_dist`, `extractBinaryWord_syndrome_zero`, `quantizedChannel`, `channel_drift_immunity`, `golay_drift_immunity`, `channel_erasure_brake`, `channel_midpoint_ambiguity`, `bitQuantizedChannel_of_sq_lt_half`, `channel_translation_equivariant`, `cartanSignFlip`, `cartanFlipLin`, `cartanFlip_projectors`, `golay_cartan_signFlip_invariant`). |
| `GQ-1.12` | T1 | `ORIGINAL_REQUEST.md:12` | Deterministic lookup adjoint `read_scatter_adjoint`, Gram multiplicities `scatter_read_gram`, causal prefix averaging `online_idempotent_iff` | `Fin n → Fin m`, `Matrix (Fin n) (Fin m) ℝ` | finite routing theorem | `owner-backed` | `[accepted_limited_scope]` | `lean/InfoGeometry/Routing/EngramConditionalMemory.lean` (`deterministic_lookup_extreme`, `read_scatter_adjoint`, `scatter_read_gram`, `onlineAvg`, `online_idempotent_iff`). |
| `GQ-1.13` | T1 | `ORIGINAL_REQUEST.md:12` | 63-bit canonical Engram Router Table address format | 63-bit hardware/router address layout | implementation gap | `open debt` | `[bucket_3_open_debt]` | No `HEAD`-tracked owner defines a 63-bit Engram address schema (untracked sibling `EngramSyndrome*.lean` files are outside `HEAD` and excluded). |

### Theme 2: Multi-Sheeted Punctured Spheres & Infinity Twistor

| ID | Theme | Source Ref | Candidate Statement | Carrier & Required Hypotheses | Kind | Status | Disposition | Owner / Debt |
|---|---|---|---|---|---|---|---|---|
| `GQ-2.1` | T2 | `ORIGINAL_REQUEST.md:13` | Real infinity twistor $I : \mathbb{T} \to \mathbb{T}^*$ ($z_2^0 w_2^1 - z_2^1 w_2^0$) is skew, equals Plücker minor `p23`, has upper-spinor radical ($z.2 = 0$), preserves translations, and matches `Cl55` anticommutator; complex $4\times 4$ `infinityLower` squares to `-lowerProjector` and Witt-raised $(W I)^2 = 0$ | `RealTwistorBlockInversion.TwistorSpace`; `Matrix (Fin 4) (Fin 4) ℂ`, `PairFrame` | linear-algebraic twistor theorem | `owner-backed` | `[accepted_limited_scope]` | `Twistor/RealInfinityTwistor.lean` (`infinityTwistor`, `infinityTwistor_skew`, `infinityTwistor_eq_p23`, `infinityTwistor_radical`, `infinityTwistor_translation`, `infinityTwistor_native_readout`); `Twistor/TwoTwistorInfinityBlocks.lean` (`infinityLower`, `wittMatrix`, `infinityLower_square`, `raised_infinity_square_zero`). |
| `GQ-2.2` | T2 | `ORIGINAL_REQUEST.md:13` | Infinity twistor $I_{\alpha\beta}$ breaks $SU(2,2)$ down to Poincaré group $\mathrm{ISO}(1,3)$ | Lie group $SU(2,2)$, stabilizer $\mathrm{Stab}_{SU(2,2)}(I) \cong \mathrm{ISO}(1,3)$ | group-theoretic gap | `open debt` | `[bucket_3_open_debt]` | `RealInfinityTwistor` proves `infinityTwistor_translation`; full $SU(2,2)$ group action and exact stabilizer isomorphism to $\mathrm{ISO}(1,3)$ are not constructed. |
| `GQ-2.3` | T2 | `ORIGINAL_REQUEST.md:13` | Three-punctured real celestial sphere equivalence `PuncturedPlane ≃ ThreePuncturedSphere`, Lorentz $S_3$ Coxeter generators (`inversionLorentz`, `exchangeLorentz`) acting by Pauli congruence, and complex Möbius bijection $\mathbb{C} \setminus \{0,1\} \simeq \mathbb{C} \setminus \{0,-1\}$ | `CelestialSphere` ($\subset \mathbb{R}^3$), `Matrix4`, `Set ℂ` | finite chart / Coxeter theorem | `owner-backed` | `[accepted_limited_scope]` | `Twistor/RealPuncturedCelestialCone.lean` (`puncturedCelestialEquiv`); `Canonical/RealCelestialPunctureLorentz.lean` (`inversionLorentz_sq`, `exchangeLorentz_sq`, `lorentz_cycle_cube`, `inversionLorentz_pauli_congruence`); `Analysis/BipolarMobiusPunctureEquiv.lean` (`mobiusPunctureEquiv`). |
| `GQ-2.4` | T2 | `ORIGINAL_REQUEST.md:13` | General $n$-punctured Riemann sphere $\mathbb{CP}^1 \setminus \{z_1, \dots, z_n\}$ and moduli space $\mathcal{M}_{0,n}$ | Arbitrary $n \ge 3$ punctures on $\mathbb{CP}^1$, $\mathcal{M}_{0,n}$ | complex algebraic geometry gap | `open debt` | `[bucket_3_open_debt]` | `HEAD` owners handle $n=3$ charts only (`ThreePuncturedSphere`, `punctured01`). General $n$ and $\mathcal{M}_{0,n}$ are open debt. |
| `GQ-2.5` | T2 | `ORIGINAL_REQUEST.md:13` | Two-sheet involution deck action (`traversalParity`, `deck_involutive`) and rank-2 Jordan logarithmic CFT monodromy block `upperJordan`, `virasoroL0Cell` | `TwoSheet ℂ`, `ChiralSheet`, `Matrix (Fin 2) (Fin 2) K` | finite deck / matrix theorem | `owner-backed` | `[accepted_limited_scope]` | `Canonical/BipolarDeckMonodromy.lean` (`traversalParity`, `traversalParity_lift_two_circuits`); `Clifford/LogCftMonodromy.lean` (`upperJordan`, `jordanNilpotent`, `virasoroL0Cell`, `upperJordan_pow`, `virasoroL0Cell_pow`). |
| `GQ-2.6` | T2 | `ORIGINAL_REQUEST.md:13` | Analytic branched covers / multi-sheeted shells with fundamental-group monodromy $\pi_1(\mathbb{CP}^1 \setminus \{z_i\})$ linking distinct Casimir leaves | Riemann surface branched cover, $\pi_1$ monodromy representation on Casimir orbits | analytic / topological gap | `open debt` | `[bucket_3_open_debt]` | Both `RealCelestialPunctureLorentz` and `BipolarMobiusPunctureEquiv` explicitly disclaim loop monodromy / universal covering. |

### Theme 3: Cayley & Cayley–Penrose Transforms, Twisted Hopf Fibration & Bohr–Sommerfeld Loop Indices

| ID | Theme | Source Ref | Candidate Statement | Carrier & Required Hypotheses | Kind | Status | Disposition | Owner / Debt |
|---|---|---|---|---|---|---|---|---|
| `GQ-3.1` | T3 | `ORIGINAL_REQUEST.md:14` | Noncommutative operator-ring Cayley squashing `(Δ - 1) ⅟(Δ + 1)`, round-trip unsquashing, modular flow equivariance, and `Cl55` elliptic Cayley `(1 - J)(1 + J)⁻¹ = -J` vs split zero-divisor obstruction `(1+K)(1-K)=0` | `[Ring R]` with `Invertible`; `Cl55` (`J² = -1`, `K² = 1`) | ring / Clifford theorem | `owner-backed` | `[accepted_limited_scope]` | `OperatorAlgebra/TomitaModularMobiusCayleySquashingBridge.lean` (`ringCayleySquash`, `ringCayleyUnsquash`, `ringCayleyUnsquash_ringCayleySquash`, `ringCayleySquash_inv_eq_neg`); `Clifford/Cl55CayleyRoPEBridge.lean` (`ellipticCayley_eq_neg`, `split_cayley_denominator_product_zero`). |
| `GQ-3.2` | T3 | `ORIGINAL_REQUEST.md:14` | Non-compact dilatation $D \in \mathfrak{p}$ conjugated via Cayley transform to compact $U(1)$ generator $J \in \mathfrak{k}$ inside a real/complex semisimple Lie algebra $\mathfrak{g}$ | Semisimple Lie algebra $\mathfrak{g} = \mathfrak{k} \oplus \mathfrak{p}$, Cayley transform in $G_{\mathbb{C}}$ | Lie-theoretic gap | `open debt` | `[bucket_3_open_debt]` | Not proved at Lie-algebra Cartan-subspace level; `Cl55CayleyRoPEBridge` proves Clifford identities only and explicitly disclaims KZ/RoPE intertwiner identification. |
| `GQ-3.3` | T3 | `ORIGINAL_REQUEST.md:14` | Concrete normalized $2\times 2$ Cayley matrix `cayley` is unitary (`cayleyᴴ * cayley = 1`, `det = 1`) and BdG polynomial `cayleyNumerator * cayleyDenominator` | `ComplexSpacetime := Matrix (Fin 2) (Fin 2) ℂ`, `BdGBlock A` | finite matrix theorem | `owner-backed` | `[accepted_limited_scope]` | `Twistor/TwoTwistorSpinCayley.lean` (`cayley_conjTranspose_mul`, `cayley_det`, `cayley_helicity_to_crossing`); `Physics/CayleyPoincareTransform.lean` (`cayley_dirac_product`). |
| `GQ-3.4` | T3 | `ORIGINAL_REQUEST.md:14` | General Cayley–Penrose transform $U(X) = (X - iI)(X + iI)^{-1}$ is well-defined (`det(X+iI) ≠ 0`), noncommutative, and unitary ($U \in U(2)$) for EVERY Hermitian $X \in \mathrm{Mat}_2(\mathbb{C})$ ($Xᴴ = X$) | `X : ComplexSpacetime`, `hX : Xᴴ = X` | theorem (Coagula M3) | `owner-backed` | `[kernel_verified]` | **Milestone 3 (`Twistor/CayleyPenroseUnitaryHopf.lean`)** closes this gap on `TwoTwistorSpinCayley.ComplexSpacetime` (`hermitian_add_I_det_ne_zero`, `hermitian_add_I_isUnit`, `cayleyPenrose_unitary`, `cayleyPenrose_det_normSq`, `cayleyPenrose_mul_noncommutative`). |
| `GQ-3.5` | T3 | `ORIGINAL_REQUEST.md:14` | Conformal compactification of Minkowski space into $U(2)$ mapping events to $\mathbb{CP}^1 \cong S^2$ and closing open light rays to $S^1$ loops | Compactified Minkowski space $\overline{M} \cong U(2)$, null geodesics $\to S^1$ | Lorentzian / conformal topology gap | `open debt` | `[bucket_3_open_debt]` | `Twistor/RealPuncturedCelestialCone` maps future null rays to `CelestialSphere`; full $U(2)$ compactification of $\mathbb{R}^{1,3}$ and light-ray closure to $S^1$ are open debt. |
| `GQ-3.6` | T3 | `ORIGINAL_REQUEST.md:14` | Algebraic Hopf map $\pi_{\mathrm{Hopf}} : R^4 \to R^3$ satisfies $\|\pi_{\mathrm{Hopf}}(Z)\|^2 = \|Z\|^4$, regularizes Dirac string denominators, and induces normalized projection $S^3 \to S^2$ (`CelestialSphere`); `spinorVec`, `spinorHolonomy` over $SU(2)$ | `CommRing R` / `ℝ`, `ColorVec3 R`, `CelestialSphere` | algebraic + sphere theorem | `owner-backed` + M3 slice | `[accepted_limited_scope]` | `Superalgebra/DiracMonopoleStringEliminationHopfQuantization.lean` (`ColorVec3.hopfMap`, `hopf_map_norm_sq_identity`, `hopf_regularizes_dirac_string_denominators`, `wu_yang_equatorial_string_product`); `Twistor/TwistedGeometriesSU2SpinorBridge.lean` (`spinorVec`, `spinorHolonomy`); M3 adds `hopfToCelestialSphere` & `hopfToCelestialSphere_eq_infinity_iff`. |
| `GQ-3.7` | T3 | `ORIGINAL_REQUEST.md:14` | Robinson congruence / twisted Hopf fibration geometry over Minkowski null lines, topological Chern class of $S^1 \hookrightarrow S^3 \to S^2$, Maslov index $\mu$ of Lagrangian loops, and Bohr–Sommerfeld quantization $\frac{1}{2\pi}\oint_\gamma \vartheta = n + \frac{\mu}{4}$ | Fiber bundle $S^1 \to S^3 \to S^2$, symplectic connection $\vartheta$, closed Lagrangian $\gamma$, Maslov index $\mu \in \mathbb{Z}$ | differential-topological gap | `open debt` | `[bucket_3_open_debt]` | `ForwardTubeCoherentPacket` explicitly disclaims Robinson handedness; `KostantSouriauBKSPolarization` proves only algebraic invertibility `maslov_phase * inv_maslov_phase = 1` in a `[CommRing R]`. |
| `GQ-3.8` | T3 | `ORIGINAL_REQUEST.md:14` | **DISCREPANCY / COUNTERMODEL:** CRT modular residues ($d_{\min} = 6$) paired with Extended Golay code $\mathcal{G}_{24}$ | `ExtendedBinaryGolay.code` ($\subseteq \mathbb{F}_2^{24}$), `golayStabilizerCode` | false parameter attribution | `counterexample` | `[countermodel_found]` | **`ExtendedBinaryGolay.lean` (`minimumWeight_eq_eight_finite`) and `Quantum/GolayLeechStabilizerCode.lean` (`golay_stabilizer_distance_eight`) prove $\mathcal{G}_{24}$ is $[24, 12, 8]$ ($d_{\min}(\mathcal{G}_{24}) = 8 \neq 6$)**, with weight-8 codeword `exists_weight_eight` and no nonzero codeword of weight $< 8$. Meanwhile, `NoncommutativeCRT` and `LeechTurynCRTAndFiveGradedClosure` prove CRT decompositions without any $d_{\min} = 6$ code (if $d_{\min}=6$ refers to ternary Golay $\mathcal{G}_{12}$ or a CRT residue code, no $d_{\min}=6$ owner exists at `HEAD`). |
| `GQ-3.9` | T3 | `ORIGINAL_REQUEST.md:14` | $\mathrm{Spin}(24)$ and Conway group $Co_0 = \mathrm{Aut}(\Lambda_{24})/\{\pm 1\}$ (or $\mathrm{Aut}(\Lambda_{24})$) | 24D Spin group $\mathrm{Spin}(24)$, finite sporadic/lattice group $Co_0$ | group-theoretic gap | `open debt` | `[bucket_3_open_debt]` | Neither $\mathrm{Spin}(24)$ nor $Co_0$ is constructed in `HEAD`-tracked owners. |

### Theme 4: Squashing Logit, Para-Kähler Structure & Super-Grassmannians

| ID | Theme | Source Ref | Candidate Statement | Carrier & Required Hypotheses | Kind | Status | Disposition | Owner / Debt |
|---|---|---|---|---|---|---|---|---|
| `GQ-4.1` | T4 | `ORIGINAL_REQUEST.md:15` | Squashing identity $\tanh(z/2) = 2\sigma(z) - 1$ for real logistic $\sigma(z) = e^z/(1+e^z)$, complex Cayley exponential $\mathrm{fugacityCayley}(e^W) = \tanh(W/2)$, and derivative $\frac{d}{dz}\tanh(z/2) = 2\,\sigma(z)(1-\sigma(z))$ | `ℝ` (`AmariBinarySimplexBridge.logistic`, `BipolarCrossRatioLog.logistic`), `ℂ` | real/complex calculus theorem | `owner-backed` + M2 slice | `[kernel_verified]` | `Analysis/BipolarCayleyOccupation.lean` (`fugacityCayley_exp`, `real_polarization_eq_tanh`); `Canonical/AmariBinarySimplexBridge.lean` (`logistic_eq_half_add_tanh_half`, `deriv_logistic`); **M2 (`Canonical/SouriauMassieuLogSumExpFisher.lean`)** bridges the two definitions (`amari_logistic_eq_bipolar_logistic`, `tanh_half_eq_two_mul_logistic_sub_one`, `deriv_tanh_half_eq_two_fisherExp`). |
| `GQ-4.2` | T4 | `ORIGINAL_REQUEST.md:15` | Interpretation of $\tanh(z/2) = 2\sigma(z) - 1$ as a relativistic rapidity-to-velocity boost and Harish-Chandra bounded realization | Relativistic rapidity $z \leftrightarrow v/c$, Hermitian symmetric bounded domain | physical / Lie-theoretic analogy | `interpretation-only` + `open debt` | `[bucket_3_open_debt]` | `HarishChandraCasimirBridge` proves $\mathfrak{sl}(2,\mathbb{R})$ Casimir eigenvalues $s(1-s)$ and `boundaryIntertwiner` unitarity only; general Harish-Chandra bounded realization theorem is open debt. |
| `GQ-4.3` | T4 | `ORIGINAL_REQUEST.md:15` | LogSumExp $\Phi(\theta) = \ln \sum_i w_i e^{\theta a_i}$ has first derivative = softmax mean (moment readout) and second derivative = softmax variance $\ge 0$, agreeing with `AmariBinarySimplexBridge.massieu` on `![1,1], ![0,1]` and with the directional second derivative of rank-2 `CartanSouriauMassieu.massieu` (Fisher covariance quadratic form) | Finite `ι` (`[Fintype ι] [Nonempty ι]`), `w > 0`, `CartanSouriauMassieu.Family ι`, `ℝ` | finite calculus / statistical theorem | `owner-backed` + M2 slice | `[accepted_limited_scope]` | `Analytic/LogSumExp.lean` (`logSumExp_deriv_eq_mean`, `logSumExp_secondDeriv_eq_variance`); `LogSumExpVariancePositivity.lean` (`logSumExpVariance_nonneg`); `CartanSouriauMassieu.lean` (`chargeCovariance_quadratic_eq_expect_sq`); **M2** proves `amari_massieu_eq_logSumExp`, `amari_logistic_eq_logSumExpMean`, `amari_fisherExp_eq_logSumExpVariance`, `cartan_souriau_directional_partition_eq_logSumExpPartition`, and `cartan_souriau_directional_massieu_secondDeriv_eq_covariance`. |
| `GQ-4.4` | T4 | `ORIGINAL_REQUEST.md:15` | Complex Fubini–Study Kähler potential on $\mathbb{CP}^n$ inducing moment map and Fubini–Study / Fisher metric as multivariable complex Hessian | Complex manifold $\mathbb{CP}^n$, Kähler $(1,1)$-form $\omega = i\partial\bar\partial \Phi$, moment map $\mu : \mathbb{CP}^n \to \mathfrak{u}(n+1)^*$ | differential-geometric gap | `open debt` | `[bucket_3_open_debt]` | `ComplexProjectiveKahlerPotential.lean` explicitly disclaims differential-form / manifold Kähler claims; `KahlerSouriauInformationBridge.lean` (`KahlerTriple`, `unifiedQGT`) is linear-algebraic on a single vector space `V`; `lean/InfoGeometry/Canonical/CompleteUnifiedBundle.lean` (`QGT`) acts on `NormalizedState NambuH`. |
| `GQ-4.5` | T4 | `ORIGINAL_REQUEST.md:15` | Para-Kähler split $V = L_+ \oplus L_-$ via $K^2 = +\mathrm{id}$, projectors $(I \pm K)/2$, isotropic half-dimensional Lagrangian sheets (`2 * finrank L_± = finrank V`), and $2\times 2$ para-Hermitian matrix algebra | `[AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]`, `ParaKahlerStructure g omega K`; `Matrix (Fin 2) (Fin 2) ℝ` | linear-algebraic theorem | `owner-backed` | `[accepted_limited_scope]` | `SuperGrassmannian/SuperGrassmannianProjectorBridge.lean` (`paraProjectorPlus`, `paraProjectorMinus`, `paraProjectors_sum_id`, `primal_sheet_is_isotropic`, `covector_vacuum_sheet_is_isotropic`); `Canonical/ParaKahlerSymplecticLagrangian.lean` (`omega_nondegenerate`, `range_plus_lagrangian_data`, `range_minus_lagrangian_data`); `Canonical/ParaKahlerSuperalgebra.lean` (`J_para`, `paracomplex_sq`, `para_hermitian_condition`, `omega_skew_symmetric`). Tangent-bundle manifold `TM` integrability is open debt. |
| `GQ-4.6` | T4 | `ORIGINAL_REQUEST.md:15` | $\mathbb{Z}_2$-graded Lie superbracket with Koszul sign, graded Koszul tensor product `StarRing`, and $(1|1)$ Berezinian super-LU factorization `L * H * R = M` with unipotent Berezinian = 1 | `[CommRing R]`, `ChakravalaGA.Parity`, `ZMod 2`-graded algebras, `Matrix (Fin 2) (Fin 2) R` | superalgebraic theorem | `owner-backed` + M4 slice | `[accepted_limited_scope]` | `Algebra/ChakravalaGA.lean` (`Parity`, `koszulSign`, `superBracket`); `Algebra/Z2GradedKoszulTensor.lean` (`GradedTensorProduct`); `Supergeometry/BerezinianDecomposition.lean` (`berezinian`, `super_lu_factorization`, `unipotent_L_berezinian`, `unipotent_R_berezinian`, `diagonal_berezinian`); `SuperGrassmannian/WeylBerezinianDeformation.lean` (`superTrace`, `evenPart`, `oddPart`, `odd_anticommutator_superTrace`); **M4** adds `superTrace_superBracket_homogeneous` and `berezinian_super_lu_mul` + `berezinian_exp_evenBlock`. |
| `GQ-4.7` | T4 | `ORIGINAL_REQUEST.md:15` | Nilpotent Grassmann odd variables $\theta_F$ ($\theta^2 = 0$) in $\mathfrak{g}_0 \oplus \mathfrak{g}_1$, supermanifold $\mathrm{Gr}(m|n, M|N)$, and general Berezinian super-partition identity $\mathcal{Z} = \mathrm{Sdet}(I + e^{\hat{Z}})$ | Grassmann exterior algebra $\Lambda(\theta_1,\dots,\theta_k)$, supermanifold $\mathrm{Gr}(m|n, M|N)$, supermatrix $(m|n)\times(m|n)$ | supermanifold gap | `open debt` | `[bucket_3_open_debt]` | `HEAD` owners treat `Matrix (Fin 2) (Fin 2) R` over `[CommRing R]` (so `M 0 1 * M 1 0` is in `R`, not odd Grassmannian) and `ChakravalaGA` exterior algebras separately; general $\mathrm{Gr}(m|n, M|N)$ and $\mathrm{Sdet}(I+e^{\hat{Z}})$ are open debt. |

### Theme 5: Bisognano–Wichmann Theorem & Unruh KMS Equivalence

| ID | Theme | Source Ref | Candidate Statement | Carrier & Required Hypotheses | Kind | Status | Disposition | Owner / Debt |
|---|---|---|---|---|---|---|---|---|
| `GQ-5.1` | T5 | `ORIGINAL_REQUEST.md:16` | Rindler boost flow preserves lightcone radius $r^2$ and intertwines `Cl(1,1)` boost; modular-to-proper rapidity $\theta = 2\pi \tau_{\mathrm{mod}}$ gives $\beta = 2\pi / a$ ($\beta = 2\pi$ at $a = 1$) and $T_U = a/(2\pi)$ | `RindlerCoordinates`, `RindlerObserver := {a : ℝ // 0 < a}`, `DoubledSpace E` | finite kinematic + parameter theorem | `owner-backed` + M5 slice | `[accepted_limited_scope]` | `Canonical/BisognanoWichmannSouriauUnification.lean` (`rindler_boost_flow_invariance`, `lightCone_boost_intertwines_minkowski_boost`, `kms_modular_period_to_inverse_temperature`, `unruh_temperature_value`); `Canonical/WedgeBoostModularBridge.lean` (`unruhFlowOfModularTime`, `modularTime_roundtrip`, `wedgeBoost_roundtrip`, `FlowEqUnruh`); `Thermodynamics/UnruhTemperature.lean` (`RindlerObserver`, `inverseTemperature_eq`, `unruhTemperature_eq`); **M5 (`BisognanoUnruhKleinCPT.lean`)** specializes to `unitAccelObserver` (`β = 2π`). |
| `GQ-5.2` | T5 | `ORIGINAL_REQUEST.md:16` | Finite matrix Tomita unitary flow `matTomitaEquiv`, finite softmax KMS trace identity $\mathrm{Tr}(\rho A (\rho B \rho^{-1})) = \mathrm{Tr}(\rho B A)$, and split-octonionic involution `modularConjugationJ` ($J^2 = \mathrm{id}$, $J K_0 J = -K_0$) | `Matrix (Fin d) (Fin d) ℂ`, `Matrix ι ι ℝ` (`[Fintype ι] [Nonempty ι]`), `SplitOctonion R` | finite algebraic theorem | `owner-backed` | `[accepted_limited_scope]` | `OperatorAlgebra/TomitaModularMobiusCayleySquashingBridge.lean` (`matDelta`, `matModularUnitary`, `matTomitaEquiv`); `QuantumContext/AttentionKMSState.lean` (`softmaxWeight`, `attentionDensityMatrix`, finite KMS trace boundary); `Superalgebra/TomitaConjugationCPTInvariant.lean` (`modularConjugationJ`, `modular_conjugation_involutive`, `cpt_time_inversion_exact`). |
| `GQ-5.3` | T5 | `ORIGINAL_REQUEST.md:16` | Infinite-dimensional Bisognano–Wichmann theorem: local AQFT net $\mathcal{A}(W_R), \mathcal{A}(W_L)$ on Minkowski Fock space with $\Delta^{it} = e^{-i 2\pi t K_1}$, KMS at $\beta = 2\pi$, and anti-unitary modular conjugation $J_W \mathcal{A}(W_R) J_W = \mathcal{A}(W_L)$ as CPT + $\pi$-rotation | von Neumann algebras $\mathcal{A}(W_R), \mathcal{A}(W_L) \subset \mathcal{B}(\mathcal{H}_{\mathrm{Fock}})$, Wightman fields / Haag–Kastler net | AQFT analytic theorem gap | `open debt` | `[bucket_3_open_debt]` | Explicitly disclaimed in `BisognanoWichmannSouriauUnification.lean:25`, `AttentionKMSState.lean:41`, and `UnorientedSuperGrassmannianCPT.lean` (real-linear `CPT_op` only, not anti-unitary Hilbert conjugation). |
| `GQ-5.4` | T5 | `ORIGINAL_REQUEST.md:16` | "Local context-window KMS restriction quantized onto $\Lambda_{24}$" | Softmax attention window $\to \Lambda_{24}$ | bridge / interpretation gap | `open debt` | `[bucket_3_open_debt]` | `AttentionKMSState` (finite diagonal softmax density matrix) and `LatticeChannel` (`Latent24` Voronoi quantization) are separate owners with no dynamical quantization map linking them. |

### Theme 6: Peirce / DeWitt Split, Klein-Bottle Orientifold & Fock Homogeneous Coordinates

| ID | Theme | Source Ref | Candidate Statement | Carrier & Required Hypotheses | Kind | Status | Disposition | Owner / Debt |
|---|---|---|---|---|---|---|---|---|
| `GQ-6.1` | T6 | `ORIGINAL_REQUEST.md:17` | Peirce decomposition $X = P_L X P_L + P_L X P_R + P_R X P_L + P_R X P_R = \mathrm{body}(X) + \mathrm{soul}(X)$ with $\mathrm{soul}_{LR}^2 = \mathrm{soul}_{RL}^2 = 0$, $2\times 2$ block parity multiplication, and instantiation on `Matrix (Fin 2) (Fin 2) R` unifying `body`/`soul` with `evenPart`/`oddPart` | `[Ring A]` with `ChiralPeirceSystem A`; `Matrix (Fin 2) (Fin 2) R` | ring / matrix theorem | `owner-backed` + M4 slice | `[kernel_verified]` | `Algebra/DeWittPeirceSuperalgebra.lean` (`ChiralPeirceSystem`, `PR_PL_ortho`, `soul_LR_sq_zero`, `soul_RL_sq_zero`, `dewitt_split`); `OperatorAlgebra/PeirceSpine/Basic.lean` (`peirce11`, `peirce00`, `conePlus`, `coneMinus`, `invS`); `Algebra/SupermatrixKoszul.lean` (`evenBlock`, `oddBlock`, `parityBlock`, block product laws); **M4 (`Supergeometry/PeirceDeWittSupertraceBerezinian.lean`)** proves `mat2ChiralPeirceSystem`, `mat2_body_eq_evenPart`, `mat2_soul_eq_oddPart`, `mat2_PL_sub_PR_eq_parityBlock`, `mat2_G_eq_parityBlock`. |
| `GQ-6.2` | T6 | `ORIGINAL_REQUEST.md:17` | DeWitt supertrace $\mathrm{Str}$ vanishes on all four Koszul-signed superbracket parity sectors (`koszulSign p q`) over `[CommRing R]` | `Matrix (Fin 2) (Fin 2) R`, `[CommRing R]`, `ChakravalaGA.Parity` | theorem (Coagula M4) | `owner-backed` | `[kernel_verified]` | **M4 (`Supergeometry/PeirceDeWittSupertraceBerezinian.lean`)** proves `superTrace_superBracket_homogeneous` across `.even/.even`, `.even/.odd`, `.odd/.even`, `.odd/.odd` (generalizing `WeylBerezinianDeformation.odd_anticommutator_superTrace`). |
| `GQ-6.3` | T6 | `ORIGINAL_REQUEST.md:17` | Parametric KMS glide on $\mathbb{R} \times \mathbb{R}$ (`kmsGlide_sq` shifts by $\beta$, fixed-point-free iff $\beta \neq 0$), Klein group representation `kmsKleinHom : KleinGroup →* Equiv.Perm (ℝ × ℝ)` ($aba^{-1}b=1$), twisted commutant split, and real-linear `CPT_op` / `moebiusTwist` holonomy (`body` $+1$, `soul` $-1$) | `ℝ × ℝ`, `KleinGroup`, `DoubledCarrier E := E × E`, `EndDoubled E` | algebraic / geometric group action | `owner-backed` + M5 slice | `[accepted_limited_scope]` | `Topology/KleinBottleKMSKeldyshWalsh.lean` (`kmsGlide`, `timeShift`, `kmsGlide_sq`, `kmsGlide_fixedPointFree_iff`, `kmsKleinHom`, `involution_conjugation_neg_iff_anticomm`); `Canonical/KleinPresentedGroup.lean` (`KleinGroup`, `kleinRep`); `Algebra/KleinBottleTwistedCommutantBridge.lean` (`ordinaryCommutant`, `twistedCommutant`, `twisted_mul_twisted`); `SuperGrassmannian/UnorientedSuperGrassmannianCPT.lean` (`CPT_op`, `moebiusTwist`, `K_op`, `cpt_moebius_pin_signatures`, `cpt_vs_moebius_body_soul_holonomy`, `symplecticForm_cpt_invariant`, `kreinForm_cpt_anti_invariant`); **M5** links `unruh_kmsGlide_sq`, `unruh_kmsKleinHom_wellDefined`, and `cpt_conjugation_on_endDoubled`. |
| `GQ-6.4` | T6 | `ORIGINAL_REQUEST.md:17` | Smooth topological Klein-bottle orientifold quotient manifold $\mathbb{T}^2 / \Omega_{\mathrm{CPT}}$ and Hilbert-space anti-unitary real structure $J A J^{-1} = \pm A^\dagger$ | 2-torus quotient manifold $\mathbb{T}^2 / \mathbb{Z}_2$, complex Hilbert space anti-unitary $J$ | topological / operator-algebraic gap | `open debt` | `[bucket_3_open_debt]` | `KleinPresentedGroup` and `KleinBottleKMSKeldyshWalsh` act on discrete group / $\mathbb{R}^2$ cover without topological quotient space; `UnorientedSuperGrassmannianCPT` works on `ℝ`-linear `E × E` without complex anti-unitarity `†`. |
| `GQ-6.5` | T6 | `ORIGINAL_REQUEST.md:17` | Positive algebraic Fock pairing on `WavePolynomial ι`, projective scale invariance on finite positive count rays, and finite parity supertrace denominator boundary | `WavePolynomial ι` (`MvPolynomial`), `RelativeCounts n`, `WeylCharacterEquivalence` | finite algebraic theorem | `owner-backed` | `[accepted_limited_scope]` | `Twistor/RealTwistorFockPairing.lean` (`fockPairing`, `fockForm`, `fockPairing_self_pos`, `fockToDual_injective`); `Canonical/ProjectiveCountsModularBridge.lean` (`countModularScalar_common_smul`); `Canonical/WeylCharacterEquivalence.lean`. |
| `GQ-6.6` | T6 | `ORIGINAL_REQUEST.md:17` | Unnormalized Fock vectors as homogeneous coordinates $[Z_0 : \dots : Z_n] \in \mathbb{P}(\mathcal{F})$ and infinite-dimensional graded partition denominator $\mathcal{Z}(z) = \mathrm{Str}(e^{\hat{N}\cdot z})$ | Projective Hilbert/Fock space $\mathbb{P}(\mathcal{F})$, number operator $\hat{N}$ | projective / analytic Fock gap | `open debt` | `[bucket_3_open_debt]` | `RealTwistorFockPairing` explicitly disclaims Hilbert completion and unbounded operators; `ProjectiveCountsModularBridge` treats finite positive real count rays only. |

### Theme 7: Souriau Partition Function as Lie Algebra Character & Leech Theta Series

| ID | Theme | Source Ref | Candidate Statement | Carrier & Required Hypotheses | Kind | Status | Disposition | Owner / Debt |
|---|---|---|---|---|---|---|---|---|
| `GQ-7.1` | T7 | `ORIGINAL_REQUEST.md:18` | Finite Souriau/Massieu family (`partition > 0`, `probability_sum_one`, `chargeCovariance` PSD), directional first/second derivative identities, multiplicative `massieuPotential (Z1 * Z2) = massieuPotential Z1 + massieuPotential Z2`, and finite $SU(2)$ Weyl character $\chi_m(e^{i\theta}) = \frac{\sin((m+1)\theta)}{\sin\theta}$ | `CartanSouriauMassieu.Family ι`, `SouriauTwistedState`, `ℝ`, `ℂ` | finite statistical / trigonometric theorem | `owner-backed` | `[accepted_limited_scope]` | `Algebraic/CartanSouriauMassieu.lean` & `CartanSouriauMassieuDirectionalCalculus.lean`; `Canonical/SouriauCharacterPartitionBridge.lean`; `Canonical/WeylCharacterThetaBridge.lean` (`weyl_denominator_su2`, `character_denominator_product`, `character_sin_ratio`, `finiteTheta`, `theta_weight_positive`); `Thermodynamics/SouriauWeylPartitionBridge.lean` (`SouriauWeylPartitionDatum`). |
| `GQ-7.2` | T7 | `ORIGINAL_REQUEST.md:18` | **SIGN DISCREPANCY / COUNTERMODEL:** Massieu potential sign convention $\Psi(\beta) = -\ln Z(\beta)$ vs repository statistical convention $+\ln Z(\beta)$ | `ℝ` (`Z > 0`), `CartanSouriauMassieu.massieu`, `SouriauCharacterPartition.massieuPotential`, `SplitOctonions.massieu` | convention discrepancy | `counterexample` | `[countermodel_found]` | **`CartanSouriauMassieu.lean:47-48` (`Real.log (partition F β)`), `Canonical/SouriauCharacterPartitionBridge.lean:41-42` (`Real.log Z`), `Physics/SouriauMassieuPlanckFunctional.lean:73-74` (`Real.log (souriauPartition beta energy)`), and `Canonical/AmariBinarySimplexBridge.lean:44-45` (`Real.log (1 + Real.exp θ)`) all define Massieu potential as $+\ln Z$** (convex, matching `deriv2_massieu = fisherExp > 0`), whereas `ORIGINAL_REQUEST.md:18` writes $\Psi(\beta) = -\ln Z(\beta)$ (concave free-energy / log-barrier convention, matching only `Projective/SplitOctonions.lean:261-268`, where `massieu X := barrierPhi X = -Real.log (detZ3 X)`). Any sign-sensitive identity requires negating `-\ln Z` to `+\ln Z`. |
| `GQ-7.3` | T7 | `ORIGINAL_REQUEST.md:18` | Kirillov coadjoint-orbit integral formula $Z(\beta) = \int_{\mathcal{O}_\mu} e^{-\langle \xi, \beta\rangle} d\lambda_{\mathcal{O}}(\xi) = \mathrm{Str}_{\mathcal{H}_\mu}(e^{-\hat{J}(\beta)}) = \chi_\mu(e^{-\beta})$ and Weyl–Kac affine character formula | Compact/reductive Lie group $G$ or Kac–Moody algebra $\hat{\mathfrak{g}}$, Liouville measure $d\lambda_{\mathcal{O}}$, Kirillov orbit $\mathcal{O}_\mu$ | harmonic analysis / representation theory gap | `open debt` | `[bucket_3_open_debt]` | No orbit-integral / Liouville measure / representation-trace equality exists in `HEAD`-tracked owners (`SouriauCharacterPartitionBridge` and `SouriauWeylPartitionBridge` hold scalar/data-carrying identities only). |
| `GQ-7.4` | T7 | `ORIGINAL_REQUEST.md:18` | Constructive norm-4 shell of `LeechLattice.numerator` (and scaled Construction-B carrier) has exact cardinality `196560`; numerical constants `e8MinimalCount = 240`, `leechMinimalCount = 196560`, `monsterMinimalRepresentationDimension = 196883`, `j_coeff_1 = 1 + 196883`, Eisenstein `linarith` check $E_4^3 - 720\Delta = E_6^2 + 1008\Delta$, and Virasoro mode bracket | `LeechLattice.numerator`, `constructionBNormFourShell`, `ℕ`, `ℝ`, `VirasoroAlgebra` | finite combinatorial + numerical theorem | `owner-backed` | `[accepted_limited_scope]` | `Canonical/Candidates/LeechFirstShellCount.lean` (`constructionB_normFourShell_ncard = 196560`); `Canonical/ViazovskaLeechMoonshineTheta.lean` (`leech_minimal_count_identity`, `monster_moonshine_relation`, `viazovska_leech_theta_eisenstein_identity`); `Monster/MonsterMoonshineThermal.lean` (`monsterOrder`, `j_coeff_1_decomp`); `CFT/VirasoroVOAZeta.lean` (`resonant_mode_bracket`). |
| `GQ-7.5` | T7 | `ORIGINAL_REQUEST.md:18` | Convergent Leech lattice theta series $\Theta_{\Lambda_{24}}(\beta) = 1 + 196{,}560 e^{-4\pi\beta} + 16{,}773{,}120 e^{-6\pi\beta} + \dots$, second shell count `16,773,120`, VOA $V_{\Lambda_{24}}$, Conway group $Co_0$, and Monster group $\mathbb{M}$ construction | Convergent modular form of weight 12, vertex operator algebra $V_{\Lambda_{24}}$, sporadic groups $Co_0, \mathbb{M}$ | analytic / algebraic structure gap | `open debt` | `[bucket_3_open_debt]` | Explicitly disclaimed in `LeechFirstShellCount.lean:28-29` ("does not construct a theta series/modular form") and `MonsterMoonshineThermal.lean:15-17` ("does not construct the Monster group, prove Monstrous Moonshine..."). |

---

## 3. Stage 2 — Coniunctio: Ground-Truth Theorem Contracts

Following `docs/EPISTEMIC_COMPILER_FIELD_PROTOCOL.md` §2, below are ground-truth theorem contracts for the primary owner-backed cores across all seven themes and for the four new Coagula theorem slices (Milestones 2–5).

### 3.1 Owner-Backed Core Contracts (Themes 1–7)

#### Contract C-T1: Souriau Affine Cocycle, Casimirs, $E_8$, & $\Lambda_{24}$ Voronoi Bottleneck Channel
- **Claim ID(s):** `GQ-1.1`, `GQ-1.2`, `GQ-1.5`, `GQ-1.7`, `GQ-1.8`, `GQ-1.9`, `GQ-1.11`, `GQ-1.12`
- **Source and exact passage:** `ORIGINAL_REQUEST.md:12` (Theme 1).
- **Carrier and typeclass assumptions:**
  - KKS/Metriplectic: `{R g : Type*} [Ring R] [LieRing g] [Module R g]`, `[CommRing R] [LieAlgebra R g]`.
  - Casimirs: `{R : Type*} [CommRing R]`, `Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R`.
  - Split $E_8$: `SplitE8Lie` (`248`-dimensional real Lie algebra over `ℝ`).
  - LatticeChannel: `Latent24 := EuclideanSpace ℝ (Fin 24)`, `IntegerWord24 := Fin 24 → ℤ`, `Word24 := Fin 24 → F₂`, `Message := Fin 12 → F₂`.
- **Operations and conventions:** `kksSymplecticForm s X Y = s.meanMoment ⁅X, Y⁆`; `casimirCharge k θ = 2 * ∑ i, (θ i)^(2*k)`; `leechVec a = WithLp.toLp 2 (scaledRealization a)` with `1/√8` coordinate scaling; `quantizedChannel τ y` decodes uniquely within squared Euclidean radius `τ`.
- **Exact candidate Lean proposition (verified owner signatures):**
  - `SouriauState.metriplectic_diagonal : s.metriplecticBracket metric dH dH = metric.cov dH dH`
  - `SatoCasimirColimitHierarchy.casimirCharge_embedChain (hk : 0 < k) : casimirCharge k (embedChain n m θ) = casimirCharge k θ` and `cartan_bracket_zero`
  - `LatticeChannel.channel_drift_immunity {τ : ℝ} (hτ : τ < 1) {a : IntegerWord24} (ha : a ∈ numerator) (y : Latent24) (h_rad : dist y (leechVec a) ^ 2 ≤ τ) : quantizedChannel τ y = some (extractMessage a)`
  - `LatticeChannel.channel_midpoint_ambiguity` (sharpness at `τ ≥ 1`) and `golay_cartan_signFlip_invariant`
- **Existing owner declarations:** `Physics/SouriauLieThermodynamics.lean`, `Algebraic/CartanSouriauAffineCocycle.lean`, `Integrable/SatoCasimirColimitHierarchy.lean`, `Krein/CartanDecomposition.lean`, `Algebra/SplitE8RootSystem.lean`, `Combinatorics/LeechLattice.lean`, `Canonical/LatticeChannel.lean`, `Canonical/LeechTurynCRTAndFiveGradedClosure.lean`, `Routing/EngramConditionalMemory.lean` (all `tracked@481ffdb39e`).
- **Required hypotheses not supplied by the source:** Smooth manifold structure on $\mathcal{O}_\mu \subset \mathfrak{g}^*$; global $G(\mathbb{Z})\backslash G/K$ manifold quotient; 63-bit router address layout.
- **Smallest owner-aligned gap:** None for the finite algebraic/lattice channel statements; `channel_drift_immunity` and `golay_cartan_signFlip_invariant` are already proved, and Milestone 5 bridges `LatticeChannel.cartanFlipLin` to Klein/CPT anticommutation.
- **Interpretations or stronger claims explicitly excluded:** Coadjoint orbit smooth manifolds; physical mass/spin Poincaré classification; arithmetic quotient $G(\mathbb{Z})\backslash G/K$; 63-bit hardware Engram table.
- **Verification target:** Existing `tracked@481ffdb39e` owners; Cartan sign-flip bridge verified in Milestone 5 (`InfoGeometry.Canonical.BisognanoUnruhKleinCPT`).

#### Contract C-T2: Real Infinity Twistor, Three-Punctured Sphere & Finite Monodromy
- **Claim ID(s):** `GQ-2.1`, `GQ-2.3`, `GQ-2.5`
- **Source and exact passage:** `ORIGINAL_REQUEST.md:13` (Theme 2).
- **Carrier and typeclass assumptions:** `RealTwistorBlockInversion.TwistorSpace` (over `ℝ`), `Matrix (Fin 4) (Fin 4) ℂ`, `CelestialSphere` ($\subset \mathbb{R}^3$), `TwoSheet ℂ`, `Matrix (Fin 2) (Fin 2) K`.
- **Operations and conventions:** `infinityTwistor z w = z.2 0 * w.2 1 - z.2 1 * w.2 0`; `wittMatrix * infinityLower = infinityRaisingMatrix`; `celestialDirection u v` stereographic chart; `upperJordan a b = !![a, b; 0, a]`.
- **Exact candidate Lean proposition:**
  - `RealInfinityTwistor.infinityTwistor_radical : infinityTwistor z = 0 ↔ z.2 = 0` and `infinityTwistor_translation`
  - `TwoTwistorInfinityBlocks.infinityLower_square : infinityLower * infinityLower = -lowerProjector` and `raised_infinity_square_zero : (wittMatrix * infinityLower) * (wittMatrix * infinityLower) = 0`
  - `RealPuncturedCelestialCone.puncturedCelestialEquiv : PuncturedPlane ≃ ThreePuncturedSphere`
  - `RealCelestialPunctureLorentz.lorentz_cycle_cube : (inversionLorentz * exchangeLorentz) ^ 3 = 1`
  - `BipolarMobiusPunctureEquiv.mobiusPunctureEquiv : SourcePoint ≃ TargetPoint`
- **Existing owner declarations:** `Twistor/RealInfinityTwistor.lean`, `Twistor/TwoTwistorInfinityBlocks.lean`, `Twistor/RealPuncturedCelestialCone.lean`, `Canonical/RealCelestialPunctureLorentz.lean`, `Analysis/BipolarMobiusPunctureEquiv.lean`, `Canonical/BipolarDeckMonodromy.lean`, `Clifford/LogCftMonodromy.lean` (all `tracked@481ffdb39e`).
- **Required hypotheses not supplied by the source:** Full $SU(2,2)$ group action (for $\mathrm{Stab}_{SU(2,2)}(I) = \mathrm{ISO}(1,3)$); general $n$-punctured moduli $\mathcal{M}_{0,n}$ ($n > 3$); analytic $\pi_1(\mathbb{CP}^1 \setminus \{z_i\})$ monodromy linking Casimir leaves.
- **Smallest owner-aligned gap:** All $n=3$ charts and finite algebraic blocks are already closed in owners; general $n$ and analytic monodromy remain `[bucket_3_open_debt]`.
- **Interpretations or stronger claims explicitly excluded:** Universal Fuchsian cover of $\mathbb{CP}^1 \setminus \{0,1,\infty\}$; $\mathcal{M}_{0,n}$ for $n \ge 4$; $SU(2,2) \to \mathrm{ISO}(1,3)$ stabilizer theorem.
- **Verification target:** Existing `tracked@481ffdb39e` owners (`RealPuncturedCelestialCone` imported by Milestone 3).

#### Contract C-T3 (Existing Owners + Gap): Cayley Squashing, Hopf Regularization, & Extended Golay $\mathcal{G}_{24}$ ($d_{\min} = 8$)
- **Claim ID(s):** `GQ-3.1`, `GQ-3.3`, `GQ-3.6`, `GQ-3.8`
- **Source and exact passage:** `ORIGINAL_REQUEST.md:14` (Theme 3).
- **Carrier and typeclass assumptions:** `[Ring R]` with `[Invertible ...]`, `Cl55`, `ColorVec3 R`, `ExtendedBinaryGolay.Word24 := Fin 24 → ZMod 2`.
- **Operations and conventions:** `ringCayleySquash Δ = (Δ - 1) * ⅟(Δ + 1)`; `ColorVec3.hopfMap z0 z1 z2 z3 = ⟨2*(z0*z2 + z1*z3), 2*(z1*z2 - z0*z3), z0^2 + z1^2 - z2^2 - z3^2⟩`; `ExtendedBinaryGolay.encode : Message → Word24` via cyclic generator $g(X) = 1 + X^2 + X^4 + X^5 + X^6 + X^{10} + X^{11}$ + parity bit.
- **Exact candidate Lean proposition:**
  - `TomitaModularMobiusCayleySquashingBridge.ringCayleyUnsquash_ringCayleySquash` and `ringCayleySquash_inv_eq_neg`
  - `DiracMonopoleHopf.ColorVec3.hopf_map_norm_sq_identity` and `hopf_regularizes_dirac_string_denominators`
  - `ExtendedBinaryGolay.minimumWeight_eq_eight_finite : (∀ w ∈ code, w ≠ 0 → 8 ≤ hammingWeight w) ∧ (∃ w ∈ code, hammingWeight w = 8)` (refuting `$d_{\min}=6$` for $\mathcal{G}_{24}$!)
- **Existing owner declarations:** `OperatorAlgebra/TomitaModularMobiusCayleySquashingBridge.lean`, `Clifford/Cl55CayleyRoPEBridge.lean`, `Twistor/TwoTwistorSpinCayley.lean`, `Physics/CayleyPoincareTransform.lean`, `Superalgebra/DiracMonopoleStringEliminationHopfQuantization.lean`, `Twistor/TwistedGeometriesSU2SpinorBridge.lean`, `Combinatorics/ExtendedBinaryGolay.lean`, `Quantum/GolayLeechStabilizerCode.lean` (all `tracked@481ffdb39e`).
- **Required hypotheses not supplied by the source:** General Hermitian $2\times 2$ Cayley–Penrose unitarity without assuming invertibility of $X + iI$ (resolved by **M3** below); $d_{\min} = 6$ corrected to $d_{\min} = 8$ for $\mathcal{G}_{24}$.
- **Smallest owner-aligned gap:** General noncommutative $U(2)$ Cayley–Penrose invertibility & unitarity for arbitrary $X = Xᴴ$, plus Hopf map landing on `RealPuncturedCelestialCone.CelestialSphere` (addressed in **Contract M3**).
- **Interpretations or stronger claims explicitly excluded:** Conformal compactification of Minkowski space closing light rays to $S^1$; topological Chern class of $S^1 \hookrightarrow S^3 \to S^2$; Bohr–Sommerfeld / Maslov index; $\mathrm{Spin}(24)/Co_0$; `$d_{\min}(\mathcal{G}_{24}) = 6$`.
- **Verification target:** Existing owners + Milestone 3 (`InfoGeometry.Twistor.CayleyPenroseUnitaryHopf`).

#### Contract C-T4 (Existing Owners): Para-Kähler Split & $\mathbb{Z}_2$-Graded Koszul Superalgebra
- **Claim ID(s):** `GQ-4.5`, `GQ-4.6`
- **Source and exact passage:** `ORIGINAL_REQUEST.md:15` (Theme 4).
- **Carrier and typeclass assumptions:** `[AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]`, `ParaKahlerStructure g omega K`; `ChakravalaGA.Parity`, `[CommRing R]`, `Matrix (Fin 2) (Fin 2) R`.
- **Operations and conventions:** `paraProjectorPlus K = (1/2) • (id + K)`, `paraProjectorMinus K = (1/2) • (id - K)`; `superBracket p q x y = x * y - koszulSign p q • (y * x)`; `superTrace M = M 0 0 - M 1 1`; `berezinian M invD = (M 0 0 - M 0 1 * invD * M 1 0) * invD`.
- **Exact candidate Lean proposition:**
  - `ParaKahlerSymplecticLagrangian.range_plus_lagrangian_data` & `range_minus_lagrangian_data` (`2 * finrank (range (paraProjectorPlus K)) = finrank V`)
  - `Berezinian.super_lu_factorization : factorL M invD * factorH M invD * factorR M invD = M`
  - `WeylBerezinian.odd_anticommutator_superTrace`
- **Existing owner declarations:** `SuperGrassmannian/SuperGrassmannianProjectorBridge.lean`, `Canonical/ParaKahlerSymplecticLagrangian.lean`, `Canonical/ParaKahlerSuperalgebra.lean`, `Algebra/ChakravalaGA.lean`, `Algebra/Z2GradedKoszulTensor.lean`, `Supergeometry/BerezinianDecomposition.lean`, `SuperGrassmannian/WeylBerezinianDeformation.lean` (all `tracked@481ffdb39e`).
- **Required hypotheses not supplied by the source:** Manifold tangent bundle $TM$ integrability; nilpotent Grassmann scalar ring $\Lambda(\theta)$ for $\mathrm{Gr}(m|n, M|N)$ and $\mathrm{Sdet}(I + e^{\hat{Z}})$.
- **Smallest owner-aligned gap:** Bridge `AmariBinarySimplexBridge` / `BipolarCayleyOccupation` / `LogSumExp` / `CartanSouriauMassieu` (**Contract M2**) and unify `DeWittPeirceSuperalgebra` / `ChakravalaGA` / `WeylBerezinianDeformation` / `BerezinianDecomposition` (**Contract M4**).
- **Interpretations or stronger claims explicitly excluded:** $\mathrm{Gr}(m|n, M|N)$ supermanifold construction; complex multivariable $\mathbb{CP}^n$ Fubini–Study Kähler geometry.
- **Verification target:** Milestones 2 & 4 (`SouriauMassieuLogSumExpFisher`, `PeirceDeWittSupertraceBerezinian`).

#### Contract C-T5: Rindler Kinematics, Normalized Modular Time & Unruh Temperature
- **Claim ID(s):** `GQ-5.1`, `GQ-5.2`
- **Source and exact passage:** `ORIGINAL_REQUEST.md:16` (Theme 5).
- **Carrier and typeclass assumptions:** `RindlerCoordinates`, `RindlerObserver := {a : ℝ // 0 < a}`, `DoubledSpace E`, `Matrix ι ι ℝ` (`[Fintype ι] [Nonempty ι]`).
- **Operations and conventions:** `wedgeBoostParameter τmod = 2 * Real.pi * τmod`; `properTime_of_modularTime obs τmod = (2 * Real.pi * τmod) / obs.a`; `modularPeriod = 1`, `inverseTemperature obs = 2 * Real.pi / obs.a`, `unruhTemperature obs = obs.a / (2 * Real.pi)`.
- **Exact candidate Lean proposition:**
  - `BisognanoWichmannUnification.finite_bisognano_wichmann_souriau_packet` (lightcone invariance + rapidity match + `β = 2π/a` + `T_U = a/(2π) > 0` + finite matrix trace invariance)
  - `AttentionKMSState.attentionDensityMatrix_trace_one` and finite KMS trace boundary
- **Existing owner declarations:** `Canonical/BisognanoWichmannSouriauUnification.lean`, `Canonical/WedgeBoostModularBridge.lean`, `Thermodynamics/UnruhTemperature.lean`, `QuantumContext/AttentionKMSState.lean`, `Superalgebra/TomitaConjugationCPTInvariant.lean` (all `tracked@481ffdb39e`).
- **Required hypotheses not supplied by the source:** Local AQFT net $\mathcal{A}(W_R), \mathcal{A}(W_L)$ on Minkowski Fock space; analytic Tomita–Takesaki operator $\Delta^{it} = e^{-i 2\pi t K_1}$ and anti-unitary $J_W$.
- **Smallest owner-aligned gap:** Specialize `RindlerObserver` at $a = 1$ ($\beta = 2\pi$) and connect directly to `kmsGlide`, `kmsKleinHom`, `ModularCPT`, and `LatticeChannel.cartanSignFlip` (**Contract M5**).
- **Interpretations or stronger claims explicitly excluded:** Infinite-dimensional Bisognano–Wichmann theorem; context-window KMS dynamical quantization onto $\Lambda_{24}$.
- **Verification target:** Milestone 5 (`InfoGeometry.Canonical.BisognanoUnruhKleinCPT`).

#### Contract C-T6: Peirce–DeWitt Split, Klein-Bottle Glide & Fock Bilinear Pairing
- **Claim ID(s):** `GQ-6.1`, `GQ-6.3`, `GQ-6.5`
- **Source and exact passage:** `ORIGINAL_REQUEST.md:17` (Theme 6).
- **Carrier and typeclass assumptions:** `[Ring A]` with `ChiralPeirceSystem A`; `Equiv.Perm (ℝ × ℝ)`, `KleinGroup`, `EndDoubled E := Module.End ℝ (E × E)`; `WavePolynomial ι`.
- **Operations and conventions:** `body X = PL * X * PL + PR * X * PR`, `soul X = PL * X * PR + PR * X * PL`; `kmsGlide β (t, τ) = (-t, τ + β/2)`, `timeShift Δt (t, τ) = (t + Δt, τ)`; `CPT_op (u, α) = (-α, u)`, `moebiusTwist (u, α) = (-α, -u)`.
- **Exact candidate Lean proposition:**
  - `DeWittPeirceSuperalgebra.dewitt_split : X = body X + soul X` and `soul_LR_sq_zero`, `soul_RL_sq_zero`
  - `KleinBottleKMSKeldyshWalsh.kmsKleinHom_wellDefined` and `involution_conjugation_neg_iff_anticomm`
  - `ModularCPT.cpt_vs_moebius_body_soul_holonomy`
  - `RealPolynomialCCR.fockPairing_self_pos`
- **Existing owner declarations:** `Algebra/DeWittPeirceSuperalgebra.lean`, `OperatorAlgebra/PeirceSpine/Basic.lean`, `Algebra/SupermatrixKoszul.lean`, `Topology/KleinBottleKMSKeldyshWalsh.lean`, `Canonical/KleinPresentedGroup.lean`, `SuperGrassmannian/UnorientedSuperGrassmannianCPT.lean`, `Algebra/KleinBottleTwistedCommutantBridge.lean`, `Twistor/RealTwistorFockPairing.lean` (all `tracked@481ffdb39e`).
- **Required hypotheses not supplied by the source:** Smooth quotient manifold $\mathbb{T}^2 / \Omega_{\mathrm{CPT}}$; Hilbert completion $\mathbb{P}(\mathcal{F})$; infinite-dimensional $\mathrm{Str}(e^{\hat{N}\cdot z})$.
- **Smallest owner-aligned gap:** Matrix instantiation of `ChiralPeirceSystem`, Koszul superbracket supertrace vanishing, and LU Berezinian multiplicativity (**Contract M4**); connecting `ModularCPT` / `kmsGlide` / `UnruhTemperature` / `LatticeChannel` (**Contract M5**).
- **Interpretations or stronger claims explicitly excluded:** Smooth Klein-bottle orientifold quotient; projective Hilbert Fock space $[Z_0 : \dots : Z_n]$; anti-unitary Hilbert $J$.
- **Verification target:** Milestones 4 & 5.

#### Contract C-T7: Finite Massieu Potential ($+\ln Z$), Weyl SU(2) Character, & Leech Norm-4 Shell (`196560`)
- **Claim ID(s):** `GQ-7.1`, `GQ-7.2`, `GQ-7.4`
- **Source and exact passage:** `ORIGINAL_REQUEST.md:18` (Theme 7).
- **Carrier and typeclass assumptions:** `CartanSouriauMassieu.Family ι` (`[Fintype ι] [Nonempty ι]`), `ℝ`, `ℂ`, `LeechLattice.numerator` ($\subseteq \mathbb{Z}^{24}$), `constructionBNormFourShell` ($\subseteq \mathbb{R}^{24}$).
- **Operations and conventions:** `CartanSouriauMassieu.massieu F β = Real.log (partition F β)` ($+\ln Z$); `su2Character (exp (I * θ)) m`; `LeechFirstShellCount.scaledFirstShellVector`.
- **Exact candidate Lean proposition:**
  - `SouriauCharacterPartition.massieuPotential_mul : massieuPotential (Z1 * Z2) = massieuPotential Z1 + massieuPotential Z2`
  - `WeylCharacterThetaBridge.character_sin_ratio (hθ : Real.sin θ ≠ 0) : su2Character (Complex.exp (Complex.I * θ)) m = (Real.sin (((m + 1 : ℕ) : ℝ) * θ) : ℂ) / (Real.sin θ : ℂ)`
  - `LeechFirstShellCount.constructionB_normFourShell_ncard : constructionBNormFourShell.ncard = 196560`
- **Existing owner declarations:** `Canonical/SouriauCharacterPartitionBridge.lean`, `Algebraic/CartanSouriauMassieu.lean`, `Algebraic/CartanSouriauMassieuDirectionalCalculus.lean`, `Canonical/WeylCharacterThetaBridge.lean`, `Canonical/Candidates/LeechFirstShellCount.lean`, `Canonical/ViazovskaLeechMoonshineTheta.lean`, `Monster/MonsterMoonshineThermal.lean`, `CFT/VirasoroVOAZeta.lean` (all `tracked@481ffdb39e`).
- **Required hypotheses not supplied by the source:** Kirillov coadjoint-orbit integral formula & Weyl–Kac character formula; convergent modular theta series $\Theta_{\Lambda_{24}}(\beta)$; second shell count `16,773,120`; VOA $V_{\Lambda_{24}}$, $Co_0$, Monster $\mathbb{M}$. Note sign convention: `+\ln Z` vs source `-\ln Z`.
- **Smallest owner-aligned gap:** Equating directional second derivative of `CartanSouriauMassieu.massieu` to `LogSumExpVariance` and `chargeCovariance` quadratic form (addressed in **Contract M2**).
- **Interpretations or stronger claims explicitly excluded:** Orbit integral = supertrace character theorem; convergent Leech theta series; Monstrous Moonshine / VOA $V_{\Lambda_{24}}$.
- **Verification target:** Milestone 2 (`SouriauMassieuLogSumExpFisher`) + existing `tracked@481ffdb39e` owners.

---

### 3.2 Ground-Truth Theorem Contracts for Milestones 2–5 (Coagula Slices)

#### Contract M2: Squashing Logit, LogSumExp Potential & Cartan–Souriau Fisher Metric
- **Claim ID(s):** `GQ-4.1`, `GQ-4.3`, `GQ-7.1`, `GQ-7.2`
- **Source and exact passage:** `ORIGINAL_REQUEST.md:15, 18` ("Squashing logit $\tanh(z/2) = 2\sigma(z) - 1$ ... LogSumExp $\Phi(z)$ as Kähler potential (moment map and Fubini–Study / Fisher metric)"; Massieu potential).
- **Carrier and typeclass assumptions:** `ℝ`; `{ι : Type*} [Fintype ι] [Nonempty ι]`; `F : CartanSouriauMassieu.Family ι`; `β v : Fin 2 → ℝ`; `θ s t z : ℝ`.
- **Operations and conventions:**
  - `AmariBinarySimplexBridge.logistic z = Real.exp z / (1 + Real.exp z)`, `massieu θ = Real.log (1 + Real.exp θ)`, `fisherExp θ = logistic θ * (1 - logistic θ)` (all `+\ln Z` convex convention).
  - `BipolarCrossRatioLog.logistic t = Real.exp t / (1 + Real.exp t)`.
  - `Analytic.logSumExp w a θ = Real.log (∑ i, w i * Real.exp (θ * a i))`, `logSumExpMean`, `logSumExpVariance`.
  - `CartanSouriauMassieu.partition F β = ∑ m, F.weight m * Real.exp (-(∑ a : Fin 2, β a * F.charge m a))`, `massieu F β = Real.log (partition F β)` (`+\ln Z`).
- **Exact candidate Lean propositions (`InfoGeometry.Canonical.SouriauMassieuLogSumExpFisher`):**
  1. `amari_logistic_eq_bipolar_logistic (z : ℝ) : AmariBinarySimplexBridge.logistic z = InfoGeometry.Analysis.BipolarCrossRatioLog.logistic z`
  2. `tanh_half_eq_two_mul_logistic_sub_one (z : ℝ) : Real.tanh (z / 2) = 2 * AmariBinarySimplexBridge.logistic z - 1`
  3. `deriv_tanh_half_eq_two_fisherExp (z : ℝ) : deriv (fun t => Real.tanh (t / 2)) z = 2 * fisherExp z`
  4. `binary_logSumExpPartition_eq` and `amari_massieu_eq_logSumExp (θ : ℝ) : AmariBinarySimplexBridge.massieu θ = InfoGeometry.Analytic.logSumExp ![1, 1] ![0, 1] θ`
  5. `amari_logistic_eq_logSumExpMean (θ : ℝ) : AmariBinarySimplexBridge.logistic θ = logSumExpMean ![1, 1] ![0, 1] θ`
  6. `amari_fisherExp_eq_logSumExpVariance (θ : ℝ) : fisherExp θ = logSumExpVariance ![1, 1] ![0, 1] θ`
  7. `cartan_souriau_directional_partition_eq_logSumExpPartition {ι : Type*} [Fintype ι] [Nonempty ι] (F : Family ι) (β v : Fin 2 → ℝ) (t : ℝ) : CartanSouriauMassieu.partition F (fun a => β a + t * v a) = logSumExpPartition (fun m => unnormalizedWeight F β m) (fun m => -directionalCharge F v m) t` and `cartan_souriau_directional_massieu_eq_logSumExp`
  8. `cartan_souriau_directional_massieu_secondDeriv_eq_logSumExpVariance`, `cartan_souriau_directional_massieu_secondDeriv_eq_covariance {ι : Type*} [Fintype ι] [Nonempty ι] (F : Family ι) (β v : Fin 2 → ℝ) : deriv (fun s => deriv (fun t => CartanSouriauMassieu.massieu F (fun a => β a + t * v a)) s) 0 = ∑ a : Fin 2, ∑ b : Fin 2, v a * chargeCovariance F β a b * v b`, and `cartan_souriau_directional_massieu_secondDeriv_nonneg`
- **Existing owner declarations (`tracked@481ffdb39e`):**
  - `AmariBinarySimplexBridge.logistic`, `massieu`, `fisherExp`, `logistic_eq_half_add_tanh_half`, `deriv_logistic`
  - `BipolarCayleyOccupation.real_polarization_eq_tanh`
  - `Analytic.logSumExp`, `logSumExpPartition`, `logSumExpMean`, `logSumExpVariance`, `logSumExp_secondDeriv_eq_variance`
  - `CartanSouriauMassieu.partition`, `massieu`, `unnormalizedWeight`, `unnormalizedWeight_pos`, `directionalCharge`, `chargeCovariance`, `chargeCovariance_quadratic_eq_expect_sq`
- **Required hypotheses not supplied by the source:** Explicit restriction to 1D scalar parameter $\theta \in \mathbb{R}$ and 1D directional slice $\beta + t v$ of the finite rank-2 family `Family ι`, plus adoption of the repository's `+\ln Z` Massieu sign convention.
- **Smallest owner-aligned gap:** Bridge the duplicate `logistic` definitions between `BipolarCrossRatioLog` and `AmariBinarySimplexBridge`, identify binary `massieu`/`logistic`/`fisherExp` with `logSumExp ![1,1] ![0,1]`, and transport `CartanSouriauMassieu.massieu` directional second derivative through `logSumExp_secondDeriv_eq_variance` to `chargeCovariance`.
- **Interpretations or stronger claims explicitly excluded:** Multivariable complex Hessian / Fubini–Study Kähler metric on $\mathbb{CP}^n$; Harish-Chandra bounded realization theorem; physical rapidity-velocity interpretation.
- **Verification target:** `lean/InfoGeometry/Canonical/SouriauMassieuLogSumExpFisher.lean` (`run_locked_lean.py`, `run_locked_lake_build.py --wait-for-build-lock`, `axiom_check.py`, `vacuity-linter.py`, `proof_proxy_staged_gate.py`, `proof_proxy_diff_gate.py`).

#### Contract M3: Noncommutative $U(2)$ Cayley–Penrose Transform & Hopf Sphere Projection
- **Claim ID(s):** `GQ-3.4`, `GQ-3.6`
- **Source and exact passage:** `ORIGINAL_REQUEST.md:14` ("Cayley–Penrose map $U = (X - iI)(X + iI)^{-1} \in U(2)$ mapping Minkowski events to $\mathbb{CP}^1 \cong S^2$ ... Hopf fibration $S^1 \hookrightarrow S^3 \to S^2$").
- **Carrier and typeclass assumptions:** `ComplexSpacetime := Matrix (Fin 2) (Fin 2) ℂ`; `z0 z1 z2 z3 : ℝ` with `z0^2 + z1^2 + z2^2 + z3^2 = 1`; `RealPuncturedCelestialCone.CelestialSphere`.
- **Operations and conventions:** Noncommutative matrix multiplication in `Matrix (Fin 2) (Fin 2) ℂ` with Hermitian conjugate `Xᴴ`; `cayleyPenrose X := (X - Complex.I • 1) * (X + Complex.I • 1)⁻¹`; `DiracMonopoleHopf.ColorVec3.hopfMap z0 z1 z2 z3`.
- **Exact candidate Lean propositions (`InfoGeometry.Twistor.CayleyPenroseUnitaryHopf`):**
  1. `hermitian_add_I_det_ne_zero (X : ComplexSpacetime) (hX : Xᴴ = X) : (X + Complex.I • (1 : ComplexSpacetime)).det ≠ 0`
  2. `hermitian_add_I_isUnit (X : ComplexSpacetime) (hX : Xᴴ = X) : IsUnit (X + Complex.I • (1 : ComplexSpacetime))`
  3. `cayleyPenrose (X : ComplexSpacetime) : ComplexSpacetime := (X - Complex.I • 1) * (X + Complex.I • 1)⁻¹`
  4. `cayleyPenrose_unitary (X : ComplexSpacetime) (hX : Xᴴ = X) : (cayleyPenrose X)ᴴ * cayleyPenrose X = 1 ∧ cayleyPenrose X * (cayleyPenrose X)ᴴ = 1`
  5. `cayleyPenrose_det_normSq (X : ComplexSpacetime) (hX : Xᴴ = X) : Complex.normSq (cayleyPenrose X).det = 1`
  6. `cayleyPenrose_mul_noncommutative : ∃ X Y : ComplexSpacetime, Xᴴ = X ∧ Yᴴ = Y ∧ cayleyPenrose X * cayleyPenrose Y ≠ cayleyPenrose Y * cayleyPenrose X`
  7. `hopfToCelestialSphere (z0 z1 z2 z3 : ℝ) (hz : z0 ^ 2 + z1 ^ 2 + z2 ^ 2 + z3 ^ 2 = 1) : CelestialSphere` and `hopfToCelestialSphere_eq_infinity_iff : hopfToCelestialSphere z0 z1 z2 z3 hz = infinityPuncture ↔ z2 = 0 ∧ z3 = 0`
- **Existing owner declarations (`tracked@481ffdb39e`):**
  - `TwoTwistorSpinCayley.ComplexSpacetime`, `hermitianCoordinates`, `eq_hermitianCoordinates`
  - `DiracMonopoleHopf.ColorVec3.hopfMap`, `hopf_map_norm_sq_identity`, `hopf_regularizes_dirac_string_denominators`
  - `RealPuncturedCelestialCone.CelestialSphere`, `infinityPuncture`, `eq_infinity_of_third_eq_one`
- **Required hypotheses not supplied by the source:** Explicit $Xᴴ = X$ Hermitian hypothesis on `ComplexSpacetime` and unit-sphere normalization $z_0^2 + z_1^2 + z_2^2 + z_3^2 = 1$.
- **Smallest owner-aligned gap:** Prove unconditional non-vanishing of `det (X + iI)` for every Hermitian $2\times 2$ matrix via `eq_hermitianCoordinates`, deduce two-sided $U(2)$ unitarity preserving matrix multiplication order, and package the normalized Hopf map into `CelestialSphere` with north-pole fiber characterization.
- **Interpretations or stronger claims explicitly excluded:** Conformal compactification of Minkowski space $\mathbb{R}^{1,3} \hookrightarrow U(2)$ closing null rays to $S^1$; topological Chern class of $S^1 \hookrightarrow S^3 \to S^2$; Robinson congruence handedness; Bohr–Sommerfeld / Maslov index.
- **Verification target:** `lean/InfoGeometry/Twistor/CayleyPenroseUnitaryHopf.lean` (full Gate 1 suite).

#### Contract M4: Peirce–DeWitt Supermatrix Split, Koszul Supercommutator Vanishing & Berezinian Exponential Bridge
- **Claim ID(s):** `GQ-4.6`, `GQ-6.1`, `GQ-6.2`
- **Source and exact passage:** `ORIGINAL_REQUEST.md:15, 17` (Berezinian superdeterminant; Peirce decomposition; DeWitt supertrace $\mathrm{Str}$ and Koszul sign rule $(-1)^{|a||b|}$).
- **Carrier and typeclass assumptions:** `Matrix (Fin 2) (Fin 2) R` over `[Ring R]` (for `ChiralPeirceSystem`) and `[CommRing R]` (for Koszul superbracket vanishing & LU factorization); `ℝ` for `Real.exp` diagonal Berezinian.
- **Operations and conventions:** `PL := evenBlock 1 0`, `PR := evenBlock 0 1`; `ChakravalaGA.superBracket p q X Y = X * Y - koszulSign p q • (Y * X)`; `WeylBerezinian.superTrace M = M 0 0 - M 1 1`; `Berezinian.berezinian M invD = (M 0 0 - M 0 1 * invD * M 1 0) * invD`.
- **Exact candidate Lean propositions (`InfoGeometry.Supergeometry.PeirceDeWittSupertraceBerezinian`):**
  1. `mat2ChiralPeirceSystem (R : Type*) [Ring R] : ChiralPeirceSystem (Matrix (Fin 2) (Fin 2) R)` (scoped so global typeclass resolution is unaffected)
  2. `mat2_body_eq_evenPart`, `mat2_soul_eq_oddPart`, `mat2_PL_sub_PR_eq_parityBlock`, `mat2_G_eq_parityBlock`
  3. `superTrace_superBracket_homogeneous {R : Type*} [CommRing R] (p q : ChakravalaGA.Parity) (X Y : Matrix (Fin 2) (Fin 2) R) (hX : match p with | .even => X = evenPart X | .odd => X = oddPart X) (hY : match q with | .even => Y = evenPart Y | .odd => Y = oddPart Y) : superTrace (ChakravalaGA.superBracket (R := R) p q X Y) = 0`
  4. `berezinian_super_lu_mul {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) (invD : R) (hD : M 1 1 * invD = 1) : berezinian (factorL M invD * factorH M invD * factorR M invD) invD = berezinian (factorL M invD) 1 * berezinian (factorH M invD) invD * berezinian (factorR M invD) 1`
  5. `berezinian_exp_evenBlock (a d : ℝ) : berezinian (evenBlock (Real.exp a) (Real.exp d)) (Real.exp (-d)) = Real.exp (superTrace (evenBlock a d))`
- **Existing owner declarations (`tracked@481ffdb39e`):**
  - `DeWittPeirceSuperalgebra.ChiralPeirceSystem`, `body`, `soul`, `dewitt_split`
  - `SupermatrixKoszul.evenBlock`, `oddBlock`, `parityBlock`
  - `ChakravalaGA.Parity`, `koszulSign`, `superBracket`
  - `WeylBerezinian.superTrace`, `evenPart`, `oddPart`, `odd_anticommutator_superTrace`
  - `Berezinian.berezinian`, `factorL`, `factorH`, `factorR`, `super_lu_factorization`, `unipotent_L_berezinian`, `unipotent_R_berezinian`, `diagonal_berezinian`
- **Required hypotheses not supplied by the source:** Explicit $(1|1)$ matrix grading (`evenPart` / `oddPart`), `[CommRing R]` base scalars, and restriction of `Sdet(exp Z) = exp(Str Z)` to diagonal even Cartan blocks `evenBlock a d`.
- **Smallest owner-aligned gap:** Bridge the five separate superalgebra/matrix owners on `Matrix (Fin 2) (Fin 2) R`, extend `odd_anticommutator_superTrace` to all four `ChakravalaGA.superBracket` parity pairs, and prove `berezinian` multiplicativity on `super_lu_factorization` + diagonal exponential bridge.
- **Interpretations or stronger claims explicitly excluded:** $\mathrm{Sdet}(e^Z) = e^{\mathrm{Str}(Z)}$ for non-commuting off-diagonal $(1|1)$ matrices over commutative scalars without Grassmann nilpotency; general $\mathrm{Gr}(m|n, M|N)$ supermanifold; $\mathcal{Z} = \mathrm{Sdet}(I + e^{\hat{Z}})$ for arbitrary dimension.
- **Verification target:** `lean/InfoGeometry/Supergeometry/PeirceDeWittSupertraceBerezinian.lean` (full Gate 1 suite).

#### Contract M5: Bisognano–Wichmann $\beta = 2\pi$ Unruh Glide & Lattice-Channel Cartan Parity
- **Claim ID(s):** `GQ-1.11`, `GQ-5.1`, `GQ-6.3`
- **Source and exact passage:** `ORIGINAL_REQUEST.md:12, 16, 17` (KMS condition at $\beta = 2\pi$; modular conjugation / CPT; Klein-bottle orientifold glide; Voronoi erasure / Cartan sign flips on $\Lambda_{24}$).
- **Carrier and typeclass assumptions:** `RindlerObserver := {a : ℝ // 0 < a}`; `Equiv.Perm (ℝ × ℝ)`; `{E : Type*} [AddCommGroup E] [Module ℝ E]`, `EndDoubled E := Module.End ℝ (E × E)`; `Latent24 := EuclideanSpace ℝ (Fin 24)`.
- **Operations and conventions:** `inverseTemperature obs = (2 * Real.pi) / obs.a`; `kmsGlide β (t, τ) = (-t, τ + β/2)`; `CPT_op`, `moebiusTwist`, `K_op` on `EndDoubled E`; `LatticeChannel.cartanFlipLin c` and `quantizedChannel τ`.
- **Exact candidate Lean propositions (`InfoGeometry.Canonical.BisognanoUnruhKleinCPT`):**
  1. `unitAccelObserver : RindlerObserver := ⟨1, one_pos⟩`, `unitAccel_inverseTemperature : inverseTemperature unitAccelObserver = 2 * Real.pi`, `unitAccel_unruhTemperature : unruhTemperature unitAccelObserver = (2 * Real.pi)⁻¹`
  2. `unruh_kmsGlide_sq (obs : RindlerObserver) (p : ℝ × ℝ) : kmsGlide (inverseTemperature obs) (kmsGlide (inverseTemperature obs) p) = (p.1, p.2 + (2 * Real.pi) / obs.a)`, `unitAccel_kmsGlide_sq`, `unruh_kmsGlide_fixedPointFree`, and `unruh_kmsKleinHom_wellDefined`
  3. `cpt_conjugation_on_endDoubled {E : Type*} [AddCommGroup E] [Module ℝ E] (X : EndDoubled E) : (CPT_op : EndDoubled E) * body X * (-CPT_op) = moebiusTwist * body X * moebiusTwist ∧ (CPT_op : EndDoubled E) * soul X * (-CPT_op) = -(moebiusTwist * soul X * moebiusTwist) ∧ (moebiusTwist : EndDoubled E) * K_op * moebiusTwist = -K_op`
  4. `cartanSignFlip_eq_cartanFlipLin`, `cartanFlipLin_anti_comm_conj_of_anticomm`, `cartanFlipLin_conjugation_neg_iff_anticomm`, `cartanFlipLin_peirce_odd_conjugates_neg`, and `golay_cartan_signFlip_preserves_decode` (`quantizedChannel τ (cartanSignFlip c y) = quantizedChannel τ y` for `c ∈ codeSubmodule`, `τ < 1`, `dist y (golayEmbed m) ^ 2 ≤ τ`)
- **Existing owner declarations (`tracked@481ffdb39e`):**
  - `UnruhTemperature.RindlerObserver`, `inverseTemperature_eq`, `unruhTemperature_eq`
  - `KleinBottleKMSKeldyshWalsh.kmsGlide`, `kmsGlide_sq`, `kmsKleinHom`, `kmsKleinHom_wellDefined`, `involution_conjugation_neg_iff_anticomm`
  - `ModularCPT.EndDoubled`, `CPT_op`, `moebiusTwist`, `K_op`, `cpt_moebius_pin_signatures`, `cpt_vs_moebius_body_soul_holonomy`
  - `LatticeChannel.cartanFlipLin`, `cartanFlipLin_involutive`, `cartanSignFlip`, `golay_drift_immunity`, `golay_cartan_signFlip_invariant`
- **Required hypotheses not supplied by the source:** Explicit specialization $a = 1$ to recover $\beta = 2\pi$; pure `ℝ`-linear involution carrier `EndDoubled E` (rather than anti-unitary Hilbert space); explicit Golay codeword `c ∈ codeSubmodule` and radius bound `τ < 1` for `quantizedChannel` invariance.
- **Smallest owner-aligned gap:** Wire `UnruhTemperature` $\beta = 2\pi/a$ into `kmsGlide` / `kmsKleinHom`, pair `ModularCPT` with `KleinBottleKMSKeldyshWalsh.involution_conjugation_neg_iff_anticomm`, and connect `cartanFlipLin_involutive` + `golay_cartan_signFlip_invariant` directly to `quantizedChannel` equality.
- **Interpretations or stronger claims explicitly excluded:** Infinite-dimensional AQFT local nets $\mathcal{A}(W_R)/\mathcal{A}(W_L)$; Hilbert anti-unitarity of `J_W`; full Bisognano–Wichmann theorem; smooth $\mathbb{T}^2/\Omega_{\mathrm{CPT}}$ quotient; dynamical quantization of attention context windows onto $\Lambda_{24}$.
- **Verification target:** `lean/InfoGeometry/Canonical/BisognanoUnruhKleinCPT.lean` (full Gate 1 suite).

---

## 4. Stage 3 — Causal Poset: Proof-Only Dependency DAG

Every edge `Ni → Nj` below indicates a **genuine Lean `import` / theorem-application dependency** verified in the source files (`HEAD` `481ffdb39e` + Coagula targets M2–M5). Narrative analogies, vocabulary overlaps, and unbridged `[bucket_3_open_debt]` / `interpretation-only` claims are excluded from the proved DAG and listed separately below.

### 4.1 Verified Proof-Dependency DAG

```text
-- Layer 0: Combinatorics, Ring Algebra, and Core Analytical Foundations (HEAD@481ffdb39e)
N01: ExtendedBinaryGolay ([24,12,8] code, d_min = 8)
N02: LeechLattice (numerator = evenBranch ∪ oddBranch)                 depends on N01 (via GolayConstructionA)
N03: BipolarCrossRatioLog (crossRatio01, bipolarLog, logistic)         depends on CayleyCriticalLineCircleBridge
N04: AmariBinarySimplexBridge (logistic, massieu, fisherExp)           depends on Bernoulli, Thermo
N05: LogSumExp (logSumExp, mean, variance, secondDeriv_eq_variance)    depends on Convex.Bregman
N06: CartanSouriauMassieu (Family, partition, massieu, covariance)
N07: TwoTwistorSpinCayley (ComplexSpacetime, eq_hermitianCoordinates)  depends on PerjesConventions
N08: DiracMonopoleStringEliminationHopfQuantization (hopfMap, norm_sq)
N09: RealPuncturedCelestialCone (CelestialSphere, infinityPuncture)    depends on RealMinkowskiCausalOrder, Cl55MinkowskiCelestialSlice
N10: DeWittPeirceSuperalgebra (ChiralPeirceSystem, body, soul, split)
N11: SupermatrixKoszul (evenBlock, oddBlock, parityBlock)
N12: ChakravalaGA (Parity, koszulSign, superBracket)
N13: WeylBerezinianDeformation (superTrace, evenPart, oddPart)
N14: BerezinianDecomposition (berezinian, factorL/H/R, super_lu)
N15: WedgeBoostModularBridge (unruhFlowOfModularTime, roundtrips)      depends on RealTomitaCore, UnruhKMS
N16: KleinPresentedGroup (KleinGroup, kleinRep)
N17: PeirceSpine.Basic (peirce11, peirce00, conePlus, coneMinus, invS)

-- Layer 1: Tracked Domain Bridges & Combinatorial Extensions (HEAD@481ffdb39e)
N18: LatticeChannel (Latent24, quantizedChannel, cartanFlipLin)        depends on N01, N02 (via GolayToLeech, TurynGolayBitwordSyndrome)
N19: LeechTurynCRTAndFiveGradedClosure (e8TripleEmbed, leechCRT)       depends on N02
N20: LeechFirstShellCount (constructionB_normFourShell_ncard = 196560) depends on N01, N02
N21: BipolarCayleyOccupation (fugacityCayley_exp, real_polarization)   depends on N03
N22: BipolarMobiusPunctureEquiv (mobiusPunctureEquiv)                  depends on N03
N23: LogSumExpVariancePositivity (logSumExpVariance_nonneg)            depends on N05
N24: CartanSouriauMassieuDirectionalCalculus (directionalMassieu)      depends on N06
N25: UnruhTemperature (RindlerObserver, β = 2π/a, T_U = a/2π)          depends on N15
N26: BisognanoWichmannSouriauUnification (finite BW-Unruh packet)      depends on N15, N25
N27: KleinBottleKMSKeldyshWalsh (kmsGlide, kmsKleinHom, anticomm)      depends on N16, N17
N28: UnorientedSuperGrassmannianCPT (CPT_op, moebiusTwist, holonomy)   depends on N10

-- Layer 2: Independent HEAD@481ffdb39e Archetype Owners (disjoint modules)
N29: SouriauLieThermodynamics (kksSymplecticForm, metriplectic)
N30: CartanSouriauAffineCocycle (theta_cocycle, affineAction)
N31: SouriauCoadjointOrbitMetriplecticTheorem (conditional 2nd law)
N32: SatoCasimirColimitHierarchy (casimirCharge, cartanDiagonal_comm)
N33: Krein.CartanDecomposition (cartanInvolution, cartanInvolution_lie)
N34: SplitE8RootSystem (splitE8Cartan, 240 roots, e8ChevalleyBasis)
N35: RealInfinityTwistor & TwoTwistorInfinityBlocks (I, (WI)^2 = 0)
N36: RealCelestialPunctureLorentz (S3 Coxeter, Pauli congruence)
N37: BipolarDeckMonodromy & LogCftMonodromy (deck_involutive, Jordan)
N38: TomitaModularMobiusCayleySquashingBridge & Cl55CayleyRoPEBridge
N39: KahlerSouriauInformationBridge & ComplexProjectiveKahlerPotential
N40: SuperGrassmannianProjectorBridge & ParaKahlerSymplecticLagrangian
N41: ParaKahlerSuperalgebra & Z2GradedKoszulTensor
N42: AttentionKMSState & TomitaConjugationCPTInvariant
N43: RealTwistorFockPairing & ProjectiveCountsModularBridge
N44: SouriauCharacterPartitionBridge & WeylCharacterThetaBridge
N45: ViazovskaLeechMoonshineTheta, MonsterMoonshineThermal, VirasoroVOAZeta

-- Layer 3: Coagula Theorem Slices (Milestones 2–5, Gate 1 PASSED)
M02: SouriauMassieuLogSumExpFisher                                     depends on N04, N05, N06, N21, N23
M03: CayleyPenroseUnitaryHopf                                          depends on N07, N08, N09
M04: PeirceDeWittSupertraceBerezinian                                  depends on N10, N11, N12, N13, N14
M05: BisognanoUnruhKleinCPT                                            depends on N18, N25, N26, N27, N28
```

### 4.2 Disconnected Open Debt & Interpretation-Only Nodes (Outside the Proved DAG)

The following items from `ORIGINAL_REQUEST.md:12-18` have **no proving derivation edge** from `N01`–`N45` or `M02`–`M05` at `HEAD` `481ffdb39e`:

- **Theme 1 (`[bucket_3_open_debt]` / `interpretation-only`):** Smooth coadjoint orbit manifolds $\mathcal{O}_\mu \subset \mathfrak{g}^*$; global KKS 2-form; Poincaré mass/spin physical interpretation; arithmetic quotient manifold $G(\mathbb{Z})\backslash G/K$; 63-bit Engram Router Table address format.
- **Theme 2 (`[bucket_3_open_debt]`):** Full $SU(2,2) \to \mathrm{ISO}(1,3)$ stabilizer proof; general $n$-punctured sphere $\mathbb{CP}^1 \setminus \{z_1,\dots,z_n\}$ and moduli $\mathcal{M}_{0,n}$; analytic $\pi_1$ branched-cover monodromy linking Casimir leaves.
- **Theme 3 (`[bucket_3_open_debt]` / `[countermodel_found]`):** General Lie-algebra Cartan conjugation $\mathfrak{p} \to \mathfrak{k}$; Minkowski $U(2)$ conformal compactification closing null rays to $S^1$; Robinson congruence geometry; topological Chern class of $S^1 \hookrightarrow S^3 \to S^2$; Maslov index $\mu$ and Bohr–Sommerfeld quantization $\frac{1}{2\pi}\oint_\gamma \vartheta = n + \frac{\mu}{4}$; $\mathrm{Spin}(24)$ and $Co_0$; `$d_{\min} = 6$` (refuted for $\mathcal{G}_{24}$ where $d_{\min} = 8$, unowned for any $d_{\min} = 6$ CRT code).
- **Theme 4 (`[bucket_3_open_debt]` / `interpretation-only`):** Relativistic rapidity-to-velocity interpretation; general Harish-Chandra bounded domain realization; $\mathbb{CP}^n$ Fubini–Study Kähler metric via complex Hessian + moment map; supermanifold $\mathrm{Gr}(m|n, M|N)$; general $\mathcal{Z} = \mathrm{Sdet}(I + e^{\hat{Z}})$ with Grassmann scalars.
- **Theme 5 (`[bucket_3_open_debt]`):** Infinite-dimensional local AQFT nets $\mathcal{A}(W_R), \mathcal{A}(W_L)$, full Bisognano–Wichmann theorem $\Delta^{it} = e^{-i 2\pi t K_1}$, anti-unitary $J_W$, and dynamical quantization of attention context windows onto $\Lambda_{24}$.
- **Theme 6 (`[bucket_3_open_debt]`):** Smooth quotient orientifold manifold $\mathbb{T}^2 / \Omega_{\mathrm{CPT}}$; Hilbert-space anti-unitary $J A J^{-1} = \pm A^\dagger$; projective Fock space $\mathbb{P}(\mathcal{F})$ homogeneous coordinates $[Z_0 : \dots : Z_n]$ and $\mathcal{Z}(z) = \mathrm{Str}(e^{\hat{N}\cdot z})$.
- **Theme 7 (`[bucket_3_open_debt]` / `[countermodel_found]`):** Kirillov orbit-integral = supertrace = character formula and Weyl–Kac affine character formula; sign convention $\Psi = -\ln Z$ vs `+\ln Z`; convergent Leech theta series $\Theta_{\Lambda_{24}}(\beta)$, second shell count `16,773,120`, VOA $V_{\Lambda_{24}}$, $Co_0$, and Monster group $\mathbb{M}$.

---

## 5. Stage 4 — Coagula: Formalization Summary & Verification Ledger

All four smallest owner-aligned Lean 4 theorem slices specified in `SPEC.md` §3 (Milestones 2–5) passed **all 8 Gate 1 checks** (`orch_1` `GATE_RESULT.md`: `PASS`), with `lean/InfoGeometry.lean` and all 18 sibling `b816b04c` files left untouched and only the 4 target `.lean` modules staged (`git diff --cached --name-only`).

### 5.0 Aggregate Gate 1 Verification Summary (All 4 Modules)

| Check | Command / Tool | Observed Result |
|---|---|---|
| 1. Serialized Lean check | `python3 tools/infra/run_locked_lean.py --wait-for-build-lock <file>.lean` | Exit `0, 0, 0, 0` across all 4 files |
| 2. Serialized Lake build | `python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock <4 modules>` | Exit `0` (`11s`), `Build completed successfully (9915 jobs)`, zero warnings on the 4 target modules |
| 3. Axiom audit (`axiom_check.py`) | `python3 tools/infra/axiom_check.py <4 modules>` | Exit `0`: `Axiom check summary: 4 passed, 0 failed.` |
| 3b. Kernel replay (`axiom_check.lean`) | `flock -x /tmp/info-geometry-build.lock lake env lean --run tools/infra/axiom_check.lean <4 .olean>` | Exit `0`: `15, 18, 13, 16` declarations clean (`All modules passed`) |
| 3c. `#print axioms` | `flock -x /tmp/info-geometry-build.lock lake env lean` across all 39 exported decls | Exit `0`: `[propext, Classical.choice, Quot.sound]` only across all 39 exports |
| 4. Vacuity linter | `python3 scripts/vacuity-linter.py <file>.lean` | Exit `0, 0, 0, 0`: `Honesty score: 1.00`, `Vacuity score: 0.00` on all 4 files (`261, 212, 165, 203` lines) |
| 5. OpenGauss screener | `python3 tools/infra/opengauss_screener.py <file>.lean` | Exit `0, 0, 0, 0`: `0 traps detected` on all 4 files |
| 6. Diff gate | `python3 tools/quality/proof_proxy_diff_gate.py --base HEAD <4 files>` | Exit `0`: `proof_proxy_diff_gate: ok` |
| 7. Staged gate | `python3 tools/quality/proof_proxy_staged_gate.py <4 files>` | Exit `0`: `proof_proxy_staged_gate: ok` (`git diff --cached --name-only` = 4 target files only) |
| 8. Placeholder & header check | `rg -n 'sorry\|admit\|axiom \|native_decide\|unsafe \|partial '` & `head -n 5` | Exit `0`: `NO_MATCHES`; exact 5-line Apache-2.0 header at byte 0 on all 4 files |

### 5.1 Slice M2 — `lean/InfoGeometry/Canonical/SouriauMassieuLogSumExpFisher.lean`
```text
Disposition: [kernel_verified] (all 11 `#print axioms`-checked exports; all 15 module declarations clean in axiom_check.lean); [accepted_limited_scope] (1D scalar / directional Fisher slice; multivariable CP^n Kähler / Harish-Chandra bounded domain remain [bucket_3_open_debt]; adopts +ln Z Massieu convention)
Lean proposition proved: InfoGeometry.Canonical.SouriauMassieuLogSumExpFisher
Owner file and declarations (261 lines; all 15 declarations clean in axiom_check.lean; 11 `#print axioms` footprints = [propext, Classical.choice, Quot.sound]):
  - amari_logistic_eq_bipolar_logistic
  - tanh_half_eq_two_mul_logistic_sub_one
  - deriv_tanh_half_eq_two_fisherExp
  - binary_logSumExpPartition_eq
  - amari_massieu_eq_logSumExp
  - amari_logistic_eq_logSumExpMean
  - amari_fisherExp_eq_logSumExpVariance
  - cartan_souriau_directional_partition_eq_logSumExpPartition
  - cartan_souriau_directional_massieu_eq_logSumExp
  - cartan_souriau_directional_massieu_secondDeriv_eq_logSumExpVariance
  - cartan_souriau_directional_massieu_secondDeriv_eq_covariance
  - cartan_souriau_directional_massieu_secondDeriv_nonneg
Kernel/build command and result:
  - python3 tools/infra/run_locked_lean.py --wait-for-build-lock lean/InfoGeometry/Canonical/SouriauMassieuLogSumExpFisher.lean -> exit 0
  - python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock InfoGeometry.Canonical.SouriauMassieuLogSumExpFisher ... -> exit 0 (9915 jobs, zero warnings on target)
Gate results:
  - tools/infra/axiom_check.py -> InfoGeometry.Canonical.SouriauMassieuLogSumExpFisher: OK (4 passed, 0 failed)
  - tools/infra/axiom_check.lean -> ✓ all 15 declarations clean (PASS)
  - scripts/vacuity-linter.py -> Honesty score: 1.00 / Vacuity score: 0.00 (261 lines, exit 0)
  - tools/infra/opengauss_screener.py -> 0 traps detected (exit 0)
  - tools/quality/proof_proxy_diff_gate.py --base HEAD -> proof_proxy_diff_gate: ok (exit 0)
  - tools/quality/proof_proxy_staged_gate.py -> proof_proxy_staged_gate: ok (exit 0)
  - rg placeholder scan -> NO_MATCHES (exit 0); Apache-2.0 5-line header verified
Assumptions and axiom footprint: [propext, Classical.choice, Quot.sound] only (verified via #print axioms on all 11 exports)
Interpretations not established: multivariable CP^n Fubini–Study Kähler metric; Harish-Chandra bounded domain; Massieu = -ln Z convention (uses +ln Z; see GQ-7.2 [countermodel_found]).
Remaining debt: see Section 4.2 Theme 4 & Theme 7 ([bucket_3_open_debt]).
```

### 5.2 Slice M3 — `lean/InfoGeometry/Twistor/CayleyPenroseUnitaryHopf.lean`
```text
Disposition: [kernel_verified] (all 8 exported declarations); [accepted_limited_scope] (finite 2×2 Hermitian matrix U(2) unitarity & normalized S^3 → S^2 Hopf projection; conformal Minkowski compactification, Chern class, Maslov/Bohr–Sommerfeld, Spin(24)/Co_0 remain [bucket_3_open_debt])
Lean proposition proved: InfoGeometry.Twistor.CayleyPenroseUnitaryHopf
Owner file and declarations (212 lines, all 8 exported declarations #print axioms = [propext, Classical.choice, Quot.sound]):
  - hermitian_add_I_det_ne_zero
  - hermitian_add_I_isUnit
  - cayleyPenrose
  - cayleyPenrose_unitary
  - cayleyPenrose_det_normSq
  - cayleyPenrose_mul_noncommutative
  - hopfToCelestialSphere
  - hopfToCelestialSphere_eq_infinity_iff
Kernel/build command and result:
  - python3 tools/infra/run_locked_lean.py --wait-for-build-lock lean/InfoGeometry/Twistor/CayleyPenroseUnitaryHopf.lean -> exit 0
  - python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock ... InfoGeometry.Twistor.CayleyPenroseUnitaryHopf ... -> exit 0 (9915 jobs, zero warnings on target)
Gate results:
  - tools/infra/axiom_check.py -> InfoGeometry.Twistor.CayleyPenroseUnitaryHopf: OK (4 passed, 0 failed)
  - tools/infra/axiom_check.lean -> ✓ all 18 declarations clean (PASS)
  - scripts/vacuity-linter.py -> Honesty score: 1.00 / Vacuity score: 0.00 (212 lines, exit 0)
  - tools/infra/opengauss_screener.py -> 0 traps detected (exit 0)
  - tools/quality/proof_proxy_diff_gate.py --base HEAD -> proof_proxy_diff_gate: ok (exit 0)
  - tools/quality/proof_proxy_staged_gate.py -> proof_proxy_staged_gate: ok (exit 0)
  - rg placeholder scan -> NO_MATCHES (exit 0); Apache-2.0 5-line header verified
Assumptions and axiom footprint: [propext, Classical.choice, Quot.sound] only (verified via #print axioms on all 8 exports)
Interpretations not established: conformal compactification of R^{1,3} closing null rays to S^1; Robinson congruence; Chern class / Maslov index / Bohr–Sommerfeld quantization; d_min(G_24) = 6 (refuted at d_min = 8; see GQ-3.8 [countermodel_found]).
Remaining debt: see Section 4.2 Theme 3 ([bucket_3_open_debt]).
```

### 5.3 Slice M4 — `lean/InfoGeometry/Supergeometry/PeirceDeWittSupertraceBerezinian.lean`
```text
Disposition: [kernel_verified] (all 7 `#print axioms`-checked exports; all 13 module declarations clean in axiom_check.lean); [accepted_limited_scope] (finite (1|1) matrix Peirce/Koszul supertrace & diagonal exp Berezinian; general Gr(m|n, M|N), Grassmann scalars, and Sdet(I + exp Z) remain [bucket_3_open_debt])
Lean proposition proved: InfoGeometry.Supergeometry.PeirceDeWittSupertraceBerezinian
Owner file and declarations (165 lines; all 13 declarations clean in axiom_check.lean; 7 `#print axioms` footprints = [propext, Classical.choice, Quot.sound]):
  - mat2ChiralPeirceSystem
  - mat2_body_eq_evenPart
  - mat2_soul_eq_oddPart
  - mat2_PL_sub_PR_eq_parityBlock
  - mat2_G_eq_parityBlock
  - superTrace_superBracket_homogeneous
  - berezinian_super_lu_mul
  - berezinian_exp_evenBlock
Kernel/build command and result:
  - python3 tools/infra/run_locked_lean.py --wait-for-build-lock lean/InfoGeometry/Supergeometry/PeirceDeWittSupertraceBerezinian.lean -> exit 0
  - python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock ... InfoGeometry.Supergeometry.PeirceDeWittSupertraceBerezinian ... -> exit 0 (9915 jobs, zero warnings on target)
Gate results:
  - tools/infra/axiom_check.py -> InfoGeometry.Supergeometry.PeirceDeWittSupertraceBerezinian: OK (4 passed, 0 failed)
  - tools/infra/axiom_check.lean -> ✓ all 13 declarations clean (PASS)
  - scripts/vacuity-linter.py -> Honesty score: 1.00 / Vacuity score: 0.00 (165 lines, exit 0)
  - tools/infra/opengauss_screener.py -> 0 traps detected (exit 0)
  - tools/quality/proof_proxy_diff_gate.py --base HEAD -> proof_proxy_diff_gate: ok (exit 0)
  - tools/quality/proof_proxy_staged_gate.py -> proof_proxy_staged_gate: ok (exit 0)
  - rg placeholder scan -> NO_MATCHES (exit 0); Apache-2.0 5-line header verified
Assumptions and axiom footprint: [propext, Classical.choice, Quot.sound] only (verified via #print axioms on all 7 exported theorem/def targets listed in GATE_RESULT.md)
Interpretations not established: Sdet(exp Z) = exp(Str Z) on non-commuting off-diagonal (1|1) blocks without Grassmann nilpotency; Gr(m|n, M|N); Sdet(I + exp Z).
Remaining debt: see Section 4.2 Theme 4 & Theme 6 ([bucket_3_open_debt]).
```

### 5.4 Slice M5 — `lean/InfoGeometry/Canonical/BisognanoUnruhKleinCPT.lean`
```text
Disposition: [kernel_verified] (all 13 exported declarations); [accepted_limited_scope] (finite Rindler β=2π glide, real-linear CPT/Möbius involution, and Λ_24 Cartan flip invariance; infinite-dim AQFT Bisognano–Wichmann theorem and attention-window quantization onto Λ_24 remain [bucket_3_open_debt])
Lean proposition proved: InfoGeometry.Canonical.BisognanoUnruhKleinCPT
Owner file and declarations (203 lines, all 13 exported declarations #print axioms = [propext, Classical.choice, Quot.sound]):
  - unitAccelObserver
  - unitAccel_inverseTemperature
  - unitAccel_unruhTemperature
  - unruh_kmsGlide_sq
  - unitAccel_kmsGlide_sq
  - unruh_kmsGlide_fixedPointFree
  - unruh_kmsKleinHom_wellDefined
  - cpt_conjugation_on_endDoubled
  - cartanSignFlip_eq_cartanFlipLin
  - cartanFlipLin_anti_comm_conj_of_anticomm
  - cartanFlipLin_conjugation_neg_iff_anticomm
  - cartanFlipLin_peirce_odd_conjugates_neg
  - golay_cartan_signFlip_preserves_decode
Kernel/build command and result:
  - python3 tools/infra/run_locked_lean.py --wait-for-build-lock lean/InfoGeometry/Canonical/BisognanoUnruhKleinCPT.lean -> exit 0
  - python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock ... InfoGeometry.Canonical.BisognanoUnruhKleinCPT -> exit 0 (9915 jobs, zero warnings on target)
Gate results:
  - tools/infra/axiom_check.py -> InfoGeometry.Canonical.BisognanoUnruhKleinCPT: OK (4 passed, 0 failed)
  - tools/infra/axiom_check.lean -> ✓ all 16 declarations clean (PASS)
  - scripts/vacuity-linter.py -> Honesty score: 1.00 / Vacuity score: 0.00 (203 lines, exit 0)
  - tools/infra/opengauss_screener.py -> 0 traps detected (exit 0)
  - tools/quality/proof_proxy_diff_gate.py --base HEAD -> proof_proxy_diff_gate: ok (exit 0)
  - tools/quality/proof_proxy_staged_gate.py -> proof_proxy_staged_gate: ok (exit 0)
  - rg placeholder scan -> NO_MATCHES (exit 0); Apache-2.0 5-line header verified
Assumptions and axiom footprint: [propext, Classical.choice, Quot.sound] only (verified via #print axioms on all 13 exports)
Interpretations not established: infinite-dimensional AQFT nets A(W_R)/A(W_L); Hilbert anti-unitarity of J_W; full Bisognano–Wichmann theorem; smooth T^2/Ω_CPT orientifold; context-window KMS quantization onto Λ_24.
Remaining debt: see Section 4.2 Theme 5 & Theme 6 ([bucket_3_open_debt]).
```
