# Nuclear Pairing, Line-Graph Flat Bands, Golay/Leech Contact Geometry, and Feshbach/Peirce Reduction: Epistemic Compilation

## 1. Intake, Provenance, and Checkout Inventory Audit

### 1.1 Source Provenance
- **Supplied intake URL**: `https://chatgpt.com/share/6b1d37e8-1a24-83ed-8ddd-bbec640f2071`
- **Supplied verbatim artifact**: 9-section synthesis (with Preamble/Research Materials table, Section 1 18-row dictionary + Mermaid graph, and Sections 2–9 mathematical claims, numerical tables, pasted Lean snippet `hamiltonian_gram`, and verification claims).
- **Authority rule**: Per `AGENTS.md`, `skills/epistemic-compilation/SKILL.md`, and `docs/EPISTEMIC_COMPILER_FIELD_PROTOCOL.md`, external transcripts, share URLs, and pasted snippets are **intake context only**, never proof authority. Only Lean source in the current checkout, its imported tracked owners, Mathlib, and kernel-checked `run_locked_lean.py` / `run_locked_lake_build.py` outputs establish theorem claims.

### 1.2 Observed Git Checkout State
- **Repository root**: `/home/goutev/repos/info-geometry-lean`
- **Observed `HEAD`**: `481ffdb39ee11ebf61aa48580b7754fb7f2a0039` (`main`: `"Register LatticeChannel in InfoGeometry"`), which is **1 commit ahead** of `007386be80` (`"Add LatticeChannel for L24 Voronoi bottleneck, bit-threshold decoder, and Cartan sign flips"`).
- **Upstream / origin**: `origin/main` and `upstream/main` are at `7d6963d99b` (`"Register TrafficRigidity modules in InfoGeometry"`).
- **Historical link cited in intake §7**: commit `341d4c65fa856074a1add25e72e8805ea6790975` exists in `.git` history (reachable via `remotes/upstream/pr/523`); `lean/InfoGeometry/Physics/NuclearFeshbachReduction.lean` is tracked in `HEAD` (`481ffdb39e`).
- **`lean/InfoGeometry.lean` status**: The 1-line addition `import InfoGeometry.Canonical.LatticeChannel` referenced against `007386be80` is **already committed in `HEAD` (`481ffdb39e`)** (`git diff lean/InfoGeometry.lean` was empty at Phase 1). Neither M1 nor M2 edited `lean/InfoGeometry.lean` and none of the four new `PairContact*` modules were added to it (note: an external/concurrent edit outside this task later added unstaged imports for pre-existing untracked `Golay*` modules to `lean/InfoGeometry.lean` at `2026-12-12 14:42:31 +0200`; per `AGENTS.md`, `lean/InfoGeometry.lean` was left untouched).

### 1.3 Absent External Artifacts, Branches, Commits, and Claimed Lean Modules
Verified absent from the filesystem, `.git` object database, and `git branch -a`:

| Claimed artifact / ref | Kind | Status in `HEAD` (`481ffdb39e`) | Epistemic consequence |
|---|---|---|---|
| `PairingModels.html` | External HTML guide (`sandbox:/workspace/...`) | **ABSENT** | Interactive comparison & claims unverified |
| `PairingModels.bib` | External BibTeX (36 entries) | **ABSENT** | Literature bibliography unverified locally |
| `PairingEvidence.zip` | External source/Python/certificate archive | **ABSENT** | External numerical tables not reproducible from archive |
| `PairContact_increment.patch` | External patch against `cf40ca76` | **ABSENT** | Not applied; external code not imported |
| `Engram-main.*` | External Engram archive | **ABSENT** | External context only |
| `cf40ca76` | Claimed prior local Git revision | **ABSENT** (`git cat-file` fatal) | Non-existent in this repo's `.git` |
| `f762bc157c70caa30dd8efa0cc606e3e41cde6b4` | Claimed local commit in §8 | **ABSENT** (`git cat-file` fatal) | Claimed §8 build/declarations not present |
| `feat/engram-golay-leech` | Claimed local branch in §8 | **ABSENT** (`git branch -a`) | Absent branch |
| `feat/golay-feshbach` | Referenced branch | **ABSENT** (`git branch -a`) | Absent branch |
| `lean/InfoGeometry/Nuclear/LeechPairContact.lean` | Claimed Lean module (§8) | **ABSENT** | Must be re-derived cleanly from tracked owners |
| `lean/InfoGeometry/Nuclear/PairContactGram.lean` | Claimed Lean module (§8) | **ABSENT** | Must be re-derived cleanly from tracked owners |
| `lean/InfoGeometry/Nuclear/PairContactGramAudit.lean` | Claimed Lean module (§8) | **ABSENT** | Must be re-derived cleanly from tracked owners |
| `lean/InfoGeometry/Physics/NuclearFeshbachEnergy.lean` | Absent referenced module | **ABSENT** | Open / not present |
| `lean/InfoGeometry/Physics/NuclearFeshbachPole.lean` | Absent referenced module | **ABSENT** | Open / not present |
| `lean/InfoGeometry/Physics/NuclearFeshbachCertificates.lean` | Absent referenced module | **ABSENT** | Open / not present |
| `lean/InfoGeometry/Canonical/GolayFeshbach.lean` | Absent referenced module | **ABSENT** | Open / not present |
| `lean/InfoGeometry/Nuclear/GolayPairFeshbach.lean` | Absent referenced module | **ABSENT** | Open / not present |

### 1.4 Tracked Owners vs. Pre-Existing Untracked Worktree Files vs. Re-Derived Deliverable B Owners
1. **Tracked `HEAD` (`481ffdb39e`) owners inspected and reused**:
   - **Peirce & Compression Defect**:
     - `lean/InfoGeometry/Core/PeirceDecomposition.lean`
     - `lean/InfoGeometry/Core/PeirceCompressionDefect.lean` *(note: under `Core/`, not `Physics/`)* — owns `compression_mul_defect`, `compression_commutator_defect`, `compression_square_defect`, `compression_square_defect_eq_star_gram`, `compression_square_defect_zero_iff_complementary_corner_zero`, `nonfaithful_star_square_zero_counterexample`, `compression_square_defect_nonneg`, `compression_square_eq_iff_commute`, `compression_mul_iff_commutes`.
     - `lean/InfoGeometry/Core/PeirceCompressionDefectAudit.lean`, `Core/PeirceCompressionCStar.lean`, `Core/PeirceTransferDynamics.lean`.
   - **Feshbach & Complementary Resolvent**:
     - `lean/InfoGeometry/Physics/NuclearFeshbachReduction.lean` — owns `effectiveHamiltonian`, `waveOperator`, `denominator`, `complementary_column`, `complementary_row`, `residual_identity`, `reconstruction_identity`, `eigen_equation_iff`, `reconstruct_eigenvector`, `blockOperator`, `block_eigen_equation_iff`, `two_channel_feshbach`, `complementary_pole_eigenvector`.
     - `lean/InfoGeometry/Physics/NuclearComplementaryResolvent.lean` — owns `kerProjection`, `liftInverse`, `complementShift`, `eigen_equation_iff_of_equiv`, `reconstruct_eigenvector_of_equiv`.
     - `lean/InfoGeometry/Physics/NuclearFeshbachSymmetry.lean` — owns `cornerInverse_unique`, `cornerInverse_commutes`, `commute_waveOperator`, `commute_effectiveHamiltonian`, `commute_resolvent`, `effectiveHamiltonian_star`.
     - `lean/InfoGeometry/Physics/NuclearFeshbachGramBridge.lean` — owns `feshbachCorrection`, `waveOperator_gram_eq_projection_add_correction`, `waveOperator_gram_eq_projection_iff_correction_eq_zero`.
     - `lean/InfoGeometry/Physics/NuclearFeshbachStarRing.lean`, `Physics/NuclearFeshbachCornerCoercivity.lean`, `Physics/NuclearFeshbachConfigurationBridge.lean`.
     - `lean/InfoGeometry/Canonical/FeshbachBoundaryCounterexamples.lean`, `Canonical/FeshbachGramKernelCriterion.lean`, `Canonical/MoorePenrose.lean`, `Canonical/Drazin.lean`.
   - **Nuclear Pairing, `⁶⁴Ge` Valence, CAR & Doubled-Real Blocks**:
     - `lean/InfoGeometry/Physics/NuclearQuasiparticleCARBridge.lean` — owns `QuasiparticleCAR`, `numberOp`, `freeQuasiparticleHamiltonian`, `pairCreation`, `pairAnnihilation`, `pairPauliDefect`, `comm_pairAnnihilation_pairCreation`, `okubo_one_fermion_associative_obstruction`, `totalNumberOp` and its 5-grade Lie algebra (`±2, ±1, 0`).
     - `lean/InfoGeometry/Physics/NuclearPairing.lean` — defines only `pairing_strength := 1`, `pairing_hamiltonian`, `pairing_gap` (does **not** own Johnson graph, SEP generator, line-graph incidence, or spectrum).
     - `lean/InfoGeometry/Physics/NuclearGe64JUN45CARHamiltonian.lean` — owns `JUN45Subshell` (`p3_2, f5_2, p1_2, g9_2`), `capacity_values` `(4, 6, 2, 10)`, `jun45_species_capacity` (`22`), `jun45_total_fermion_modes` (`44`), `ge64_jun45_unconstrained_dim` (`53509225`), `speQ`/`speR`, and 44-mode CAR Hamiltonian (does **not** formalize the `J(11,2) □ J(11,2)` `3025`-state like-particle paired truncation).
     - `lean/InfoGeometry/Physics/NuclearGe64Jun45ValenceSpace.lean` — owns 44-mode `Fin 44` index contract and `4p + 4n` count `8`.
     - `lean/InfoGeometry/Physics/NuclearGe64Valence.lean` — owns `p32Subshell`/`g92Subshell` capacities `4`/`10` and `3⁻` octupole parity.
     - `lean/InfoGeometry/External/Auto/FarneaGe64IsospinMixing.lean` — experimental `64Ge` `E1`/`M2` isospin-mixing ratios only.
     - `lean/InfoGeometry/Algebra/ChiralDoubledRealBlock.lean` — doubled-real `H × H` swap, Krein `η`, and charge clock (does **not** formalize the `2×2` rotation matrix for `e^{-iθ}`).
   - **Golay, Leech, Syndrome, QEC & Engram Routing**:
     - `lean/InfoGeometry/Combinatorics/ExtendedBinaryGolay.lean` — `F₂`, `Message`, `Word23`, `Word24`, `encode`, `code`, `codeSubmodule`, `hammingWeight`, `minimumWeight_encode_finite`, `minimumWeight_eq_eight_finite`, `four_dvd_hammingWeight`, `card_code`.
     - `lean/InfoGeometry/Combinatorics/ExtendedBinaryGolayWeightEnumerator.lean`, `Combinatorics/GolayConstructionA.lean`.
     - `lean/InfoGeometry/Combinatorics/LeechLattice.lean` — `bitLift`, `wordLift`, `coordinateSum`, `evenNumerator`, `oddNumerator`, `numerator`, `scaledRealization`, `normSqNumerator`, `scaledRealization_normSq`, `signed_two_coordinate_vector_has_scaled_norm_four`.
     - `lean/InfoGeometry/Combinatorics/LeechEvenIntegral.lean` — `four_dvd_normSq_sub_weight`, `golayA_four_dvd_normSq`, `numerator_normSq_ge_32_of_ne_zero`, `scaled_normSq_ge_four_of_ne_zero`.
     - `lean/InfoGeometry/Canonical/GolayToLeech.lean` — `golayNumeratorLift`, `golayNumeratorLift_mem`, `golayNumeratorLift_scaled_normSq`.
     - `lean/InfoGeometry/Canonical/TurynGolayBitwordSyndrome.lean` — `golaySyndromeMap`, `ker_golaySyndromeMap`, `golayPrefixMatrix`, `golayPrefixMatrix_det_ne_zero`, `golaySyndromeMap_inj_on_weight_le_three`, `syndromeProj`, `golayCodeProj`.
     - `lean/InfoGeometry/Canonical/LatticeChannel.lean` — `Latent24`, `leechVec`, `golayEmbed`, `extractMessageFromWord`, `extractMessageFromWord_encode`, `boundedSyndromeDecode`, `boundedSyndromeDecode_correct`, `quantizedChannel`, `channel_drift_immunity`, `bitQuantizedChannel_of_sq_lt_half`, `bitQuantizedChannel_of_weight_le_three`, `cartanFlipLin`, `cartanProj`.
     - `lean/InfoGeometry/Canonical/GolayLeechStabilizerCode.lean`, `Quantum/GolayLeechStabilizerCode.lean`.
     - `lean/InfoGeometry/Canonical/KnillLaflammeQEC.lean` — `QuantumCode`, `ErrorOperators`, `knillLaflammeCondition`, `orthogonalKnillLaflamme`, `recoveryChannel`, `canCorrectErrors_orthogonal`.
     - `lean/InfoGeometry/Routing/EngramConditionalMemory.lean` — `deterministicAttention`, `deterministic_lookup_mul_apply`, `scatter_read_gram`.

2. **Pre-existing untracked worktree files (UNTOUCHED & NOT IMPORTED)**:
   - Reported failing in `lake build InfoGeometry`: `Canonical/CartanCylinderWalk.lean`, `Canonical/GolayProtectedWalk.lean`, `Quantum/GolayLogical.lean`, `Combinatorics/GolayOctads.lean`.
   - Other pre-existing untracked Lean files: `Combinatorics/GolayLookup.lean`, `GolayPuncture.lean`, `GolaySextets.lean`, `GolaySystematic.lean`, `LeechBall.lean`, `Quantum/GolayPauli.lean`, `GolayCartan.lean`, `Nuclear/GolayPairTransfer.lean` (which imports `GolayProtectedWalk`), `Nuclear/GolayPairTransferAudit.lean`, `Routing/EngramSyndrome.lean`, `EngramSyndromeAudit.lean`.
   - **Boundary observation on `GolayPairTransfer.lean` (untracked, failing transitive dependency)**: even in that pre-existing untracked file, `pairHam_uniform` only proves the uniform-vector eigenvalue and `pairHam_variational_lower_bound` proves the Rayleigh bound; it does **not** prove the matrix operator identity `H - E_0 I = -G Q`, the excitation spectrum `1 + 11 + 54 = 66`, the line-graph incidence `B^T B = 2I + A`, the 54D/44D subspaces, Leech contact geometry, or `H + δ N_k` Feshbach/Peirce defect diagonals.

3. **Newly re-derived Deliverable B owners (exclusively built on tracked `HEAD` `481ffdb39e` owners + Mathlib)**:
   - `lean/InfoGeometry/Nuclear/PairContactOperator.lean` (M1)
   - `lean/InfoGeometry/Nuclear/PairContactLeechGeometry.lean` (M1)
   - `lean/InfoGeometry/Nuclear/PairContactFeshbachBridge.lean` (M1)
   - `lean/InfoGeometry/Nuclear/PairContactAudit.lean` (M2)

---

## 2. Complete Atomic Claim Ledger (All 9 Sections + Preamble & 18-Row Dictionary)

Status legend (from `skills/epistemic-compilation/SKILL.md`):
- `[kernel_verified]` — exact stated Lean theorem compiled with `{propext, Classical.choice, Quot.sound}` (or fewer).
- `[accepted_limited_scope]` — a smaller / exact finite statement was proved and its boundary is explicit.
- `[bucket_2_conditional]` — depends on explicit unproved or domain-restricted hypotheses.
- `[bucket_3_open_debt]` — requested claim exceeds current owners or depends on absent external artifacts.
- `[countermodel_found]` — requested statement is false, overstrong, or contradicted by checkout evidence.

*(All Deliverable B declarations in `PairContactOperator`, `PairContactLeechGeometry`, `PairContactFeshbachBridge`, and `PairContactAudit` are audited in Section 6 via `#print axioms` and Gate 1.)*

### 2.1 Preamble & Research Materials
| ID | Source ref | Atomic claim | Kind | Owner / target | Label & exact boundary |
|---|---|---|---|---|---|
| PR1 | `ref:5` | Nuclear pairing Hamiltonian, classical exclusion process, quantum walk, flat-band Hamiltonian, and a geometric construction inside the Leech lattice can all be expressed using the same finite configuration space. | Thesis / synthesis | `PairContactOperator.PairConfig`, `PairContactLeechGeometry` | `[accepted_limited_scope]`: holds for the finite configuration set `PairConfig Ω n` (`n = 2`, `Ω ≤ 24`) linking pairing `H`, SEP `Q`, line-graph incidence `B^T B`, and `√2 D_{24}` contact coordinates. A continuous/topological quantum walk on the same carrier is not constructed here (`CartanCylinderWalk` / `GolayProtectedWalk` are untracked and failing). |
| PR2 | `ref:7` | Matched repository against 36 research publications and tested correspondence numerically. | External provenance | Absent `PairingModels.bib` | `[bucket_3_open_debt]`: bibliography and numerical suite are not present in this checkout. |
| PR3 | `ref:13` | `PairingModels.html` contains interactive derivations, references, walk comparison, and Lean declaration index. | External artifact | Absent | `[bucket_3_open_debt]`: file absent from checkout (`sandbox:/workspace/scratch/4e0b821a3ebc/MatchFiles/PairingModels.html`). |
| PR4 | `ref:14` | `PairingModels.bib` contains 36 publications. | External artifact | Absent | `[bucket_3_open_debt]`: file absent from checkout. |
| PR5 | `ref:15` | `PairingEvidence.zip` contains Lean sources, patches, Python experiments, numerical results, and verification certificates. | External artifact | Absent | `[bucket_3_open_debt]`: archive absent from checkout. |
| PR6 | `ref:16` | `PairContact_increment.patch` adds 3 new Lean modules on revision `cf40ca76`. | External artifact | Absent (`cf40ca76` absent) | `[countermodel_found]` for repo presence (`cf40ca76` and patch do not exist in `.git`); `[bucket_3_open_debt]` for external patch contents. |

### 2.2 Section 1: 18-Row Correspondence Dictionary & Synthesis Graph
| ID | Source ref | Atomic claim (concept ↔ established model / correspondence) | Kind | Owner / status in `HEAD` (`481ffdb39e`) | Label & exact boundary |
|---|---|---|---|---|---|
| D1 | `ref:24` | Head–tail decomposition of bitwords ↔ Haar multiresolution analysis (Murtagh, 2006): "Exact finite decomposition". | Cross-domain analogy | No Haar-MRA wavelet transform owner checked in `Nuclear` / `Canonical` | `[bucket_3_open_debt]`: finite dyadic bit-splitting resembles finite Haar scaling on `2^k` vectors, but no explicit Haar MRA basis-change map and orthogonality theorem on `Word24` is formalized. |
| D2 | `ref:25` | Cantor cylinders and branching ↔ Cuntz algebras & wavelet representations (Bratteli–Jørgensen, 1996): "Operator-algebraic". | Cross-domain analogy | Untracked `Canonical/CartanCylinderWalk.lean` fails; no `O_2` Cuntz-isometry relation theorem in tracked owners | `[bucket_3_open_debt]`: requires infinite-dimensional Hilbert-space C*-isometries `S_i^* S_j = δ_{ij} 1, ∑ S_i S_i^* = 1`, which exceed finite matrix/ring owners. |
| D3 | `ref:26` | Tower of `2×2` modules ↔ UHF algebras, spin chains, CAR algebras (Jordan–Wigner): "Algebraic". | Algebraic correspondence | Tracked `Algebra.FiniteSpinAlgebra`, `Canonical.BitwordCliffordPeirceAlgebra` (`jwPlus`), `Physics.NuclearQuasiparticleCARBridge` | `[accepted_limited_scope]`: finite-dimensional `2^N` spin/JW/CAR generators and `QuasiparticleCAR` exist for fixed finite modes; an inductive UHF direct-limit `M_{2^∞}` C*-algebra colimit is not established here. |
| D4 | `ref:27` | Koszul signs and antisymmetric hopping ↔ Graded fermionic tensor products (Szalay et al., 2020): "Exact sign mechanism". | Algebraic theorem | Tracked `Physics.NuclearQuasiparticleCARBridge`; Deliverable B `PairContactOperator` (`pairDag_comm`, `pairAnn_comm`, `pairDag_pairAnn_comm_of_ne`) | `[kernel_verified]` at the finite CAR algebra level (`QuasiparticleCAR` anticommutes single fermions and commutes time-reversed pairs `P_i†, P_j†`); full graded fermionic Fock-space tensor-product isomorphism is `[accepted_limited_scope]` (mode-level CAR verified, general tensor functor not constructed). |
| D5 | `ref:28` | Symmetric and antisymmetric filters ↔ Involution eigenspaces & stabilizer measurements (Knill–Laflamme, 1996): "Exact under correction conditions". | Conditional algebraic correspondence | Tracked `Canonical.LatticeChannel` (`cartanProj`), `Canonical.KnillLaflammeQEC`, `Canonical.TurynGolayBitwordSyndrome` (`syndromeProj`) | `[bucket_2_conditional]`: `cartanProj S (±1)` are orthogonal idempotents for any linear involution `S` (`cartanFlip_projectors`), and `KnillLaflammeQEC.canCorrectErrors_orthogonal` proves recovery *given* `orthogonalKnillLaflamme`; stabilizer measurement equivalence holds only under explicit KL conditions. |
| D6 | `ref:29` | Cancellation through symmetry ↔ Decoherence-free subspaces (Lidar–Chuang–Whaley, 1998): "Exact for specified noise". | Spectral / DFS theorem | Deliverable B `PairContactOperator` (`finrank_ker_pairingHamiltonian_12_2`, `finrank_ker_pairingHamiltonian_inter_slotPhase_12_2`) | `[accepted_limited_scope]`: exact 54D `ker H` and 44D `ker H ∩ ker(Z_k - I)` verified for fixed `k : Fin 12` and uniform pairing `H` + single-site `Z_k`; does NOT extend to arbitrary multi-site phase noise or arbitrary Lindbladian master equations (`⟨H⟩_{Z_1 ψ} = -2G ≠ 0`). |
| D7 | `ref:30` | Protected observables ↔ Operator-algebra QEC (Bény–Kempf–Kribs, 2007): "Exact algebraic criterion". | Algebraic theorem | Tracked `Canonical.KnillLaflammeQEC`; Deliverable B `PairContactFeshbachBridge` (`knillLaflamme_implies_bkk_on_code`, `bkk_comm_iff_defect_cancel`) | `[accepted_limited_scope]`: proved on finite matrices (`QuantumCode`, `ErrorOperators`) for the commutator condition `[A, P_C E_a† E_b P_C] = 0` and its equivalence to zero compression defect; the full BKK duality equivalence with a noiseless subsystem recovery channel is `[bucket_3_open_debt]`. |
| D8 | `ref:31` | Forward and backward quantum walks ↔ Chiral quantum walks & topological phases (Cedzich et al., 2019): "Requires additional symmetry and gap hypotheses". | Conditional / open | `Algebra.ChiralDoubledRealBlock` (doubled real `H×H` grading); untracked `CartanCylinderWalk.lean` fails | `[bucket_3_open_debt]`: no unitary chiral quantum-walk evolution operator, spectral gap, or topological bulk/edge invariant is formalized in tracked owners. |
| D9 | `ref:32` | Fractal stabilizers ↔ Haah's commuting Pauli Hamiltonians (Haah, 2012): "Structural research direction". | Research direction | None in tracked `Nuclear` / `Quantum` | `[bucket_3_open_debt]`: explicitly labeled as a structural direction only; no 3D cubic-code polynomial-ring stabilizer model exists. |
| D10 | `ref:33` | Golay-protected quantum words ↔ Quantum Golay CSS code (Paetznick–Reichardt, 2011): "Exact ideal-code correspondence". | Structural / scope-split | Tracked `Canonical.GolayLeechStabilizerCode`, `Quantum.GolayLeechStabilizerCode`, `Combinatorics.ExtendedBinaryGolay` | `[accepted_limited_scope]`: tracked `Quantum.GolayLeechStabilizerCode` proves symplectic isotropy (`golay_stabilizer_commutes`) of the `[24,12,8]`-based Pauli product carrier (`encode(m₁)` `X`, `encode(m₂)` `Z`), while punctured `[[23,1,7]]` CSS logical-qubit encoding and Paetznick–Reichardt fault-tolerance / magic-state distillation are `[bucket_3_open_debt]`. |
| D11 | `ref:34` | Leech-lattice quantum memory ↔ GKP codes (GKP, 2000; Conrad et al., 2021; Burchards, 2025): "Symplectic lattice construction". | Geometric / coding analogy | Tracked `Canonical.LatticeChannel` (`quantizedChannel`, `channel_drift_immunity`, `bitQuantizedChannel_of_sq_lt_half`), `Combinatorics.LeechLattice`, `Combinatorics.LeechEvenIntegral` | `[accepted_limited_scope]`: `LatticeChannel` formalizes classical Euclidean Voronoi (`dist² < 1`) and bitwise (`weight ≤ 3`) Golay/Leech decoding on `ℝ²⁴`; continuous-variable bosonic GKP symplectic quadratures `[q_j, p_k] = i δ_{jk}` and modular stabilizer states on `L²(ℝ²⁴)` are `[bucket_3_open_debt]`. |
| D12 | `ref:35` | Overlapping Engram addresses ↔ Separating hash families & redundant residue codes (Goldreich–Ron–Sudan, 1998): "Exact under joint separation". | Conditional analogy | Tracked `Routing.EngramConditionalMemory` (`deterministicAttention`); untracked `EngramSyndrome.lean` | `[bucket_3_open_debt]`: `EngramConditionalMemory` models deterministic hash lookup `H * W` and Frobenius scatter adjoint, not `(k, l)`-separating hash families or CRT list-decoding bounds. |
| D13 | `ref:36` | Nuclear pair hopping ↔ Degenerate pairing and quasispin (Barbaro et al., 1999): "Exact Hamiltonian match". | Exact finite matrix identity | Deliverable B `PairContactOperator` (`pairingHamiltonian`, `pairingHamiltonian_sub_ground_eq_neg_smul_sep`, `omega12_even_eigenvalues`) | `[kernel_verified]` for the degenerate pairing matrix `-G(nI + A)` on `PairConfig Ω n` matching Barbaro et al. Eq. (24); `su(2)` quasispin Casimir algebra `S_+ S_-` isomorphism on all seniority sectors is `[accepted_limited_scope]` (verified for `n = 2`, `Ω = 12` spectrum `1 + 11 + 54 = 66`). |
| D14 | `ref:37` | Stochastic pair hopping ↔ Bernoulli–Laplace diffusion and symmetric exclusion (Forsström–Jonasson, 2015): "Exact shifted operator". | Exact matrix identity | Deliverable B `PairContactOperator` (`sepGenerator`, `pairingHamiltonian_sub_ground_eq_neg_smul_sep`) | `[kernel_verified]` for the generator shift `H - E₀ I = -G Q` on `PairConfig Ω n`; general-`(Ω, n)` Forsström–Jonasson spectral multiplicity formula and Markov mixing-time bounds are `[accepted_limited_scope]` (`Ω=12, n=2` full spectrum `1 + 11 + 54` proved via `spectral_decomposition_12_2`; general `r ≤ n` proof open). |
| D15 | `ref:38` | Destructive interference on a lattice ↔ Line-graph flat bands (Kollár et al., 2019): "Exact incidence-matrix representation". | Exact matrix factorization | Deliverable B `PairContactOperator` (`incidenceMatrix`, `incidence_transpose_mul_incidence`, `pairingHamiltonian_twoPair_eq_neg_gram`, `fourCycle_in_ker_incidence_and_ham`) | `[kernel_verified]` for `B^T B = 2I + A`, `H = -G B^T B`, `B B^T = (Ω-2)I + J`, and 54D flat-band kernel at `Ω = 12, n = 2`; physical cQED resonator realizations are external context. |
| D16 | `ref:39` | Projection anomaly ↔ Multiplicative domain of quantum channels (Choi–Johnston–Kribs, 2008): "Exact operator defect". | Exact ring/matrix theorem | Tracked `Core.PeirceCompressionDefect` (`compression_mul_defect`, `compression_mul_iff_commutes`); Deliverable B `PairContactFeshbachBridge` | `[accepted_limited_scope]`: exact for compression `X ↦ P X P` in faithful `*`-rings / finite matrices (`D_P(H) = P H R H P`, vanishing iff `[P, H] = 0`); general non-projection CPTP Kraus maps `Φ(X) = ∑ V_i X V_i†` (`Φ(A†A) = Φ(A)†Φ(A)`) are `[bucket_3_open_debt]` (only `isometry_conjugation_mul` and `operator_compression_mul_defect` for single `v` exist). |
| D17 | `ref:40` | Memory generated by eliminated sectors ↔ Mori–Zwanzig projection (Gouasmi–Parish–Duraisamy, 2016): "Dynamical correspondence". | Heuristic / first-moment analogy | Deliverable B `PairContactFeshbachBridge` (`compressionDefect_eq_feshbach_firstMoment`) | `[accepted_limited_scope]` for the algebraic resolvent identity `E(H_eff(E) - PHP) = P H R H P + P H (1-P) H R H P`; time-domain Volterra integro-differential Mori–Zwanzig memory kernel `∫₀ᵗ K(t-s) P(s) ds` is `[bucket_3_open_debt]`. |
| D18 | `ref:41` | Effective nuclear interaction ↔ Feshbach and Bloch–Horowitz reduction (Suzuki et al., 2012): "Existing certified-inverse framework". | Exact algebraic framework | Tracked `Physics.NuclearFeshbachReduction`, `Physics.NuclearComplementaryResolvent`, `Physics.NuclearFeshbachSymmetry` | `[kernel_verified]` for exact idempotent-projected Feshbach / Bloch–Horowitz reduction *conditional on* a supplied complementary inverse `R` satisfying `(1-P)R = R` and `denominator P H E * R = 1 - P` (`eigen_equation_iff`, `reconstruct_eigenvector`). |
| SG1 | `ref:45–62` | Section 1 Mermaid synthesis flowchart linking Binary words → Tensor tower / Golay → Pair operators / Address recovery → Fixed-particle space → Johnson graph → {Pairing, SEP, Leech contacts, Line-graph flat bands} → Protected subspaces / Peirce & Feshbach → Effective dynamics & memory. | Narrative architecture graph | Section 5 Causal DAG below | `[accepted_limited_scope]` for proved algebraic edges (`PairConfig` → Pairing / SEP / `L(K_Ω)` / `√2 D_{24}`, Peirce ↔ Feshbach); `[bucket_3_open_debt]` for unproved edges (`Golay syndrome sectors → Fixed-particle configuration space` has no isometric morphism — in fact §5 Table shows direct Golay lift fails connectivity — and `Effective dynamics and memory` time-evolution). |

### 2.3 Section 2: Nuclear Pairing & Symmetric Exclusion Process
| ID | Source ref | Atomic claim | Kind | Owner / target | Label & exact boundary |
|---|---|---|---|---|---|
| S2.1 | `ref:70–85` | Configuration space `X_{Ω,n} = \binom{\{1,\dots,\Omega\}}{n} = V(J(\Omega, n))` has size `C(Ω, n)` (`66` for `Ω=12, n=2`). | Definition & cardinality | `PairContactOperator`: `PairConfig Ω n`, `card_pairConfig`, `card_pairConfig_12_2` | `[kernel_verified]`. |
| S2.2 | `ref:88–100` | `P_i† = a_i† a_{\bar i}†` and `H = -G ∑_{i,j} P_i† P_j = -G(nI + A)` on `X_{Ω,n}` (matching Barbaro et al. Eq. 24). | CAR pair algebra + matrix representation | `NuclearQuasiparticleCARBridge`; `PairContactOperator` (`pairDag_comm`, `pairAnn_comm`, `pairDag_pairAnn_comm_of_ne`, `pairingHamiltonian`) | `[accepted_limited_scope]`: CAR pair commutation (`[P_i†, P_j†] = 0`, `[P_i, P_j] = 0`, `[P_i†, P_j] = 0` for `i≠j`) and `pairingHamiltonian Ω n G := -G • (n•1 + pairAdjacency Ω n)` are `[kernel_verified]`, while the explicit Fock-space representation isomorphism mapping `∑ P_i† P_j` on `Finset.powersetCard n` to `nI + A` is stated at the matrix level (verified via `quartic_contraction` and pair commutators). |
| S2.3 | `ref:102–108` | Every configuration `S ∈ X_{Ω,n}` has degree `d = n(Ω - n)` possible single-pair transfers. | Combinatorial theorem | `PairContactOperator.pairAdjacency_rowSum` | `[kernel_verified]` (proved unconditionally for `PairConfig Ω n`; note `PairConfig` itself is nonempty iff `n ≤ Ω`, and `rowSum` uses `Finset.card_sdiff_add_card_inter`). |
| S2.4 | `ref:110–128` | Continuous-time SEP generator `Q = A - d I` satisfies `H - E_0 I = -G Q` where `E_0 = -G n (Ω - n + 1)`. | Exact matrix identity | `PairContactOperator`: `sepGenerator`, `groundEnergy`, `pairingHamiltonian_sub_ground_eq_neg_smul_sep` | `[kernel_verified]` for all `Ω n : ℕ` and `G : ℝ` on `Matrix (PairConfig Ω n) (PairConfig Ω n) ℝ` (audited in `witness_twelveSlot_sep_and_spectrum`). |
| S2.5 | `ref:130` | *"I have now formally proved this operator identity in Lean for the repository's twelve-slot model."* | Provenance / verification claim | Absent in `HEAD` (`481ffdb39e`); untracked `GolayPairTransfer.lean` | `[countermodel_found]` for the claim against `HEAD` (`481ffdb39e`): absent in `HEAD`, and even untracked `GolayPairTransfer.lean` only proved the uniform-vector action `pairHam_uniform` rather than the matrix identity `H - E_0 I = -G Q`. Re-derived in `PairContactOperator`. |
| S2.6 | `ref:132–144` | Excitation spectrum `(E_r - E_0)/G = r(Ω - r + 1)`, equivalently `E_r = -G(n - r)(Ω - n - r + 1)` (Forsström–Jonasson / quasispin seniority). | Spectral theorem | `PairContactOperator.spectral_decomposition_12_2` (proved for `Ω=12, n=2`, `r ∈ {0,1,2}`) | `[accepted_limited_scope]`: `[kernel_verified]` for `Ω = 12, n = 2` (`r = 0, 1, 2`); general `(Ω, n, r)` Johnson-scheme / Hahn-polynomial diagonalization is `[bucket_3_open_debt]`. |
| S2.7 | `ref:146–153` | For `Ω = 12, n = 2`, the 66-state spectrum decomposes into: Uniform ground state (mult `1`, `E/G = -22`, `-Q = 0`), Single-slot contrasts (mult `11`, `E/G = -10`, `-Q = 12`), Balanced interference modes (mult `54`, `E/G = 0`, `-Q = 22`). | Exact finite spectral decomposition | `PairContactOperator`: `pairingHamiltonian_mulVec_const`, `singleSlot_contrast_eigenvalue_12_2`, `finrank_ker_pairingHamiltonian_12_2`, `spectral_decomposition_12_2` | `[kernel_verified]` for `G ≠ 0` (`1 + 11 + 54 = 66` orthogonal eigenspace direct sum; audited in `witness_twelveSlot_sep_and_spectrum`). |
| S2.8 | `ref:155–165` | Same spectrum supports Markov diffusion `e^{tQ}` and coherent evolution `e^{-it(H - E_0 I)/\hbar}`. | Dynamical correspondence | No continuous-time `Matrix.exp` semigroup theorem in tracked owners | `[bucket_2_conditional]` / `[bucket_3_open_debt]`: real symmetric spectral decomposition determines both `e^{tQ}` and `e^{-it(H - E_0 I)/\hbar}` mathematically, but matrix exponentials `NormedSpace.exp` are not constructed in Lean here. |
| S2.9 | `ref:166–177` | Doubled real representation `e^{-iθ} ↔ [[cos θ, sin θ], [-sin θ, cos θ]]` connects with internal-phase Clifford construction. | Algebraic isomorphism | `PairContactOperator`: `rotMat`, `rotMat_zero`, `rotMat_add`, `rotMat_orth`, `rotMat_two_pi`; `Algebra.ChiralDoubledRealBlock` | `[accepted_limited_scope]`: `rotMat θ` forms a real orthogonal `SO(2)` homomorphism (`rotMat θ₁ * rotMat θ₂ = rotMat (θ₁ + θ₂)`) representing `e^{-iθ}` (note sign convention `sin θ` in `(0,1)` corresponds to `e^{-iθ}` acting on `(Re, Im)` or `e^{+iθ}` depending on basis convention); `ChiralDoubledRealBlock` separately formalizes `H × H` swap & Krein clock, not `rotMat`. |
| S2.10 | `ref:179` | Coherent evolution starting at one configuration exhibits exact revival at dimensionless time `π`. | Spectral periodicity claim | `PairContactOperator.omega12_even_eigenvalues` | `[accepted_limited_scope]`: since `-Q` has integer eigenvalues `{0, 12, 22}` on `Ω=12, n=2` and all three are **even integers**, `rotMat (π * λ) = 1` for every `λ ∈ {0, 12, 22}` (because `λ π ∈ 2π ℤ`). Note: if `e^{-it(H - E_0 I)/G}` is normalized by `G = 1` (`ħ = 1`), `t = π` gives exact revival (indeed `t = π` is the minimal revival time since `gcd(12, 22) = 2`); this depends on `ħ = G = 1` dimensionless scaling. |
| S2.11 | `ref:179` | Interactive guide demonstrates diffusion approaching equilibrium vs coherent revival. | External numerical/UI claim | Absent `PairingModels.html` | `[bucket_3_open_debt]`: external HTML interactive widget is absent. |

### 2.4 Section 3: Line-Graph Flat Bands & 54D / 44D Subspaces
| ID | Source ref | Atomic claim | Kind | Owner / target | Label & exact boundary |
|---|---|---|---|---|---|
| S3.1 | `ref:185–213` | `J(12,2) = L(K_{12})`, unsigned incidence `B ∈ {0,1}^{12×66}` satisfies `B^T B = 2I + A` and `H = -G B^T B` (line-graph flat-band mechanism). | Exact matrix factorization | `PairContactOperator`: `incidenceMatrix`, `incidence_transpose_mul_incidence`, `pairingHamiltonian_twoPair_eq_neg_gram` | `[kernel_verified]` for all `Ω : ℕ` (`n = 2`), not just `Ω = 12`. |
| S3.2 | `ref:215–254` | 4-cycle state `ψ = (1/2)(|12⟩ - |23⟩ + |34⟩ - |41⟩)` satisfies `B ψ = 0` and `H ψ = 0` (stationary destructive interference). | Concrete eigenstate theorem | `PairContactOperator.fourCycle_in_ker_incidence_and_ham` | `[kernel_verified]` for any 4 distinct indices `i, j, k, l : Fin Ω`. |
| S3.3 | `ref:254` | *"The graded fermionic algebra determines the hopping signs and permits the pair representation."* | Interpretation / qualitative link | `NuclearQuasiparticleCARBridge`; `PairContactOperator` (`pairDag_comm`) | `[accepted_limited_scope]`: CAR anticommutation implies pair operators `[P_i†, P_j] = 0` (`i ≠ j`) with **positive** (`+1`) pair-hopping coefficients in `-G ∑ P_i† P_j`; the alternating `±1` signs of `ψ` come from the *wavefunction amplitudes*, not negative hopping matrix elements. |
| S3.4 | `ref:258–268` | `B B^T = 10 I + 1 1^T`, hence `dim ker H = 66 - 12 = 54`. | Exact matrix & rank-nullity theorem | `PairContactOperator`: `incidence_mul_incidence_transpose`, `finrank_ker_pairingHamiltonian_12_2` | `[kernel_verified]` for `G ≠ 0` (note: if `G = 0`, `H = 0` so `dim ker H = 66`, hence `G ≠ 0` is essential!). |
| S3.5 | `ref:270–280` | Exhaustive alternating 4-cycle enumeration table: `66` configs, `1,485` alternating 4-cycles, `54` independent zero-energy states; `55` configs excluding 1 slot, `990` alternating cycles excluding 1 slot, `44` independent zero-energy states fixed by `Z_k`, `12` slots checked. | Combinatorial & rank table | `PairContactOperator` (`66`, `54`, `44` for ∀ `k : Fin 12`; `55 = C(11,2)`, `1485 = C(12,4)*3`, `990 = C(11,4)*3`) | `[accepted_limited_scope]` / `[kernel_verified]`: the dimensions `66, 54, 44` for all `12` slots `k : Fin 12` are `[kernel_verified]` algebraically; linear-spanning of `ker H` specifically by the 1485 4-cycle vectors (as opposed to rank-nullity on `B`) is a standard graph cycle-space fact, not separately enumerated in `PairContactOperator`. |
| S3.6 | `ref:282–293` | For specified `Z_k`, `dim(ker H ∩ ker(Z_k - I)) = 44`, forming a 44-dimensional decoherence-free subspace (DFS) for single-site phase noise `Z_k` and uniform `H`. | Exact subspace dimension theorem | `PairContactOperator.finrank_ker_pairingHamiltonian_inter_slotPhase_12_2` | `[kernel_verified]` for `G ≠ 0` and every `k : Fin 12`; DFS invariance applies specifically to `{H, Z_k}`. |
| S3.7 | `ref:294` | *"It has enough dimension to accommodate five logical qubits in principle."* | Dimension inequality / encoding proposal | `32 ≤ 44` | `[accepted_limited_scope]` as raw dimension bound `2^5 = 32 ≤ 44`; `[bucket_3_open_debt]` for constructing any logical 5-qubit Pauli algebra or fault-tolerant gate set inside `ker H ∩ ker(Z_k - I)`. |
| S3.8 | `ref:296–306` | Phase sensitivity on the displayed 4-cycle: `⟨H⟩_ψ = 0`, `⟨H⟩_{Z_0 ψ} = 0`, `⟨H⟩_{Z_1 ψ} = -2G`; a different phase site destroys cancellation. | Concrete expectation-value theorem | `PairContactOperator.fourCycle_phase_sensitivity_12_2` | `[kernel_verified]`; confirms DFS fragility outside the designated site `k = 0`. |

### 2.5 Section 4: Golay + Symmetry-Protected Sectors, KL & Bény–Kempf–Kribs
| ID | Source ref | Atomic claim | Kind | Owner / target | Label & exact boundary |
|---|---|---|---|---|---|
| S4.1 | `ref:312–324` | `V† X^f X^e V = δ_{ef} I` for `|e|, |f| ≤ 3`, where `V` embeds into systematic Golay words and `X^e` is binary address translation. | Classical / `X`-only orthogonality | `TurynGolayBitwordSyndrome.golaySyndromeMap_inj_on_weight_le_three`; `LatticeChannel.boundedSyndromeDecode_correct` | `[accepted_limited_scope]`: true for **classical** bit-flip (`X^e`) translations on the 12-dimensional `[24,12,8]` extended Golay code (`2^{12}` codewords, cosets of weight `≤ 3` disjoint). **Scope warning**: on 24 qubits this protects only `X^e` errors, NOT arbitrary 3-qubit Pauli errors (which require e.g. the `[[23,1,7]]` CSS code). |
| S4.2 | `ref:326–348` | Restricting `V` to `W_k` (`Z_k V ψ = V ψ`), Pauli anticommutation gives `Z_k^b X^e V ψ = (-1)^{b e_k} X^e V ψ`, satisfying the ideal Knill–Laflamme criterion for `{Z_k^b X^e : b ∈ {0,1}, |e| ≤ 3}`. | Conditional QEC theorem | Formalized algebraically only in §4 prose; explicit quantum-channel caveat in `ref:368` | `[bucket_2_conditional]` / `[bucket_3_open_debt]`: mathematically valid *provided* `Z_k` acts on a single physical qubit `k` of the 24-qubit embedding (so `Z_k X^e = (-1)^{e_k} X^e Z_k` and `X^f X^e` have disjoint cosets for `|e|,|f| ≤ 3`) AND `Z_k V ψ = V ψ`. However, `W_k` in §3 lives in `ℝ^{66}` (`PairConfig 12 2`), whereas `V` maps into `ℂ^{2^{24}}` (or `ℝ^{2^{24}}`), and as §4 `ref:368` itself admits, no combined 24-qubit quantum-channel implementation is formalized in Lean. |
| S4.3 | `ref:350–356` | Full-observable KL condition `P E_a† E_b P = λ_{ab} P`. | Definition | `Canonical.KnillLaflammeQEC.knillLaflammeCondition` | `[kernel_verified]` (definition & `canCorrectErrors_orthogonal` for orthogonal KL). |
| S4.4 | `ref:358–364` | Operator-algebra QEC (Bény–Kempf–Kribs): for observable algebra `A`, `[A, P E_a† E_b P] = 0`. | Algebraic theorem | `PairContactFeshbachBridge.knillLaflamme_implies_bkk_on_code` | `[kernel_verified]` for the implication `knillLaflammeCondition → bkkAlgebraCondition`; full BKK sufficiency (existence of a CPTP recovery map for any `A` satisfying `[A, P E_a† E_b P] = 0`) is `[bucket_3_open_debt]`. |
| S4.5 | `ref:366` | Commutator formulation `[A, P E_a† E_b P] = 0` connects with projector-anomaly and Peirce-compression machinery. | Exact equivalence | `PairContactFeshbachBridge.bkk_comm_iff_defect_cancel` | `[kernel_verified]` on `Matrix n n ℂ`: commutation with `Q` iff zero `compressionDefect Q (P_C E_a† E_a P_C)` iff vanishing Peirce off-diagonal leakage `(1 - Q) X Q = 0`. |
| S4.6 | `ref:368` | *"A complete quantum-channel implementation of this combined construction remains to be formalized."* | Explicit open-debt disclosure | — | `[bucket_3_open_debt]`: matches our audit exactly. |

### 2.6 Section 5: Leech Lattice Occupation Geometry
| ID | Source ref | Atomic claim | Kind | Owner / target | Label & exact boundary |
|---|---|---|---|---|---|
| S5.1 | `ref:378–382` | Golay coordinates `c(S) = GolayEncode(S)` provide error-correcting redundancy for storage. | Coding construction | `ExtendedBinaryGolay.encode`, `LatticeChannel.boundedSyndromeDecode` | `[kernel_verified]` for arbitrary `Message` (`Fin 12 → F₂`) with weight `≤ 3` bit-flip correction; explicit injective embedding `PairConfig 12 2 ↪ Message` in `PairContactLeechGeometry`. |
| S5.2 | `ref:386–395` | Occupation coordinates `v_S = (4/√8) 1_S = √2 · 1_S ∈ ℝ^{24}` (zero-padded). | Definition | `PairContactLeechGeometry`: `occInt`, `occVec`, `occVec_apply` | `[kernel_verified]`. |
| S5.3 | `ref:397–405` | For even-cardinality `S`, `v_S ∈ √2 D_{24} ⊆ Λ_{24}` under the repository's `1/√8` normalization. | Lattice membership theorem | `PairContactLeechGeometry.occInt_mem_numerator_iff_even` | `[kernel_verified]`: `occInt S ∈ LeechLattice.numerator ↔ Even S.card` (note: `4 · 1_S = evenNumerator 0 (1_S)`, which belongs to `numerator` iff `coordinateSum (1_S) = S.card` is even; scaled by `1/√8`, `(4/√8) 1_S = √2 · 1_S`, matching Conway–Sloane `√2 D_{24} ⊆ Λ_{24}`!). |
| S5.4 | `ref:407–421` | Metric `‖v_S - v_T‖^2 = 2 |S Δ T|`; for `|S| = |T|`, `‖v_S - v_T‖^2 = 4 ↔` exactly one pair transfer. | Exact metric theorem | `PairContactLeechGeometry`: `occ_distSq_symmDiff`, `occ_distSq_four_iff_transfer` | `[kernel_verified]` (audited in `witness_leech_contact_and_golay_recovery`). |
| S5.5 | `ref:423–433` | For two pairs (`n = 2`), `H_{ST} = -(G/2) ⟨v_S, v_T⟩` holds for diagonal, allowed transfers, and forbidden transitions. | Exact Gram identity | `PairContactLeechGeometry.pairingHamiltonian_eq_neg_half_occ_inner` | `[kernel_verified]` for `Ω ≤ 24`, `n = 2`. **Scope warning**: holds strictly for single-species `n = 2` (`J(Ω, 2)`); fails off-diagonally for `⁶⁴Ge` `H_p ⊗ I + I ⊗ H_n` (`S6.4`). |
| S5.6 | `ref:435–444` | Exhaustive table: Occupation Leech lift achieves `660 / 0 / 0` on 66 states and `54,450 / 0 / 0` on 3,025 states across `4,573,800` unordered pairs (`C(3025, 2)`), vs Direct Golay lift (`600/60/765` and `23,409/31,041/896,157`). | Edge-count & external comparison | `PairContactLeechGeometry`: `twelveSlot_edge_count`, `ge64_edge_count`, `ge64_exhaustive_pair_count`, `ge64_leech_adj_iff` | `[kernel_verified]` for Occupation Leech lift `0` missed / `0` false edges (`660`, `54450`, `4573800` exact); `[bucket_3_open_debt]` for the unverified numerical error counts (`600/60/765`, `23409/31041/896157`) of the absent "Direct Golay lift" Python script. |
| S5.7 | `ref:446` | Whether full Leech lattice exceptional symmetries (`Co_0`) provide additional computational advantages is an open question. | Open question | — | `[bucket_3_open_debt]` (explicitly stated as open). |

### 2.7 Section 6: `⁶⁴Ge` Reduced Model (`⁵⁶Ni` Core)
| ID | Source ref | Atomic claim | Kind | Owner / target | Label & exact boundary |
|---|---|---|---|---|---|
| S6.1 | `ref:450–458` | `⁵⁶Ni` core + JUN45 orbitals `p_{3/2}(4→2), f_{5/2}(6→3), p_{1/2}(2→1), g_{9/2}(10→5)` total `22` substates / `11` time-reversed doublets per species. | Combinatorial valence count | `NuclearGe64JUN45CARHamiltonian` (`JUN45Subshell.capacity_values`, `jun45_species_capacity`); `PairContactLeechGeometry.ge64OrbitalDoublets_eq`, `two_mul_ge64OrbitalDoublets_eq` | `[kernel_verified]`. |
| S6.2 | `ref:460–474` | Paired space `H_paired = ℝ^{C(11,2)} ⊗ ℝ^{C(11,2)}` has dimension `55^2 = 3025`. | Definition & dimension | `PairContactLeechGeometry.ge64_capacity` | `[kernel_verified]`. Note: tracked `NuclearGe64JUN45CARHamiltonian` models the unconstrained 44-mode determinant space (`53,509,225`), NOT this `3,025`-state seniority-zero paired truncation. |
| S6.3 | `ref:476–480` | Configuration graph is the Cartesian product `J(11,2) □ J(11,2)`. | Graph structure | `PairContactLeechGeometry`: `ge64Adj`, `ge64_leech_adj_iff` | `[kernel_verified]`. |
| S6.4 | `ref:482–486` | Independent-species pairing Hamiltonian `H = H_p ⊗ I + I ⊗ H_n`. | Matrix definition & ground state | `PairContactLeechGeometry`: `ge64Hamiltonian`, `ge64Hamiltonian_eq`, `ge64_ground_energy` (`-40 G`) | `[kernel_verified]`. **Scope correction**: `H = -G(4 I + A_□)` does **not** equal `-(G/2) ⟨v, w⟩` on off-diagonal neighbors (e.g., `-G` vs `-3G` on a single-species pair hop because the spectator species contributes `+2` to `⟨v, w⟩`). |
| S6.5 | `ref:488–497` | Embedding `11 (p) + 11 (n) + 2 (unused) = 24` places all `3025` states in `√2 D_{24} ⊆ Λ_{24}` with `‖v - w‖^2 = 4 ↔` edge of `J(11,2) □ J(11,2)`. | Exact lattice adjacency embedding | `PairContactLeechGeometry`: `ge64OccSet`, `ge64OccSet_card`, `ge64OccInt_mem_numerator`, `ge64_leech_adj_iff` | `[kernel_verified]` (audited in `witness_ge64_leech_contact`). |
| S6.6 | `ref:499–503` | `3025 < 4096 = 2^{12}`, so the reduced basis fits inside a single classical 12-bit Golay payload. | Capacity inequality | `PairContactLeechGeometry.ge64_capacity` | `[kernel_verified]`. |
| S6.7 | `ref:505–507` | Experiment establishes exact connectivity for the paired truncation; omits orbital splittings, broken pairs, `p-n` interaction, and empirical fitting; insufficient for quantitative `⁶⁴Ge` spectrum prediction. | Explicit physics boundary caveat | — | `[accepted_limited_scope]`: matches tracked `NuclearGe64JUN45CARHamiltonian` (which encodes realistic JUN45 `speQ` splittings and two-body `V`, unlike this degenerate toy benchmark). |

### 2.8 Section 7: Peirce Compression Defect, Feshbach Reduction & Symmetry Breaking `H + δ N_k`
| ID | Source ref | Atomic claim | Kind | Owner / target | Label & exact boundary |
|---|---|---|---|---|---|
| S7.1 | `ref:513–537` | For `P^2 = P = P†`, `R = I - P`, and self-adjoint `H`: `D_P(H) = P H^2 P - (P H P)^2 = P H R H P = (R H P)† (R H P) ⪰ 0`. | Exact operator/matrix theorem | `Core.PeirceCompressionDefect` (`compression_square_defect_eq_star_gram`, `compression_square_defect_nonneg`); `PairContactFeshbachBridge` (`compressionDefect_eq_peirce_gram`, `compressionDefect_quad_nonneg`) | `[kernel_verified]`. |
| S7.2 | `ref:541–549` | Six-discipline interpretation table of `D_P(H)`: (1) Operator algebras (multiplicative-domain defect of compression), (2) Quantum information (leakage from protected subspace), (3) Quantum geometry (energy variance for rank-1 projections), (4) Quantum Zeno dynamics (leading coefficient of short-time escape probability), (5) Mori–Zwanzig theory (initial memory-kernel contribution, generator-dependent sign), (6) Nuclear many-body theory (coupling to complementary model space). | Narrative / cross-disciplinary interpretations | `PeirceCompressionDefect`, `PairContactFeshbachBridge` | `[accepted_limited_scope]` for (1) & (6) as algebraic defect `P H (1-P) H P` and (3) for rank-1 variance `⟨ψ, H^2 ψ⟩ - ⟨ψ, H ψ⟩^2`; `[bucket_3_open_debt]` for (2) CPTP leakage rates, (4) Zeno time-asymptotic expansion `1 - ‖P e^{-itH} P ψ‖^2 = t^2 ⟨D_P(H)⟩ + O(t^4)`, and (5) Mori–Zwanzig Volterra memory kernel. |
| S7.3 | `ref:552–563` | Effective Hamiltonian `H_eff(E) = P H P + P H R (E - R H R)^{-1}_R R H P` is already certified in `NuclearFeshbachReduction.lean` (citing commit `341d4c65fa`). | Existing tracked framework | `Physics.NuclearFeshbachReduction` (`effectiveHamiltonian`, `eigen_equation_iff`, `reconstruct_eigenvector`), `NuclearComplementaryResolvent`, `PairContactFeshbachBridge` (`compressionDefect_eq_feshbach_firstMoment`, `effectiveHamiltonian_unit_complement`) | `[kernel_verified]` (conditional on supplied complementary inverse `R` off complementary poles; commit `341d4c65fa` is in `.git` history `upstream/pr/523` and `NuclearFeshbachReduction` is tracked in `HEAD` `481ffdb39e`). |
| S7.4 | `ref:567` | Uniform 66-state system admits an exact reduction to 3 collective amplitudes for a localized initial configuration `S₀`. | Exact dynamical closure | `PairContactFeshbachBridge.collectiveProj3_comm_pairingHamiltonian` | `[kernel_verified]` for all `66` configurations `S₀ : PairConfig 12 2`: `[P₃(S₀), H] = 0` (`D_{P₃}(H) = 0`). |
| S7.5 | `ref:569–580` | Under `H' = H + δ N_k` across all `792 = 66 × 12` pairs `(S₀, k)`: when `k ∈ S₀` (occupied), `diag(D_{P₃}(H') / δ^2) = (0, 1/4, 0)`; when `k ∉ S₀` (empty), `diag(D_{P₃}(H') / δ^2) = (0, 9/100, 4/25)`. | Exact parametric matrix theorem | `PairContactFeshbachBridge`: `perturbed_compressionDefect_diag_occupied`, `perturbed_compressionDefect_diag_empty` | `[kernel_verified]` **parametrically for all 792 pairs** `(S₀, k)` via shell cardinalities `(1; 10+10; 0+45)` vs `(1; 2+18; 9+36)` (audited in `witness_symmetry_breaking_occupied_and_empty`). |
| S7.6 | `ref:582–584` | Retaining the additional occupation bit restores invariance: refined invariant dimension is `4` when `k ∈ S₀` and `5` when `k ∉ S₀` across all `792` combinations. | Exact invariant-subspace theorem | `PairContactFeshbachBridge`: `refinedProj4_comm_perturbed_occupied`, `refinedProj5_comm_perturbed_empty` | `[kernel_verified]` **parametrically for all 792 pairs** `(S₀, k)`: `P_m^2 = P_m = P_m^T`, `tr(P_4) = 4` / `tr(P_5) = 5`, and `[P_m, H'] = 0` (`compressionDefect P_m H' = 0`). |
| S7.7 | `ref:586` | *"The missing degree of freedom manifests itself through a measurable compression defect. Adding the appropriate binary distinction restores exact reduced dynamics for this perturbation."* | Physical / epistemic interpretation | — | `[accepted_limited_scope]`: true as a summary of the `H + δ N_k` example (`S7.5`–`S7.6`); not a general theorem that every perturbation is closed by a single binary refinement. |

### 2.9 Section 8: Claimed Lean 4 Formalization & Verification Status
| ID | Source ref | Atomic claim | Kind | Owner / target | Label & exact boundary |
|---|---|---|---|---|---|
| S8.1 | `ref:590–594` | Local commit `f762bc157c70caa30dd8efa0cc606e3e41cde6b4` on branch `feat/engram-golay-leech`. | Git provenance claim | Absent in `.git` | `[countermodel_found]` for presence in this checkout (neither commit nor branch exists). |
| S8.2 | `ref:596–600` | Three modules: `Nuclear/LeechPairContact.lean`, `Nuclear/PairContactGram.lean`, `Nuclear/PairContactGramAudit.lean`. | File existence claim | All 3 files absent | `[countermodel_found]` for presence in `HEAD`; re-derived cleanly as `PairContactOperator.lean`, `PairContactLeechGeometry.lean`, `PairContactFeshbachBridge.lean`, `PairContactAudit.lean`. |
| S8.3 | `ref:602–614` | Pasted theorem `hamiltonian_gram` using `Message`, `slots u`, `pairH g (basis v) u`, `point (support u) i`, `overlap_entry`. | Pasted Lean snippet | `slots`, `point`, `pairH`, `overlap_entry` are **absent** from `HEAD` (`481ffdb39e`) | `[bucket_3_open_debt]` as pasted; re-derived cleanly against tracked owners in `PairContactLeechGeometry.pairingHamiltonian_eq_neg_half_occ_inner`. |
| S8.4 | `ref:616–633` | Recovery theorem `d_H(frame(u), a) ≤ 3 ∧ d_H(frame(v), b) ≤ 3 → entry(G, a, b) = some(H_{uv})`. | Pasted recovery theorem | `frame`, `entry` absent from `HEAD`; re-derived as `PairContactLeechGeometry.recoveredPairingEntry_correct` | `[bucket_3_open_debt]` for the absent `PairContactGramAudit.lean` declaration; re-derived and `[kernel_verified]` in Deliverable B (`witness_leech_contact_and_golay_recovery`). |
| S8.5 | `ref:639–647` | Verification table: Lean `4.34.1`, `14` theorems, `9` defs, `23` declarations, `36/36` Lake jobs, independent verification, `3/3` `--wfail`, OpenGauss Gate 4 `3/3`, `0` unapproved axioms. | Verification claim | External build on absent branch `feat/engram-golay-leech` | `[countermodel_found]` as a claim about this checkout's `HEAD`; our **new** Deliverable B verification table is recorded independently in Section 6 (Gate 1). |
| S8.6 | `ref:648–649` | Numerical archive reproduction & interactive evolution comparison passed. | External check claim | Absent `PairingEvidence.zip`, `PairingModels.html` | `[bucket_3_open_debt]` (archives absent). |

### 2.10 Section 9: General Mathematical Principle & Future Target
| ID | Source ref | Atomic claim | Kind | Owner / target | Label & exact boundary |
|---|---|---|---|---|---|
| S9.1 | `ref:659–665` | A. Geometric separation `d(x, y) > 2ε` ensures unique bounded-distance recovery. | Metric packing principle | `LatticeChannel.channel_drift_immunity` (`dist² ≤ τ < 1` from `2 ≤ dist`), `boundedSyndromeDecode_correct` (`wt ≤ 3` from `d_min = 8 > 6`) | `[kernel_verified]` in `LatticeChannel` for `Λ₂₄` (`d_min = 2 > 2·1`) and `𝒢₂₄` (`d_min = 8 > 2·3`). |
| S9.2 | `ref:667–673` | B. Algebraic protection `[A, P E_a† E_b P] = 0` ensures correctability of observable algebra `A`. | QEC condition | `PairContactFeshbachBridge` (`knillLaflamme_implies_bkk_on_code`, `bkk_comm_iff_defect_cancel`) | `[bucket_2_conditional]` / `[accepted_limited_scope]`: `[A, P E_a† E_b P] = 0` is a necessary/sufficient algebraic condition in BKK theory; in Lean we prove `KL → BKK` and `BKK ↔ zero defect`, while constructing a full CPTP recovery channel for non-scalar `P E_a† E_b P` remains `[bucket_3_open_debt]`. |
| S9.3 | `ref:675–689` | C. Dynamical closure `(I-P)HP = 0` preserves retained sector; when violated, `PH(I-P)HP` measures leading defect and Feshbach resolvent describes energy-dependent return. | Exact algebraic framework | `PeirceCompressionDefect`, `NuclearFeshbachReduction`, `PairContactFeshbachBridge` | `[kernel_verified]` for `(I-P)HP = 0 ↔ [P, H] = 0 ↔ D_P(H) = 0` (for self-adjoint `P, H`) and the Feshbach first-moment identity. |
| S9.4 | `ref:691` | Summary synthesis: Golay protects discrete address, Leech represents configuration geometry, Koszul controls exchange, destructive interference creates stationary subspaces, operator-algebra QEC specifies surviving info, Peirce/Feshbach determine eliminated-sector influence. | Narrative summary | Combined Deliverable B modules | `[accepted_limited_scope]`: valid as a high-level index of the proved finite fragments when keeping the carrier boundaries (`Fin 12 → F₂`, `ℝ²⁴`, `PairConfig Ω n`, `QuasiparticleCAR`, `Matrix n n ℝ/ℂ`) distinct. |
| S9.5 | `ref:693` | Proposed next target: *"certified symmetry-adapted nuclear many-body solver, with the compression defect serving as an explicit criterion for when the reduced basis must be enlarged."* | Research proposal | None | `[bucket_3_open_debt]`: future research target, not a completed implementation. |

---

## 3. Explicit Separation of Theorem Candidates vs. Narrative / Physical Interpretations

| Pure mathematical theorem candidate (formalizable carrier & law) | Narrative / physical / cross-domain interpretation (excluded from Lean types) |
|---|---|
| `H - E₀ I = -G Q` on `Matrix (PairConfig Ω n) (PairConfig Ω n) ℝ` | "Nuclear physics and stochastic diffusion are the same system / physical law" |
| `rotMat (π * λ) = 1` for `λ ∈ {0, 12, 22}` | "Coherent nuclear pair evolution revives at time `π` in real nuclei" (requires `ħ = G = 1`, zero single-particle splitting) |
| `dim (ker H ∩ ker(Z_k - I)) = 44 ≥ 32 = 2^5` | "Accommodates five fault-tolerant logical qubits" (no 5-qubit Pauli algebra or gate set constructed) |
| `V† X^f X^e V = δ_{ef} I` (`|e|, |f| ≤ 3`) & `Z_k^b X^e V ψ = (-1)^{b e_k} X^e V ψ` | "Golay + Cartan gives full 3-qubit quantum error correction" (only classical `X`-flips + 1 designated `Z_k` phase flip, no arbitrary `Y`/`Z` errors) |
| `occInt S ∈ LeechLattice.numerator ↔ Even S.card`, `‖v_S - v_T‖^2 = 2 |S Δ T|` | "Exceptional `Co_0` symmetries of `Λ₂₄` accelerate nuclear simulation" (embedding uses only `√2 D_{24} ⊆ Λ_{24}`) |
| `ge64_leech_adj_iff` on `J(11,2) □ J(11,2)` (`3025` states) | "Predicts `⁶⁴Ge` nuclear energy spectrum" (omits orbital splittings, broken pairs, `p-n` interaction, and empirical fitting) |
| `D_P(H) = P H (1 - P) H P = ((1 - P) H P)^T ((1 - P) H P)` | "Quantum Zeno escape rate / Mori–Zwanzig memory kernel / observer awareness" (requires continuous time evolution & stochastic/open-system laws) |
| `diag(D_{P₃}(H + δ N_k) / δ^2) ∈ {(0, 1/4, 0), (0, 9/100, 4/25)}` | "Anomalies measure missing binary distinctions in physical memory" (exact 4D/5D invariant closure holds specifically for `H + δ N_k`) |

---

## 4. Ground-Truth Theorem Contracts (Deliverable B)

### Contract 1: CAR Pair Algebra, `H - E_0 I = -G Q`, Line-Graph Factorization & `54D`/`44D` Subspaces
```text
Claim ID(s): S2.1–S2.4, S2.7, S2.9, S2.10, S3.1–S3.2, S3.4–S3.8
Source and exact passage: supplied_synthesis_reference.md §§2–3 (lines 70–306)
Carrier and typeclass assumptions:
  - Abstract CAR: QuasiparticleCAR ι A with [DecidableEq ι] [Fintype ι] [Ring A] [Algebra ℝ A],
    and doubled modes (m ⊕ m) for pairDag / pairAnn.
  - Configuration space: PairConfig Ω n := {S : Finset (Fin Ω) // S ∈ Finset.powersetCard n Finset.univ}.
  - Operator algebra: Matrix (PairConfig Ω n) (PairConfig Ω n) ℝ (noncommutative matrix ring).
Operations and conventions:
  - pairAdjacency Ω n S T = 1 iff (S.1 \ T.1).card = 1 ∧ (T.1 \ S.1).card = 1 else 0
  - pairingHamiltonian Ω n G = -G • ((n : ℝ) • 1 + pairAdjacency Ω n)
  - sepGenerator Ω n = pairAdjacency Ω n - ((n * (Ω - n) : ℕ) : ℝ) • 1
  - groundEnergy Ω n G = -G * ((n * (Ω - n + 1) : ℕ) : ℝ)
  - incidenceMatrix Ω i S = if i ∈ S.1 then 1 else 0
  - slotPhaseOp Ω k = Matrix.diagonal (fun S => if k ∈ S.1 then (-1 : ℝ) else 1)
Exact candidate Lean propositions:
  - pairingHamiltonian_sub_ground_eq_neg_smul_sep (hn : n ≤ Ω) :
      pairingHamiltonian Ω n G - groundEnergy Ω n G • 1 = -G • sepGenerator Ω n
  - incidence_transpose_mul_incidence :
      (incidenceMatrix Ω)ᵀ * incidenceMatrix Ω = (2 : ℝ) • 1 + pairAdjacency Ω 2
  - pairingHamiltonian_twoPair_eq_neg_gram :
      pairingHamiltonian Ω 2 G = -G • ((incidenceMatrix Ω)ᵀ * incidenceMatrix Ω)
  - finrank_ker_pairingHamiltonian_12_2 (hG : G ≠ 0) : finrank ℝ (ker H) = 54
  - full 1 + 11 + 54 = 66 orthogonal eigenspace decomposition for Ω = 12, n = 2, G ≠ 0
  - finrank_ker_pairingHamiltonian_inter_slotPhase_12_2 (hG : G ≠ 0) (k : Fin 12) :
      finrank ℝ (ker H ⊓ ker (slotPhaseOp 12 k - 1)) = 44
Existing owner declarations: InfoGeometry.Physics.NuclearQuasiparticleCARBridge (QuasiparticleCAR, freeQuasiparticleHamiltonian)
Required hypotheses not supplied by source: n ≤ Ω for row-sum / ground-energy identities; G ≠ 0 for rank-54/44 kernel dimensions (if G = 0, ker H has dimension 66); 0 ≤ G for Rayleigh lower bound.
Smallest owner-aligned gap: NuclearPairing.lean defines only pairing_strength := 1 and lacks PairConfig, pairAdjacency, SEP shift, incidence factorization, and eigenspace dimensions.
Interpretations or stronger claims explicitly excluded: continuous-time Matrix.exp semigroups, 5-qubit logical Pauli gate construction, general-(Ω,n) Johnson-scheme diagonalization, and physical nuclear spectrum fitting.
Verification target: lean/InfoGeometry/Nuclear/PairContactOperator.lean (PairContactAudit.lean + Gate 1).
```

### Contract 2: Occupation Leech Geometry, Golay Gram Recovery & `⁶⁴Ge` `J(11,2) □ J(11,2)` Connectivity
```text
Claim ID(s): S5.1–S5.6, S6.1–S6.6, S8.4
Source and exact passage: supplied_synthesis_reference.md §§5–6, §8 (lines 374–507, 602–634)
Carrier and typeclass assumptions:
  - Leech carrier: GolayConstructionA.IntegerWord24 (Fin 24 → ℤ), LeechLattice.numerator, LeechLattice.scaledRealization (1/√8 scaling).
  - Golay carrier: ExtendedBinaryGolay.Message (Fin 12 → F₂), Word24 (Fin 24 → F₂), LatticeChannel.boundedSyndromeDecode.
  - ⁶⁴Ge carrier: PairConfig 11 2 × PairConfig 11 2, reusing NuclearGe64JUN45CARHamiltonian.JUN45Subshell.
Operations and conventions:
  - occInt S i = if i ∈ S then (4 : ℤ) else 0; occVec S = scaledRealization (occInt S)
  - ge64OccSet Sp Sn = (Sp.1.map cast) ∪ (Sn.1.map (shift +11)) ⊆ Fin 24
  - ge64Adj = Kronecker sum (pairAdjacency 11 2) ⊗ 1 + 1 ⊗ (pairAdjacency 11 2)
  - ge64Hamiltonian Gp Gn = H_p ⊗ 1 + 1 ⊗ H_n
Exact candidate Lean propositions:
  - occInt_mem_numerator_iff_even : occInt S ∈ LeechLattice.numerator ↔ Even S.card
  - occ_distSq_symmDiff : ∑ i, (occVec S i - occVec T i)^2 = 2 * ((symmDiff S T).card : ℝ)
  - occ_distSq_four_iff_transfer (hcard : S.card = T.card) : dist² = 4 ↔ (S\T).card = 1 ∧ (T\S).card = 1
  - pairingHamiltonian_eq_neg_half_occ_inner (hΩ : Ω ≤ 24) : H_{ST} = -(G/2) * ∑ i, occVec S i * occVec T i
  - recoveredPairingEntry_correct (hw₁ ≤ 3, hw₂ ≤ 3) : recoveredPairingEntry G (encode u + e₁) (encode v + e₂) = some (H_{uv})
  - ge64_leech_adj_iff : ∑ i, (occVec (ge64OccSet Sp Sn) i - occVec (ge64OccSet Tp Tn) i)^2 = 4 ↔ ge64Adj (Sp,Sn) (Tp,Tn) = 1
Existing owner declarations: LeechLattice.numerator, LeechLattice.scaledRealization, ExtendedBinaryGolay.encode, LatticeChannel.boundedSyndromeDecode, JUN45Subshell, jun45_species_capacity.
Required hypotheses not supplied by source: Ω ≤ 24 for Fin 24 embedding; n = 2 for the Gram formula H_{ST} = -(G/2)⟨v_S, v_T⟩; single-species vs two-species distinction for ⁶⁴Ge.
Smallest owner-aligned gap: Neither LeechLattice nor LatticeChannel nor NuclearGe64JUN45CARHamiltonian connects occupation sets of PairConfig to numerator, boundedSyndromeDecode, or J(11,2) □ J(11,2).
Interpretations or stronger claims explicitly excluded: Direct Golay lift error statistics (external/absent), H_p⊗I+I⊗H_n = -(G/2)⟨v,w⟩ (false off-diagonally), orbital splittings, broken pairs, p-n interactions, and GKP bosonic Hilbert-space codes.
Verification target: lean/InfoGeometry/Nuclear/PairContactLeechGeometry.lean (PairContactAudit.lean + Gate 1).
```

### Contract 3: Peirce Compression Defect, Feshbach First-Moment, `792`-Pair `H + δ N_k` Refinement & BKK/KL Bridge
```text
Claim ID(s): S4.4–S4.5, S7.1, S7.3–S7.6, S9.2–S9.3
Source and exact passage: supplied_synthesis_reference.md §§4, 7, 9 (lines 350–366, 513–584, 667–689)
Carrier and typeclass assumptions:
  - Peirce / Defect: Matrix n n ℝ (or Matrix (PairConfig 12 2) (PairConfig 12 2) ℝ) reusing PeirceCompressionDefect over [Ring A] [StarRing A].
  - Feshbach: Module.End K V reusing NuclearFeshbachReduction.effectiveHamiltonian & denominator.
  - BKK / KL: QuantumCode n R, ErrorOperators n R over [CommRing R] [StarRing R] (and ℂ for properness) reusing KnillLaflammeQEC.
Operations and conventions:
  - compressionDefect P H := P * (H * H) * P - (P * H * P) * (P * H * P)
  - perturbedPairHam G δ k := pairingHamiltonian 12 2 G + δ • slotNumberOp k
  - collectiveProj3 S₀ := rank-3 projector onto 3-shell vectors around S₀
  - bkkAlgebraCondition code errors A := ∀ a b, A * (P_C E_a† E_b P_C) = (P_C E_a† E_b P_C) * A
Exact candidate Lean propositions:
  - compressionDefect_eq_peirce_gram & compressionDefect_eq_zero_iff_commute (via PeirceCompressionDefect)
  - compressionDefect_eq_feshbach_firstMoment (via NuclearFeshbachReduction.complementary_column)
  - collectiveProj3_comm_pairingHamiltonian (∀ S₀ : PairConfig 12 2)
  - perturbed_compressionDefect_diag_occupied (∀ S₀, k ∈ S₀.1) : diag = (0, δ²/4, 0)
  - perturbed_compressionDefect_diag_empty (∀ S₀, k ∉ S₀.1) : diag = (0, 9δ²/100, 4δ²/25)
  - refinedProj4_comm_perturbed_occupied (tr = 4) & refinedProj5_comm_perturbed_empty (tr = 5)
  - knillLaflamme_implies_bkk_on_code & bkk_comm_iff_defect_cancel
Existing owner declarations: PeirceCompressionDefect.compression_square_defect_eq_star_gram, PeirceCompressionDefect.compression_square_eq_iff_commute, NuclearFeshbachReduction.effectiveHamiltonian, NuclearFeshbachReduction.complementary_column, KnillLaflammeQEC.knillLaflammeCondition, KnillLaflammeQEC.IsCodeState.
Required hypotheses not supplied by source: P² = P, Pᵀ = P, Hᵀ = H for defect positivity/commutation; complementary resolvent (1-P)R = R and denominator P H E * R = 1 - P for Feshbach identity; properness Mᴴ M = 0 → M = 0 (over ℂ/ℝ, false over ZMod 4!).
Smallest owner-aligned gap: Connecting matrix compressionDefect to NuclearFeshbachReduction.effectiveHamiltonian, proving the 792-pair parametric shell decomposition, and bridging KnillLaflammeQEC to BKK commutation & defect cancellation.
Interpretations or stronger claims explicitly excluded: Continuous-time Zeno asymptotics, Mori–Zwanzig Volterra convolution equations, full CPTP recovery-map synthesis for arbitrary BKK algebras, and general perturbation basis-refinement completeness.
Verification target: lean/InfoGeometry/Nuclear/PairContactFeshbachBridge.lean (PairContactAudit.lean + Gate 1).
```

---

## 5. Causal Dependency DAG (Proved Dependencies Only)

Solid edges (`-->`) represent **strict Lean proof/import dependencies** inside tracked `HEAD` (`481ffdb39e`) + Deliverable B. Dashed edges (`-.->`) connect to unproved, absent, or interpretation-only nodes placed **explicitly outside** the proved DAG.

```mermaid
flowchart TD
    subgraph Proved_Core ["Proved Dependency DAG (Tracked HEAD 481ffdb39e + Deliverable B)"]
        CAR["NuclearQuasiparticleCARBridge<br/>(QuasiparticleCAR, 5-grading)"]
        PC["PairConfig Ω n &amp; pairAdjacency<br/>(PairContactOperator)"]
        CAR -->|"pairDag / pairAnn commutators"| PC
        SEP["H - E₀ I = -G Q<br/>&amp; Rayleigh lower bound"]
        LG["BᵀB = 2I + A, H = -G BᵀB<br/>&amp; 4-cycle ker H"]
        SPEC12["Ω=12, n=2 Spectrum 1+11+54=66<br/>&amp; 44D DFS ker H ∩ ker(Zₖ-I)"]
        ROT["Doubled-real SO(2) rotMat<br/>&amp; π-revival on {0,12,22}"]
        PC --> SEP
        PC --> LG
        LG --> SPEC12
        SEP --> ROT

        GOL["ExtendedBinaryGolay<br/>&amp; TurynGolayBitwordSyndrome"]
        LEECH["LeechLattice &amp; LeechEvenIntegral<br/>(numerator, 1/√8 scaling)"]
        LCHAN["Canonical.LatticeChannel<br/>(boundedSyndromeDecode)"]
        GOL --> LEECH
        GOL --> LCHAN
        LEECH --> LCHAN

        JUN["NuclearGe64JUN45CARHamiltonian<br/>(JUN45Subshell: 4,6,2,10 = 22)"]
        OCC["Occupation Leech Lift v_S ∈ √2 D₂₄<br/>‖v_S - v_T‖² = 2|S Δ T| &amp; Gram H_ST"]
        GRAMREC["Golay-Protected Gram Entry Recovery<br/>(wt e₁,e₂ ≤ 3)"]
        GE64["⁶⁴Ge J(11,2) □ J(11,2) (3025 &lt; 4096)<br/>&amp; Leech Adjacency ‖v-w‖² = 4"]
        PC --> OCC
        LEECH --> OCC
        OCC --> GRAMREC
        LCHAN --> GRAMREC
        JUN --> GE64
        OCC --> GE64

        PEIRCE["Core.PeirceCompressionDefect<br/>(D_P(H) = P H (1-P) H P)"]
        FESH["Physics.NuclearFeshbachReduction<br/>(effectiveHamiltonian, denominator)"]
        KL["Canonical.KnillLaflammeQEC<br/>(QuantumCode, knillLaflammeCondition)"]
        DEFBR["compressionDefect = Feshbach 1st Moment<br/>&amp; BKK Commutator ↔ Defect=0"]
        SB792["792-Pair H + δ Nₖ Shell Defect<br/>&amp; Refined 4D/5D Closure"]
        PEIRCE --> DEFBR
        FESH --> DEFBR
        KL --> DEFBR
        PEIRCE --> SB792
        PC --> SB792
    end

    subgraph Outside_Proved_DAG ["Outside Proved DAG (Absent / Unproved / Interpretation-Only)"]
        ABS["Absent §8 Modules &amp; Archives<br/>(LeechPairContact, PairingEvidence.zip, f762bc15)"]
        QCHAN["24-Qubit CPTP Joint (Zₖ, Xᵉ) Channel<br/>&amp; 5-Qubit Logical Algebra"]
        DYN["Continuous e^{tQ} / e^{-itH}, Zeno,<br/>&amp; Mori–Zwanzig Memory"]
        PHYS["Physical ⁶⁴Ge Spectrum Fitting,<br/>GKP Bosonic &amp; Haah Fracton Bridges"]
    end

    SPEC12 -. "dimension 44 ≥ 32 only (no code algebra)" .-> QCHAN
    KL -. "missing 24-qubit channel" .-> QCHAN
    DEFBR -. "algebraic 1st moment only" .-> DYN
    ROT -. "discrete phase only" .-> DYN
    GE64 -. "omits splittings, p-n, broken pairs" .-> PHYS
    ABS -. "absent from checkout" .-> GRAMREC
```

---

## 6. Verification Record and Remaining Open Debt

All four Deliverable B Lean 4 modules were compiled and audited under Lean `v4.34.1` and the checkout's pinned Mathlib (`HEAD` `481ffdb39ee11ebf61aa48580b7754fb7f2a0039`).

### 6.1 Deliverable B Artifact Inventory & Declaration Counts
| Module | Lines | Public theorems | Public defs / abbrevs | `#print axioms` audited |
|---|---:|---:|---:|---:|
| `InfoGeometry.Nuclear.PairContactOperator` | 1,436 | 45 | 15 | 41 |
| `InfoGeometry.Nuclear.PairContactLeechGeometry` | 494 | 19 | 9 | 19 |
| `InfoGeometry.Nuclear.PairContactFeshbachBridge` | 3,335 | 21 | 8 | 21 |
| `InfoGeometry.Nuclear.PairContactAudit` | 282 | 4 | 0 | 4 |
| **Total** | **5,547** | **89** | **32** | **85** |

### 6.2 Gate 1 Verification Commands & Results
1. **Per-file locked Lean elaboration (`tools/infra/run_locked_lean.py`)**:
   - `python3 tools/infra/run_locked_lean.py lean/InfoGeometry/Nuclear/PairContactOperator.lean` — **PASS** (exit `0`, `0` errors, `0` warnings).
   - `python3 tools/infra/run_locked_lean.py lean/InfoGeometry/Nuclear/PairContactLeechGeometry.lean` — **PASS** (exit `0`, `0` errors, `0` warnings).
   - `python3 tools/infra/run_locked_lean.py lean/InfoGeometry/Nuclear/PairContactFeshbachBridge.lean` — **PASS** (exit `0`, `0` errors, `0` warnings).
   - `python3 tools/infra/run_locked_lean.py lean/InfoGeometry/Nuclear/PairContactAudit.lean` — **PASS** (exit `0`, `0` errors, `0` warnings).
2. **Locked Lake module build (`tools/infra/run_locked_lake_build.py`)**:
   - `python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock InfoGeometry.Nuclear.PairContactOperator InfoGeometry.Nuclear.PairContactLeechGeometry InfoGeometry.Nuclear.PairContactFeshbachBridge InfoGeometry.Nuclear.PairContactAudit` — **PASS** (`Build completed successfully (9024 jobs)`, exit `0`; `0` warnings and `0` errors in all four `PairContact*` modules).
   - `python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock --wfail ...` exited `1` solely due to pre-existing linter warnings in historical tracked dependencies (`InfoGeometry.Combinatorics.BinaryCyclicGolayPolynomial`, `ExtendedBinaryGolay`, `KnillLaflammeQEC`, etc.), with `0` warnings emitted by any `PairContact*` module.
3. **Exhaustive `#print axioms` audit (`PairContactAudit.lean`)**:
   - All **85** audited declarations across all four modules depend **exclusively** on subsets of `{propext, Classical.choice, Quot.sound}` (`0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler`, `0` custom axioms).
4. **Semantic vacuity gate (`tools/quality/semantic_vacuity_gate.py --fail-on error`)**:
   - **PASS** (exit `0`, `0` errors across all 4 files; `5` benign `warning/trivial_surface` notices on one-line `rfl`/`simp` helper lemmas `vecHead_cons_val`, `vecTail_cons_val`, `mem_pairOf_slot_iff`, `totalNumber_eq_sum`, `mem_pairOf_iff`).
5. **OpenGauss / staged-gate & scoped lexical axiom scan**:
   - `proof_proxy_staged_gate.check_text` on all 4 files: `0` OpenGauss T1–T17 errors, `0` proxy/vacuity defects, `0` header errors, and `0` imports of pre-existing untracked worktree files (for `PairContactLeechGeometry`, `PairContactFeshbachBridge`, and `PairContactAudit`, `check_text` reports only the expected unstaged-index note that `PairContactOperator`/`PairContactLeechGeometry`/`PairContactFeshbachBridge` are not yet `git add`-staged).
   - Scoped `axiom_audit.scan_file` across all 4 files: `'clean': True`, `total_gaps = 0` (`0` `sorry`, `0` `admit`, `0` `axiom`).
6. **Preservation audit**:
   - `git rev-parse HEAD` remains `481ffdb39ee11ebf61aa48580b7754fb7f2a0039`.
   - None of the pre-existing untracked worktree files (`GolayPairTransfer.lean`, `CartanCylinderWalk.lean`, `GolayProtectedWalk.lean`, `GolayLogical.lean`, `GolayOctads.lean`, etc.) were modified, imported, or deleted.
   - Neither M1 nor M2 edited `lean/InfoGeometry.lean` (an external/concurrent process outside this task modified `lean/InfoGeometry.lean` with unrelated pre-existing `Golay*` imports at `14:42:31 +0200`; left untouched per `AGENTS.md`).

### 6.3 Remaining Open Debt (Repo-Grounded)
1. **External / absent artifacts**: `PairingModels.html`, `PairingModels.bib`, `PairingEvidence.zip`, `PairContact_increment.patch`, `cf40ca76`, `f762bc15...`, `feat/engram-golay-leech`, and the absent module names listed in §1.3 remain outside the repository; only the re-derived Deliverable B modules will carry `[kernel_verified]` status.
2. **24-qubit CPTP quantum channel & 5-qubit logical algebra**: formalizing the combined `(Z_k^b X^e)` channel on `ℂ^{2^{24}}` and constructing a 5-qubit logical Pauli algebra inside the 44D DFS `ker H ∩ ker(Z_k - I)`.
3. **General-`(Ω, n)` Forsström–Jonasson spectral diagonalization**: proving `E_r = -G(n - r)(Ω - n - r + 1)` and multiplicities `C(Ω, r) - C(Ω, r-1)` for arbitrary `r ≤ n ≤ Ω/2` (currently proved completely for `Ω = 12, n = 2`).
4. **Realistic `⁶⁴Ge` physics**: combining the `3,025`-state paired benchmark with JUN45 single-particle splittings (`speQ`), broken-pair (`seniority > 0`) sectors, and `p-n` matrix elements already begun in `NuclearGe64JUN45CARHamiltonian.lean`.
5. **Continuous-time dynamics**: matrix exponential `e^{tQ}` mixing bounds, `e^{-itH}` unitarity, Zeno short-time expansion, and Mori–Zwanzig Volterra memory-kernel equations.
