/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import InfoGeometry.Canonical.CoordinateFreeSouriau
import InfoGeometry.Canonical.CoordinateFreeSouriauDerivation
import InfoGeometry.Canonical.CoordinatelessSouriauCocycleFisherBridge
import InfoGeometry.Canonical.CoordinatelessSouriauKMSBridge
import InfoGeometry.Canonical.ChiralSuperPoincareSouriauBridge
import InfoGeometry.Canonical.DikinMetriplecticCapstone
import InfoGeometry.Canonical.DikinSouriauTrapCapstone
import InfoGeometry.Canonical.SouriauCoadjointOrbitMetriplecticTheorem
import InfoGeometry.Canonical.DiracSouriauDecoupledDrazin
import InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare
import InfoGeometry.Algebra.CuntzLorentzPoincarePresentation
import InfoGeometry.Algebra.CuntzSupergradedSUSY
import InfoGeometry.Algebra.Pin55SplitJordanSpinorEquivarianceSynthesis
import InfoGeometry.Algebra.DeWittPeirceSuperalgebra
import InfoGeometry.SuperGrassmannian.SuperMetriplecticGrassmannian
import InfoGeometry.SuperGrassmannian.KantorTanakaSuperGrassmannian
import InfoGeometry.SuperGrassmannian.ParaKahlerBruhatHorizonBridge
import InfoGeometry.SuperGrassmannian.SuperPoincareSubalgebraObservables
import InfoGeometry.Physics.HfbOrthogonalGrassmannian
import InfoGeometry.Krein.DoubledSpace
import InfoGeometry.Canonical.RealDoubledKreinMirror
import InfoGeometry.Canonical.RealMirrorComplexStructure
import InfoGeometry.Canonical.ChiralBoundarySymplecticBridge
import InfoGeometry.Thermo.OnsagerOperatorClosure
import InfoGeometry.GrandUnification.ArchetypeDictionary
import InfoGeometry.Canonical.SouriauDoubledQuadraticMomentMap
import InfoGeometry.Canonical.SouriauKKSForm
import InfoGeometry.Physics.SouriauLieThermodynamics
import InfoGeometry.Canonical.DrazinSpectralFittingBridge
import InfoGeometry.CFT.NarainTDuality
import InfoGeometry.Canonical.BohrSommerfeldHolonomyQuantization

/-!
# Unified Coordinate-Free Metriplectic–Souriau Bridge

Connects the 18 coordinate-free Souriau, metriplectic, Drazin, Cuntz/SUSY, Pin(5,5)/Jordan,
DeWitt Peirce, and Super-Grassmannian owners together with the clean tracked `InfoGeometry`
owners covering all 5 `stable-consumer/` lanes:
1. `UnifiedKreinHFB`: `HfbOrthogonalGrassmannian`, `DoubledSpace`, `RealDoubledKreinMirror`,
   `RealMirrorComplexStructure`, `ChiralBoundarySymplecticBridge`, `OnsagerOperatorClosure`,
   `FiveGradedSplit55TripotentAndSuperPoincare`, `SuperMetriplecticGrassmannian`,
   `ParaKahlerBruhatHorizonBridge`.
2. `OSpSuperTopologicalMatter`: `KantorTanakaSuperGrassmannian`, `ArchetypeDictionary`,
   `RealDoubledKreinMirror`.
3. `CausalArchetypes`: `ArchetypeDictionary`, `SouriauDoubledQuadraticMomentMap`,
   `SouriauKKSForm`, `SouriauLieThermodynamics`, `OnsagerOperatorClosure`.
4. `SpectralCantorSynthesis`: `DrazinSpectralFittingBridge`, `CuntzSupergradedSUSY`,
   `CuntzLorentzPoincarePresentation`, `DiracSouriauDecoupledDrazin`.
5. `NuclearTDualityArchetypes`: `NarainTDuality`, `BohrSommerfeldHolonomyQuantization`.

Key architectural guarantees:
- Zero new `structure` or `class` declarations; all bridges are constructive definitions and
  structure-free theorems.
- Constructs the block-to-Nambu-to-tripotent embedding `nambuFromBlocks` and
  `nambuToTripotentCore` explicitly, proves Lie-bracket and KKS trace-pairing compatibility inside
  `im(coreProjector)`, and composes directly with `ofMomentImage_full_coadjoint_orbit_metriplectic_theorem`.
- Keeps `H ∈ 𝔤₀` strictly separate from nilpotent `P₀ ∈ 𝔤₊₂` throughout.
-/

set_option autoImplicit false

namespace InfoGeometry.Synthesis.CoordinateFreeMetriplecticSouriauBridge

open Matrix
open InfoGeometry.Canonical.Drazin
open InfoGeometry.Canonical.SouriauCoadjointOrbitMetriplectic
open InfoGeometry.Physics.HfbOrthogonalGrassmannian
open InfoGeometry.SuperGrassmannian
open InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare
open InfoGeometry.Superalgebra.GLpqRootWeightLattices

/-! ## Section 1: Constructed Block-to-Nambu-to-Tripotent Map & Trap T16 Witnesses -/

/-- Constructive block assembly of a `2n × 2n` real Nambu–Gor'kov Hamiltonian `[[h, Δ], [-Δ, -h]]`
from Hermitian single-particle block `h` and skew-symmetric pairing block `Δ`. -/
def nambuFromBlocks {n : ℕ} (h Δ : Matrix (Fin n) (Fin n) ℝ) : NambuMat n :=
  Matrix.fromBlocks h Δ (-Δ) (-h)

/-- If `hᵀ = h` and `Δᵀ = -Δ`, then `nambuFromBlocks h Δ` is a genuine HFB Hamiltonian. -/
theorem nambuFromBlocks_isHfbHamiltonian {n : ℕ} (h Δ : Matrix (Fin n) (Fin n) ℝ)
    (hh : hᵀ = h) (hΔ : Δᵀ = -Δ) :
    IsHfbHamiltonian (nambuFromBlocks h Δ) :=
  hfbHamiltonian_fromBlocks h Δ hh hΔ

/-- Reindexing equivalence between the `(n ⊕ n)` Nambu carrier and `Fin (n + n)`. -/
abbrev nambuToCoreEquiv (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (n + n) :=
  finSumFinEquiv

/-- Explicit representation map embedding `NambuMat n` into the `(n + n | ν)` superalgebra
core block `GLpqSuperalgebra (n + n) ν ℝ`. -/
def nambuToTripotentCore {n ν : ℕ} (X : NambuMat n) : GLpqSuperalgebra (n + n) ν ℝ :=
  Matrix.fromBlocks (Matrix.reindex (nambuToCoreEquiv n) (nambuToCoreEquiv n) X) 0 0 0

theorem nambuToTripotentCore_map_add {n ν : ℕ} (X Y : NambuMat n) :
    nambuToTripotentCore (ν := ν) (X + Y) =
      nambuToTripotentCore X + nambuToTripotentCore Y := by
  unfold nambuToTripotentCore
  rw [Matrix.reindex_apply, Matrix.submatrix_add, Matrix.fromBlocks_add]
  simp [Matrix.reindex_apply]

theorem nambuToTripotentCore_map_smul {n ν : ℕ} (c : ℝ) (X : NambuMat n) :
    nambuToTripotentCore (ν := ν) (c • X) =
      c • nambuToTripotentCore X := by
  unfold nambuToTripotentCore
  rw [Matrix.reindex_apply, Matrix.submatrix_smul, Matrix.fromBlocks_smul]
  simp [Matrix.reindex_apply]

theorem nambuToTripotentCore_map_mul {n ν : ℕ} (X Y : NambuMat n) :
    nambuToTripotentCore (ν := ν) (X * Y) =
      nambuToTripotentCore X * nambuToTripotentCore Y := by
  unfold nambuToTripotentCore
  rw [Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero]
  congr 1
  exact (Matrix.reindexAlgEquiv ℝ ℝ (nambuToCoreEquiv n)).map_mul X Y

theorem nambuToTripotentCore_lieBracket {n ν : ℕ} (X Y : NambuMat n) :
    nambuToTripotentCore (ν := ν) (X * Y - Y * X) =
      nambuToTripotentCore X * nambuToTripotentCore Y -
        nambuToTripotentCore Y * nambuToTripotentCore X := by
  have hneg : nambuToTripotentCore (ν := ν) (-(Y * X)) =
      -(nambuToTripotentCore (ν := ν) (Y * X)) := by
    simpa [neg_one_smul] using nambuToTripotentCore_map_smul (ν := ν) (-1 : ℝ) (Y * X)
  rw [sub_eq_add_neg, nambuToTripotentCore_map_add, hneg,
    nambuToTripotentCore_map_mul, nambuToTripotentCore_map_mul, sub_eq_add_neg]

/-- Balanced-core Drazin projector `P_core = P_+ + P_-` inside `GLpqSuperalgebra (n + n) ν ℝ`. -/
def coreProjector (n ν : ℕ) : GLpqSuperalgebra (n + n) ν ℝ :=
  (glpqRefinedTripotentFrame n ν ℝ).Pp + (glpqRefinedTripotentFrame n ν ℝ).Pm

theorem coreProjector_eq_parityPp (n ν : ℕ) :
    coreProjector n ν = glpqParityPp (n + n) ν ℝ := by
  unfold coreProjector
  change glpqRefinedPp n ν ℝ + glpqRefinedPm n ν ℝ = glpqParityPp (n + n) ν ℝ
  unfold glpqRefinedPp glpqRefinedPm glpqParityPp
  ext u v
  rcases u with i | a <;> rcases v with j | b
  · by_cases hij : i = j
    · subst hij
      by_cases hi : i.val < n
      · have hnot : ¬ (n ≤ i.val) := by omega
        simp [hi, hnot]
      · have hge : n ≤ i.val := by omega
        simp [hi, hge]
    · simp [hij]
  · simp
  · simp
  · simp

theorem coreProjector_idem (n ν : ℕ) :
    coreProjector n ν * coreProjector n ν = coreProjector n ν := by
  rw [coreProjector_eq_parityPp]
  exact (glpqParityTripotentFrame (n + n) ν ℝ).hpp

theorem coreProjector_isDrazinInverse (n ν : ℕ) :
    IsDrazinInverse (coreProjector n ν) (coreProjector n ν) 1 :=
  IsDrazinInverse.of_idempotent (coreProjector_idem n ν)

theorem nambuToTripotentCore_mem_im_P_core {n ν : ℕ} (X : NambuMat n) :
    coreProjector n ν * nambuToTripotentCore (ν := ν) X * coreProjector n ν =
      nambuToTripotentCore X := by
  rw [coreProjector_eq_parityPp]
  unfold glpqParityPp nambuToTripotentCore
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp

theorem nambuToTripotentCore_mul_P0_eq_zero {n ν : ℕ} (X : NambuMat n) :
    nambuToTripotentCore (ν := ν) X * (glpqRefinedTripotentFrame n ν ℝ).P0 = 0 := by
  rw [glpqRefinedTripotentFrame_P0_eq]
  unfold nambuToTripotentCore
  rw [Matrix.fromBlocks_multiply]
  simp [Matrix.fromBlocks_zero]

theorem nambuToTripotentCore_mem_glpqEvenPart {n ν : ℕ} (X : NambuMat n) :
    glpqEvenPart (nambuToTripotentCore (ν := ν) X) = nambuToTripotentCore X := by
  unfold glpqEvenPart nambuToTripotentCore
  ext u v
  rcases u with i | a <;> rcases v with j | b <;> simp

theorem nambuToTripotentCore_trace {n ν : ℕ} (X : NambuMat n) :
    Matrix.trace (nambuToTripotentCore (ν := ν) X) = Matrix.trace X := by
  unfold nambuToTripotentCore
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Finset.sum_const_zero, add_zero,
    Matrix.reindex_apply, Matrix.submatrix_apply]
  exact (Equiv.sum_comp (nambuToCoreEquiv n).symm (fun i => X i i)).trans
    (Fintype.sum_sum_type (fun i => X i i))

theorem nambuToTripotentCore_liePoisson {n ν : ℕ} (R A B : NambuMat n) :
    Matrix.trace
        (nambuToTripotentCore (ν := ν) R *
          (nambuToTripotentCore (ν := ν) A * nambuToTripotentCore (ν := ν) B -
            nambuToTripotentCore (ν := ν) B * nambuToTripotentCore (ν := ν) A)) =
      liePoisson R A B := by
  rw [← nambuToTripotentCore_lieBracket, ← nambuToTripotentCore_map_mul,
    nambuToTripotentCore_trace]
  rfl

/-- Explicit Trap T16 non-commutativity witness for `NambuMat 1`. -/
theorem nambuMat_noncomm_witness :
    let A : NambuMat 1 := Matrix.fromBlocks 1 0 0 0
    let B : NambuMat 1 := Matrix.fromBlocks 0 1 0 0
    A * B ≠ B * A := by
  intro A B h
  have h01 := congrFun (congrFun h (Sum.inl 0)) (Sum.inr 0)
  have hL : (A * B) (Sum.inl 0) (Sum.inr 0) = 1 := by
    simp [A, B, Matrix.fromBlocks_multiply]
  have hR : (B * A) (Sum.inl 0) (Sum.inr 0) = 0 := by
    simp [A, B, Matrix.fromBlocks_multiply]
  rw [hL, hR] at h01
  norm_num at h01

/-- Explicit Trap T16 non-commutativity witness transported to `GLpqSuperalgebra (1 + 1) 0 ℝ`. -/
theorem glpqSuperalgebra_noncomm_witness :
    let A : NambuMat 1 := Matrix.fromBlocks 1 0 0 0
    let B : NambuMat 1 := Matrix.fromBlocks 0 1 0 0
    nambuToTripotentCore (ν := 0) A * nambuToTripotentCore (ν := 0) B ≠
      nambuToTripotentCore (ν := 0) B * nambuToTripotentCore (ν := 0) A := by
  intro A B h
  have h01 := congrFun (congrFun h (Sum.inl (nambuToCoreEquiv 1 (Sum.inl 0))))
    (Sum.inl (nambuToCoreEquiv 1 (Sum.inr 0)))
  rw [← nambuToTripotentCore_map_mul, ← nambuToTripotentCore_map_mul] at h01
  have hL : (nambuToTripotentCore (ν := 0) (A * B))
      (Sum.inl (nambuToCoreEquiv 1 (Sum.inl 0)))
      (Sum.inl (nambuToCoreEquiv 1 (Sum.inr 0))) = 1 := by
    simp [A, B, nambuToTripotentCore, Matrix.fromBlocks_multiply, Matrix.reindex_apply]
  have hR : (nambuToTripotentCore (ν := 0) (B * A))
      (Sum.inl (nambuToCoreEquiv 1 (Sum.inl 0)))
      (Sum.inl (nambuToCoreEquiv 1 (Sum.inr 0))) = 0 := by
    simp [A, B, nambuToTripotentCore, Matrix.fromBlocks_multiply, Matrix.reindex_apply]
  rw [hL, hR] at h01
  norm_num at h01

/-- Explicit Trap T16 non-commutativity witness for `Matrix (Fin 3) (Fin 3) ℝ`. -/
theorem mat3R_noncomm_witness :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℝ, A * B ≠ B * A :=
  ⟨InfoGeometry.SuperGrassmannian.KantorTanakaSuperGrassmannian.E 0 1,
   InfoGeometry.SuperGrassmannian.KantorTanakaSuperGrassmannian.E 1 0,
   InfoGeometry.SuperGrassmannian.KantorTanakaSuperGrassmannian.kt_matrix_noncomm (R := ℝ)⟩

/-! ## Section 2: Constructive Dynamical Theorem Inside `im(P_core)` -/

/-- Constructive dynamical theorem inside the Drazin core `im(coreProjector n ν)`:
builds `H_nambu := nambuFromBlocks h Δ`, forms the cranked Routhian `H' := routhian H_nambu Jx ω`,
embeds via `ι := nambuToTripotentCore` into `im(P_core)`, proves Lie-bracket and KKS
trace-pairing transfer for an arbitrary observable `F : NambuMat n`, verifies Casimir vanishing
for `gradS`, and composes directly with `ofMomentImage_full_coadjoint_orbit_metriplectic_theorem`
on the Casimir centralizer orbit `{X : NambuMat n // X * gradS = gradS * X}` without assuming any
representation or orbit-closure hypothesis. -/
theorem constructed_block_nambu_tripotent_metriplectic_dynamics
    {n ν : ℕ}
    (h Δ Jx : Matrix (Fin n) (Fin n) ℝ)
    (hh : hᵀ = h) (hΔ : Δᵀ = -Δ) (ω : ℝ)
    (R gradS F : NambuMat n)
    (hcomm : R * gradS = gradS * R)
    (M : SymmetricPsdMetric n) :
    let H_nambu := nambuFromBlocks h Δ
    let H' := routhian H_nambu Jx ω
    let ι := nambuToTripotentCore (n := n) (ν := ν)
    let P_core := coreProjector n ν
    let revRate := fun X : NambuMat n => liePoisson X gradS H'
    let metRate := fun _ : NambuMat n => morrisonMetric M H' gradS gradS
    let totRate := fun X : NambuMat n => matrixMetriplecticDeriv X M H' gradS gradS
    IsHfbHamiltonian H_nambu ∧
    ι (F * H' - H' * F) = ι F * ι H' - ι H' * ι F ∧
    P_core * ι H' * P_core = ι H' ∧
    IsDrazinInverse P_core P_core 1 ∧
    ι H' * (glpqRefinedTripotentFrame n ν ℝ).P0 = 0 ∧
    Matrix.trace (ι R * (ι F * ι H' - ι H' * ι F)) = liePoisson R F H' ∧
    Matrix.trace (ι R * (ι gradS * ι H' - ι H' * ι gradS)) = 0 ∧
    matrixMetriplecticDeriv R M H' gradS H' = 0 ∧
    (∃ y : NambuMat n, ι y = ι R) ∧
    revRate R = 0 ∧
    0 ≤ metRate R ∧
    totRate R = metRate R ∧
    0 ≤ totRate R := by
  intro H_nambu H' ι P_core revRate metRate totRate
  let Orbit := {X : NambuMat n // X * gradS = gradS * X}
  let momentSub : Orbit → GLpqSuperalgebra (n + n) ν ℝ := fun x => ι x.1
  let revSub : Orbit → ℝ := fun x => revRate x.1
  let metSub : Orbit → ℝ := fun x => metRate x.1
  let totSub : Orbit → ℝ := fun x => totRate x.1
  have hOrbit :=
    InfiniteCoadjointOrbitMetriplecticContext.ofMomentImage_full_coadjoint_orbit_metriplectic_theorem
      (Orbit := Orbit)
      (LieAlg := NambuMat n)
      (LieCoalg := GLpqSuperalgebra (n + n) ν ℝ)
      (moment := momentSub)
      (geometricTemperature := H')
      (reversibleVectorField := id)
      (metricVectorField := id)
      (entropy := fun _ => 0)
      (reversibleEntropyRate := revSub)
      (metricEntropyRate := metSub)
      (totalEntropyRate := totSub)
      (casimir_reversible := by
        intro x
        exact liePoisson_eq_zero_of_comm_left x.2 H')
      (onsager_metric_nonnegative := by
        intro _
        exact morrisonMetric_psd M H' gradS)
      (total_entropy_split := by
        intro x
        rfl)
      ⟨R, hcomm⟩
  rcases hOrbit with ⟨⟨y, hy⟩, _, _, hrev, hmet, htot_eq, htot_nonneg⟩
  refine ⟨nambuFromBlocks_isHfbHamiltonian h Δ hh hΔ,
    nambuToTripotentCore_lieBracket F H',
    nambuToTripotentCore_mem_im_P_core H',
    coreProjector_isDrazinInverse n ν,
    nambuToTripotentCore_mul_P0_eq_zero H',
    nambuToTripotentCore_liePoisson R F H',
    ?_,
    ?_,
    ⟨y.1, hy⟩,
    hrev,
    hmet,
    htot_eq,
    htot_nonneg⟩
  · rw [nambuToTripotentCore_liePoisson R gradS H']
    exact liePoisson_eq_zero_of_comm_left hcomm H'
  · unfold matrixMetriplecticDeriv
    rw [liePoisson_self_eq_zero, morrisonMetric_degeneracy_left, add_zero]

/-! ## Section 3: Strict Separation of `H ∈ 𝔤₀` and `P₀ ∈ 𝔤₊₂` -/

/-- In any 5-graded `TripotentFrame`, `gradeP2 Y` is strictly square-zero and has `[J, gradeP2 Y] = 2 * gradeP2 Y`,
whereas `grade0 X` satisfies `[J, grade0 X] = 0` and cannot equal `gradeP2 Y` whenever `(grade0 X)^2 ≠ 0`. -/
theorem tripotent_grade0_ne_gradeP2_of_sq_ne_zero {A : Type*} [Ring A]
    (F : TripotentFrame A) (X Y : A)
    (hHsq : F.grade0 X * F.grade0 X ≠ 0) :
    F.J * F.grade0 X - F.grade0 X * F.J = 0 ∧
    F.J * F.gradeP2 Y - F.gradeP2 Y * F.J = 2 * F.gradeP2 Y ∧
    F.gradeP2 Y * F.gradeP2 Y = 0 ∧
    F.grade0 X ≠ F.gradeP2 Y := by
  have hadX := (F.adJ_eigenvalues X).2.2.1
  have hadY := (F.adJ_eigenvalues Y).1
  have hP2sq : F.gradeP2 Y * F.gradeP2 Y = 0 := (F.five_grade_multiplication_laws Y Y).2.2.2
  refine ⟨hadX, hadY, hP2sq, ?_⟩
  intro hEq
  rw [hEq, hP2sq] at hHsq
  exact hHsq rfl

/-- In `KantorTanakaSuperGrassmannian`, the grading Hamiltonian `H ℝ ∈ gradeSubmodule ℝ 0`
has `H ℝ * H ℝ ≠ 0` and `supertrace (H ℝ) = 0`, whereas `E 0 2 ∈ gradeSubmodule ℝ 2` has
`(E 0 2)^2 = 0`, so `H ℝ ≠ E 0 2`. -/
theorem kantor_tanaka_H_distinct_from_P2 :
    let H_kt := InfoGeometry.SuperGrassmannian.KantorTanakaSuperGrassmannian.H ℝ
    let P2_kt : Matrix (Fin 3) (Fin 3) ℝ :=
      InfoGeometry.SuperGrassmannian.KantorTanakaSuperGrassmannian.E 0 2
    H_kt ∈ InfoGeometry.SuperGrassmannian.KantorTanakaSuperGrassmannian.gradeSubmodule ℝ 0 ∧
    P2_kt ∈ InfoGeometry.SuperGrassmannian.KantorTanakaSuperGrassmannian.gradeSubmodule ℝ 2 ∧
    InfoGeometry.SuperGrassmannian.KantorTanakaSuperGrassmannian.supertrace H_kt = 0 ∧
    H_kt * H_kt ≠ 0 ∧
    P2_kt * P2_kt = 0 ∧
    H_kt ≠ P2_kt := by
  intro H_kt P2_kt
  have hH_mem : H_kt ∈ InfoGeometry.SuperGrassmannian.KantorTanakaSuperGrassmannian.gradeSubmodule ℝ 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp [H_kt, InfoGeometry.SuperGrassmannian.KantorTanakaSuperGrassmannian.H,
        InfoGeometry.SuperGrassmannian.KantorTanakaSuperGrassmannian.matrixWeight] at hij ⊢
  have hP2_mem : P2_kt ∈ InfoGeometry.SuperGrassmannian.KantorTanakaSuperGrassmannian.gradeSubmodule ℝ 2 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp [P2_kt, InfoGeometry.SuperGrassmannian.KantorTanakaSuperGrassmannian.E,
        InfoGeometry.SuperGrassmannian.KantorTanakaSuperGrassmannian.matrixWeight] at hij ⊢
  have hH_sq : H_kt * H_kt ≠ 0 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [H_kt, InfoGeometry.SuperGrassmannian.KantorTanakaSuperGrassmannian.H,
      Matrix.mul_apply, Fin.sum_univ_three] at h00
  have hP2_sq : P2_kt * P2_kt = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P2_kt, InfoGeometry.SuperGrassmannian.KantorTanakaSuperGrassmannian.E,
        Matrix.mul_apply]
  have hNe : H_kt ≠ P2_kt := by
    intro hEq
    rw [hEq, hP2_sq] at hH_sq
    exact hH_sq rfl
  exact ⟨hH_mem, hP2_mem,
    InfoGeometry.SuperGrassmannian.KantorTanakaSuperGrassmannian.supertrace_H,
    hH_sq, hP2_sq, hNe⟩

/-- Combines the RHB energy-vs-`P₀` non-identification with the Poincaré boost non-centrality of
nonzero `P₀`. -/
theorem rhb_energy_and_poincare_P0_separated
    (D : InfoGeometry.SuperGrassmannian.SuperPoincareSubalgebraObservables.CurrentRHBReadoutData)
    {A : Type*} [Ring A]
    (P : InfoGeometry.Canonical.ChiralSuperPoincareSouriauBridge.PoincareAlgebraSocket A)
    (i : Fin 3) (hP : P.momentum 0 ≠ 0) :
    (InfoGeometry.SuperGrassmannian.SuperPoincareSubalgebraObservables.currentRHBModelEnergy D =
        D.modelEnergy ∧
      InfoGeometry.SuperGrassmannian.SuperPoincareSubalgebraObservables.currentRHBGeneratorReadout D .P0 =
        none) ∧
    InfoGeometry.Canonical.ChiralSuperPoincareSouriauBridge.poincareCommutator
        (P.lorentz 0 (Fin.succ i)) (P.momentum 0) ≠ 0 :=
  ⟨InfoGeometry.SuperGrassmannian.SuperPoincareSubalgebraObservables.currentRHB_modelEnergy_not_P0 D,
    P.nonzero_time_translation_not_boost_central i hP⟩

/-! ## Section 4: Cross-Lane & 5-Lane `stable-consumer` Unification Theorems -/

/-- Unifies the coordinate-free Souriau, derivation, KMS, cocycle-Fisher, and Dikin tube lanes. -/
theorem coordinate_free_souriau_kms_cocycle_dikin_packet
    {M T : Type*}
    (g : InfoGeometry.Canonical.CoordinateFreeSouriau.CoordinateFreeMetric (T := T))
    (S : InfoGeometry.Canonical.CoordinateFreeSouriau.ConformalSouriau (M := M) (T := T) g)
    (p : M) (X Y : T) (hXY : g.inner X Y ≠ 0)
    {M₂ : Type*} {Tangent₂ : M₂ → Type*}
    (C₂ : InfoGeometry.Canonical.CoordinateFreeSouriauDerivation.ComplexifiedDerivationContext
      (M := M₂) Tangent₂)
    (hReal : C₂.realIsometry) (hThermal : C₂.thermalIsometry)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Symmetry Tangent₃ : Type*}
    (ω : InfoGeometry.Canonical.CoordinatelessSouriauKMSBridge.CyclicAlgebraicState (H := H))
    (beta : ℝ)
    (J : InfoGeometry.Canonical.CoordinatelessSouriauKMSBridge.OperatorSouriauMoment (H := H) Symmetry)
    (A B : InfoGeometry.Volume.ConnesCocycle.AlgebraEnd H)
    (ωs : InfoGeometry.Canonical.CoordinatelessSouriauKMSBridge.AlgebraicState (H := H))
    (CF : InfoGeometry.Canonical.CoordinatelessSouriauCocycleFisherBridge.CocycleFisherCorrection
      (H := H) (Tangent := Tangent₃) ωs)
    (U V : Tangent₃)
    (hbase : ∀ W : Tangent₃, 0 ≤ CF.base.metric W W)
    (Ytube : InfoGeometry.SymmetricDomains.DikinMetriplectic.TubeCoordinate)
    (v1 v2 r : ℝ) (hr_nonneg : 0 ≤ r) (hr_lt : r < 1)
    (h_in : InfoGeometry.SymmetricDomains.DikinMetriplectic.dikinQuadraticForm Ytube v1 v2 ≤ r ^ 2)
    (x : ℝ) (st : InfoGeometry.SymmetricDomains.DikinMetriplectic.MetriplecticState) :
    (S.sigma p = 0 ↔ g.inner (S.bracket p X) Y + g.inner X (S.bracket p Y) = 0) ∧
    ((∀ p' : M₂, ∀ X' Y' : Tangent₂ p',
      InfoGeometry.Canonical.CoordinateFreeSouriauDerivation.metricLieDerivative
        (Tangent := Tangent₂) C₂.metric C₂.bracket C₂.realLane p' X' Y' = 0) ∧
     (∀ p' : M₂, ∀ X' Y' : Tangent₂ p',
      InfoGeometry.Canonical.CoordinateFreeSouriauDerivation.metricLieDerivative
        (Tangent := Tangent₂) C₂.metric C₂.bracket C₂.thermalLane p' X' Y' = 0)) ∧
    (let C := ω.toObservableCoordinatelessSouriauFisherContext beta J
     C.state.eval 1 = 1 ∧
     C.state.eval (A * C.sigma C.beta B) = C.state.eval (B * A) ∧
     C.souriauMoment.thermalGenerator =
       C.souriauMoment.momentOperator C.souriauMoment.geometricTemperature ∧
     C.fisherMetric.metric A B = C.fisherMetric.metric B A ∧
     C.state.eval (C.weylGauge.gauge A) = C.state.eval A) ∧
    (CF.correctedMetric U V = CF.correctedMetric V U ∧ 0 ≤ CF.correctedMetric U U) ∧
    ((InfoGeometry.SymmetricDomains.DikinMetriplectic.universalLogBarrier Ytube =
        -Real.log (InfoGeometry.SymmetricDomains.DikinMetriplectic.coneCharacteristicPoly Ytube)) ∧
     ((InfoGeometry.SymmetricDomains.DikinMetriplectic.coneHessianMetric Ytube).det =
        1 / (InfoGeometry.SymmetricDomains.DikinMetriplectic.coneCharacteristicPoly Ytube) ^ 2) ∧
     (0 < Ytube.y1 + v1 ∧ 0 < Ytube.y2 + v2) ∧
     (0 ≤ Real.exp (-x) - 1 + x) ∧
     (0 ≤ st.dissipation_rate)) :=
  ⟨InfoGeometry.Canonical.CoordinateFreeSouriau.sigma_zero_iff_equilibrium_at_pair g S p X Y hXY,
   InfoGeometry.Canonical.CoordinateFreeSouriauDerivation.ComplexifiedDerivationContext.split_equilibrium_packet
     (Tangent := Tangent₂) C₂ hReal hThermal,
   ω.observable_coordinateless_constructive_packet beta J A B,
   ⟨CF.correctedMetric_symm U V, CF.correctedMetric_diagonal_nonnegative hbase U⟩,
   InfoGeometry.Canonical.DikinMetriplecticCapstone.verification_capstone Ytube v1 v2 r hr_nonneg
     hr_lt h_in x st⟩

/-- Unifies the algebraic SUSY, Cuntz–Lorentz–Poincaré, Pin(5,5)/Jordan, DeWitt Peirce, and
Para-Kähler Bruhat horizon lanes (structure-free). -/
theorem algebraic_susy_cuntz_pin55_dewitt_parakahler_packet
    (n_cuntz : ℕ) (i_cuntz : Fin n_cuntz)
    (L_lor : InfoGeometry.Algebra.CuntzLorentzPoincarePresentation.LorentzLinearPresentation)
    (a_lor x_lor y_lor : InfoGeometry.Algebra.CuntzLorentzPoincarePresentation.FiniteFourVector)
    (X_mat2 : InfoGeometry.Algebra.LorentzBiquaternionEquivalence.Mat2)
    {K_j A_j : Type*} [CommRing K_j] [NonAssocSemiring A_j] [SMul K_j A_j]
    [InfoGeometry.Algebra.SplitJordanSpinor.SplitCompositionAlgebra K_j A_j]
    (J_j : InfoGeometry.Algebra.SplitJordanSpinor.JordanMatrix2 K_j A_j)
    {x_cl y_cl : CliffordAlgebra InfoGeometry.Physics.Pin55Formal.q55}
    (hx_cl : x_cl ∈ InfoGeometry.Physics.Pin55Formal.v4Set)
    (hy_cl : y_cl ∈ InfoGeometry.Physics.Pin55Formal.v4Set)
    (X_os : InfoGeometry.Algebra.JordanCayleyInversionOs.Herm2x2Os) (d_os : ℚ) (c_os : ℤ)
    {A_dw : Type*} [Ring A_dw] [InfoGeometry.Algebra.DeWittPeirceSuperalgebra.ChiralPeirceSystem A_dw]
    (X_dw B_dw F_dw : A_dw)
    (hX_dw : X_dw = B_dw + F_dw)
    (hB_dw : InfoGeometry.Algebra.DeWittPeirceSuperalgebra.body B_dw = B_dw)
    (hF_dw : InfoGeometry.Algebra.DeWittPeirceSuperalgebra.soul F_dw = F_dw)
    {n_bh : Type*} [Fintype n_bh] [DecidableEq n_bh]
    {η_bh Γ_bh : Matrix n_bh n_bh ℝ} (hflip : Γ_bhᵀ * η_bh * Γ_bh = -η_bh)
    {c₁ c₂ κ τ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂) (hτ : 0 < τ) :
    (let ant := InfoGeometry.Algebra.SupergradedSUSY.algebraicAnticommutator
        (InfoGeometry.Algebra.SupergradedSUSY.cuntzMajoranaSupercharge n_cuntz i_cuntz)
        (InfoGeometry.Algebra.SupergradedSUSY.cuntzMajoranaSupercharge n_cuntz i_cuntz)
     InfoGeometry.Algebra.SupergradedSUSY.evenProj n_cuntz ant = ant ∧
     InfoGeometry.Algebra.SupergradedSUSY.oddProj n_cuntz ant = 0) ∧
    (Function.Injective
        InfoGeometry.Algebra.CuntzLorentzPoincarePresentation.poincareObservableOperatorRep ∧
     InfoGeometry.Algebra.CuntzLorentzPoincarePresentation.minkowskiInterval4
        (((L_lor.affinePoincareElement a_lor :
            InfoGeometry.Algebra.CuntzLorentzPoincarePresentation.FinitePoincareGroup) :
          Equiv.Perm InfoGeometry.Algebra.CuntzLorentzPoincarePresentation.FiniteFourVector) x_lor)
        (((L_lor.affinePoincareElement a_lor :
            InfoGeometry.Algebra.CuntzLorentzPoincarePresentation.FinitePoincareGroup) :
          Equiv.Perm InfoGeometry.Algebra.CuntzLorentzPoincarePresentation.FiniteFourVector) y_lor) =
        InfoGeometry.Algebra.CuntzLorentzPoincarePresentation.minkowskiInterval4 x_lor y_lor ∧
     Matrix.det
        (InfoGeometry.Algebra.LorentzBiquaternionEquivalence.exactBoostTransport
          (InfoGeometry.Algebra.LorentzBiquaternionEquivalence.exactBoostTransport X_mat2)) =
        Matrix.det X_mat2) ∧
    (InfoGeometry.Physics.Pin55Formal.ProjectiveSignEq (x_cl * x_cl) 1 ∧
     (∃ z ∈ InfoGeometry.Physics.Pin55Formal.v4Set,
        InfoGeometry.Physics.Pin55Formal.ProjectiveSignEq (x_cl * y_cl) z) ∧
     InfoGeometry.Physics.Pin55Formal.r₀ * InfoGeometry.Physics.Pin55Formal.r₅ +
        InfoGeometry.Physics.Pin55Formal.r₅ * InfoGeometry.Physics.Pin55Formal.r₀ = 0) ∧
    ((X_os ∈ InfoGeometry.Algebra.Pin55SplitJordanSpinorEquivarianceSynthesis.Herm2x2Os.detStratum d_os ↔
      X_os.traceReversal ∈
        InfoGeometry.Algebra.Pin55SplitJordanSpinorEquivarianceSynthesis.Herm2x2Os.detStratum d_os) ∧
     (InfoGeometry.Algebra.SplitJordanSpinor.JordanMatrix2.determinant (A := A_j)
        (InfoGeometry.Algebra.Pin55SplitJordanSpinorEquivarianceSynthesis.jordanTraceReversal J_j) =
      InfoGeometry.Algebra.SplitJordanSpinor.JordanMatrix2.determinant (A := A_j) J_j)) ∧
    (B_dw = InfoGeometry.Algebra.DeWittPeirceSuperalgebra.body X_dw ∧
     F_dw = InfoGeometry.Algebra.DeWittPeirceSuperalgebra.soul X_dw) ∧
    ((InfoGeometry.SuperGrassmannian.ParaKahlerBruhatHorizonBridge.horizonReflection Γ_bh)ᵀ *
        InfoGeometry.SuperGrassmannian.ParaKahlerBruhatHorizonBridge.ambientMetric η_bh *
        InfoGeometry.SuperGrassmannian.ParaKahlerBruhatHorizonBridge.horizonReflection Γ_bh =
      InfoGeometry.SuperGrassmannian.ParaKahlerBruhatHorizonBridge.ambientMetric η_bh ∧
     κ + Real.log c₁ / τ ≤
      Real.log
        (InfoGeometry.SuperGrassmannian.ParaKahlerBruhatHorizonBridge.jacobiHyperbolic c₁ c₂ κ τ) /
        τ) := by
  have hPin :=
    InfoGeometry.Algebra.Pin55SplitJordanSpinorEquivarianceSynthesis.pin55_projective_v4_and_split_jordan_determinant_strata_synthesis
      J_j hx_cl hy_cl X_os d_os c_os
  exact
    ⟨InfoGeometry.Algebra.SupergradedSUSY.cuntz_anticommutator_parity_sector n_cuntz i_cuntz,
     ⟨InfoGeometry.Algebra.CuntzLorentzPoincarePresentation.poincareObservableOperatorRep_injective,
      InfoGeometry.Algebra.CuntzLorentzPoincarePresentation.LorentzLinearPresentation.affinePoincareElement_preserves_interval
        L_lor a_lor x_lor y_lor,
      InfoGeometry.Algebra.CuntzLorentzPoincarePresentation.exactBoostTransport_comp_self_det
        X_mat2⟩,
     hPin.1,
     ⟨hPin.2.1.1, hPin.2.2.1⟩,
     InfoGeometry.Algebra.DeWittPeirceSuperalgebra.dewitt_split_unique X_dw B_dw F_dw hX_dw hB_dw hF_dw,
     ⟨InfoGeometry.SuperGrassmannian.ParaKahlerBruhatHorizonBridge.horizonReflection_isometry_of_neg hflip,
      InfoGeometry.SuperGrassmannian.ParaKahlerBruhatHorizonBridge.jacobiHyperbolic_lyapunov_lower
        hc₁ hc₂ hτ⟩⟩

/-- Unifies all 5 `stable-consumer/` lanes through their clean tracked `InfoGeometry` owners:
1. `UnifiedKreinHFB` (`HfbOrthogonalGrassmannian`, `DoubledSpace`, `RealDoubledKreinMirror`,
   `RealMirrorComplexStructure`, `ChiralBoundarySymplecticBridge`, `OnsagerOperatorClosure`),
2. `OSpSuperTopologicalMatter` (`KantorTanakaSuperGrassmannian`),
3. `CausalArchetypes` (`ArchetypeDictionary`, `SouriauDoubledQuadraticMomentMap`, `SouriauKKSForm`,
   `SouriauLieThermodynamics`),
4. `SpectralCantorSynthesis` (`DrazinSpectralFittingBridge`, `DiracSouriauDecoupledDrazin`),
5. `NuclearTDualityArchetypes` (`NarainTDuality`, `BohrSommerfeldHolonomyQuantization`). -/
theorem five_lane_stable_consumer_unification
    -- Lane 1: UnifiedKreinHFB
    {n_hfb : ℕ} (ρ κ : Matrix (Fin n_hfb) (Fin n_hfb) ℝ)
    (hρ : ρᵀ = ρ) (hκ : κᵀ = -κ) (hidem : ρ * ρ - κ * κ = ρ) (hcomm : ρ * κ = κ * ρ)
    {E_k : Type*} [NormedAddCommGroup E_k] [InnerProductSpace ℝ E_k] [CompleteSpace E_k]
    [Nontrivial E_k]
    {V_m : Type*} [AddCommGroup V_m] [Module ℝ V_m]
    (K_m : InfoGeometry.Canonical.DoubledHestenesKreinData V_m)
    {k_m : ℤ} {T_m : InfoGeometry.Canonical.DoubledHestenesKreinData.Operator V_m}
    (hTm : InfoGeometry.Canonical.DoubledHestenesKreinData.HasGrade K_m.clock k_m T_m)
    (I_rc : V_m →ₗ[ℝ] V_m) (J_rc : V_m ≃ₗ[ℝ] V_m)
    (hJI : J_rc.toLinearMap.comp I_rc = -I_rc.comp J_rc.toLinearMap)
    (u_cb v_cb : InfoGeometry.Canonical.ChiralBoundarySymplectic.ChiralDoubled E_k)
    {V_on : Type*} [AddCommGroup V_on] [Module ℝ V_on]
    (PS : InfoGeometry.Thermo.OnsagerClosure.OnsagerCasimirSystem.ParityOnsagerSystem V_on)
    (x_on y_on : V_on)
    -- Lane 2: OSpSuperTopologicalMatter
    (a_kt b_kt c_kt : ℝ)
    -- Lane 3: CausalArchetypes
    {R_ad A_ad M_ad : Type*} [Ring R_ad] [Invertible (2 : R_ad)] [Ring A_ad] [Module R_ad A_ad]
    [IsScalarTower R_ad A_ad A_ad] [SMulCommClass R_ad A_ad A_ad]
    [AddCommGroup M_ad] [Module A_ad M_ad]
    (inv_ad : InfoGeometry.GrandUnification.ArchetypeDictionary.SplitInvolution R_ad A_ad)
    (x_ad a_ad b_ad : M_ad)
    (ha_ad : inv_ad.chiral_plus a_ad = a_ad)
    (hb_ad : inv_ad.chiral_minus b_ad = b_ad)
    (hsum_ad : x_ad = a_ad + b_ad)
    (G_qm : InfoGeometry.Krein.DoubledSpace E_k →L[ℝ] InfoGeometry.Krein.DoubledSpace E_k)
    (hG_qm : InfoGeometry.Canonical.SouriauDoubledQuadraticMomentMap.IsSymplecticGenerator G_qm)
    (z_qm v_qm : InfoGeometry.Krein.DoubledSpace E_k)
    {R_kks L_kks : Type*} [Ring R_kks] [LieRing L_kks] [Module R_kks L_kks]
    (μ_kks : Module.Dual R_kks L_kks) (X_kks Y_kks Z_kks : L_kks)
    {R_slt g_slt : Type*} [CommRing R_slt] [LieRing g_slt] [LieAlgebra R_slt g_slt]
    (s_slt : InfoGeometry.Physics.SouriauLieThermodynamics.SouriauState (R := R_slt) (g := g_slt))
    (met_slt : InfoGeometry.Physics.SouriauLieThermodynamics.SouriauState.SouriauFisherMetric R_slt g_slt)
    (dH_slt : g_slt)
    -- Lane 4: SpectralCantorSynthesis
    {R_dz M_dz : Type*} [Ring R_dz] [AddCommGroup M_dz] [Module R_dz M_dz]
    {a_dz b_dz : R_dz} {k_dz : ℕ}
    (hdz : IsDrazinInverse a_dz b_dz k_dz)
    (v_dz u_dz : M_dz) (him_dz : v_dz = (a_dz ^ k_dz) • u_dz) (hker_dz : (a_dz ^ k_dz) • v_dz = 0)
    (D_dz : InfoGeometry.Canonical.DrazinSpectralFittingBridge.FittingDecomposition a_dz b_dz k_dz v_dz)
    (A₁_dr A₂_dr : Matrix (Fin 2) (Fin 2) ℝ) (hA₁ : IsUnit A₁_dr.det) (hA₂ : A₂_dr ^ 2 = 0)
    -- Lane 5: NuclearTDualityArchetypes
    (R_nar : ℝ) (hR_nar : R_nar ≠ 0) (n_nar w_nar : ℤ)
    (r_bs : ℝ) :
    -- Lane 1 conclusions
    IsHfbProjector (Matrix.fromBlocks ρ κ (-κ) (1 - ρ)) ∧
    (InfoGeometry.Krein.KreinSpace.jCLM (H := InfoGeometry.Krein.DoubledSpace E_k) ≠
      InfoGeometry.Krein.modular_j (E := E_k)) ∧
    InfoGeometry.Canonical.DoubledHestenesKreinData.HasGrade K_m.clock (-k_m)
      (K_m.mirrorConjugate T_m) ∧
    InfoGeometry.Canonical.IsComplexAntilinearMirror I_rc J_rc ∧
    InfoGeometry.Canonical.ChiralBoundarySymplectic.ChiralDoubled.metric u_cb v_cb =
      InfoGeometry.Canonical.ChiralBoundarySymplectic.ChiralDoubled.symplecticForm u_cb
        (InfoGeometry.Canonical.ChiralBoundarySymplectic.ChiralDoubled.J v_cb) ∧
    PS.totalGenerator (PS.T.op x_on) (PS.T.op y_on) = PS.totalGenerator y_on x_on ∧
    -- Lane 2 conclusions
    (InfoGeometry.SuperGrassmannian.KantorTanakaSuperGrassmannian.ktSuperBracket true true
        (InfoGeometry.SuperGrassmannian.SuperconformalOSpJordanPair.Q_plus ℝ)
        (InfoGeometry.SuperGrassmannian.SuperconformalOSpJordanPair.Q_minus ℝ) =
      InfoGeometry.SuperGrassmannian.KantorTanakaSuperGrassmannian.H ℝ ∧
     InfoGeometry.SuperGrassmannian.SuperconformalOSpJordanPair.jordanPairPlus
        (a_kt • (InfoGeometry.SuperGrassmannian.KantorTanakaSuperGrassmannian.E 0 1 +
          InfoGeometry.SuperGrassmannian.KantorTanakaSuperGrassmannian.E 1 2 : Matrix (Fin 3) (Fin 3) ℝ))
        (b_kt • (InfoGeometry.SuperGrassmannian.KantorTanakaSuperGrassmannian.E 1 0 -
          InfoGeometry.SuperGrassmannian.KantorTanakaSuperGrassmannian.E 2 1 : Matrix (Fin 3) (Fin 3) ℝ))
        (c_kt • (InfoGeometry.SuperGrassmannian.KantorTanakaSuperGrassmannian.E 0 1 +
          InfoGeometry.SuperGrassmannian.KantorTanakaSuperGrassmannian.E 1 2 : Matrix (Fin 3) (Fin 3) ℝ)) =
      (a_kt * b_kt * c_kt) •
        (InfoGeometry.SuperGrassmannian.KantorTanakaSuperGrassmannian.E 0 1 +
          InfoGeometry.SuperGrassmannian.KantorTanakaSuperGrassmannian.E 1 2 : Matrix (Fin 3) (Fin 3) ℝ)) ∧
    -- Lane 3 conclusions
    (a_ad = inv_ad.chiral_plus x_ad ∧ b_ad = inv_ad.chiral_minus x_ad) ∧
    fderiv ℝ (InfoGeometry.Canonical.SouriauDoubledQuadraticMomentMap.quadraticMoment G_qm)
      z_qm v_qm =
      InfoGeometry.Canonical.SouriauDoubledQuadraticMomentMap.symplecticForm (G_qm z_qm) v_qm ∧
    (SouriauKKS.kksForm μ_kks X_kks ⁅Y_kks, Z_kks⁆ +
      SouriauKKS.kksForm μ_kks Y_kks ⁅Z_kks, X_kks⁆ +
      SouriauKKS.kksForm μ_kks Z_kks ⁅X_kks, Y_kks⁆ = 0) ∧
    s_slt.metriplecticBracket met_slt dH_slt dH_slt = met_slt.cov dH_slt dH_slt ∧
    -- Lane 4 conclusions
    (v_dz = 0 ∧
     D_dz.v_im = (IsDrazinInverse.projection a_dz b_dz) • v_dz ∧
     (∃ D_mat : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ,
        IsDrazinInverse
          (Matrix.fromBlocks A₁_dr (0 : Matrix (Fin 2) (Fin 2) ℝ)
            (0 : Matrix (Fin 2) (Fin 2) ℝ) A₂_dr) D_mat 2)) ∧
    -- Lane 5 conclusions
    (InfoGeometry.CFT.NarainTDuality.tDualityRadius
        (InfoGeometry.CFT.NarainTDuality.tDualityRadius R_nar) = R_nar ∧
     InfoGeometry.CFT.NarainTDuality.narainLeftMomentum n_nar w_nar
        (InfoGeometry.CFT.NarainTDuality.tDualityRadius R_nar) =
      InfoGeometry.CFT.NarainTDuality.narainLeftMomentum w_nar n_nar R_nar ∧
     (InfoGeometry.Canonical.BohrSommerfeldHolonomyQuantization.bohrSommerfeldHolonomy
        (InfoGeometry.Canonical.BohrSommerfeldHolonomyQuantization.kksSphereArea r_bs) = 1 ↔
      ∃ n : ℤ, 2 * r_bs = n)) := by
  have hkt := InfoGeometry.SuperGrassmannian.KantorTanakaSuperGrassmannian.kt_osp_superBracket_closure_match (R := ℝ)
  have hjp := InfoGeometry.SuperGrassmannian.KantorTanakaSuperGrassmannian.kt_jordan_pair_match a_kt b_kt c_kt
  exact
    ⟨hfbProjector_fromBlocks ρ κ hρ hκ hidem hcomm,
     InfoGeometry.Krein.jCLM_ne_modular_j (E := E_k),
     K_m.mirror_reverses_operator_grade hTm,
     InfoGeometry.Canonical.mirror_is_complex_antilinear I_rc J_rc hJI,
     InfoGeometry.Canonical.ChiralBoundarySymplectic.ChiralDoubled.metric_eq_symplectic_J u_cb v_cb,
     PS.onsager_casimir_master_reciprocity x_on y_on,
     ⟨hkt.2.2.1, hjp.1⟩,
     inv_ad.chiral_decomposition_unique x_ad a_ad b_ad ha_ad hb_ad hsum_ad,
     InfoGeometry.Canonical.SouriauDoubledQuadraticMomentMap.fderiv_quadraticMoment
       G_qm hG_qm z_qm v_qm,
     SouriauKKS.kksForm_jacobi μ_kks X_kks Y_kks Z_kks,
     s_slt.metriplectic_diagonal met_slt dH_slt,
     ⟨InfoGeometry.Canonical.DrazinSpectralFittingBridge.drazin_fitting_trivial_intersection
        hdz v_dz u_dz him_dz hker_dz,
      (InfoGeometry.Canonical.DrazinSpectralFittingBridge.fitting_decomposition_unique
        hdz v_dz D_dz).1,
      InfoGeometry.Canonical.DiracSouriau.block_drazin_inverse_decoupled A₁_dr hA₁ A₂_dr hA₂⟩,
     ⟨InfoGeometry.CFT.NarainTDuality.t_duality_involution R_nar hR_nar,
      InfoGeometry.CFT.NarainTDuality.t_duality_momentum_exchange n_nar w_nar R_nar hR_nar,
      InfoGeometry.Canonical.BohrSommerfeldHolonomyQuantization.kks_bohrSommerfeld_halfInteger_spin
        r_bs⟩⟩

end InfoGeometry.Synthesis.CoordinateFreeMetriplecticSouriauBridge
