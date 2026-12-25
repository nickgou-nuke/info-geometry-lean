/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.CStarMatrixTowerIsometry
import InfoGeometry.Canonical.Cl11CompatibleLocalStateNet
import InfoGeometry.Clifford.Cl11TensorTowerNormalizedTrace
import InfoGeometry.Clifford.Cl11TensorTowerLimit
import InfoGeometry.Analysis.DivisibilityExpLogCFCColimitBridge
import InfoGeometry.Canonical.EinsteinCartanFisherOnsagerMaurerCartanColimitBridge
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic

/-!
# Spectral Permanence and Conditional-Expectation Skeletons on the Clifford / Matrix Tensor Tower

Formalizes the exact two-way mathematical bridge along the matched Clifford / matrix tensor tower:

1. **Upward Refinement (Spectral Permanence, Order Embedding & CFC Transport):**
   Along the faithful `C⋆`-matrix tensor tower embeddings `cstarConcreteMap` (`CStarMatrixTowerIsometry`),
   the real spectrum of any self-adjoint element and the complex spectrum of any normal element are
   strictly invariant (`spectrum ℝ (φ a) = spectrum ℝ a`, `spectrum ℂ (φ a) = spectrum ℂ a`), the C⋆
   order is preserved (`φ x ≤ φ y ↔ x ≤ y`), and `CFC.log`, `CFC.rpow`, and the divisibility root net
   `k • (a^{1/k} - 1)` commute with the tower embeddings.
2. **Downward Coarse-Graining (Conditional-Expectation Skeleton & Normalized Spectral Moments):**
   On the real `Cl(1,1)` matrix tower `MatStage n`, `stageEmbed n (A ↦ A ⊗ I₂)` squares the
   characteristic determinant `det(λI - A ⊗ I₂) = det(λI - A)²` and preserves all normalized trace
   moments `normalizedTrace (n + 1) ((stageEmbed n A)^k) = normalizedTrace n (A^k)`, while the
   conditional expectation `stageRestrict n` preserves the normalized trace
   `normalizedTrace n (stageRestrict n Y) = normalizedTrace (n + 1) Y`, splits every fine operator into
   a skeleton `stageExpectation n Y` plus a traceless kernel residual, and erases the linear fine mode
   `fineCreation n` while retaining its positive Gram skeleton `(1/2) • 1`.
3. **Instantiation on `Cl11TensorTowerLimit` & Einstein–Cartan Colimit Forms:**
   Instantiates `EinsteinCartanFisherOnsagerMaurerCartanColimitBridge` (`colimit_tower_torsionForm_compat`,
   `colimit_tower_riemannCurvatureForm_compat`) directly on the `Cl11TensorTowerLimit` direct-limit
   tower and proves exact retraction of pushed tetrads and spin connections under `stageRestrict n`.
-/

noncomputable section

open scoped ComplexOrder BigOperators ContinuousFunctionalCalculus Matrix NNReal
  InnerProductSpace Topology Kronecker

namespace InfoGeometry.Canonical.CliffordTowerSpectralPermanenceSkeletonBridge

open Matrix
open InfoGeometry.Canonical.CantorBernoulliCStarMatrixTraceState
open InfoGeometry.Canonical.CStarMatrixTowerIsometry
open InfoGeometry.Canonical.Cl11CompatibleLocalStateNet
open InfoGeometry.Clifford.Cl11TensorTower
open InfoGeometry.Clifford.TowerMatrix
open InfoGeometry.Analysis.NoncommutativeDivisibilityExpLogColimit
open InfoGeometry.Analysis.DivisibilityExpLogCFCColimitBridge
open InfoGeometry.Canonical.EinsteinCartanFisherOnsagerMaurerCartanColimitBridge
open InfoGeometry.OperatorAlgebra.ExteriorAlgebra

/-! ## Section 1: Upward Refinement — Spectral Permanence & CFC Naturality -/

section UpwardSpectralPermanence

local instance cstarStageRealCFC (n : ℕ) :
    ContinuousFunctionalCalculus ℝ (CStarMatrixStage n) IsSelfAdjoint :=
  IsSelfAdjoint.instContinuousFunctionalCalculus

local instance cstarStageNonnegSpectrum (n : ℕ) :
    NonnegSpectrumClass ℝ (CStarMatrixStage n) :=
  CStarAlgebra.instNonnegSpectrumClass

/-- **Theorem (Real Spectral Permanence):** Every faithful C⋆-matrix tower embedding
`cstarConcreteMap` preserves the real spectrum of any self-adjoint element. -/
theorem cstarConcreteMap_spectrum_real_eq {i j : ℕ} (hij : i ≤ j)
    {a : CStarMatrixStage i} (ha : IsSelfAdjoint a) :
    spectrum ℝ (cstarConcreteMap hij a) = spectrum ℝ a :=
  ha.map_spectrum_real (cstarConcreteMap hij) (cstarConcreteMap_injective hij)
    (cstarConcreteMap_isometry hij).continuous

/-- One-step specialization of real spectral permanence for `cstarConcreteStep n`. -/
theorem cstarConcreteStep_spectrum_real_eq (n : ℕ)
    {a : CStarMatrixStage n} (ha : IsSelfAdjoint a) :
    spectrum ℝ (cstarConcreteStep n a) = spectrum ℝ a :=
  ha.map_spectrum_real (cstarConcreteStep n) (cstarConcreteStep_injective n)
    (cstarConcreteStep_isometry n).continuous

/-- For any element of `CStarMatrixStage i`, the complex spectrum can only shrink or stay equal
under the unital algebra embedding `cstarConcreteMap`. -/
theorem cstarConcreteMap_spectrum_complex_subset {i j : ℕ} (hij : i ≤ j)
    (a : CStarMatrixStage i) :
    spectrum ℂ (cstarConcreteMap hij a) ⊆ spectrum ℂ a :=
  AlgHom.spectrum_apply_subset (cstarConcreteMap hij).toAlgHom a

/-- **Theorem (Complex Normal Spectral Permanence):** For any normal element `a : CStarMatrixStage i`,
the faithful C⋆-matrix tower embedding `cstarConcreteMap hij` preserves the full complex spectrum
without erasing any spectral point. -/
theorem cstarConcreteMap_spectrum_complex_eq_of_isStarNormal {i j : ℕ} (hij : i ≤ j)
    {a : CStarMatrixStage i} [ha : IsStarNormal a] :
    spectrum ℂ (cstarConcreteMap hij a) = spectrum ℂ a := by
  have h_sub := cstarConcreteMap_spectrum_complex_subset hij a
  refine Set.eq_of_subset_of_subset h_sub fun x hx => ?_
  by_contra hx'
  obtain ⟨f, h_eqOn, h_eqOn_x, -⟩ := exists_continuous_zero_one_of_isClosed
    (spectrum.isClosed (a := cstarConcreteMap hij a) (𝕜 := ℂ))
    (isClosed_singleton (x := x)) (Set.disjoint_singleton_right.mpr hx')
  let g : ℂ → ℂ := fun z => (f z : ℂ)
  have hg_cont : Continuous g := Complex.continuous_ofReal.comp f.continuous
  have hg_eqOn : Set.EqOn g 0 (spectrum ℂ (cstarConcreteMap hij a)) := by
    intro z hz
    simp only [g, Pi.zero_apply, h_eqOn hz, Pi.zero_apply, Complex.ofReal_zero]
  have hg_x : g x = 1 := by
    simp only [g, h_eqOn_x (Set.mem_singleton x), Pi.one_apply, Complex.ofReal_one]
  have hφ_inj : Function.Injective (cstarConcreteMap hij) := cstarConcreteMap_injective hij
  have hφ_cont : Continuous (cstarConcreteMap hij) := (cstarConcreteMap_isometry hij).continuous
  suffices cstarConcreteMap hij (cfc g a) = 0 by
    rw [map_eq_zero_iff (cstarConcreteMap hij) hφ_inj, ← cfc_zero ℂ a,
      cfc_eq_cfc_iff_eqOn] at this
    exact zero_ne_one <| calc
      0 = g x := (this hx).symm
      _ = 1 := hg_x
  calc
    cstarConcreteMap hij (cfc g a) = cfc g (cstarConcreteMap hij a) :=
      StarAlgHomClass.map_cfc (cstarConcreteMap hij) g a (hφ := hφ_cont)
    _ = cfc (0 : ℂ → ℂ) (cstarConcreteMap hij a) := cfc_congr hg_eqOn
    _ = 0 := by simp

/-- The C⋆-matrix tower embedding is an order embedding on self-adjoint observables. -/
theorem cstarConcreteMap_le_iff {i j : ℕ} (hij : i ≤ j)
    (x y : CStarMatrixStage i) :
    cstarConcreteMap hij x ≤ cstarConcreteMap hij y ↔ x ≤ y :=
  NonUnitalStarAlgHom.map_le_map_iff (cstarConcreteMap hij) (cstarConcreteMap_injective hij)

/-- Strict order reflection and preservation along `cstarConcreteMap`. -/
theorem cstarConcreteMap_lt_iff {i j : ℕ} (hij : i ≤ j)
    (x y : CStarMatrixStage i) :
    cstarConcreteMap hij x < cstarConcreteMap hij y ↔ x < y :=
  NonUnitalStarAlgHom.map_lt_map_iff (cstarConcreteMap hij) (cstarConcreteMap_injective hij)

/-- Real continuous functional calculus intertwines every faithful C⋆-matrix tower embedding. -/
theorem cstarConcreteMap_cfc_real {i j : ℕ} (hij : i ≤ j)
    (f : ℝ → ℝ) (a : CStarMatrixStage i)
    (hf : ContinuousOn f (spectrum ℝ a) := by cfc_cont_tac)
    (ha : IsSelfAdjoint a := by cfc_tac) :
    cstarConcreteMap hij (cfc f a) = cfc f (cstarConcreteMap hij a) :=
  StarAlgHomClass.map_cfc (cstarConcreteMap hij) f a
    (hφ := (cstarConcreteMap_isometry hij).continuous)

/-- `CFC.log` commutes with every C⋆-matrix tower embedding `cstarConcreteMap hij`. -/
theorem cstarConcreteMap_cfc_log {i j : ℕ} (hij : i ≤ j)
    {a : CStarMatrixStage i} (ha : IsStrictlyPositive a) :
    cstarConcreteMap hij (CFC.log a) = CFC.log (cstarConcreteMap hij a) := by
  change cstarConcreteMap hij (cfc Real.log a) = cfc Real.log (cstarConcreteMap hij a)
  exact cstarConcreteMap_cfc_real hij Real.log a
    (hf := Real.continuousOn_log.mono fun x hx => (ha.spectrum_pos hx).ne')
    (ha := ha.isSelfAdjoint)

/-- `a ^ t` (real power via CFC) commutes with every C⋆-matrix tower embedding `cstarConcreteMap hij`. -/
theorem cstarConcreteMap_cfc_rpow {i j : ℕ} (hij : i ≤ j)
    (a : CStarMatrixStage i) (t : ℝ)
    (ha : 0 ≤ a := by cfc_tac) :
    cstarConcreteMap hij (a ^ t) = (cstarConcreteMap hij a) ^ t := by
  have hpos : 0 ≤ cstarConcreteMap hij a := by
    rw [← map_zero (cstarConcreteMap hij)]
    exact (cstarConcreteMap_le_iff hij 0 a).mpr ha
  rw [CFC.rpow_eq_cfc_real ha, CFC.rpow_eq_cfc_real hpos]
  by_cases ht : ContinuousOn (fun x : ℝ => x ^ t) (spectrum ℝ a)
  · exact cstarConcreteMap_cfc_real hij (fun x : ℝ => x ^ t) a
      (hf := ht) (ha := ha.isSelfAdjoint)
  · have ht' : ¬ ContinuousOn (fun x : ℝ => x ^ t) (spectrum ℝ (cstarConcreteMap hij a)) := by
      rwa [cstarConcreteMap_spectrum_real_eq hij ha.isSelfAdjoint]
    rw [cfc_apply_of_not_continuousOn a ht, cfc_apply_of_not_continuousOn _ ht', map_zero]

/-- The divisibility root approximant `opRootDiff k (opNthRoot k a) = k • (a^{1/k} - 1)`
commutes strictly with `cstarConcreteMap`. -/
theorem cstarConcreteMap_divisibility_root_approx {i j : ℕ} (hij : i ≤ j)
    (k : PNatDiv) {a : CStarMatrixStage i} (ha : 0 ≤ a) :
    cstarConcreteMap hij (opRootDiff k (opNthRoot k a)) =
      opRootDiff k (opNthRoot k (cstarConcreteMap hij a)) := by
  rw [starAlgHom_opRootDiff]
  dsimp [opNthRoot]
  congr 1
  exact cstarConcreteMap_cfc_rpow hij a ((k.val : ℝ)⁻¹) ha

/-- Strictly positive elements push forward to strictly positive elements with identical real
spectrum, and their divisibility root colimit converges to `CFC.log (cstarConcreteMap hij a) =
cstarConcreteMap hij (CFC.log a)`. -/
theorem cstarConcreteMap_divisibility_log_tendsto {i j : ℕ} (hij : i ≤ j)
    {a : CStarMatrixStage i} (ha : IsStrictlyPositive a) :
    IsStrictlyPositive (cstarConcreteMap hij a) ∧
    Filter.Tendsto
      (fun k : PNatDiv => opRootDiff k (opNthRoot k (cstarConcreteMap hij a)))
      Filter.atTop (nhds (cstarConcreteMap hij (CFC.log a))) := by
  have hsa : IsSelfAdjoint (cstarConcreteMap hij a) := ha.isSelfAdjoint.map (cstarConcreteMap hij)
  have hspec_pos : ∀ x ∈ spectrum ℝ (cstarConcreteMap hij a), 0 < x := by
    intro x hx
    rw [cstarConcreteMap_spectrum_real_eq hij ha.isSelfAdjoint] at hx
    exact ha.spectrum_pos hx
  have hsp : IsStrictlyPositive (cstarConcreteMap hij a) :=
    CStarAlgebra.isStrictlyPositive_iff_isSelfAdjoint_and_spectrum_pos.mpr ⟨hsa, hspec_pos⟩
  refine ⟨hsp, ?_⟩
  rw [cstarConcreteMap_cfc_log hij ha]
  exact tendsto_opRootDiff_cfc_log hsp

end UpwardSpectralPermanence

/-! ## Section 2: Downward Coarse-Graining — Conditional-Expectation Skeleton & Spectral Moments -/

section DownwardSkeleton

/-- On the real `Cl(1,1)` matrix tower, tensor embedding `A ↦ A ⊗ I₂` squares the characteristic
polynomial determinant `det(λI - A ⊗ I₂) = det(λI - A)²`, doubling algebraic multiplicities
while keeping the eigenvalue set unchanged. -/
theorem matStageEmbed_charpoly_det_sq (n : ℕ) (r : ℝ) (A : MatStage n) :
    Matrix.det (r • (1 : MatStage (n + 1)) - matStageEmbed n A) =
      (Matrix.det (r • (1 : MatStage n) - A)) ^ (2 : ℕ) := by
  have hsub : r • (1 : MatStage (n + 1)) - matStageEmbed n A =
      matStageEmbed n (r • (1 : MatStage n) - A) := by
    change r • (1 : MatStage (n + 1)) - stageEmbed n A =
      stageEmbed n (r • (1 : MatStage n) - A)
    rw [map_sub, map_smul, map_one]
  rw [hsub, matStageEmbed_det]

/-- All normalized trace spectral moments `2⁻ⁿ Tr(Aᵏ)` carry over identically up the `Cl(1,1)`
matrix tensor tower. -/
theorem normalizedTrace_stageEmbed_pow (n k : ℕ) (A : MatStage n) :
    normalizedTrace (n + 1) ((stageEmbed n A) ^ k) = normalizedTrace n (A ^ k) := by
  rw [← map_pow, stageEmbed_apply, normalizedTrace_matStageEmbed_readout]

/-- The conditional expectation `stageRestrict n` is an exact left inverse on every power `Aᵏ`
pushed into stage `n + 1`. -/
theorem stageRestrict_stageEmbed_pow (n k : ℕ) (A : MatStage n) :
    stageRestrict n ((stageEmbed n A) ^ k) = A ^ k := by
  rw [← map_pow, stageRestrict_stageEmbed]

/-- **Theorem (Normalized Trace Invariance of Conditional Expectation):** Coarse-graining downward
with `stageRestrict n` preserves the normalized trace state `normalizedTrace`. -/
theorem normalizedTrace_stageRestrict (n : ℕ) (Y : MatStage (n + 1)) :
    normalizedTrace n (stageRestrict n Y) = normalizedTrace (n + 1) Y :=
  InfoGeometry.Canonical.Cl11CompatibleLocalStateNet.normalizedTrace_stageRestrict n Y

/-- Restriction of a Kronecker product is its normalized last-factor trace. -/
theorem stageRestrict_kronecker (n : ℕ) (A : MatStage n)
    (B : Matrix (Fin 2) (Fin 2) ℝ) :
    stageRestrict n (A ⊗ₖ B) = ((B 0 0 + B 1 1) / 2) • A := by
  ext i j
  change (A i j * B 0 0 + A i j * B 1 1) / 2 =
    ((B 0 0 + B 1 1) / 2) * A i j
  ring

/-- Left bimodule law for `stageRestrict`: coarse embedded operators pull out on the left. -/
theorem stageRestrict_embed_mul (n : ℕ) (A : MatStage n)
    (Y : MatStage (n + 1)) :
    stageRestrict n (stageEmbed n A * Y) = A * stageRestrict n Y := by
  ext i j
  change
    ((∑ k : Idx n × Fin 2,
        (A i k.1 * (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 k.2) * Y k (j, 0)) +
      (∑ k : Idx n × Fin 2,
        (A i k.1 * (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 k.2) * Y k (j, 1))) / 2 =
      ∑ k : Idx n, A i k * ((Y (k, 0) (j, 0) + Y (k, 1) (j, 1)) / 2)
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two,
    Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
    mul_one, mul_zero, zero_mul, add_zero, zero_add]
  calc
    (∑ k : Idx n, A i k * Y (k, 0) (j, 0) + ∑ k : Idx n, A i k * Y (k, 1) (j, 1)) / 2 =
        (∑ k : Idx n, (A i k * Y (k, 0) (j, 0) + A i k * Y (k, 1) (j, 1))) / 2 := by
      rw [Finset.sum_add_distrib]
    _ = ∑ k : Idx n, (A i k * Y (k, 0) (j, 0) + A i k * Y (k, 1) (j, 1)) / 2 :=
      Finset.sum_div _ _ _
    _ = _ := by
      refine Finset.sum_congr rfl fun k _ => ?_
      ring

/-- Right bimodule law for `stageRestrict`: coarse embedded operators pull out on the right. -/
theorem stageRestrict_mul_embed (n : ℕ) (Y : MatStage (n + 1))
    (A : MatStage n) :
    stageRestrict n (Y * stageEmbed n A) = stageRestrict n Y * A := by
  have h := stageRestrict_embed_mul n Aᵀ Yᵀ
  have hs : stageEmbed n Aᵀ = (stageEmbed n A)ᵀ := by
    simpa only [Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using stageEmbed_star n A
  rw [hs, ← Matrix.transpose_mul, stageRestrict_transpose] at h
  have ht := congrArg Matrix.transpose h
  simpa only [Matrix.transpose_transpose, Matrix.transpose_mul,
    stageRestrict_transpose] using ht

/-- Positive semidefiniteness is preserved by averaging the two principal diagonal blocks. -/
theorem stageRestrict_posSemidef (n : ℕ) {Y : MatStage (n + 1)}
    (hY : Y.PosSemidef) : (stageRestrict n Y).PosSemidef := by
  have h0 := hY.submatrix (fun i : Idx n => (i, (0 : Fin 2)))
  have h1 := hY.submatrix (fun i : Idx n => (i, (1 : Fin 2)))
  have h := (h0.add h1).smul (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  convert h using 1
  ext i j
  change (Y (i, 0) (j, 0) + Y (i, 1) (j, 1)) / 2 =
    (1 / 2 : ℝ) * (Y (i, 0) (j, 0) + Y (i, 1) (j, 1))
  ring

/-- Re-embedded conditional-expectation projection on `MatStage (n + 1)`. -/
def stageExpectation (n : ℕ) : MatStage (n + 1) →ₗ[ℝ] MatStage (n + 1) :=
  (stageEmbed n).toLinearMap.comp (stageRestrict n)

@[simp]
theorem stageExpectation_apply (n : ℕ) (Y : MatStage (n + 1)) :
    stageExpectation n Y = stageEmbed n (stageRestrict n Y) := rfl

/-- Coarse-graining twice agrees with coarse-graining once (`stageExpectation` is idempotent). -/
theorem stageExpectation_idempotent (n : ℕ) :
    stageExpectation n ∘ₗ stageExpectation n = stageExpectation n := by
  apply LinearMap.ext
  intro Y
  change stageEmbed n (stageRestrict n (stageEmbed n (stageRestrict n Y))) =
    stageEmbed n (stageRestrict n Y)
  rw [stageRestrict_stageEmbed]

/-- Every operator splits into a coarse skeleton plus a conditional-expectation kernel residual. -/
theorem stageRestrict_residual (n : ℕ) (Y : MatStage (n + 1)) :
    stageRestrict n (Y - stageExpectation n Y) = 0 := by
  rw [map_sub, stageExpectation_apply, stageRestrict_stageEmbed, sub_self]

/-- Last-factor off-diagonal Witt creation matrix unit in `MatStage (n + 1)`. -/
def fineCreation (n : ℕ) : MatStage (n + 1) :=
  (1 : MatStage n) ⊗ₖ wittCreationBase

theorem fineCreation_ne_zero (n : ℕ) : fineCreation n ≠ 0 := by
  intro h
  have he := congrArg (fun M : MatStage (n + 1) =>
    M ((default : Idx n), (0 : Fin 2)) ((default : Idx n), (1 : Fin 2))) h
  change (1 : MatStage n) default default * 1 = (0 : ℝ) at he
  simp at he

@[simp]
theorem stageRestrict_fineCreation (n : ℕ) :
    stageRestrict n (fineCreation n) = 0 := by
  rw [fineCreation, stageRestrict_kronecker]
  norm_num [wittCreationBase]

theorem stageRestrict_fineCreation_gram (n : ℕ) :
    stageRestrict n (star (fineCreation n) * fineCreation n) =
      (1 / 2 : ℝ) • (1 : MatStage n) := by
  have hs : star (fineCreation n) = (1 : MatStage n) ⊗ₖ star wittCreationBase := by
    ext ⟨i, a⟩ ⟨j, b⟩
    change star ((1 : MatStage n) j i * wittCreationBase b a) =
      (1 : MatStage n) i j * star (wittCreationBase b a)
    simp [Matrix.one_apply, eq_comm]
  have hm : star (fineCreation n) * fineCreation n =
      (1 : MatStage n) ⊗ₖ (star wittCreationBase * wittCreationBase) := by
    rw [hs]
    change ((1 : MatStage n) ⊗ₖ star wittCreationBase) *
      ((1 : MatStage n) ⊗ₖ wittCreationBase) = _
    rw [← Matrix.mul_kronecker_mul, one_mul]
  rw [hm, stageRestrict_kronecker]
  congr 1
  norm_num [wittCreationBase, Matrix.star_eq_conjTranspose, Matrix.mul_apply,
    Fin.sum_univ_two]

/-- Every fine-stage operator `Y : MatStage (n + 1)` decomposes canonically into an idempotent
coarse skeleton `stageExpectation n Y` plus a conditional-expectation kernel fluctuation
`Y - stageExpectation n Y`. -/
theorem stageExpectation_skeleton_fluctuation_decomp (n : ℕ) (Y : MatStage (n + 1)) :
    Y = stageExpectation n Y + (Y - stageExpectation n Y) ∧
    stageExpectation n (stageExpectation n Y) = stageExpectation n Y ∧
    stageRestrict n (Y - stageExpectation n Y) = 0 := by
  refine ⟨by abel, ?_, stageRestrict_residual n Y⟩
  exact LinearMap.congr_fun (stageExpectation_idempotent n) Y

/-- The fine off-diagonal mode `fineCreation n` is nonzero and killed linearly by the conditional
expectation, while its positive Gram operator `star (fineCreation n) * fineCreation n` survives as
`(1 / 2) • 1` at stage `n` with normalized trace `1 / 2`. -/
theorem skeleton_erases_fine_mode_retains_gram (n : ℕ) :
    fineCreation n ≠ 0 ∧
    stageRestrict n (fineCreation n) = 0 ∧
    stageRestrict n (star (fineCreation n) * fineCreation n) = (1 / 2 : ℝ) • (1 : MatStage n) ∧
    normalizedTrace (n + 1) (star (fineCreation n) * fineCreation n) = (1 / 2 : ℝ) := by
  refine ⟨fineCreation_ne_zero n, stageRestrict_fineCreation n,
    stageRestrict_fineCreation_gram n, ?_⟩
  rw [← normalizedTrace_stageRestrict n (star (fineCreation n) * fineCreation n),
    stageRestrict_fineCreation_gram n]
  unfold normalizedTrace
  have htr : Matrix.trace ((1 / 2 : ℝ) • (1 : MatStage n)) = (1 / 2 : ℝ) * (2 : ℝ) ^ n := by
    rw [Matrix.trace_smul, smul_eq_mul, Matrix.trace_one, idx_card_pow_two]
    push_cast
    rfl
  rw [htr]
  have hpow : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  field_simp [hpow]

end DownwardSkeleton

/-! ## Section 3: Instantiating Einstein–Cartan Colimit Forms & Skeleton Retraction on `Cl(1,1)` -/

section Cl11EinsteinCartanColimit

open InfoGeometry.Clifford.Cl11TensorTowerLimit

/-- Lift the `Cl11TensorTowerLimit.ofStage n` ring embedding to an `ℝ`-linear map compatible with
the `Algebra ℝ Limit` module structure. -/
noncomputable def cl11OfStageLin (n : ℕ) : MatStage n →ₗ[ℝ] Limit where
  toFun := ofStage n
  map_add' x y := ofStage_add n x y
  map_smul' r x := by
    change ofStage n (r • x) = r • ofStage n x
    rw [Algebra.smul_def, ofStage_mul, ← realAlgebraMap_stage n r,
      Algebra.smul_def]
    rfl

@[simp]
theorem cl11OfStageLin_apply (n : ℕ) (x : MatStage n) :
    cl11OfStageLin n x = ofStage n x := rfl

/-- Cocone compatibility of `cl11OfStageLin` with the `stageEmbed` tower bonding maps. -/
theorem cl11OfStageLin_comp_stageEmbed (n : ℕ) :
    (cl11OfStageLin (n + 1)).comp (stageEmbed n).toLinearMap = cl11OfStageLin n := by
  ext x
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, cl11OfStageLin_apply,
    ofStage_apply_bond]

/-- Downward conditional-expectation coarse-graining exactly retracts pushed Einstein–Cartan
tetrad vectors back to stage `n`. -/
theorem cl11_skeleton_retract_tetrad {d_dim : ℕ} (n : ℕ)
    (e : TetradVector d_dim ℝ (MatStage n)) :
    mapTetrad (stageRestrict n) (mapTetrad (stageEmbed n).toLinearMap e) = e := by
  rw [← mapTetrad_comp]
  have hcomp : (stageRestrict n).comp (stageEmbed n).toLinearMap = LinearMap.id := by
    ext A
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, stageRestrict_stageEmbed,
      LinearMap.id_apply]
  rw [hcomp, mapTetrad_id]

/-- Downward conditional-expectation coarse-graining exactly retracts pushed Einstein–Cartan
spin connections back to stage `n`. -/
theorem cl11_skeleton_retract_spinConnection {d_dim : ℕ} (n : ℕ)
    (omega : SpinConnectionMatrix d_dim ℝ (MatStage n)) :
    mapSpinConnection (stageRestrict n) (mapSpinConnection (stageEmbed n).toLinearMap omega) =
      omega := by
  rw [← mapSpinConnection_comp]
  have hcomp : (stageRestrict n).comp (stageEmbed n).toLinearMap = LinearMap.id := by
    ext A
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, stageRestrict_stageEmbed,
      LinearMap.id_apply]
  rw [hcomp, mapSpinConnection_id]

/-- Direct instantiation of Cartan torsion colimit invariance on `Cl11TensorTowerLimit`. -/
theorem cl11_colimit_torsionForm
    (dStage : ∀ n, Module.End ℝ (ExteriorAlgebra ℝ (MatStage n)))
    (dInf : Module.End ℝ (ExteriorAlgebra ℝ Limit))
    (hd : ∀ n x, ExteriorAlgebra.map (cl11OfStageLin n) (dStage n x) =
      dInf (ExteriorAlgebra.map (cl11OfStageLin n) x))
    {d_dim : ℕ} (n m : ℕ)
    (omega : SpinConnectionMatrix d_dim ℝ (MatStage n))
    (e : TetradVector d_dim ℝ (MatStage n)) :
    torsionForm dInf
        (mapSpinConnection (cl11OfStageLin (n + m))
          (mapSpinConnection (linSeq MatStage (fun k => (stageEmbed k).toLinearMap) n m) omega))
        (mapTetrad (cl11OfStageLin (n + m))
          (mapTetrad (linSeq MatStage (fun k => (stageEmbed k).toLinearMap) n m) e)) =
      mapTetrad (cl11OfStageLin n) (torsionForm (dStage n) omega e) :=
  colimit_tower_torsionForm_compat MatStage (fun k => (stageEmbed k).toLinearMap) Limit
    cl11OfStageLin cl11OfStageLin_comp_stageEmbed dStage dInf hd n m omega e

/-- Direct instantiation of Riemann curvature colimit invariance on `Cl11TensorTowerLimit`. -/
theorem cl11_colimit_riemannCurvatureForm
    (dStage : ∀ n, Module.End ℝ (ExteriorAlgebra ℝ (MatStage n)))
    (dInf : Module.End ℝ (ExteriorAlgebra ℝ Limit))
    (hd : ∀ n x, ExteriorAlgebra.map (cl11OfStageLin n) (dStage n x) =
      dInf (ExteriorAlgebra.map (cl11OfStageLin n) x))
    {d_dim : ℕ} (n m : ℕ)
    (omega : SpinConnectionMatrix d_dim ℝ (MatStage n)) :
    riemannCurvatureForm dInf
        (mapSpinConnection (cl11OfStageLin (n + m))
          (mapSpinConnection (linSeq MatStage (fun k => (stageEmbed k).toLinearMap) n m) omega)) =
      mapSpinConnection (cl11OfStageLin n) (riemannCurvatureForm (dStage n) omega) :=
  colimit_tower_riemannCurvatureForm_compat MatStage (fun k => (stageEmbed k).toLinearMap) Limit
    cl11OfStageLin cl11OfStageLin_comp_stageEmbed dStage dInf hd n m omega

end Cl11EinsteinCartanColimit

/-! ## Section 4: Noncommutativity Witnesses & Master Synthesis -/

section MasterSynthesis

/-- Carrier-matched noncommutativity witness on `MatStage 1`. -/
theorem matStage_one_noncommutative :
    ∃ A B : MatStage 1, A * B ≠ B * A := by
  let p0 : Idx 1 := ((0 : Fin 1), (0 : Fin 2))
  let p1 : Idx 1 := ((0 : Fin 1), (1 : Fin 2))
  let A : MatStage 1 := Matrix.single p0 p0 (1 : ℝ)
  let B : MatStage 1 := Matrix.single p0 p1 (1 : ℝ)
  have hp : p0 ≠ p1 := fun heq => absurd (congrArg Prod.snd heq) (by decide)
  refine ⟨A, B, ?_⟩
  intro h
  have h01 := congrFun (congrFun h p0) p1
  have hAB : (A * B) p0 p1 = 1 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single p0]
    · simp [A, B]
    · intro x _ hx
      simp [A, hx.symm]
    · intro hx; exact absurd (Finset.mem_univ p0) hx
  have hBA : (B * A) p0 p1 = 0 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun x _ => ?_
    simp [A, hp]
  rw [hAB, hBA] at h01
  exact one_ne_zero h01

/-- Carrier-matched noncommutativity witness on `CStarMatrixStage 1`. -/
theorem cstarMatrixStage_one_noncommutative :
    ∃ A B : CStarMatrixStage 1, A * B ≠ B * A := by
  let A₀ : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ := !![(1 : ℂ), 0; 0, -1]
  let B₀ : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ := !![(0 : ℂ), 1; 1, 0]
  refine ⟨CStarMatrix.ofMatrixStarAlgEquiv A₀, CStarMatrix.ofMatrixStarAlgEquiv B₀, ?_⟩
  intro h
  have h0 : A₀ * B₀ = B₀ * A₀ := by
    apply (CStarMatrix.ofMatrixStarAlgEquiv :
      Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ ≃⋆ₐ[ℂ] CStarMatrixStage 1).injective
    rw [map_mul, map_mul]
    exact h
  have h01 : (A₀ * B₀) 0 1 = (B₀ * A₀) 0 1 := congrFun (congrFun h0 0) 1
  simp only [A₀, B₀, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h01
  norm_num at h01

/-- **Master Synthesis: Spectral Permanence Upward vs. Conditional-Expectation Skeleton Downward**
Combines:
1. Real spectral permanence, norm isometry, and `CFC.log` transport along `cstarConcreteMap`;
2. Characteristic determinant squaring and normalized spectral-moment invariance along `stageEmbed`;
3. Conditional-expectation normalized trace invariance, skeleton-fluctuation splitting, and
   erasure of `fineCreation` with survival of its positive Gram trace along `stageRestrict`;
4. Exact retraction of pushed Einstein–Cartan tetrads and spin connections (`stageRestrict ∘ stageEmbed`);
5. Both explicit carrier-matched noncommutativity witnesses (`MatStage 1` and `CStarMatrixStage 1`). -/
theorem clifford_tower_spectral_permanence_skeleton_synthesis
    {i j : ℕ} (hij : i ≤ j) {a : CStarMatrixStage i} (ha : IsStrictlyPositive a)
    (n k : ℕ) (r : ℝ) (A : MatStage n) (Y : MatStage (n + 1))
    {d_dim : ℕ} (e : TetradVector d_dim ℝ (MatStage n))
    (omega : SpinConnectionMatrix d_dim ℝ (MatStage n)) :
    (spectrum ℝ (cstarConcreteMap hij a) = spectrum ℝ a ∧
      ‖cstarConcreteMap hij a‖ = ‖a‖ ∧
      cstarConcreteMap hij (CFC.log a) = CFC.log (cstarConcreteMap hij a)) ∧
    (Matrix.det (r • (1 : MatStage (n + 1)) - matStageEmbed n A) =
        (Matrix.det (r • (1 : MatStage n) - A)) ^ (2 : ℕ) ∧
      normalizedTrace (n + 1) ((stageEmbed n A) ^ k) = normalizedTrace n (A ^ k)) ∧
    (normalizedTrace n (stageRestrict n Y) = normalizedTrace (n + 1) Y ∧
      stageRestrict n (fineCreation n) = 0 ∧
      normalizedTrace (n + 1) (star (fineCreation n) * fineCreation n) = (1 / 2 : ℝ)) ∧
    (mapTetrad (stageRestrict n) (mapTetrad (stageEmbed n).toLinearMap e) = e ∧
      mapSpinConnection (stageRestrict n) (mapSpinConnection (stageEmbed n).toLinearMap omega) =
        omega) ∧
    ((∃ X₁ X₂ : MatStage 1, X₁ * X₂ ≠ X₂ * X₁) ∧
      (∃ Z₁ Z₂ : CStarMatrixStage 1, Z₁ * Z₂ ≠ Z₂ * Z₁)) := by
  refine ⟨⟨cstarConcreteMap_spectrum_real_eq hij ha.isSelfAdjoint,
      cstarConcreteMap_norm hij a, cstarConcreteMap_cfc_log hij ha⟩,
    ⟨matStageEmbed_charpoly_det_sq n r A, normalizedTrace_stageEmbed_pow n k A⟩,
    ⟨normalizedTrace_stageRestrict n Y,
      (skeleton_erases_fine_mode_retains_gram n).2.1,
      (skeleton_erases_fine_mode_retains_gram n).2.2.2⟩,
    ⟨cl11_skeleton_retract_tetrad n e, cl11_skeleton_retract_spinConnection n omega⟩,
    ⟨matStage_one_noncommutative, cstarMatrixStage_one_noncommutative⟩⟩

end MasterSynthesis

end InfoGeometry.Canonical.CliffordTowerSpectralPermanenceSkeletonBridge
