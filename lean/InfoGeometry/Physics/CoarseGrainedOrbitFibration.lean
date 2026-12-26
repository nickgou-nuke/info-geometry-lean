/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Physics.PolarizedChiralCurvatureGram
import InfoGeometry.Physics.ModularSynthesisSoldering
import InfoGeometry.Canonical.KuboMoriBogoliubovPositiveForm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Physics.CoarseGrainedOrbitFibration

open KuboMoriBogoliubov
open KuboMoriBogoliubov.FaithfulDensityState
open InfoGeometry.Canonical.ModularLogarithmicMean
open InfoGeometry.Canonical.FiniteTomitaKuboMori
open InfoGeometry.Physics.PolarizedChiralCurvatureGram
open InfoGeometry.Physics.SynthesisUniversalQuotient
open InfoGeometry.Physics.ModularSynthesisSoldering
open Matrix
open scoped BigOperators Matrix

/-! ## Scalar Algebraic Helpers -/

section ScalarHelpers

private theorem scalar_complex_diff_mul_eq (a b z : ℂ) (h : z * a = b * z) :
    (a - b) * z = 0 := by
  calc
    (a - b) * z = z * a - b * z := by ring
    _ = 0 := sub_eq_zero.mpr h

private theorem scalar_real_diff_mul_eq (a b z : ℝ) (h : z * a = b * z) :
    (a - b) * z = 0 := by
  calc
    (a - b) * z = z * a - b * z := by ring
    _ = 0 := sub_eq_zero.mpr h

private theorem scalar_orbit_entry_complex (pi pj z : ℂ) (hdiff : pj - pi ≠ 0) :
    -Complex.I * (Complex.I * z / (pj - pi) * pj - pi * (Complex.I * z / (pj - pi))) = z := by
  calc
    -Complex.I * (Complex.I * z / (pj - pi) * pj - pi * (Complex.I * z / (pj - pi)))
        = (-Complex.I * Complex.I) * z * ((pj - pi) / (pj - pi)) := by ring
    _ = 1 * z * 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg, div_self hdiff]
    _ = z := by ring

private theorem scalar_sub_proj_cancel (a b c d : ℝ) (h1 : d = b) (h2 : c = b) :
    (a + -b) + (-c + d) = a - d := by
  rw [h2, h1, neg_add_cancel, add_zero, sub_eq_add_neg]

end ScalarHelpers

/-! ## 1. Vertical / Horizontal BKM Orthogonal Decomposition (`∂_μ ρ = -i [H_μ, ρ] + K_ρ(L_μ)`) -/

section OrbitBKMOrthogonalDecomposition

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Complex diagonal density matrix `ρ = diag(p_1, ..., p_n)` embedded into `Matrix n n ℂ`. -/
def densityMatC (rho : FaithfulDensityState n) : Matrix n n ℂ :=
  Matrix.diagonal (fun i => (rho.eigenvalues i : ℂ))

theorem densityMatC_conjTranspose (rho : FaithfulDensityState n) :
    (densityMatC rho)ᴴ = densityMatC rho := by
  ext i j
  simp only [densityMatC, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  by_cases h : j = i
  · subst h
    simp
  · simp [h, Ne.symm h]

/-- Vertical unitary-orbit tangent vector `-i [H, ρ]` in `Matrix n n ℂ`. -/
def verticalOrbitTangent (rho : FaithfulDensityState n) (H : Matrix n n ℂ) : Matrix n n ℂ :=
  (-Complex.I) • (H * densityMatC rho - densityMatC rho * H)

/-- Horizontal Kubo–Mori–Bogoliubov gradient tangent `K_ρ(L)` in `Matrix n n ℂ`. -/
def horizontalBKMTangent (rho : FaithfulDensityState n) (L : Matrix n n ℂ) : Matrix n n ℂ :=
  Matrix.of fun i j => (rho.bkmWeight j i : ℂ) * L i j

theorem commute_densityMatC_iff (rho : FaithfulDensityState n) (L : Matrix n n ℂ) :
    Commute L (densityMatC rho) ↔
      ∀ i j : n, rho.eigenvalues i ≠ rho.eigenvalues j → L i j = 0 := by
  constructor
  · intro hcomm i j hij
    have hentry := congrArg (fun M : Matrix n n ℂ => M i j) hcomm.eq
    simp only [densityMatC, Matrix.mul_diagonal, Matrix.diagonal_mul] at hentry
    have hdiff := scalar_complex_diff_mul_eq
      (rho.eigenvalues j : ℂ) (rho.eigenvalues i : ℂ) (L i j) hentry
    have hne : (rho.eigenvalues j : ℂ) - (rho.eigenvalues i : ℂ) ≠ 0 := by
      intro hzero
      apply hij
      exact Complex.ofReal_injective (sub_eq_zero.mp hzero).symm
    exact (mul_eq_zero.mp hdiff).resolve_left hne
  · intro hzero
    rw [commute_iff_eq]
    ext i j
    simp only [densityMatC, Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hij : rho.eigenvalues i = rho.eigenvalues j
    · rw [hij, mul_comm]
    · simp [hzero i j hij]

theorem commute_horizontalBKMTangent (rho : FaithfulDensityState n) {L : Matrix n n ℂ}
    (hcomm : Commute L (densityMatC rho)) :
    Commute (horizontalBKMTangent rho L) (densityMatC rho) := by
  rw [commute_densityMatC_iff] at hcomm ⊢
  intro i j hij
  simp [horizontalBKMTangent, hcomm i j hij]

/-- Exact Hilbert–Schmidt / inverse-BKM trace orthogonality between any vertical unitary-orbit
tangent `-i [H, ρ]` and any observable `L` commuting with `ρ`. -/
theorem vertical_trace_orthogonal_to_commuting
    (rho : FaithfulDensityState n) (H L : Matrix n n ℂ)
    (hcomm : Commute L (densityMatC rho)) :
    Matrix.trace ((verticalOrbitTangent rho H)ᴴ * L) = 0 := by
  unfold verticalOrbitTangent
  have hconj :
      ((-Complex.I) • (H * densityMatC rho - densityMatC rho * H))ᴴ =
        Complex.I • (densityMatC rho * Hᴴ - Hᴴ * densityMatC rho) := by
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, densityMatC_conjTranspose]
    simp
  rw [hconj, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, sub_mul, Matrix.trace_sub]
  have hcyc :
      Matrix.trace (densityMatC rho * Hᴴ * L) = Matrix.trace (Hᴴ * densityMatC rho * L) := by
    calc
      Matrix.trace (densityMatC rho * Hᴴ * L)
          = Matrix.trace (densityMatC rho * (Hᴴ * L)) := by rw [Matrix.mul_assoc]
      _ = Matrix.trace ((Hᴴ * L) * densityMatC rho) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (Hᴴ * (L * densityMatC rho)) := by rw [Matrix.mul_assoc]
      _ = Matrix.trace (Hᴴ * (densityMatC rho * L)) := by rw [hcomm.eq]
      _ = Matrix.trace (Hᴴ * densityMatC rho * L) := by rw [Matrix.mul_assoc]
  rw [hcyc, sub_self, mul_zero]

/-- **Vertical/Horizontal BKM Orthogonality Theorem (Complex Matrix Carrier):**
Any vertical orbit tangent `V_vert = -i [H, ρ]` is orthogonal in the trace pairing
to both a commuting gradient `L` and its BKM horizontal tangent `K_ρ(L)`. -/
theorem vertical_bkm_orthogonal_to_commuting_horizontal
    (rho : FaithfulDensityState n) (H L : Matrix n n ℂ)
    (hcomm : Commute L (densityMatC rho)) :
    Matrix.trace ((verticalOrbitTangent rho H)ᴴ * L) = 0 ∧
    Matrix.trace ((verticalOrbitTangent rho H)ᴴ * horizontalBKMTangent rho L) = 0 :=
  ⟨vertical_trace_orthogonal_to_commuting rho H L hcomm,
   vertical_trace_orthogonal_to_commuting rho H (horizontalBKMTangent rho L)
     (commute_horizontalBKMTangent rho hcomm)⟩

theorem commute_densityMatrix_iff (rho : FaithfulDensityState n) (L : Matrix n n ℝ) :
    Commute L rho.densityMatrix ↔
      ∀ i j : n, rho.eigenvalues i ≠ rho.eigenvalues j → L i j = 0 := by
  constructor
  · intro hcomm i j hij
    have hentry := congrArg (fun M : Matrix n n ℝ => M i j) hcomm.eq
    simp only [FaithfulDensityState.densityMatrix, Matrix.mul_diagonal,
      Matrix.diagonal_mul] at hentry
    have hdiff := scalar_real_diff_mul_eq
      (rho.eigenvalues j) (rho.eigenvalues i) (L i j) hentry
    exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr (Ne.symm hij))
  · intro hzero
    rw [commute_iff_eq]
    ext i j
    simp only [FaithfulDensityState.densityMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hij : rho.eigenvalues i = rho.eigenvalues j
    · rw [hij, mul_comm]
    · simp [hzero i j hij]

theorem commute_kuboAction_densityMatrix (rho : FaithfulDensityState n) {L : Matrix n n ℝ}
    (hcomm : Commute L rho.densityMatrix) :
    Commute (kuboAction rho.eigenvalues L) rho.densityMatrix := by
  rw [commute_densityMatrix_iff] at hcomm ⊢
  intro i j hij
  simp [kuboAction, hcomm i j hij]

theorem vertical_real_entry_mul_commuting_eq_zero
    (rho : FaithfulDensityState n) (H L : Matrix n n ℝ)
    (hcomm : Commute L rho.densityMatrix) (i j : n) :
    (H * rho.densityMatrix - rho.densityMatrix * H) i j * L i j = 0 := by
  rw [commute_densityMatrix_iff] at hcomm
  simp only [Matrix.sub_apply, FaithfulDensityState.densityMatrix,
    Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hij : rho.eigenvalues i = rho.eigenvalues j
  · rw [hij, mul_comm (H i j) (rho.eigenvalues j), sub_self, zero_mul]
  · rw [hcomm i j hij, mul_zero]

/-- **Vertical/Horizontal BKM Orthogonality Theorem (Real `bkmInnerProduct` Carrier):**
For any real generator `H` and commuting `L` (`[L, ρ] = 0`), `[H, ρ]` is `bkmInnerProduct`-orthogonal to `L`. -/
theorem vertical_bkm_real_orthogonal_to_commuting
    (rho : FaithfulDensityState n) (H L : Matrix n n ℝ)
    (hcomm : Commute L rho.densityMatrix) :
    rho.bkmInnerProduct (H * rho.densityMatrix - rho.densityMatrix * H) L = 0 := by
  unfold FaithfulDensityState.bkmInnerProduct
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  rw [vertical_real_entry_mul_commuting_eq_zero rho H L hcomm j i, zero_mul]

/-- **Vertical/Horizontal `kuboPair` Orthogonality Theorem (Real Carrier):**
For any real generator `H` and commuting `L` (`[L, ρ] = 0`), `[H, ρ]` is `kuboPair`-orthogonal to `L`. -/
theorem vertical_kuboPair_real_orthogonal_to_commuting
    (rho : FaithfulDensityState n) (H L : Matrix n n ℝ)
    (hcomm : Commute L rho.densityMatrix) :
    kuboPair rho.eigenvalues (H * rho.densityMatrix - rho.densityMatrix * H) L = 0 := by
  unfold kuboPair hsPair kuboAction
  apply Finset.sum_eq_zero
  intro ij _
  simp only [Matrix.of_apply]
  have hmul := vertical_real_entry_mul_commuting_eq_zero rho H L hcomm ij.1 ij.2
  rw [← mul_assoc, mul_comm ((H * rho.densityMatrix - rho.densityMatrix * H) ij.1 ij.2)
    (logMean (rho.eigenvalues ij.1) (rho.eigenvalues ij.2)), mul_assoc, hmul, mul_zero]

theorem vertical_bkm_real_orthogonal_to_kuboAction
    (rho : FaithfulDensityState n) (H L : Matrix n n ℝ)
    (hcomm : Commute L rho.densityMatrix) :
    rho.bkmInnerProduct (H * rho.densityMatrix - rho.densityMatrix * H)
      (kuboAction rho.eigenvalues L) = 0 :=
  vertical_bkm_real_orthogonal_to_commuting rho H (kuboAction rho.eigenvalues L)
    (commute_kuboAction_densityMatrix rho hcomm)

theorem vertical_kuboPair_real_orthogonal_to_kuboAction
    (rho : FaithfulDensityState n) (H L : Matrix n n ℝ)
    (hcomm : Commute L rho.densityMatrix) :
    kuboPair rho.eigenvalues (H * rho.densityMatrix - rho.densityMatrix * H)
      (kuboAction rho.eigenvalues L) = 0 :=
  vertical_kuboPair_real_orthogonal_to_commuting rho H (kuboAction rho.eigenvalues L)
    (commute_kuboAction_densityMatrix rho hcomm)

/-- Explicit unitary-orbit generator `H` extracting the off-spectral-block part of `δρ`:
`H_{ij} = i δρ_{ij} / (p_j - p_i)` when `p_i ≠ p_j`, and `0` when `p_i = p_j`. -/
def orbitGeneratorC (rho : FaithfulDensityState n) (δρ : Matrix n n ℂ) : Matrix n n ℂ :=
  Matrix.of fun i j =>
    if rho.eigenvalues i = rho.eigenvalues j then 0
    else Complex.I * δρ i j / ((rho.eigenvalues j : ℂ) - (rho.eigenvalues i : ℂ))

/-- Explicit commuting BKM gradient `L` extracting the spectral-block-diagonal part of `δρ`:
`L_{ij} = δρ_{ij} / c(p_j, p_i)` when `p_i = p_j`, and `0` when `p_i ≠ p_j`. -/
def bkmGradientC (rho : FaithfulDensityState n) (δρ : Matrix n n ℂ) : Matrix n n ℂ :=
  Matrix.of fun i j =>
    if rho.eigenvalues i = rho.eigenvalues j then
      δρ i j / (rho.bkmWeight j i : ℂ)
    else 0

theorem bkmGradientC_commute (rho : FaithfulDensityState n) (δρ : Matrix n n ℂ) :
    Commute (bkmGradientC rho δρ) (densityMatC rho) := by
  rw [commute_densityMatC_iff]
  intro i j hij
  simp [bkmGradientC, hij]

theorem verticalOrbitTangent_orbitGeneratorC_apply
    (rho : FaithfulDensityState n) (δρ : Matrix n n ℂ) (i j : n) :
    verticalOrbitTangent rho (orbitGeneratorC rho δρ) i j =
      if rho.eigenvalues i = rho.eigenvalues j then 0 else δρ i j := by
  unfold verticalOrbitTangent orbitGeneratorC densityMatC
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, Matrix.mul_diagonal,
    Matrix.diagonal_mul, Matrix.of_apply]
  by_cases hij : rho.eigenvalues i = rho.eigenvalues j
  · simp [hij]
  · rw [ite_eq_right hij, ite_eq_right hij]
    have hdiff : (rho.eigenvalues j : ℂ) - (rho.eigenvalues i : ℂ) ≠ 0 := by
      intro hzero
      apply hij
      exact Complex.ofReal_injective (sub_eq_zero.mp hzero).symm
    exact scalar_orbit_entry_complex
      (rho.eigenvalues i : ℂ) (rho.eigenvalues j : ℂ) (δρ i j) hdiff

theorem horizontalBKMTangent_bkmGradientC_apply
    (rho : FaithfulDensityState n) (δρ : Matrix n n ℂ) (i j : n) :
    horizontalBKMTangent rho (bkmGradientC rho δρ) i j =
      if rho.eigenvalues i = rho.eigenvalues j then δρ i j else 0 := by
  unfold horizontalBKMTangent bkmGradientC
  simp only [Matrix.of_apply]
  by_cases hij : rho.eigenvalues i = rho.eigenvalues j
  · rw [ite_eq_left hij, ite_eq_left hij]
    have hw : (rho.bkmWeight j i : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (rho.bkm_weight_pos j i).ne'
    exact mul_div_cancel₀ (δρ i j) hw
  · rw [ite_eq_right hij, ite_eq_right hij, mul_zero]

/-- Exact formula `δρ = -i [H, ρ] + K_ρ(L)` using `orbitGeneratorC` and `bkmGradientC`. -/
theorem tangent_vertical_horizontal_decomp_eq
    (rho : FaithfulDensityState n) (δρ : Matrix n n ℂ) :
    δρ = verticalOrbitTangent rho (orbitGeneratorC rho δρ) +
      horizontalBKMTangent rho (bkmGradientC rho δρ) := by
  ext i j
  rw [Matrix.add_apply, verticalOrbitTangent_orbitGeneratorC_apply,
    horizontalBKMTangent_bkmGradientC_apply]
  by_cases hij : rho.eigenvalues i = rho.eigenvalues j
  · simp [hij]
  · simp [hij]

/-- **Vertical/Horizontal BKM Orthogonal Decomposition Theorem (Complex Carrier):**
Every matrix tangent `δρ : Matrix n n ℂ` decomposes as `δρ = -i [H, ρ] + K_ρ(L)` with `[L, ρ] = 0`
and exact trace orthogonality of the vertical and horizontal components. -/
theorem tangent_vertical_horizontal_decomp
    (rho : FaithfulDensityState n) (δρ : Matrix n n ℂ) :
    ∃ H L : Matrix n n ℂ,
      Commute L (densityMatC rho) ∧
      δρ = verticalOrbitTangent rho H + horizontalBKMTangent rho L ∧
      Matrix.trace ((verticalOrbitTangent rho H)ᴴ * L) = 0 ∧
      Matrix.trace ((verticalOrbitTangent rho H)ᴴ * horizontalBKMTangent rho L) = 0 := by
  refine ⟨orbitGeneratorC rho δρ, bkmGradientC rho δρ, bkmGradientC_commute rho δρ,
    tangent_vertical_horizontal_decomp_eq rho δρ, ?_⟩
  exact vertical_bkm_orthogonal_to_commuting_horizontal rho
    (orbitGeneratorC rho δρ) (bkmGradientC rho δρ) (bkmGradientC_commute rho δρ)

/-- Real orbit generator `H` extracting the off-spectral-block part of `δρ : Matrix n n ℝ`. -/
def orbitGeneratorR (rho : FaithfulDensityState n) (δρ : Matrix n n ℝ) : Matrix n n ℝ :=
  Matrix.of fun i j =>
    if rho.eigenvalues i = rho.eigenvalues j then 0
    else δρ i j / (rho.eigenvalues j - rho.eigenvalues i)

/-- Real commuting BKM gradient `L` extracting the spectral-block-diagonal part of `δρ`. -/
def bkmGradientR (rho : FaithfulDensityState n) (δρ : Matrix n n ℝ) : Matrix n n ℝ :=
  Matrix.of fun i j =>
    if rho.eigenvalues i = rho.eigenvalues j then
      δρ i j / rho.eigenvalues i
    else 0

theorem bkmGradientR_commute (rho : FaithfulDensityState n) (δρ : Matrix n n ℝ) :
    Commute (bkmGradientR rho δρ) rho.densityMatrix := by
  rw [commute_densityMatrix_iff]
  intro i j hij
  simp [bkmGradientR, hij]

/-- **Vertical/Horizontal BKM Orthogonal Decomposition Theorem (Real Carrier):**
Every real matrix tangent `δρ : Matrix n n ℝ` decomposes as `δρ = [H, ρ] + K_ρ(L)` with
`[L, ρ] = 0` and exact `bkmInnerProduct` / `kuboPair` orthogonality. -/
theorem tangent_vertical_horizontal_decomp_real
    (rho : FaithfulDensityState n) (δρ : Matrix n n ℝ) :
    ∃ H L : Matrix n n ℝ,
      Commute L rho.densityMatrix ∧
      δρ = (H * rho.densityMatrix - rho.densityMatrix * H) + kuboAction rho.eigenvalues L ∧
      rho.bkmInnerProduct (H * rho.densityMatrix - rho.densityMatrix * H)
        (kuboAction rho.eigenvalues L) = 0 ∧
      kuboPair rho.eigenvalues (H * rho.densityMatrix - rho.densityMatrix * H)
        (kuboAction rho.eigenvalues L) = 0 := by
  refine ⟨orbitGeneratorR rho δρ, bkmGradientR rho δρ, bkmGradientR_commute rho δρ, ?_, ?_, ?_⟩
  · ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, FaithfulDensityState.densityMatrix,
      Matrix.mul_diagonal, Matrix.diagonal_mul, orbitGeneratorR, kuboAction, bkmGradientR,
      Matrix.of_apply]
    by_cases hij : rho.eigenvalues i = rho.eigenvalues j
    · rw [ite_eq_left hij, ite_eq_left hij, hij]
      rw [logMean_same, mul_div_cancel₀ _ (rho.p_pos j).ne']
      ring
    · rw [ite_eq_right hij, ite_eq_right hij, mul_zero, add_zero]
      have hdiff : rho.eigenvalues j - rho.eigenvalues i ≠ 0 :=
        sub_ne_zero.mpr (Ne.symm hij)
      calc
        δρ i j = δρ i j * ((rho.eigenvalues j - rho.eigenvalues i) /
            (rho.eigenvalues j - rho.eigenvalues i)) := by rw [div_self hdiff, mul_one]
        _ = δρ i j / (rho.eigenvalues j - rho.eigenvalues i) * rho.eigenvalues j -
              rho.eigenvalues i * (δρ i j / (rho.eigenvalues j - rho.eigenvalues i)) := by ring
  · exact vertical_bkm_real_orthogonal_to_kuboAction rho
      (orbitGeneratorR rho δρ) (bkmGradientR rho δρ) (bkmGradientR_commute rho δρ)
  · exact vertical_kuboPair_real_orthogonal_to_kuboAction rho
      (orbitGeneratorR rho δρ) (bkmGradientR rho δρ) (bkmGradientR_commute rho δρ)

end OrbitBKMOrthogonalDecomposition

/-! ## 2. Coarse-Graining Monotonicity (`g_coarse ≤ g_fine`) and Nested Kernels -/

section CoarseGrainingDefinition

/-- A coarse-graining map on matrix observables `Matrix ι ι ℝ` that contracts the Kubo–Mori–Bogoliubov
quadratic form `kuboPair p (proj X) (proj X) ≤ kuboPair p X X`. -/
structure CoarseGrainingMap {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ) where
  proj : Matrix ι ι ℝ →ₗ[ℝ] Matrix ι ι ℝ
  contractive : ∀ X : Matrix ι ι ℝ, kuboPair p (proj X) (proj X) ≤ kuboPair p X X

/-- Identity coarse-graining map. -/
def CoarseGrainingMap.id {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ) :
    CoarseGrainingMap p where
  proj := LinearMap.id
  contractive _ := le_rfl

instance : Inhabited (CoarseGrainingMap (fun _ : Unit => (1 : ℝ))) where
  default := CoarseGrainingMap.id (fun _ : Unit => (1 : ℝ))

end CoarseGrainingDefinition

section CoarseGrainingMonotonicity

variable {ι I : Type*} [Fintype ι] [DecidableEq ι]

private theorem kuboPair_sub_proj_eq (p : ι → ℝ)
    (P : Matrix ι ι ℝ →ₗ[ℝ] Matrix ι ι ℝ)
    (hidem : ∀ X : Matrix ι ι ℝ, P (P X) = P X)
    (hsym : ∀ X Y : Matrix ι ι ℝ, kuboPair p (P X) Y = kuboPair p X (P Y))
    (X : Matrix ι ι ℝ) :
    kuboPair p (X - P X) (X - P X) = kuboPair p X X - kuboPair p (P X) (P X) := by
  have hleft :
      kuboPair p (X - P X) (X - P X) =
        (kuboPair p X X + -kuboPair p X (P X)) +
          (-kuboPair p X (P X) + kuboPair p (P X) (P X)) := by
    rw [sub_eq_add_neg, pair_add_right, pair_neg_right]
    rw [kubo_pair_symm p (X + -P X) X, pair_add_right, pair_neg_right]
    rw [kubo_pair_symm p (X + -P X) (P X), pair_add_right, pair_neg_right]
    rw [neg_add, neg_neg, kubo_pair_symm p (P X) X]
  have h1 : kuboPair p (P X) (P X) = kuboPair p X (P X) := by
    calc
      kuboPair p (P X) (P X) = kuboPair p X (P (P X)) := hsym X (P X)
      _ = kuboPair p X (P X) := by rw [hidem X]
  rw [hleft]
  exact scalar_sub_proj_cancel _ _ _ _ h1 rfl

/-- Any `kuboPair p`-self-adjoint idempotent linear map (`P ∘ P = P`, `⟨P X, Y⟩_p = ⟨X, P Y⟩_p`)
is automatically Kubo–Mori contractive, proved from `0 ≤ kuboPair p (X - P X) (X - P X)`. -/
def CoarseGrainingMap.ofOrthogonalProjector
    (p : ι → ℝ) (hp : ∀ i, 0 < p i)
    (P : Matrix ι ι ℝ →ₗ[ℝ] Matrix ι ι ℝ)
    (hidem : ∀ X : Matrix ι ι ℝ, P (P X) = P X)
    (hsym : ∀ X Y : Matrix ι ι ℝ, kuboPair p (P X) Y = kuboPair p X (P Y)) :
    CoarseGrainingMap p where
  proj := P
  contractive X := by
    have hnonneg : 0 ≤ kuboPair p (X - P X) (X - P X) := pair_nonneg p hp (X - P X)
    rw [kuboPair_sub_proj_eq p P hidem hsym X] at hnonneg
    exact sub_nonneg.mp hnonneg

/-- Linear diagonal pinching operator `X ↦ diag(X_ii)` projecting observables onto the
commuting diagonal subalgebra. -/
def diagonalPinchLinear (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Matrix ι ι ℝ →ₗ[ℝ] Matrix ι ι ℝ where
  toFun X := Matrix.diagonal X.diag
  map_add' X Y := by
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.diag_apply, Matrix.add_apply]
    split_ifs <;> simp
  map_smul' c X := by
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.diag_apply, Matrix.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    split_ifs
    · rfl
    · simp

theorem diagonalPinchLinear_idem (X : Matrix ι ι ℝ) :
    diagonalPinchLinear ι (diagonalPinchLinear ι X) = diagonalPinchLinear ι X := by
  ext i j
  simp [diagonalPinchLinear, Matrix.diagonal_apply]

theorem diagonalPinchLinear_kubo_symm (p : ι → ℝ) (X Y : Matrix ι ι ℝ) :
    kuboPair p (diagonalPinchLinear ι X) Y = kuboPair p X (diagonalPinchLinear ι Y) := by
  unfold kuboPair hsPair kuboAction diagonalPinchLinear
  simp only [LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, Matrix.diagonal_apply]
  apply Finset.sum_congr rfl
  intro ij _
  by_cases h : ij.1 = ij.2
  · simp [h]
  · simp [h]

/-- Concrete non-vacuous diagonal pinching coarse-graining map `X ↦ Matrix.diagonal X.diag`. -/
def CoarseGrainingMap.diagonalPinch (p : ι → ℝ) (hp : ∀ i, 0 < p i) :
    CoarseGrainingMap p :=
  CoarseGrainingMap.ofOrthogonalProjector p hp (diagonalPinchLinear ι)
    diagonalPinchLinear_idem (diagonalPinchLinear_kubo_symm p)

/-- Non-vacuity of diagonal pinching: any observable with a nonzero off-diagonal entry
exhibits strict Kubo–Mori metric contraction `g_coarse(X, X) < g_fine(X, X)`. -/
theorem diagonalPinch_strict_lt_of_offdiag
    (p : ι → ℝ) (hp : ∀ i, 0 < p i)
    (X : Matrix ι ι ℝ) {i₀ j₀ : ι} (hne : i₀ ≠ j₀) (hX : X i₀ j₀ ≠ 0) :
    kuboPair p ((CoarseGrainingMap.diagonalPinch p hp).proj X)
        ((CoarseGrainingMap.diagonalPinch p hp).proj X) <
      kuboPair p X X := by
  change kuboPair p (diagonalPinchLinear ι X) (diagonalPinchLinear ι X) < kuboPair p X X
  have hdiff :
      kuboPair p X X - kuboPair p (diagonalPinchLinear ι X) (diagonalPinchLinear ι X) =
        kuboPair p (X - diagonalPinchLinear ι X) (X - diagonalPinchLinear ι X) :=
    (kuboPair_sub_proj_eq p (diagonalPinchLinear ι)
      diagonalPinchLinear_idem (diagonalPinchLinear_kubo_symm p) X).symm
  have hres_ne : X - diagonalPinchLinear ι X ≠ 0 := by
    intro hzero
    have hentry := congrArg (fun M : Matrix ι ι ℝ => M i₀ j₀) hzero
    simp [diagonalPinchLinear, hne] at hentry
    exact hX hentry
  have hpos : 0 < kuboPair p (X - diagonalPinchLinear ι X) (X - diagonalPinchLinear ι X) :=
    kubo_pair_positive p hp _ hres_ne
  rw [← hdiff] at hpos
  exact sub_pos.mp hpos

variable [Fintype I]

theorem synthesis_coarseGrained_eq (p : ι → ℝ) (P : CoarseGrainingMap p)
    (F : I → Matrix ι ι ℝ) (v : I → ℝ) :
    synthesis (fun i => P.proj (F i)) v = P.proj (synthesis F v) := by
  unfold synthesis
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]

/-- **Coarse-Graining BKM Monotonicity Inequality (`g_coarse ≤ g_fine`):**
Passing from a fine synthesis `S_fine` (generated by `F`) to a coarse-grained synthesis
`S_coarse = P ∘ S_fine` contracts the BKM pullback metric `g_coarse(v, v) ≤ g_fine(v, v)`. -/
theorem coarseGraining_bkm_monotone (p : ι → ℝ) (P : CoarseGrainingMap p)
    (F : I → Matrix ι ι ℝ) (v : I → ℝ) :
    bkmPullbackMetric p (fun i => P.proj (F i)) v v ≤ bkmPullbackMetric p F v v := by
  change gramForm p (fun i => P.proj (F i)) v v ≤ gramForm p F v v
  unfold gramForm
  rw [synthesis_coarseGrained_eq p P F v]
  exact P.contractive (synthesis F v)

/-- **Nested Synthesis Kernel Inclusion (`ker S_fine ⊆ ker S_coarse`):**
Coarse-graining enlarges the synthesis kernel: every null variation of `S_fine`
remains null under `S_coarse = P ∘ S_fine`. -/
theorem coarseGraining_ker_nested (p : ι → ℝ) (P : CoarseGrainingMap p)
    (F : I → Matrix ι ι ℝ) :
    LinearMap.ker (synthesisLinear F) ≤ LinearMap.ker (synthesisLinear (fun i => P.proj (F i))) := by
  intro v hv
  rw [LinearMap.mem_ker, synthesisLinear_apply] at hv ⊢
  rw [synthesis_coarseGrained_eq p P F v, hv, map_zero]

/-- Exact equality between the kernel of the BKM pullback bilinear form `g = S^* K_ρ S`
and the synthesis kernel `ker S` for any faithful density `p > 0`. -/
theorem bkmPullbackMetric_ker_eq_synthesis_ker (p : ι → ℝ) (hp : ∀ i, 0 < p i)
    (F : I → Matrix ι ι ℝ) :
    LinearMap.ker (bkmPullbackMetric p F) = LinearMap.ker (synthesisLinear F) := by
  ext v
  rw [LinearMap.mem_ker, LinearMap.mem_ker, synthesisLinear_apply]
  constructor
  · intro hv
    have hvv : bkmPullbackMetric p F v v = 0 := by
      rw [hv]
      rfl
    change gramForm p F v v = 0 at hvv
    exact (gram_kernel p hp F v).mp hvv
  · intro hS
    ext w
    change kuboPair p (synthesis F v) (synthesis F w) = 0
    rw [hS, kubo_pair_symm, pair_zero_right]

/-- **Nested BKM Pullback Metric Kernel Inclusion (`ker g_fine ⊆ ker g_coarse`):**
Under faithful density `p > 0`, coarse-graining preserves kernel nesting for the BKM
pullback metric itself: `ker (S_fine^* K_ρ S_fine) ≤ ker (S_coarse^* K_ρ S_coarse)`. -/
theorem coarseGraining_gram_ker_nested (p : ι → ℝ) (hp : ∀ i, 0 < p i)
    (P : CoarseGrainingMap p) (F : I → Matrix ι ι ℝ) :
    LinearMap.ker (bkmPullbackMetric p F) ≤
      LinearMap.ker (bkmPullbackMetric p (fun i => P.proj (F i))) := by
  rw [bkmPullbackMetric_ker_eq_synthesis_ker p hp F,
    bkmPullbackMetric_ker_eq_synthesis_ker p hp (fun i => P.proj (F i))]
  exact coarseGraining_ker_nested p P F

end CoarseGrainingMonotonicity

/-! ## 3. Closed Non-Commutativity & Non-Vacuous `2 × 2` Witnesses (T16) -/

section NoncommutativityWitnesses

/-- Closed `2 × 2` complex matrix non-commutativity witness for Trap T16 compliance. -/
theorem orbitFibration_noncomm_witness_complex :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A := by
  refine ⟨!![0, 1; 1, 0], !![1, 1; 1, 0], ?_⟩
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h01

/-- Closed `2 × 2` real matrix non-commutativity witness for Trap T16 compliance. -/
theorem orbitFibration_noncomm_witness_real :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A := by
  refine ⟨!![0, 1; 1, 0], !![1, 1; 1, 0], ?_⟩
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h01

/-- Concrete `2 × 2` non-vacuous witness of strict coarse-graining contraction under diagonal
pinching for `p = ![1/4, 3/4]` and off-diagonal perturbation `E₀₁`. -/
theorem diagonalPinch_twoByTwo_witness :
    let p : Fin 2 → ℝ := ![1 / 4, 3 / 4]
    let hp : ∀ i, 0 < p i := by
      intro i
      fin_cases i <;> norm_num [p]
    let X : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
    kuboPair p ((CoarseGrainingMap.diagonalPinch p hp).proj X)
        ((CoarseGrainingMap.diagonalPinch p hp).proj X) <
      kuboPair p X X := by
  intro p hp X
  have hne : (0 : Fin 2) ≠ 1 := by decide
  have hX : X 0 1 ≠ 0 := by simp [X]
  exact diagonalPinch_strict_lt_of_offdiag p hp X hne hX

end NoncommutativityWitnesses

end InfoGeometry.Physics.CoarseGrainedOrbitFibration
