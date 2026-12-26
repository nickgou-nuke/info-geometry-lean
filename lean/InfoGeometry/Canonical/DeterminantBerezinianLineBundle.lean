/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.EquivariantSpectralJetBundleChernWeil
import InfoGeometry.Canonical.WeylBerezinianCharacter
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Determinant–Berezinian Line Bundle and BKM Rank Walls

Finite real bilinear Gram construction, coefficient kernel, determinant zero criterion,
frame transitions, BKM cyclic jets, exact degeneracy walls, and graded Berezinian metrics.
-/

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Canonical.DeterminantBerezinianLineBundle
open Matrix
open scoped BigOperators
open DrazinCyclicModule EquivariantSpectralJetBundleChernWeil
open KuboMoriBogoliubov

section Gram
variable {E i : Type*} [AddCommGroup E] [Module ℝ E]
    [Fintype i] [DecidableEq i]

/-- Metric matrix in an arbitrary finite frame, including redundant frames. -/
def gram (B : LinearMap.BilinForm ℝ E) (f : i → E) : Matrix i i ℝ :=
  fun a b => B (f a) (f b)

def assemble (f : i → E) (v : i → ℝ) : E := ∑ a, v a • f a

theorem gram_mulVec (B : LinearMap.BilinForm ℝ E) (f : i → E)
    (v : i → ℝ) (a : i) :
    (gram B f *ᵥ v) a = B (f a) (assemble f v) := by
  simp only [Matrix.mulVec, dotProduct, gram, assemble, map_sum, map_smul,
    smul_eq_mul]
  apply Finset.sum_congr rfl
  intro b _
  exact mul_comm _ _

theorem gram_kernel_iff (B : LinearMap.BilinForm ℝ E)
    (hp : ∀ x : E, x ≠ 0 → 0 < B x x) (f : i → E) (v : i → ℝ) :
    gram B f *ᵥ v = 0 ↔ assemble f v = 0 := by
  constructor
  · intro h
    by_contra hn
    have hz (a : i) : B (f a) (assemble f v) = 0 := by
      rw [← gram_mulVec B f v a, h] <;> rfl
    have hh : B (assemble f v) (assemble f v) = 0 := by
      change B (∑ a, v a • f a) (assemble f v) = 0
      simp only [map_sum, map_smul, LinearMap.sum_apply,
        LinearMap.smul_apply, smul_eq_mul, hz, mul_zero, Finset.sum_const_zero]
    exact (ne_of_gt (hp _ hn)) hh
  · intro h
    funext a
    rw [gram_mulVec, h, map_zero] <;> rfl

/-- Exact rank loss criterion. No invertibility of a redundant Gram
matrix is assumed, and no totalized inverse is used. -/
theorem gram_det_zero_iff (B : LinearMap.BilinForm ℝ E)
    (hp : ∀ x : E, x ≠ 0 → 0 < B x x) (f : i → E) :
    (gram B f).det = 0 ↔ ∃ v : i → ℝ, v ≠ 0 ∧ assemble f v = 0 := by
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  exact exists_congr fun v => and_congr Iff.rfl (gram_kernel_iff B hp f v)

/-- A change of column frame by C sends G to Cᵀ G C. -/
def changeFrame (f : i → E) (C : Matrix i i ℝ) : i → E :=
  fun b => ∑ a, C a b • f a

theorem gram_changeFrame (B : LinearMap.BilinForm ℝ E) (f : i → E)
    (C : Matrix i i ℝ) :
    gram B (changeFrame f C) = Cᵀ * gram B f * C := by
  ext a b
  simp only [gram, changeFrame, map_sum, map_smul,
    LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.transpose_apply]
  simp only [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem determinant_metric_change (B : LinearMap.BilinForm ℝ E) (f : i → E)
    (C : Matrix i i ℝ) :
    (gram B (changeFrame f C)).det = C.det^2 * (gram B f).det := by
  rw [gram_changeFrame, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  ring

end Gram

section Positivity
variable {E i : Type*} [AddCommGroup E] [Module ℝ E]
    [Fintype i] [DecidableEq i]

theorem gram_quadratic (B : LinearMap.BilinForm ℝ E) (f : i → E) (v : i → ℝ) :
    v ⬝ᵥ (gram B f *ᵥ v) = B (assemble f v) (assemble f v) := by
  change (∑ a, v a * (gram B f *ᵥ v) a) = _
  simp only [gram_mulVec]
  change _ = B (∑ a, v a • f a) (assemble f v)
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]

theorem gram_posSemidef (B : LinearMap.BilinForm ℝ E)
    (hs : ∀ x y, B x y = B y x)
    (hp : ∀ x : E, x ≠ 0 → 0 < B x x) (f : i → E) :
    (gram B f).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · change (gram B f)ᴴ = gram B f
    ext a b
    simpa [gram, Matrix.conjTranspose_apply] using hs (f b) (f a)
  · intro v
    have hh : star v = v := by ext a; simp
    rw [hh, gram_quadratic]
    by_cases h : assemble f v = 0
    · simp [h]
    · exact le_of_lt (hp _ h)

theorem gram_det_nonneg (B : LinearMap.BilinForm ℝ E)
    (hs : ∀ x y, B x y = B y x)
    (hp : ∀ x : E, x ≠ 0 → 0 < B x x) (f : i → E) :
    0 ≤ (gram B f).det := (gram_posSemidef B hs hp f).det_nonneg

end Positivity

section Cyclic
variable {n : Type*} [Fintype n] [DecidableEq n]

def cyclicFrame (W N : Matrix n n ℝ) (r : ℕ) : Fin r → Matrix n n ℝ :=
  fun j => W*N^(j:ℕ)

/-- BKM squared determinant volume; finite-dimensional and not a
regularized Quillen determinant. -/
def bkmDeterminantMetric (rho : FaithfulDensityState n) (W N : Matrix n n ℝ)
    (r : ℕ) : ℝ := (gram rho.bkmBilinForm (cyclicFrame W N r)).det

theorem cyclic_assemble (W N : Matrix n n ℝ) (r : ℕ) (v : Fin r → ℝ) :
    assemble (cyclicFrame W N r) v =
      DrazinCyclicModule.synthesis W N
        (DrazinCyclicModule.coefficientPolynomial r v) := by
  rw [DrazinCyclicModule.synthesis_coefficients]
  rfl

theorem cyclic_metric_ne_zero (rho : FaithfulDensityState n) (W N : Matrix n n ℝ)
    (r : ℕ) (h : EquivariantSpectralJetBundleChernWeil.ExactOrder W N r) :
    bkmDeterminantMetric rho W N r ≠ 0 := by
  intro hz
  obtain ⟨v,hv,hzv⟩ :=
    (gram_det_zero_iff rho.bkmBilinForm rho.bkmBilinForm_pos
      (cyclicFrame W N r)).mp hz
  rw [cyclic_assemble] at hzv
  apply hv
  apply DrazinCyclicModule.minimal_coefficients_injective W N r h
  dsimp only
  rw [hzv]
  simp [DrazinCyclicModule.coefficientPolynomial]

theorem cyclic_metric_pos (rho : FaithfulDensityState n) (W N : Matrix n n ℝ)
    (r : ℕ) (h : EquivariantSpectralJetBundleChernWeil.ExactOrder W N r) :
    0 < bkmDeterminantMetric rho W N r := by
  apply lt_of_le_of_ne
  · exact gram_det_nonneg rho.bkmBilinForm rho.bkmBilinForm_isSymm.eq
      rho.bkmBilinForm_pos _
  · exact (cyclic_metric_ne_zero rho W N r h).symm

theorem cyclic_metric_zero_of_last (rho : FaithfulDensityState n)
    (W N : Matrix n n ℝ) (r : ℕ) (h : W*N^r=0) :
    bkmDeterminantMetric rho W N (r+1) = 0 := by
  apply (gram_det_zero_iff rho.bkmBilinForm rho.bkmBilinForm_pos
    (cyclicFrame W N (r+1))).mpr
  let j : Fin (r+1) := ⟨r, Nat.lt_succ_self r⟩
  let v : Fin (r+1) → ℝ := fun a => if j=a then 1 else 0
  refine ⟨v, ?_, ?_⟩
  · intro hv
    have hh := congrFun hv j
    simp [v] at hh
  · unfold assemble
    rw [Finset.sum_eq_single j]
    · simp [v, cyclicFrame, j, h]
    · intro b _ hb
      simp [v, Ne.symm hb]
    · simp

/-- On Σ_(r+1), the determinant of the (r+1)-column trial frame
vanishes exactly on Σ_r. This is not a divisor assertion. -/
theorem bkm_determinant_wall_iff {M : Type*}
    (F : EquivariantSpectralJetBundleChernWeil.SpectralJetFamily M (Matrix n n ℝ))
    (rho : M → FaithfulDensityState n)
    (x : M) (r : ℕ) (hx : x ∈ F.degeneracy (r+1)) :
    bkmDeterminantMetric (rho x) (F.W x) (F.N x) (r+1)=0 ↔
      x ∈ F.degeneracy r := by
  constructor
  · intro hz
    by_contra hn
    have hl : F.length x = r+1 := by
      have ha := (F.length_le_iff x (r+1)).mpr hx
      have hb : ¬ F.length x ≤ r := fun h => hn ((F.length_le_iff x r).mp h)
      omega
    have he := F.length_exact x
    rw [hl] at he
    exact cyclic_metric_ne_zero (rho x) _ _ _ he hz
  · intro h
    exact cyclic_metric_zero_of_last (rho x) _ _ r h

end Cyclic

section LineTransition
variable {K a b : Type*} [Field K] [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b]

/-- Berezinian on parity-preserving frames. The factors are separately
invertible when interpreting the result as a line transition. -/
def ber (A : Matrix a a K) (B : Matrix b b K) : K := A.det/B.det

theorem ber_mul (A C : Matrix a a K) (B D : Matrix b b K) :
    ber (A*C) (B*D) = ber A B * ber C D := by
  simp only [ber, Matrix.det_mul]
  rw [div_mul_div_comm]

theorem ber_nonzero (A : Matrix a a K) (B : Matrix b b K)
    (hA : A.det ≠ 0) (hB : B.det ≠ 0) : ber A B ≠ 0 :=
  div_ne_zero hA hB

/-- Pointwise Čech-style gluing law of an actual pair of frame
transitions. Topological overlap and continuity data are separate. -/
theorem ber_transition (A₁ A₂ A₃ : Matrix a a K)
    (B₁ B₂ B₃ : Matrix b b K) (ha : A₁*A₂=A₃) (hb : B₁*B₂=B₃) :
    ber A₁ B₁ * ber A₂ B₂ = ber A₃ B₃ := by
  rw [← ber_mul, ha, hb]

/-- Positive determinant metrics transform by the square of the
Berezinian rather than by the Berezinian itself. -/
theorem graded_metric_change (Gp A : Matrix a a K) (Gm B : Matrix b b K)
    (hB : B.det ≠ 0) (hGm : Gm.det ≠ 0) :
    (Aᵀ*Gp*A).det/(Bᵀ*Gm*B).det =
      ber A B ^ 2 * (Gp.det/Gm.det) := by
  simp only [Matrix.det_mul, Matrix.det_transpose, ber]
  field_simp [hB,hGm] <;> ring

end LineTransition
end InfoGeometry.Canonical.DeterminantBerezinianLineBundle
