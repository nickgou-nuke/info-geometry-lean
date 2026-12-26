/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.AlgebraicCartanMaurerCartanBKMUnification

/-!
# Para-Kähler Generating Potential, Fisher–BKM Metric, Berry Form, and Amari–Chentsov Curvature

Formalizes the chain:
Para-Kähler Generating Potential (`Ψ`) ⟹ Fisher–BKM Riemannian Metric (`g`) +
Berry Symplectic Form (`ω`) ⟹ Gauss–Codazzi / Peirce Curvature & Amari–Chentsov
Levi-Civita Curvature (`R^{(0)}`).

1. **`HermitianBKMSusceptibility`**: `ℂ`-linear Hermitian self-adjoint positive-definite
   susceptibility operator `𝒦_ρ`, splitting `QGT = g_Fisher + i · ω_Berry`.
2. **`grassmann_curvature_from_soldering`**: relates the projected Grassmannian curvature
   `P Aᴴ Q B P - P Bᴴ Q A P` to `-(θ_Xᴴ θ_Y - θ_Yᴴ θ_X)` for `θ_X = Q A P`.
3. **`amariFisherRiemannCurvature` & `amariFisherRiemannCurvature_symmetries`**:
   on a dually flat para-Kähler statistical manifold (`R^{(±1)} = 0`), proves all four
   Riemann curvature tensor symmetries (antisymmetry in `(X, Y)` and `(Z, W)`, pair symmetry,
   and first Bianchi identity) for `R^{(0)}(X, Y, Z, W) = (1/4)(g(T X W, T Y Z) - g(T X Z, T Y W))`.
4. **`soldering_amari_fisher_curvature_unification`**: instantiates `amariFisherRiemannCurvature`
   directly with `solderingBKMMetric` from `CartanPeirceMaurerCartanMetricBridge`.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Canonical.ParaKahlerFisherQGT

open Matrix
open InfoGeometry.Canonical
open InfoGeometry.Canonical.CartanPeirceMaurerCartanMetricBridge
open InfoGeometry.Canonical.AlgebraicCartanMaurerCartanBKMUnification
open KuboMoriBogoliubov

section ParaKahlerQuantumGeometricTensor

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Hermitian Susceptibility Operator `𝒦_ρ` on `Matrix n n ℂ`:**
Packages a `ℂ`-linear BKM / Fisher susceptibility map `K : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ`
that is Hermitian self-adjoint (`Tr(Aᴴ * K B) = star (Tr(Bᴴ * K A))`) and strictly
positive definite (`0 ≤ (Tr(Aᴴ * K A)).re` and `(Tr(Aᴴ * K A)).re = 0 → A = 0`). -/
structure HermitianBKMSusceptibility (n : Type*) [Fintype n] [DecidableEq n] where
  K : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ
  herm_symm : ∀ A B : Matrix n n ℂ,
    Matrix.trace (Aᴴ * K B) = star (Matrix.trace (Bᴴ * K A))
  pos_re : ∀ A : Matrix n n ℂ, 0 ≤ (Matrix.trace (Aᴴ * K A)).re
  faithful_re : ∀ A : Matrix n n ℂ, (Matrix.trace (Aᴴ * K A)).re = 0 → A = 0

def unitHermitianBKMSusceptibility : HermitianBKMSusceptibility (Fin 1) where
  K := LinearMap.id
  herm_symm := by
    intro A B
    simp only [LinearMap.id_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Fin.sum_univ_one, Matrix.conjTranspose_apply, Complex.star_def, map_mul,
      starRingEnd_self_apply]
    exact mul_comm _ _
  pos_re := by
    intro A
    simp only [LinearMap.id_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Fin.sum_univ_one, Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_re,
      Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add]
    exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  faithful_re := by
    intro A hA
    ext i j
    fin_cases i <;> fin_cases j
    simp only [LinearMap.id_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Fin.sum_univ_one, Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_re,
      Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add] at hA
    dsimp
    have hre_sq : (A 0 0).re * (A 0 0).re = 0 := by
      have hneg : (A 0 0).re * (A 0 0).re = -((A 0 0).im * (A 0 0).im) := by
        linear_combination hA
      apply le_antisymm
      · rw [hneg]
        exact neg_nonpos.mpr (mul_self_nonneg _)
      · exact mul_self_nonneg _
    have him_sq : (A 0 0).im * (A 0 0).im = 0 := by
      have hneg : (A 0 0).im * (A 0 0).im = -((A 0 0).re * (A 0 0).re) := by
        linear_combination hA
      apply le_antisymm
      · rw [hneg]
        exact neg_nonpos.mpr (mul_self_nonneg _)
      · exact mul_self_nonneg _
    have hre : (A 0 0).re = 0 := mul_self_eq_zero.mp hre_sq
    have him : (A 0 0).im = 0 := mul_self_eq_zero.mp him_sq
    exact Complex.ext hre him

namespace HermitianBKMSusceptibility

variable (H : HermitianBKMSusceptibility n)

/-- **Complex Quantum Geometric Tensor `QGT(θ_X, θ_Y) = Tr(θ_Xᴴ * 𝒦_ρ(θ_Y))`.** -/
def qgt (θ_X θ_Y : Matrix n n ℂ) : ℂ :=
  Matrix.trace (θ_Xᴴ * H.K θ_Y)

/-- **Para-Kähler Fisher–BKM Riemannian Metric `g_Fisher(X, Y) = Re(QGT(θ_X, θ_Y))`.** -/
def fisherMetric (θ_X θ_Y : Matrix n n ℂ) : ℝ :=
  (H.qgt θ_X θ_Y).re

/-- **Para-Kähler Berry / Uhlmann Symplectic Form `ω_Berry(X, Y) = Im(QGT(θ_X, θ_Y))`.** -/
def berryForm (θ_X θ_Y : Matrix n n ℂ) : ℝ :=
  (H.qgt θ_X θ_Y).im

theorem fisherMetric_symm (θ_X θ_Y : Matrix n n ℂ) :
    H.fisherMetric θ_X θ_Y = H.fisherMetric θ_Y θ_X := by
  unfold fisherMetric qgt
  rw [H.herm_symm θ_X θ_Y, Complex.star_def, Complex.conj_re]

theorem fisherMetric_nonneg (θ_X : Matrix n n ℂ) :
    0 ≤ H.fisherMetric θ_X θ_X :=
  H.pos_re θ_X

theorem fisherMetric_pos_iff (θ_X : Matrix n n ℂ) :
    0 < H.fisherMetric θ_X θ_X ↔ θ_X ≠ 0 := by
  constructor
  · intro hpos h0
    subst h0
    unfold fisherMetric qgt at hpos
    simp at hpos
  · intro hne
    have hge := H.fisherMetric_nonneg θ_X
    have hne0 : H.fisherMetric θ_X θ_X ≠ 0 := fun h0 => hne (H.faithful_re θ_X h0)
    exact lt_of_le_of_ne hge (Ne.symm hne0)

theorem berryForm_skew (θ_X θ_Y : Matrix n n ℂ) :
    H.berryForm θ_X θ_Y = -H.berryForm θ_Y θ_X := by
  unfold berryForm qgt
  rw [H.herm_symm θ_X θ_Y, Complex.star_def, Complex.conj_im]

theorem berryForm_self (θ_X : Matrix n n ℂ) :
    H.berryForm θ_X θ_X = 0 := by
  have h := H.berryForm_skew θ_X θ_X
  have h2 : (2 : ℝ) * H.berryForm θ_X θ_X = 0 := by
    calc (2 : ℝ) * H.berryForm θ_X θ_X
        = H.berryForm θ_X θ_X + H.berryForm θ_X θ_X := two_mul _
      _ = H.berryForm θ_X θ_X + -H.berryForm θ_X θ_X := by rw [← h]
      _ = 0 := add_neg_cancel _
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- **Kähler / Para-Kähler Decomposition `QGT = g_Fisher + i · ω_Berry`.** -/
theorem qgt_eq_fisher_add_I_mul_berry (θ_X θ_Y : Matrix n n ℂ) :
    H.qgt θ_X θ_Y = (H.fisherMetric θ_X θ_Y : ℂ) + Complex.I * (H.berryForm θ_X θ_Y : ℂ) := by
  unfold fisherMetric berryForm
  rw [mul_comm Complex.I]
  exact (Complex.re_add_im (H.qgt θ_X θ_Y)).symm

end HermitianBKMSusceptibility

end ParaKahlerQuantumGeometricTensor

section GaussCodazziAndAmariCurvature

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- **Cartan Soldering Form `θ(X) = Q * A * P` and Projected Grassmannian Curvature:**
    `P Aᴴ Q B P - P Bᴴ Q A P = -(θ_Xᴴ θ_Y - θ_Yᴴ θ_X)`. -/
theorem grassmann_curvature_from_soldering
    (P Q A B : Matrix n n ℂ)
    (hQ_idem : Q * Q = Q) (hP_herm : Pᴴ = P) (hQ_herm : Qᴴ = Q) :
    let θ_X := Q * A * P
    let θ_Y := Q * B * P
    P * Bᴴ * Q * A * P - P * Aᴴ * Q * B * P = -(θ_Xᴴ * θ_Y - θ_Yᴴ * θ_X) := by
  intro θ_X θ_Y
  have h1 : θ_Xᴴ * θ_Y = P * Aᴴ * Q * B * P := by
    dsimp [θ_X, θ_Y]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hP_herm, hQ_herm]
    calc
      (P * (Aᴴ * Q)) * (Q * B * P)
          = P * Aᴴ * (Q * Q) * B * P := by simp only [mul_assoc]
      _ = P * Aᴴ * Q * B * P := by rw [hQ_idem]
  have h2 : θ_Yᴴ * θ_X = P * Bᴴ * Q * A * P := by
    dsimp [θ_X, θ_Y]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hP_herm, hQ_herm]
    calc
      (P * (Bᴴ * Q)) * (Q * A * P)
          = P * Bᴴ * (Q * Q) * A * P := by simp only [mul_assoc]
      _ = P * Bᴴ * Q * A * P := by rw [hQ_idem]
  rw [h1, h2, neg_sub]

/-- **Amari–Chentsov Para-Kähler Levi-Civita Curvature Tensor (`α = 0`):**
    `R_Fisher(X, Y, Z, W) = (1 / 4) * (g(T X W, T Y Z) - g(T X Z, T Y W))`. -/
def amariFisherRiemannCurvature {V : Type*}
    (g : V → V → ℝ) (T : V → V → V) (X Y Z W : V) : ℝ :=
  (1 / 4 : ℝ) * (g (T X W) (T Y Z) - g (T X Z) (T Y W))

/-- **Algebraic Bianchi & Skew-Symmetries of the Fisher Curvature Tensor.** -/
theorem amariFisherRiemannCurvature_symmetries {V : Type*}
    (g : V → V → ℝ) (hg_symm : ∀ u v : V, g u v = g v u)
    (T : V → V → V) (hT_symm : ∀ u v : V, T u v = T v u)
    (X Y Z W : V) :
    amariFisherRiemannCurvature g T X Y Z W = -amariFisherRiemannCurvature g T Y X Z W ∧
      amariFisherRiemannCurvature g T X Y Z W = -amariFisherRiemannCurvature g T X Y W Z ∧
      amariFisherRiemannCurvature g T X Y Z W = amariFisherRiemannCurvature g T Z W X Y ∧
      amariFisherRiemannCurvature g T X Y Z W +
        amariFisherRiemannCurvature g T Y Z X W +
        amariFisherRiemannCurvature g T Z X Y W = 0 := by
  unfold amariFisherRiemannCurvature
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hg_symm (T Y W) (T X Z), hg_symm (T Y Z) (T X W), ← mul_neg, neg_sub]
  · rw [← mul_neg, neg_sub]
  · rw [hg_symm (T X W) (T Y Z), hg_symm (T X Z) (T Y W),
      hT_symm Y Z, hT_symm X W, hT_symm Y W, hT_symm X Z, hg_symm (T W Y) (T Z X)]
  · rw [← mul_add, ← mul_add]
    have h0 :
        (g (T X W) (T Y Z) - g (T X Z) (T Y W)) +
          (g (T Y W) (T Z X) - g (T Y X) (T Z W)) +
          (g (T Z W) (T X Y) - g (T Z Y) (T X W)) = 0 := by
      rw [hT_symm Y W, hT_symm Z W, hT_symm X W, hT_symm Y X, hT_symm Z Y, hT_symm Z X,
        hg_symm (T W Y) (T X Z), hg_symm (T W X) (T Y Z), hg_symm (T X Y) (T W Z)]
      abel
    rw [h0, mul_zero]

/-- **Unification with `solderingBKMMetric`:**
    instantiates `amariFisherRiemannCurvature` directly with the Peirce-soldered BKM metric,
    certifying symmetry, PSD, strict off-fiber positivity, and all four Riemann symmetries. -/
theorem soldering_amari_fisher_curvature_unification
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (rho : FaithfulDensityState n) (P : Matrix n n ℂ)
    (theta : V →ₗ[ℝ] Matrix n n ℂ)
    (T : V → V → V) (hT_symm : ∀ u v : V, T u v = T v u)
    (X Y Z W : V) :
    let g : V → V → ℝ := fun u v => solderingBKMMetric rho (peirceSolderMap P theta) u v
    (0 ≤ g X X) ∧
      (0 < g X X ↔ (1 - P) * theta X * P ≠ 0) ∧
      (amariFisherRiemannCurvature g T X Y Z W = -amariFisherRiemannCurvature g T Y X Z W) ∧
      (amariFisherRiemannCurvature g T X Y Z W = -amariFisherRiemannCurvature g T X Y W Z) ∧
      (amariFisherRiemannCurvature g T X Y Z W = amariFisherRiemannCurvature g T Z W X Y) ∧
      (amariFisherRiemannCurvature g T X Y Z W +
        amariFisherRiemannCurvature g T Y Z X W +
        amariFisherRiemannCurvature g T Z X Y W = 0) := by
  intro g
  have hsymm : ∀ u v : V, g u v = g v u := fun u v =>
    solderingBKMMetric_symm rho (peirceSolderMap P theta) u v
  have hcurv := amariFisherRiemannCurvature_symmetries g hsymm T hT_symm X Y Z W
  exact ⟨solderingBKMMetric_psd rho (peirceSolderMap P theta) X,
    peirceSolderingBKMMetric_pos_iff rho P theta X,
    hcurv.1, hcurv.2.1, hcurv.2.2.1, hcurv.2.2.2⟩

end GaussCodazziAndAmariCurvature

end InfoGeometry.Canonical.ParaKahlerFisherQGT
