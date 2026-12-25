/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Twistor.PenroseIncidence
import InfoGeometry.Twistor.CayleyPenroseCompactification
import Mathlib.Data.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace CayleyBergmanSouriauLegendre

noncomputable section

/-!
# Cayley–Bergman–Souriau–Legendre Duality on the Siegel Future Tube

This module proves the exact matrix Cayley–Bergman identity, its determinant
corollary, and the diagonal Bergman kernel = Souriau partition function
identity on the Siegel future tube `Z = X + i β` (`X = Xᵀ`, `β = βᵀ ≻ 0`).
-/

section CayleyBergmanIdentity

variable {n : ℕ}

/-- Exact matrix Cayley–Bergman identity on the Siegel future tube `Z = X + i β`:
if `W = (Z - i I) V` where `(Z + i I) V = I` and `X, β` are Hermitian, then
`I - Wᴴ W = 4 Vᴴ β V`. -/
theorem cayley_bergman_identity
    (X β V : Matrix (Fin n) (Fin n) ℂ)
    (hX : X.conjTranspose = X) (hβ : β.conjTranspose = β)
    (hV : ((X + Complex.I • β) + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) * V = 1) :
    let Z := X + Complex.I • β
    let W := (Z - Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) * V
    (1 : Matrix (Fin n) (Fin n) ℂ) - W.conjTranspose * W =
      (4 : ℂ) • (V.conjTranspose * β * V) := by
  intro Z W
  have hZct : Z.conjTranspose = X - Complex.I • β := by
    dsimp [Z]
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hX, hβ]
    simp [sub_eq_add_neg]
  have hVct : V.conjTranspose * (Z.conjTranspose - Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) = 1 := by
    have h := congrArg Matrix.conjTranspose hV
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one] at h
    simpa [Z, sub_eq_add_neg] using h
  have hWct : W.conjTranspose =
      V.conjTranspose * (Z.conjTranspose + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) := by
    dsimp [W]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one]
    simp [sub_neg_eq_add]
  have hdiff :
      (Z.conjTranspose - Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) *
        (Z + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) -
      (Z.conjTranspose + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) *
        (Z - Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) =
      (4 : ℂ) • β := by
    rw [hZct]
    dsimp [Z]
    ext i j
    simp only [sub_mul, mul_add, add_mul, mul_sub, Matrix.mul_one, Matrix.one_mul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, neg_one_smul,
      Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  calc
    (1 : Matrix (Fin n) (Fin n) ℂ) - W.conjTranspose * W
        = V.conjTranspose *
            ((Z.conjTranspose - Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) *
              (Z + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ))) * V -
          V.conjTranspose *
            ((Z.conjTranspose + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) *
              (Z - Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ))) * V := by
            have h1 : V.conjTranspose *
                ((Z.conjTranspose - Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) *
                  (Z + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ))) * V = 1 := by
              rw [← Matrix.mul_assoc V.conjTranspose, Matrix.mul_assoc _ (Z + _), hV,
                Matrix.mul_one, hVct]
            rw [h1, hWct]
            dsimp [W]
            simp only [Matrix.mul_assoc]
    _ = V.conjTranspose *
          ((Z.conjTranspose - Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) *
            (Z + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) -
           (Z.conjTranspose + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) *
            (Z - Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ))) * V := by
            rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    _ = V.conjTranspose * ((4 : ℂ) • β) * V := by rw [hdiff]
    _ = (4 : ℂ) • (V.conjTranspose * β * V) := by
            rw [Matrix.mul_smul, Matrix.smul_mul]

/-- Determinant corollary of the Cayley–Bergman identity:
`det(I - Wᴴ W) = 4^n * det(Vᴴ V) * det(β)`. -/
theorem cayley_bergman_determinant
    (X β V : Matrix (Fin n) (Fin n) ℂ)
    (hX : X.conjTranspose = X) (hβ : β.conjTranspose = β)
    (hV : ((X + Complex.I • β) + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) * V = 1) :
    let Z := X + Complex.I • β
    let W := (Z - Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) * V
    ((1 : Matrix (Fin n) (Fin n) ℂ) - W.conjTranspose * W).det =
      (4 : ℂ) ^ n * (V.conjTranspose * V).det * β.det := by
  intro Z W
  have hID := cayley_bergman_identity X β V hX hβ hV
  dsimp [Z, W] at hID ⊢
  rw [hID, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul]
  ring

end CayleyBergmanIdentity

section BergmanKernelAndPartitionFunction

/-- Bergman reproducing kernel on the bounded symmetric domain `D_{n,n}`:
`K_ν(W₁, W₂) = det(I - W₁ W₂ᴴ)^{-ν}` for `ν > 0`. -/
def bergmanKernel {n : ℕ} (ν : ℝ) (_hν : 0 < ν)
    (W₁ W₂ : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  ((1 : Matrix (Fin n) (Fin n) ℂ) - W₁ * W₂.conjTranspose).det ^ (-ν : ℂ)

/-- Souriau partition function on the dual future cone `Herm^+(n)`:
`Z_ν(β) = (det β)^{-ν}`. -/
def souriauPartitionFunction {n : ℕ} (ν : ℝ) (_hν : 0 < ν)
    (β : Matrix (Fin n) (Fin n) ℝ)
    (_hβ : β.PosDef) : ℝ :=
  (β.det : ℝ) ^ (-ν)

/-- The real part of the diagonal Bergman kernel at the Cayley image of `X + i β`
equals the Souriau partition function times the Cayley-gauge factor. -/
theorem diagonal_bergman_eq_partition {n : ℕ} (ν : ℝ) (hν : 0 < ν)
    (X : Matrix (Fin n) (Fin n) ℝ) (β : Matrix (Fin n) (Fin n) ℝ)
    (hX : X = X.transpose) (hβ_sym : β = β.transpose) (hβ : β.PosDef) :
    let Xc : Matrix (Fin n) (Fin n) ℂ := X.map Complex.ofReal
    let βc : Matrix (Fin n) (Fin n) ℂ := β.map Complex.ofReal
    let Z : Matrix (Fin n) (Fin n) ℂ := Xc + Complex.I • βc
    let V : Matrix (Fin n) (Fin n) ℂ := (Z + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹
    let W : Matrix (Fin n) (Fin n) ℂ := (Z - Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) * V
    (bergmanKernel ν hν W W).re =
      (4 : ℝ) ^ (-(n : ℝ) * ν) * ((V * V.conjTranspose).det.re) ^ (-ν) *
        souriauPartitionFunction ν hν β hβ := by
  intro Xc βc Z V W
  have hXc_ct : Xc.conjTranspose = Xc := by
    ext i j
    simp only [Xc, Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def,
      Complex.conj_ofReal]
    exact congrArg Complex.ofReal (congrFun (congrFun hX j) i)
  have hβc_ct : βc.conjTranspose = βc := by
    ext i j
    simp only [βc, Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def,
      Complex.conj_ofReal]
    exact congrArg Complex.ofReal (congrFun (congrFun hβ_sym j) i)
  -- Step 1: Z + i I = X + i (β + I) is invertible via positive-definiteness of β + I.
  have h_inj : Function.Injective ((Z + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)).mulVec) := by
    intro v₁ v₂ h₂
    have h₃ : (Z + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)).mulVec (v₁ - v₂) = 0 := by
      rw [Matrix.mulVec_sub, h₂, sub_self]
    have h₄ : v₁ - v₂ = 0 := by
      let v : Fin n → ℂ := v₁ - v₂
      let u : Fin n → ℝ := fun i => (v i).re
      let w : Fin n → ℝ := fun i => (v i).im
      let Y : Matrix (Fin n) (Fin n) ℝ := β + 1
      have hv_eq : ∀ i : Fin n,
          (∑ j : Fin n, X i j * u j - ∑ j : Fin n, Y i j * w j = 0) ∧
          (∑ j : Fin n, X i j * w j + ∑ j : Fin n, Y i j * u j = 0) := by
        intro i
        have hi : ((Z + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)).mulVec v) i = 0 :=
          congrFun h₃ i
        have hre := congrArg Complex.re hi
        have him := congrArg Complex.im hi
        have hsum_eq :
            ((Z + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)).mulVec v) i =
              ∑ j : Fin n, ((X i j : ℂ) + Complex.I * (Y i j : ℂ)) * v j := by
          simp only [Z, Xc, βc, Y, Matrix.mulVec, dotProduct, Matrix.add_apply,
            Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Complex.ofReal_add,
            Matrix.one_apply]
          refine Finset.sum_congr rfl fun j _ => ?_
          congr 1
          by_cases hij : i = j
          · simp only [hij, ite_true]; push_cast; ring
          · simp only [hij, ite_false]; push_cast; ring
        rw [hsum_eq] at hre him
        simp only [Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im,
          Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add, add_zero, sub_zero,
          Complex.zero_re, Complex.zero_im, Finset.sum_sub_distrib,
          Finset.sum_add_distrib] at hre him
        exact ⟨hre, him⟩
      have hXu : X.mulVec u = Y.mulVec w := by
        ext i; exact sub_eq_zero.mp (hv_eq i).1
      have hXw : X.mulVec w = -(Y.mulVec u) := by
        ext i; have hi := (hv_eq i).2; simp only [Matrix.mulVec, dotProduct, Pi.neg_apply]; linarith
      have hsym : dotProduct w (X.mulVec u) = dotProduct u (X.mulVec w) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ← hX, dotProduct_comm]
      have hquad_zero : dotProduct u (Y.mulVec u) + dotProduct w (Y.mulVec w) = 0 := by
        have h1 : dotProduct w (Y.mulVec w) = -dotProduct u (Y.mulVec u) := by
          rw [← hXu, hsym, hXw, dotProduct_neg]
        linarith
      have hY_quad : ∀ x : Fin n → ℝ,
          dotProduct x (Y.mulVec x) = dotProduct x (β.mulVec x) + ∑ i : Fin n, x i ^ 2 := by
        intro x
        simp only [Y, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add]
        congr 1
        simp only [dotProduct, sq]
      have hY_pos : ∀ x : Fin n → ℝ, x ≠ 0 → 0 < dotProduct x (Y.mulVec x) := by
        intro x hx
        rw [hY_quad]
        have hβnn : 0 ≤ dotProduct x (β.mulVec x) :=
          le_of_lt (by simpa using hβ.dotProduct_mulVec_pos hx)
        have hsq : 0 < ∑ i : Fin n, x i ^ 2 := by
          obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
          exact Finset.sum_pos' (fun j _ => sq_nonneg (x j))
            ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
        linarith
      have hu_nn : 0 ≤ dotProduct u (Y.mulVec u) := by
        by_cases h0 : u = 0
        · rw [h0]; simp
        · exact (hY_pos u h0).le
      have hw_nn : 0 ≤ dotProduct w (Y.mulVec w) := by
        by_cases h0 : w = 0
        · rw [h0]; simp
        · exact (hY_pos w h0).le
      have hu0 : u = 0 := by
        by_contra hne; linarith [hY_pos u hne]
      have hw0 : w = 0 := by
        by_contra hne; linarith [hY_pos w hne]
      ext i
      exact Complex.ext (congrFun hu0 i) (congrFun hw0 i)
    exact sub_eq_zero.mp h₄
  have h_inv : IsUnit (Z + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) := by
    let M : Matrix (Fin n) (Fin n) ℂ := Z + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)
    have hbij : Function.Bijective M.toLin' :=
      LinearMap.injective_iff_surjective.mp h_inj |> fun hs => ⟨h_inj, hs⟩
    have hunit_det : IsUnit M.det := by
      have hne : M.det ≠ 0 := by
        intro h0
        obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
        exact hv_ne (h_inj (by rw [hv_zero, Matrix.mulVec_zero]))
      exact isUnit_iff_ne_zero.mpr hne
    exact (Matrix.isUnit_iff_isUnit_det M).mpr hunit_det
  have h_det_inv : IsUnit (Z + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp h_inv
  have hV : ((Xc + Complex.I • βc) + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) * V = 1 :=
    Matrix.mul_nonsing_inv _ h_det_inv
  -- Step 2: Determinant identity via Cayley–Bergman.
  have h_det_βc : βc.det = (β.det : ℂ) := by
    change (β.map Complex.ofRealHom).det = Complex.ofRealHom β.det
    exact (RingHom.map_det Complex.ofRealHom β).symm
  have h_det : ((1 : Matrix (Fin n) (Fin n) ℂ) - W * W.conjTranspose).det =
      (4 : ℂ) ^ n * (V * V.conjTranspose).det * (β.det : ℂ) := by
    rw [Matrix.det_one_sub_mul_comm]
    have hcb := cayley_bergman_determinant Xc βc V hXc_ct hβc_ct hV
    dsimp [Z, W] at hcb ⊢
    rw [hcb, h_det_βc, Matrix.det_mul, Matrix.det_mul, mul_comm V.conjTranspose.det V.det]
  -- Step 3: Positivity & reality of det(V Vᴴ) and det(β).
  have hV_unit : IsUnit V :=
    (Matrix.isUnit_iff_isUnit_det V).mpr <|
      isUnit_iff_ne_zero.mpr fun h0 => by
        have h1 := congrArg Matrix.det hV
        rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at h1
        exact zero_ne_one h1
  have hV_det_ne : V.det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det V).mp hV_unit)
  have hVV_eq : (V * V.conjTranspose).det = (Complex.normSq V.det : ℂ) := by
    rw [Matrix.det_mul, Matrix.det_conjTranspose, Complex.star_def, Complex.mul_conj]
  have hVV_pos : 0 < Complex.normSq V.det := Complex.normSq_pos.mpr hV_det_ne
  have hVV_re : (V * V.conjTranspose).det.re = Complex.normSq V.det := by
    rw [hVV_eq, Complex.ofReal_re]
  have hβ_pos : 0 < β.det := hβ.det_pos
  have hdet_ofReal : ((1 : Matrix (Fin n) (Fin n) ℂ) - W * W.conjTranspose).det =
      (((4 : ℝ) ^ n * (V * V.conjTranspose).det.re * β.det : ℝ) : ℂ) := by
    rw [h_det, hVV_eq, Complex.ofReal_re]
    push_cast
    ring
  have hdet_nonneg : 0 ≤ (4 : ℝ) ^ n * (V * V.conjTranspose).det.re * β.det := by
    rw [hVV_re]
    positivity
  -- Step 4: Evaluate real part of real-base complex power.
  unfold bergmanKernel souriauPartitionFunction
  rw [hdet_ofReal, ← Complex.ofReal_neg, ← Complex.ofReal_cpow hdet_nonneg, Complex.ofReal_re]
  have h4n_nn : 0 ≤ (4 : ℝ) ^ n := by positivity
  have hVV_nn : 0 ≤ (V * V.conjTranspose).det.re := hVV_re ▸ hVV_pos.le
  rw [Real.mul_rpow (mul_nonneg h4n_nn hVV_nn) hβ_pos.le,
    Real.mul_rpow h4n_nn hVV_nn,
    ← Real.rpow_natCast (4 : ℝ) n,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
  ring_nf

end BergmanKernelAndPartitionFunction

end

end CayleyBergmanSouriauLegendre
