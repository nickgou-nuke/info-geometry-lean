/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.GrandUnification.RiemannThetaSiegel
import InfoGeometry.Geometry.RealSiegelSpace
import InfoGeometry.Geometry.SiegelSplitCliffordBridge
import Mathlib.Tactic

/-!
# Equivalence of Real and Complex Siegel Moduli and Half-Integer Riemann Theta Parity

Connects `InfoGeometry.Geometry.Cartan.RealSiegelSpace` and
`SiegelSplitCliffordBridge.siegelMat` directly to
`InfoGeometry.GrandUnification.SiegelUpperHalfSpace` and
`RiemannThetaSiegel.riemannTheta`:

1. `realSiegelEquivUpperHalf : RealSiegelSpace g ≃ SiegelUpperHalfSpace g`:
   exact equivalence `(X, Y) ↔ X + iY`.
2. `HalfChar g`, `halfCharVec`, `charParityExp`, `charParitySign`: half-integer theta
   characteristics `(α, β) ∈ (½ℤ/ℤ)^{2g}` and their inner parity `4 ∑ αᵢ βᵢ mod 2`.
3. `riemannTheta_halfChar_neg`: proves `ϑ[α, β](-z | Ω) = (-1)^{4 α·β} ϑ[α, β](z | Ω)`
   on the convergent `tsum`.
4. `riemannTheta_odd_halfChar_zero`: odd half-integer theta constants vanish identically
   at `z = 0`.
-/

noncomputable section

namespace InfoGeometry.GrandUnification.RiemannThetaHalfCharBridge

open InfoGeometry.GrandUnification
open InfoGeometry.GrandUnification.RiemannThetaSiegel
open InfoGeometry.Geometry.Cartan
open InfoGeometry.Geometry.SiegelSplitCliffordBridge
open scoped BigOperators Matrix

set_option autoImplicit false

/-- Embed a real Siegel datum `(X, Y)` into `SiegelUpperHalfSpace g` via `siegelMat Ω = X + iY`. -/
def realSiegelToUpperHalf {g : ℕ} (Ω : RealSiegelSpace g) : SiegelUpperHalfSpace g :=
  ⟨siegelMat Ω, by
    refine ⟨?_, ?_⟩
    · exact siegelMat_transpose Ω
    · have him : (siegelMat Ω).map Complex.im = Ω.Y := by
        ext i j
        simp [siegelMat]
      rw [him]
      exact Ω.Y_posDef⟩

/-- Extract `(Re Ω, Im Ω)` as a `RealSiegelSpace g` datum. -/
def upperHalfToRealSiegel {g : ℕ} (Ω : SiegelUpperHalfSpace g) : RealSiegelSpace g where
  X := Ω.val.map Complex.re
  Y := Ω.val.map Complex.im
  X_symm := by
    ext i j
    simp [Ω.isSymm.apply i j]
  Y_symm := by
    ext i j
    simp [Ω.isSymm.apply i j]
  Y_posDef := Ω.imPosDef

/-- Exact equivalence between `RealSiegelSpace g` and `SiegelUpperHalfSpace g`. -/
def realSiegelEquivUpperHalf (g : ℕ) : RealSiegelSpace g ≃ SiegelUpperHalfSpace g where
  toFun := realSiegelToUpperHalf
  invFun := upperHalfToRealSiegel
  left_inv Ω := by
    cases Ω with
    | mk X Y hX hY hP =>
      simp only [upperHalfToRealSiegel, realSiegelToUpperHalf, SiegelUpperHalfSpace.val, siegelMat]
      congr 1
      · ext i j; simp
      · ext i j; simp
  right_inv Ω := by
    apply SiegelUpperHalfSpace.ext
    ext i j
    simp only [realSiegelToUpperHalf, upperHalfToRealSiegel, SiegelUpperHalfSpace.val, siegelMat,
      Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, mul_comm Complex.I _]
    exact Complex.re_add_im (Ω.val i j)

@[simp]
theorem realSiegelToUpperHalf_val {g : ℕ} (Ω : RealSiegelSpace g) :
    (realSiegelToUpperHalf Ω).val = siegelMat Ω :=
  rfl

/-- Boolean encoding of the `2^(2g)` half-integer theta characteristics in `(½ℤ / ℤ)^(2g)`. -/
abbrev HalfChar (g : ℕ) : Type := (Fin g → Bool) × (Fin g → Bool)

/-- Convert a Boolean characteristic vector into `{0, 1/2}^g ⊂ ℝ^g`. -/
def halfCharVec {g : ℕ} (b : Fin g → Bool) : Fin g → ℝ :=
  fun i => if b i then (1 / 2 : ℝ) else 0

/-- Inner parity integer `4 · ∑ᵢ αᵢ βᵢ` counting coordinates where both `αᵢ = 1/2` and `βᵢ = 1/2`. -/
def charParityExp {g : ℕ} (c : HalfChar g) : ℕ :=
  (Finset.univ.filter fun i : Fin g => c.1 i && c.2 i).card

/-- Theta reflection parity sign `(-1)^{charParityExp c}`. -/
def charParitySign {g : ℕ} (c : HalfChar g) : ℤ :=
  (-1 : ℤ) ^ charParityExp c

private theorem exp_neg_two_pi_I_int (k : ℤ) :
    Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ))) = 1 := by
  have h : -(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) =
      ((-k : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I (-k)

private theorem exp_neg_half_char_dot {g : ℕ} (c : HalfChar g) :
    Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I *
        ∑ i : Fin g, (((halfCharVec c.1 i : ℝ) : ℂ) * ((if c.2 i then (1 : ℤ) else 0 : ℤ) : ℂ)))) =
      (charParitySign c : ℂ) := by
  have hsum :
      (∑ i : Fin g, (((halfCharVec c.1 i : ℝ) : ℂ) * ((if c.2 i then (1 : ℤ) else 0 : ℤ) : ℂ))) =
        ((charParityExp c : ℕ) : ℂ) / 2 := by
    have hpt :
        ∀ i : Fin g,
          (((halfCharVec c.1 i : ℝ) : ℂ) * ((if c.2 i then (1 : ℤ) else 0 : ℤ) : ℂ)) =
            if (c.1 i && c.2 i) = true then (1 / 2 : ℂ) else 0 := by
      intro i
      cases h1 : c.1 i <;> cases h2 : c.2 i <;> simp_all [halfCharVec]
    simp only [hpt, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, charParityExp]
    ring
  rw [hsum]
  have hexp :
      -(2 * (Real.pi : ℂ) * Complex.I * (((charParityExp c : ℕ) : ℂ) / 2)) =
        ((charParityExp c : ℕ) : ℂ) * (-Complex.I * (Real.pi : ℂ)) := by
    ring
  rw [hexp, Complex.exp_nat_mul]
  have hpi : Complex.exp (-Complex.I * (Real.pi : ℂ)) = (-1 : ℂ) := by
    rw [neg_mul, Complex.exp_neg, show Complex.I * (Real.pi : ℂ) = (Real.pi : ℂ) * Complex.I by ring,
      Complex.exp_pi_mul_I]
    norm_num
  rw [hpi]
  simp [charParitySign]

/-- Half-integer Riemann theta reflection identity:
`ϑ[α, β](-z | Ω) = (-1)^{4 α·β} ϑ[α, β](z | Ω)`. -/
theorem riemannTheta_halfChar_neg {g : ℕ} (c : HalfChar g) (z : Fin g → ℂ)
    (Ω : SiegelUpperHalfSpace g) :
    riemannTheta (halfCharVec c.1) (halfCharVec c.2) (-z) Ω =
      (charParitySign c : ℂ) * riemannTheta (halfCharVec c.1) (halfCharVec c.2) z Ω := by
  have hneg_eq := riemannTheta_neg_char (-halfCharVec c.1) (-halfCharVec c.2) z Ω
  simp only [neg_neg] at hneg_eq
  rw [hneg_eq]
  let m₁ : Fin g → ℤ := fun i => if c.1 i then 1 else 0
  let m₂ : Fin g → ℤ := fun i => if c.2 i then 1 else 0
  let shiftM : (Fin g → ℤ) ≃ (Fin g → ℤ) :=
    { toFun := fun n => n + m₁
      invFun := fun n => n - m₁
      left_inv := fun n => by ext j; simp
      right_inv := fun n => by ext j; simp }
  unfold riemannTheta
  rw [← shiftM.tsum_eq]
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  change riemannThetaTerm (-halfCharVec c.1) (-halfCharVec c.2) z Ω (n + m₁) =
    (charParitySign c : ℂ) * riemannThetaTerm (halfCharVec c.1) (halfCharVec c.2) z Ω n
  simp only [riemannThetaTerm, Pi.neg_apply, Pi.add_apply]
  have hu :
      (fun j : Fin g => ((((n j + m₁ j : ℤ) : ℝ) + -halfCharVec c.1 j : ℝ) : ℂ)) =
        fun j : Fin g => (((n j : ℝ) + halfCharVec c.1 j : ℝ) : ℂ) := by
    ext j
    (cases h1 : c.1 j <;> simp [m₁, halfCharVec, h1]); ring
  have hz :
      (fun j : Fin g => z j + ((-halfCharVec c.2 j : ℝ) : ℂ)) =
        fun j : Fin g => (z j + (halfCharVec c.2 j : ℂ)) - ((m₂ j : ℤ) : ℂ) := by
    ext j
    (cases h2 : c.2 j <;> simp [m₂, halfCharVec, h2]); ring
  rw [hu, hz]
  set u : Fin g → ℂ := fun j => (((n j : ℝ) + halfCharVec c.1 j : ℝ) : ℂ)
  have hlin :
      (u ⬝ᵥ fun j => z j + (halfCharVec c.2 j : ℂ) - ((m₂ j : ℤ) : ℂ)) =
        (u ⬝ᵥ fun j => z j + (halfCharVec c.2 j : ℂ)) -
          ((∑ i : Fin g, n i * m₂ i : ℤ) : ℂ) -
          ∑ i : Fin g, (((halfCharVec c.1 i : ℝ) : ℂ) * ((m₂ i : ℤ) : ℂ)) := by
    simp only [dotProduct, u, sub_eq_add_neg, mul_add, mul_neg, add_mul, Finset.sum_add_distrib,
      Finset.sum_neg_distrib, Complex.ofReal_add, Complex.ofReal_intCast]
    push_cast
    ring
  rw [hlin]
  have hexp_split :
      Complex.I * (Real.pi : ℂ) * (u ⬝ᵥ (Ω.val *ᵥ u)) +
          2 * (Real.pi : ℂ) * Complex.I *
            ((u ⬝ᵥ fun j => z j + (halfCharVec c.2 j : ℂ)) -
              ((∑ i : Fin g, n i * m₂ i : ℤ) : ℂ) -
              ∑ i : Fin g, (((halfCharVec c.1 i : ℝ) : ℂ) * ((m₂ i : ℤ) : ℂ))) =
        (-(2 * (Real.pi : ℂ) * Complex.I * ((∑ i : Fin g, n i * m₂ i : ℤ) : ℂ))) +
          (-(2 * (Real.pi : ℂ) * Complex.I *
              ∑ i : Fin g, (((halfCharVec c.1 i : ℝ) : ℂ) * ((m₂ i : ℤ) : ℂ)))) +
          (Complex.I * (Real.pi : ℂ) * (u ⬝ᵥ (Ω.val *ᵥ u)) +
            2 * (Real.pi : ℂ) * Complex.I * (u ⬝ᵥ fun j => z j + (halfCharVec c.2 j : ℂ))) := by
    ring
  rw [hexp_split, Complex.exp_add, Complex.exp_add, exp_neg_two_pi_I_int, one_mul]
  congr 1
  exact exp_neg_half_char_dot c

/-- Every odd half-integer Riemann theta constant vanishes identically at `z = 0`. -/
theorem riemannTheta_odd_halfChar_zero {g : ℕ} (c : HalfChar g) (hc : Odd (charParityExp c))
    (Ω : SiegelUpperHalfSpace g) :
    riemannTheta (halfCharVec c.1) (halfCharVec c.2) 0 Ω = 0 := by
  have hneg := riemannTheta_halfChar_neg c (0 : Fin g → ℂ) Ω
  rw [neg_zero] at hneg
  have hsign : charParitySign c = -1 := by
    rw [charParitySign]
    exact hc.neg_one_pow
  rw [hsign] at hneg
  simp only [Int.cast_neg, Int.cast_one] at hneg
  have htwo : (2 : ℂ) * riemannTheta (halfCharVec c.1) (halfCharVec c.2) 0 Ω = 0 := by
    linear_combination hneg
  exact (mul_eq_zero.mp htwo).resolve_left two_ne_zero

end InfoGeometry.GrandUnification.RiemannThetaHalfCharBridge
