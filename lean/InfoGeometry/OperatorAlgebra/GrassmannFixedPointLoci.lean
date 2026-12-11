/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing

set_option autoImplicit false

/-!
- Algebraic fixed loci for `Pin⁺`, `Pin⁻`, `sheetSwap`, and the two complement maps, and their
  fixed-point lifts to the repository's existing Grassmann--Krein projector.
- An explicit `AnisotropicStar` hypothesis for the no-fixed-point result, and a concrete matrix
  construction whose Krein norm is invertible.

This module proves ring-theoretic identities. It does not construct `ℂP¹`, `ℝP²`, a smooth
structure, a topological quotient, or a C*-algebraic positivity theorem. Those interpretations
require additional carriers and hypotheses.
-/

namespace InfoGeometry.OperatorAlgebra.GrassmannFixedPointLoci

open Matrix
open InfoGeometry.Clifford.SplitAtomDoubling
open InfoGeometry.OperatorAlgebra.ChiralKreinCayleyDicksonBridge
open InfoGeometry.OperatorAlgebra.TomitaMobiusKreinR3Bridge
open InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge

section CoreDefinitions

variable {A : Type*} [Ring A] [StarRing A]

def negUnit (u : Aˣ) : Aˣ where
  val := -(u : A)
  inv := -((u⁻¹ : Aˣ) : A)
  val_inv := by rw [neg_mul_neg, Units.mul_inv]
  inv_val := by rw [neg_mul_neg, Units.inv_mul]

def starUnit (u : Aˣ) : Aˣ where
  val := star (u : A)
  inv := star ((u⁻¹ : Aˣ) : A)
  val_inv := by rw [← star_mul, Units.inv_mul, star_one]
  inv_val := by rw [← star_mul, Units.mul_inv, star_one]

/-- Anisotropic (formally real) `StarRing` condition: `x* x + y* y = 0` implies `x = y = 0`
(holds in `ℝ`, `ℂ`, `ℍ`, and every `C*`-algebra). -/
def AnisotropicStar (A : Type*) [Ring A] [StarRing A] : Prop :=
  ∀ x y : A, star x * x + star y * y = 0 → x = 0 ∧ y = 0

omit [StarRing A] in
private theorem h1x1_mul (a b : A) :
    (!![a] : Matrix (Fin 1) (Fin 1) A) * !![b] = !![a * b] := by
  ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]

private theorem h1x1_conj (a : A) :
    (!![a] : Matrix (Fin 1) (Fin 1) A)ᴴ = !![star a] := by
  ext i j; fin_cases i; fin_cases j; simp

private theorem homCol_quad_eq_hermKernel (J : Block2 A) (z : A) :
    (homCol z)ᴴ * J * homCol z = !![hermKernel J z z] := by
  ext i j; fin_cases i; fin_cases j
  simp [homCol, hermKernel, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
  noncomm_ring

private theorem grassmannProjector_chiralDiag_eq (a d z : A) (nU : Aˣ) :
    grassmannProjector (chiralDiag a d) z nU =
      !![z * ((nU⁻¹ : Aˣ) : A) * star z * a, z * ((nU⁻¹ : Aˣ) : A) * d;
         ((nU⁻¹ : Aˣ) : A) * star z * a, ((nU⁻¹ : Aˣ) : A) * d] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [grassmannProjector, homCol, chiralDiag, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.vecMul_apply, Matrix.vecHead, mul_assoc]

/-! ## Node 0: Affine Chart Injectivity & Universal Complement Obstruction -/

/-- Exact Injectivity of the Affine Grassmann Chart:
for any diagonal metric `diag(a, d)` with invertible `d`, the map `(z, nU) ↦ Π_{diag(a,d)}(z, nU)`
is unconditionally injective (identifying affine chart fixed points with projector fixed points). -/
theorem grassmannProjector_chiralDiag_injective (a : A) (d : Aˣ)
    (z₁ z₂ : A) (n₁ n₂ : Aˣ) :
    grassmannProjector (chiralDiag a (d : A)) z₁ n₁ =
      grassmannProjector (chiralDiag a (d : A)) z₂ n₂ ↔
    z₁ = z₂ ∧ n₁ = n₂ := by
  constructor
  · intro hEq
    rw [grassmannProjector_chiralDiag_eq, grassmannProjector_chiralDiag_eq] at hEq
    have h01 := congr_fun (congr_fun hEq 0) 1
    have h11 := congr_fun (congr_fun hEq 1) 1
    simp at h01 h11
    have hn : n₁ = n₂ := Units.ext h11
    have hz : z₁ = z₂ := by
      rw [hn] at h01
      have h1 := congr_arg (· * (n₂ : A)) h01
      simpa [mul_assoc] using h1
    exact ⟨hz, hn⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- In every nontrivial ring, including characteristic two, an idempotent cannot equal its
complement. This is a purely algebraic statement about idempotents. -/
theorem no_complement_fixed_idempotent {R : Type*} [Ring R] [Nontrivial R]
    (P : R) (hP : P * P = P) : 1 - P ≠ P := by
  intro h
  have hadd : P + P = 1 := (sub_eq_iff_eq_add.mp h).symm
  have hmul : P * (P + P) = P * 1 := congr_arg (P * ·) hadd
  rw [mul_add, hP, mul_one] at hmul
  have hP1 : P = 1 := hmul.symm.trans hadd
  rw [hP1, sub_self] at h
  exact zero_ne_one h

/-! ## Node 1: Affine Chart Fixed-Point Equations & Horizon Dichotomy (`ℝℙ²` vs. `U(A)`) -/

omit [StarRing A] in
/-- `Pin⁺` (`z ↦ -z`) fixed locus: `-z = z ↔ z + z = 0` (collapsing to `z = 0` when `2 ∈ Aˣ`). -/
theorem pinPlus_fixed_affine_iff (z : A) :
    -z = z ↔ z + z = 0 := by
  constructor
  · intro h
    calc
      z + z = -z + z := by rw [h]
      _ = 0 := neg_add_cancel z
  · intro h
    exact (eq_neg_of_add_eq_zero_left h).symm

omit [StarRing A] in
theorem pinPlus_fixed_eq_zero_of_two_unit (h2 : IsUnit (2 : A)) (z : A) :
    -z = z ↔ z = 0 := by
  rw [pinPlus_fixed_affine_iff]
  constructor
  · intro h
    rcases h2 with ⟨u2, hu2⟩
    have hmul : (u2 : A) * z = 0 := by rw [hu2, two_mul]; exact h
    have hinv := congr_arg (((u2⁻¹ : Aˣ) : A) * ·) hmul
    rw [← mul_assoc, Units.inv_mul, one_mul, mul_zero] at hinv
    exact hinv
  · rintro rfl; simp

omit [StarRing A] in
/-- `Pin⁻` (`z ↦ -z⁻¹`) fixed locus: `-z⁻¹ = z ↔ z² = -1` (algebraic complex structures). -/
theorem pinMinus_fixed_affine_iff (z : Aˣ) :
    -((z⁻¹ : Aˣ) : A) = (z : A) ↔ (z : A) * (z : A) = -1 := by
  constructor
  · intro h
    have h1 := congr_arg ((z : A) * ·) h
    rw [mul_neg, Units.mul_inv] at h1
    exact h1.symm
  · intro h
    have h1 := congr_arg (((z⁻¹ : Aˣ) : A) * ·) h
    rw [← mul_assoc, Units.inv_mul, one_mul, mul_neg, mul_one] at h1
    exact h1.symm

omit [StarRing A] in
/-- `sheetSwap` (`z ↦ z⁻¹`) fixed locus: `z⁻¹ = z ↔ z² = 1` (algebraic involutions). -/
theorem sheetSwap_fixed_affine_iff (z : Aˣ) :
    ((z⁻¹ : Aˣ) : A) = (z : A) ↔ (z : A) * (z : A) = 1 := by
  constructor
  · intro h
    have h1 := congr_arg ((z : A) * ·) h
    rw [Units.mul_inv] at h1
    exact h1.symm
  · intro h
    have h1 := congr_arg (((z⁻¹ : Aˣ) : A) * ·) h
    rw [← mul_assoc, Units.inv_mul, one_mul, mul_one] at h1
    exact h1.symm

/-- Krein Complement (`z ↦ (z*)⁻¹`) Fixed Locus = Unitary Boundary `U(A)` = Null Horizon:
`(z*)⁻¹ = z ↔ z* z = 1 ∧ z z* = 1 ↔ N_ε(z) = 0`. -/
theorem kreinComplement_fixed_iff_unitary_and_null (z : Aˣ) :
    ((((starUnit z)⁻¹ : Aˣ) : A) = (z : A) ↔
      star (z : A) * (z : A) = 1 ∧ (z : A) * star (z : A) = 1) ∧
    ((((starUnit z)⁻¹ : Aˣ) : A) = (z : A) ↔
      hermKernel gradeEps (z : A) (z : A) = 0) := by
  have hsz_inv : (((starUnit z)⁻¹ : Aˣ) : A) = star ((z⁻¹ : Aˣ) : A) := rfl
  have hleft : (((starUnit z)⁻¹ : Aˣ) : A) = (z : A) ↔ star (z : A) * (z : A) = 1 := by
    constructor
    · intro h
      have h1 := congr_arg (star (z : A) * ·) h
      have hcancel : star (z : A) * (((starUnit z)⁻¹ : Aˣ) : A) = 1 := by
        rw [hsz_inv, ← star_mul, Units.inv_mul, star_one]
      rw [hcancel] at h1
      exact h1.symm
    · intro h
      have h1 := congr_arg ((((starUnit z)⁻¹ : Aˣ) : A) * ·) h
      have hcancel : (((starUnit z)⁻¹ : Aˣ) : A) * star (z : A) = 1 := by
        rw [hsz_inv, ← star_mul, Units.mul_inv, star_one]
      rw [← mul_assoc, hcancel, one_mul, mul_one] at h1
      exact h1.symm
  have hboth : star (z : A) * (z : A) = 1 → (z : A) * star (z : A) = 1 := by
    intro h
    have hstar_eq : star (z : A) = ((z⁻¹ : Aˣ) : A) := by
      have h1 := congr_arg (· * ((z⁻¹ : Aˣ) : A)) h
      rw [mul_assoc, Units.mul_inv, mul_one, one_mul] at h1
      exact h1
    rw [hstar_eq, Units.mul_inv]
  have hkernel : hermKernel gradeEps (z : A) (z : A) = star (z : A) * (z : A) - 1 := by
    simp [hermKernel, gradeEps, twisted, sub_eq_add_neg]
  refine ⟨?_, ?_⟩
  · rw [hleft]
    exact ⟨fun h => ⟨h, hboth h⟩, And.left⟩
  · rw [hleft, hkernel, sub_eq_zero]

/-- For an arbitrary metric parameter `Ω`, fixed points of the chart involution
`z ↦ (z†)⁻¹ Ω` are exactly the zero locus of the corresponding Krein norm.
No commutativity or self-adjointness assumption on `Ω` is needed for this
algebraic equivalence. -/
theorem kreinOmega_complement_fixed_iff_norm_zero (Ω : A) (z : Aˣ) :
    (((starUnit z)⁻¹ : Aˣ) : A) * Ω = (z : A) ↔
      star (z : A) * (z : A) - Ω = 0 := by
  have hsz_inv : (((starUnit z)⁻¹ : Aˣ) : A) = star ((z⁻¹ : Aˣ) : A) := rfl
  have hcancel₁ : star (z : A) * star ((z⁻¹ : Aˣ) : A) = 1 := by
    rw [← star_mul, Units.inv_mul, star_one]
  have hcancel₂ : star ((z⁻¹ : Aˣ) : A) * star (z : A) = 1 := by
    rw [← star_mul, Units.mul_inv, star_one]
  rw [hsz_inv]
  constructor
  · intro hfix
    have hnorm : star (z : A) * (z : A) = Ω := by
      calc
        star (z : A) * (z : A) = star (z : A) * (star ((z⁻¹ : Aˣ) : A) * Ω) := by rw [hfix]
        _ = (star (z : A) * star ((z⁻¹ : Aˣ) : A)) * Ω := by rw [← mul_assoc]
        _ = Ω := by rw [hcancel₁, one_mul]
    exact sub_eq_zero.mpr hnorm
  · intro hzero
    have hnorm : star (z : A) * (z : A) = Ω := sub_eq_zero.mp hzero
    calc
      star ((z⁻¹ : Aˣ) : A) * Ω = star ((z⁻¹ : Aˣ) : A) * (star (z : A) * (z : A)) := by rw [hnorm]
      _ = (star ((z⁻¹ : Aˣ) : A) * star (z : A)) * (z : A) := by rw [← mul_assoc]
      _ = (z : A) := by rw [hcancel₂, one_mul]

/-- The chart complement has no fixed point wherever its Krein norm is a unit.
This only uses that the ambient ring is nontrivial to rule out `0` being a unit. -/
theorem kreinOmega_complement_no_fixed_of_norm_isUnit [Nontrivial A]
    (Ω : A) (z : Aˣ) (hnorm : IsUnit (star (z : A) * (z : A) - Ω)) :
    (((starUnit z)⁻¹ : Aˣ) : A) * Ω ≠ (z : A) := by
  intro hfix
  have hz : star (z : A) * (z : A) - Ω = 0 :=
    (kreinOmega_complement_fixed_iff_norm_zero Ω z).mp hfix
  rcases hnorm with ⟨u, hu⟩
  have hone : (1 : A) = 0 := by
    calc
      1 = (u : A) * ((u⁻¹ : Aˣ) : A) := (Units.mul_inv u).symm
      _ = 0 := by rw [hu, hz, zero_mul]
  have hzero : (0 : A) = 1 := hone.symm
  exact zero_ne_one hzero

/-- The unweighted `Pin⁻` matrix preserves `diag(1,-Ω)` up to sign only in
the two scalar-sign cases `Ω = 1` or `Ω = -1`. This computes the actual
congruence over an arbitrary ring; it imposes no commutativity assumption. -/
theorem bivectorK_congruence_kreinDiag (Ω : A) :
    ((bivectorK : Block2 A)ᴴ * chiralDiag 1 (-Ω) * bivectorK =
        -chiralDiag 1 (-Ω) ↔ Ω = 1) ∧
    ((bivectorK : Block2 A)ᴴ * chiralDiag 1 (-Ω) * bivectorK =
        chiralDiag 1 (-Ω) ↔ Ω = -1) := by
  have hcalc : (bivectorK : Block2 A)ᴴ * chiralDiag 1 (-Ω) * bivectorK =
      chiralDiag (-Ω) 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [bivectorK, negative, chiralDiag, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hcalc]
  constructor
  · constructor
    · intro h
      have h00 := congr_fun (congr_fun h 0) 0
      simpa [chiralDiag] using h00
    · intro hΩ
      subst Ω
      ext i j; fin_cases i <;> fin_cases j <;> simp [chiralDiag]
  · constructor
    · intro h
      have h00 := congr_fun (congr_fun h 0) 0
      have hneg : -Ω = 1 := by simpa [chiralDiag] using h00
      have hΩ : Ω = -1 := by simpa using congr_arg Neg.neg hneg
      exact hΩ
    · intro hΩ
      subst Ω
      ext i j; fin_cases i <;> fin_cases j <;> simp [chiralDiag]

/-- Euclidean Antipodal Complement (`z ↦ -(z*)⁻¹`) Fixed Locus = Null Euclidean Norm:
`-(z*)⁻¹ = z ↔ z* z = -1 ∧ z z* = -1 ↔ N_1(z) = 0`. -/
theorem euclideanAntipodal_fixed_iff_null (z : Aˣ) :
    (-(((starUnit z)⁻¹ : Aˣ) : A) = (z : A) ↔
      star (z : A) * (z : A) = -1 ∧ (z : A) * star (z : A) = -1) ∧
    (-(((starUnit z)⁻¹ : Aˣ) : A) = (z : A) ↔
      hermKernel (1 : Block2 A) (z : A) (z : A) = 0) := by
  have hsz_inv : (((starUnit z)⁻¹ : Aˣ) : A) = star ((z⁻¹ : Aˣ) : A) := rfl
  have hleft : -(((starUnit z)⁻¹ : Aˣ) : A) = (z : A) ↔ star (z : A) * (z : A) = -1 := by
    constructor
    · intro h
      have h1 := congr_arg (star (z : A) * ·) h
      have hcancel : star (z : A) * (((starUnit z)⁻¹ : Aˣ) : A) = 1 := by
        rw [hsz_inv, ← star_mul, Units.inv_mul, star_one]
      rw [mul_neg, hcancel] at h1
      exact h1.symm
    · intro h
      have h1 := congr_arg ((((starUnit z)⁻¹ : Aˣ) : A) * ·) h
      have hcancel : (((starUnit z)⁻¹ : Aˣ) : A) * star (z : A) = 1 := by
        rw [hsz_inv, ← star_mul, Units.mul_inv, star_one]
      rw [← mul_assoc, hcancel, one_mul, mul_neg, mul_one] at h1
      exact h1.symm
  have hboth : star (z : A) * (z : A) = -1 → (z : A) * star (z : A) = -1 := by
    intro h
    have hstar_eq : star (z : A) = -((z⁻¹ : Aˣ) : A) := by
      have h1 := congr_arg (· * ((z⁻¹ : Aˣ) : A)) h
      rw [mul_assoc, Units.mul_inv, mul_one, neg_mul, one_mul] at h1
      exact h1
    rw [hstar_eq, mul_neg, Units.mul_inv]
  have hkernel : hermKernel (1 : Block2 A) (z : A) (z : A) = star (z : A) * (z : A) + 1 := by
    simp [hermKernel]
  refine ⟨?_, ?_⟩
  · rw [hleft]
    exact ⟨fun h => ⟨h, hboth h⟩, And.left⟩
  · rw [hleft, hkernel]
    exact ⟨fun h => by rw [h, neg_add_cancel], fun h => eq_neg_of_add_eq_zero_left h⟩

/-- Sharp Geometric Contrast: Fixed-Point-Free `ℝℙ²` vs. Unitary Boundary `U(A)`:
In any nontrivial anisotropic `StarRing`:
1. The Euclidean antipodal map `z ↦ -(z*)⁻¹` has NO fixed points (`ℝℙ²` quotient is free).
2. The Krein complement map `z ↦ (z*)⁻¹` ALWAYS has fixed points (`±1 ∈ U(A)`), every one
   lying on the singular Krein horizon `N_ε(z) = 0`. -/
theorem rp2_antipodal_fixedPointFree_vs_krein_unitary_boundary
    [Nontrivial A] (haniso : AnisotropicStar A) :
    (∀ z : Aˣ, -(((starUnit z)⁻¹ : Aˣ) : A) ≠ (z : A)) ∧
    (∃ z : Aˣ, (((starUnit z)⁻¹ : Aˣ) : A) = (z : A) ∧ hermKernel gradeEps (z : A) (z : A) = 0) := by
  constructor
  · intro z hfix
    have h0 : star (z : A) * (z : A) + star (1 : A) * (1 : A) = 0 := by
      have hk := (euclideanAntipodal_fixed_iff_null z).2.mp hfix
      simpa [hermKernel] using hk
    exact one_ne_zero (haniso (z : A) 1 h0).2
  · refine ⟨1, ?_, ?_⟩
    · change star ((1⁻¹ : Aˣ) : A) = (1 : A); simp
    · simp [hermKernel, gradeEps, twisted]

/-! ## Node 2: Exact Projector Fixed-Point Lifts (`Pin⁺`, `Pin⁻`, `sheetSwap`) -/

private theorem grassmannProjector_neg_metric (J : Block2 A) (z : A) (nU : Aˣ) :
    grassmannProjector (-J) z (negUnit nU) = grassmannProjector J z nU := by
  have h1 : (!![-((nU⁻¹ : Aˣ) : A)] : Matrix (Fin 1) (Fin 1) A) = - !![((nU⁻¹ : Aˣ) : A)] := by
    ext i j; fin_cases i; fin_cases j; simp
  unfold grassmannProjector
  change homCol z * !![-((nU⁻¹ : Aˣ) : A)] * (homCol z)ᴴ * (-J) = _
  rw [h1]
  simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg]

private theorem pinPlus_on_chiralDiag (a d z : A) (nU : Aˣ) :
    gradeEps * grassmannProjector (chiralDiag a d) z nU * gradeEps =
      grassmannProjector (chiralDiag a d) (-z) nU := by
  rw [grassmannProjector_chiralDiag_eq, grassmannProjector_chiralDiag_eq]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [gradeEps, twisted, Matrix.mul_apply, Fin.sum_univ_two, star_neg, mul_neg, neg_mul]

private theorem pinMinus_action_general (J : Block2 A) (z nU : Aˣ)
    (hnU : (nU : A) = hermKernel J (z : A) (z : A)) :
    let J_K : Block2 A := bivectorKᴴ * J * bivectorK
    let nU_K : Aˣ := (starUnit z)⁻¹ * nU * z⁻¹
    ((nU_K : A) = hermKernel J_K (-((z⁻¹ : Aˣ) : A)) (-((z⁻¹ : Aˣ) : A))) ∧
    bivectorK * grassmannProjector J (z : A) nU * (-bivectorK) =
      grassmannProjector J_K (-((z⁻¹ : Aˣ) : A)) nU_K := by
  intro J_K nU_K
  have hK_h : (bivectorK : Block2 A)ᴴ = -bivectorK := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [bivectorK, negative]
  have hK_sq : (bivectorK : Block2 A) * bivectorK = -1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [bivectorK, negative, Matrix.mul_apply, Fin.sum_univ_two]
  have hKh_sq : (bivectorK : Block2 A)ᴴ * bivectorKᴴ = -1 := by
    rw [hK_h, Matrix.neg_mul, Matrix.mul_neg, neg_neg, hK_sq]
  have hcol : (bivectorK : Block2 A) * homCol (z : A) = homCol (-((z⁻¹ : Aˣ) : A)) * !![-(z : A)] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [bivectorK, negative, homCol, Matrix.mul_apply, Fin.sum_univ_two]
  have hcol' : homCol (-((z⁻¹ : Aˣ) : A)) =
      ((bivectorK : Block2 A) * homCol (z : A)) * !![-((z⁻¹ : Aˣ) : A)] := by
    rw [hcol, Matrix.mul_assoc, h1x1_mul]
    have h1 : (!![-(z : A) * -((z⁻¹ : Aˣ) : A)] : Matrix (Fin 1) (Fin 1) A) = 1 := by
      ext i j; fin_cases i; fin_cases j; simp
    rw [h1, Matrix.mul_one]
  have hK_col : (bivectorK : Block2 A) * ((bivectorK : Block2 A) * homCol (z : A)) = -homCol (z : A) := by
    rw [← Matrix.mul_assoc, hK_sq, Matrix.neg_mul, Matrix.one_mul]
  have hKh_col : ((homCol (z : A))ᴴ * (bivectorK : Block2 A)ᴴ) *
      (bivectorK : Block2 A)ᴴ = -(homCol (z : A))ᴴ := by
    rw [Matrix.mul_assoc, hKh_sq, Matrix.mul_neg, Matrix.mul_one]
  have hnorm : (nU_K : A) = hermKernel J_K (-((z⁻¹ : Aˣ) : A)) (-((z⁻¹ : Aˣ) : A)) := by
    have hmat : !![hermKernel J_K (-((z⁻¹ : Aˣ) : A)) (-((z⁻¹ : Aˣ) : A))] = !![(nU_K : A)] := by
      calc
        !![hermKernel J_K (-((z⁻¹ : Aˣ) : A)) (-((z⁻¹ : Aˣ) : A))]
            = (homCol (-((z⁻¹ : Aˣ) : A)))ᴴ * (bivectorKᴴ * J * bivectorK) *
                homCol (-((z⁻¹ : Aˣ) : A)) := (homCol_quad_eq_hermKernel _ _).symm
        _ = !![-((z⁻¹ : Aˣ) : A)]ᴴ *
              ((((homCol (z : A))ᴴ * (bivectorK : Block2 A)ᴴ) *
                (bivectorK : Block2 A)ᴴ) * J *
                ((bivectorK : Block2 A) * ((bivectorK : Block2 A) * homCol (z : A)))) *
              !![-((z⁻¹ : Aˣ) : A)] := by
                rw [hcol']; simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = !![-((z⁻¹ : Aˣ) : A)]ᴴ * ((homCol (z : A))ᴴ * J * homCol (z : A)) *
              !![-((z⁻¹ : Aˣ) : A)] := by
                rw [hKh_col, hK_col]
                simp [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
        _ = !![-star ((z⁻¹ : Aˣ) : A)] * !![(nU : A)] * !![-((z⁻¹ : Aˣ) : A)] := by
                rw [homCol_quad_eq_hermKernel, ← hnU, h1x1_conj, star_neg]
        _ = !![(nU_K : A)] := by
                rw [h1x1_mul, h1x1_mul]
                have hval : (nU_K : A) = star ((z⁻¹ : Aˣ) : A) * (nU : A) * ((z⁻¹ : Aˣ) : A) := rfl
                rw [hval]; simp [neg_mul, mul_neg]
    simpa using (congr_fun (congr_fun hmat 0) 0).symm
  have hRight : (homCol (z : A))ᴴ * J * (-(bivectorK : Block2 A)) =
      ((bivectorK : Block2 A) * homCol (z : A))ᴴ * J_K := by
    dsimp only [J_K]
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (bivectorK : Block2 A)ᴴ bivectorKᴴ, hKh_sq]
    simp
  have hnU_K_inv : ((nU_K⁻¹ : Aˣ) : A) = (-(z : A)) * ((nU⁻¹ : Aˣ) : A) * (-(star (z : A))) := by
    have hsz : (starUnit z : A) = star (z : A) := rfl
    simp [nU_K, _root_.mul_inv_rev, Units.val_mul, mul_assoc, hsz]
  refine ⟨hnorm, ?_⟩
  unfold grassmannProjector
  calc
    (bivectorK : Block2 A) * (homCol (z : A) * !![((nU⁻¹ : Aˣ) : A)] * (homCol (z : A))ᴴ * J) *
        (-(bivectorK : Block2 A))
        = ((bivectorK : Block2 A) * homCol (z : A)) * !![((nU⁻¹ : Aˣ) : A)] *
            ((homCol (z : A))ᴴ * J * (-(bivectorK : Block2 A))) := by simp [Matrix.mul_assoc]
    _ = ((bivectorK : Block2 A) * homCol (z : A)) * !![((nU⁻¹ : Aˣ) : A)] *
          (((bivectorK : Block2 A) * homCol (z : A))ᴴ * J_K) := by rw [hRight]
    _ = (homCol (-((z⁻¹ : Aˣ) : A)) * !![-(z : A)]) * !![((nU⁻¹ : Aˣ) : A)] *
          ((homCol (-((z⁻¹ : Aˣ) : A)) * !![-(z : A)])ᴴ * J_K) := by rw [hcol]
    _ = homCol (-((z⁻¹ : Aˣ) : A)) * (!![-(z : A)] * !![((nU⁻¹ : Aˣ) : A)] * !![-(z : A)]ᴴ) *
          (homCol (-((z⁻¹ : Aˣ) : A)))ᴴ * J_K := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = homCol (-((z⁻¹ : Aˣ) : A)) * !![((nU_K⁻¹ : Aˣ) : A)] *
          (homCol (-((z⁻¹ : Aˣ) : A)))ᴴ * J_K := by
            rw [h1x1_conj, star_neg, h1x1_mul, h1x1_mul, hnU_K_inv]

/-- `Pin⁺` Projector Fixed-Point Theorem:
for any diagonal metric `diag(a, d)` with `d : Aˣ`, `ε Π(z) ε = Π(z) ↔ z + z = 0`. -/
theorem pinPlus_projector_fixed_iff (a : A) (d : Aˣ) (z : A) (nU : Aˣ) :
    gradeEps * grassmannProjector (chiralDiag a (d : A)) z nU * gradeEps =
      grassmannProjector (chiralDiag a (d : A)) z nU ↔
    z + z = 0 := by
  rw [pinPlus_on_chiralDiag, grassmannProjector_chiralDiag_injective, pinPlus_fixed_affine_iff]
  simp

/-- `Pin⁻` Euclidean Projector Fixed-Point Theorem (`J = 1`):
`K Π_1(z) (-K) = Π_1(z) ↔ z² = -1`. -/
theorem pinMinus_euclidean_projector_fixed_iff (z nU : Aˣ)
    (hnU : (nU : A) = hermKernel (1 : Block2 A) (z : A) (z : A)) :
    bivectorK * grassmannProjector (1 : Block2 A) (z : A) nU * (-bivectorK) =
      grassmannProjector (1 : Block2 A) (z : A) nU ↔
    (z : A) * (z : A) = -1 := by
  have hK1 : (bivectorK : Block2 A)ᴴ * (1 : Block2 A) * bivectorK = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [bivectorK, negative, Matrix.mul_apply, Fin.sum_univ_two]
  have h1diag : (1 : Block2 A) = chiralDiag (1 : A) ((1 : Aˣ) : A) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [chiralDiag]
  have hact := pinMinus_action_general (1 : Block2 A) z nU hnU
  rw [hK1] at hact
  rw [hact.2, h1diag, grassmannProjector_chiralDiag_injective, ← pinMinus_fixed_affine_iff]
  constructor
  · exact And.left
  · intro hfix
    refine ⟨hfix, Units.ext ?_⟩
    rw [hact.1, hfix, ← hnU]

/-- `Pin⁻` Krein Projector Fixed-Point Theorem (`J = ε`):
`K Π_ε(z) (-K) = Π_ε(z) ↔ z² = -1`. -/
theorem pinMinus_krein_projector_fixed_iff (z nU : Aˣ)
    (hnU : (nU : A) = hermKernel gradeEps (z : A) (z : A)) :
    bivectorK * grassmannProjector gradeEps (z : A) nU * (-bivectorK) =
      grassmannProjector gradeEps (z : A) nU ↔
    (z : A) * (z : A) = -1 := by
  have hKε : (bivectorK : Block2 A)ᴴ * gradeEps * bivectorK = -gradeEps := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [bivectorK, negative, gradeEps, twisted, Matrix.mul_apply, Fin.sum_univ_two]
  have hact := pinMinus_action_general (gradeEps : Block2 A) z nU hnU
  rw [hKε] at hact
  let nNeg : Aˣ := negUnit ((starUnit z)⁻¹ * nU * z⁻¹)
  have hnn : negUnit nNeg = (starUnit z)⁻¹ * nU * z⁻¹ := by
    apply Units.ext; change -(-(((starUnit z)⁻¹ * nU * z⁻¹ : Aˣ) : A)) = _; rw [neg_neg]
  have hproj : bivectorK * grassmannProjector gradeEps (z : A) nU * (-bivectorK) =
      grassmannProjector gradeEps (-((z⁻¹ : Aˣ) : A)) nNeg := by
    rw [hact.2]
    have hneg := grassmannProjector_neg_metric (gradeEps : Block2 A) (-((z⁻¹ : Aˣ) : A)) nNeg
    rwa [hnn] at hneg
  have hnorm_neg : hermKernel (-gradeEps) (-((z⁻¹ : Aˣ) : A)) (-((z⁻¹ : Aˣ) : A)) =
      -(hermKernel gradeEps (-((z⁻¹ : Aˣ) : A)) (-((z⁻¹ : Aˣ) : A))) := by
    simp [hermKernel, gradeEps, twisted]
    abel
  have hnNeg : (nNeg : A) = hermKernel gradeEps (-((z⁻¹ : Aˣ) : A)) (-((z⁻¹ : Aˣ) : A)) := by
    have h1 := congr_arg Neg.neg hact.1
    rw [hnorm_neg, neg_neg] at h1
    exact h1
  have hεdiag : (gradeEps : Block2 A) = chiralDiag (1 : A) ((negUnit (1 : Aˣ)) : A) := rfl
  rw [hproj, hεdiag, grassmannProjector_chiralDiag_injective, ← pinMinus_fixed_affine_iff]
  constructor
  · exact And.left
  · intro hfix
    refine ⟨hfix, Units.ext ?_⟩
    rw [hnNeg, hfix, ← hnU]

/-- `sheetSwap` Krein Projector Fixed-Point Theorem (`J = ε`):
`S Π_ε(z) S = Π_ε(z) ↔ z² = 1`. -/
theorem sheetSwap_krein_projector_fixed_iff (z nU : Aˣ)
    (hnU : (nU : A) = hermKernel gradeEps (z : A) (z : A)) :
    sheetSwap * grassmannProjector gradeEps (z : A) nU * sheetSwap =
      grassmannProjector gradeEps (z : A) nU ↔
    (z : A) * (z : A) = 1 := by
  have hS_conj : ∀ X : Block2 A,
      sheetSwap * X * sheetSwap = gradeEps * (bivectorK * X * (-bivectorK)) * gradeEps := by
    intro X
    have hεK : (gradeEps : Block2 A) * bivectorK = sheetSwap := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [gradeEps, twisted, bivectorK, negative, sheetSwap, Matrix.mul_apply, Fin.sum_univ_two]
    have hKε : (bivectorK : Block2 A) * gradeEps = -sheetSwap := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [gradeEps, twisted, bivectorK, negative, sheetSwap, Matrix.mul_apply, Fin.sum_univ_two]
    calc
      sheetSwap * X * sheetSwap
          = (gradeEps * bivectorK) * X * (-(bivectorK * gradeEps)) := by
              rw [hεK, hKε, neg_neg]
      _ = gradeEps * (bivectorK * X * (-bivectorK)) * gradeEps := by
              simp [Matrix.mul_assoc]
  have hKε : (bivectorK : Block2 A)ᴴ * gradeEps * bivectorK = -gradeEps := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [bivectorK, negative, gradeEps, twisted, Matrix.mul_apply, Fin.sum_univ_two]
  have hact := pinMinus_action_general (gradeEps : Block2 A) z nU hnU
  rw [hKε] at hact
  let nNeg : Aˣ := negUnit ((starUnit z)⁻¹ * nU * z⁻¹)
  have hnn : negUnit nNeg = (starUnit z)⁻¹ * nU * z⁻¹ := by
    apply Units.ext; change -(-(((starUnit z)⁻¹ * nU * z⁻¹ : Aˣ) : A)) = _; rw [neg_neg]
  have hnorm_neg : hermKernel (-gradeEps) (-((z⁻¹ : Aˣ) : A)) (-((z⁻¹ : Aˣ) : A)) =
      -(hermKernel gradeEps ((z⁻¹ : Aˣ) : A) ((z⁻¹ : Aˣ) : A)) := by
    simp [hermKernel, gradeEps, twisted, star_neg]
    abel
  have hnNeg : (nNeg : A) = hermKernel gradeEps ((z⁻¹ : Aˣ) : A) ((z⁻¹ : Aˣ) : A) := by
    have h1 := congr_arg Neg.neg hact.1
    rw [hnorm_neg, neg_neg] at h1
    exact h1
  have hS_proj : sheetSwap * grassmannProjector gradeEps (z : A) nU * sheetSwap =
      grassmannProjector gradeEps ((z⁻¹ : Aˣ) : A) nNeg := by
    rw [hS_conj, hact.2]
    have hneg := grassmannProjector_neg_metric (gradeEps : Block2 A) (-((z⁻¹ : Aˣ) : A)) nNeg
    rw [hnn] at hneg
    rw [hneg]
    have hpin := pinPlus_on_chiralDiag (1 : A) (-1 : A) (-((z⁻¹ : Aˣ) : A)) nNeg
    simpa [gradeEps, twisted, chiralDiag, neg_neg] using hpin
  have hεdiag : (gradeEps : Block2 A) = chiralDiag (1 : A) ((negUnit (1 : Aˣ)) : A) := rfl
  rw [hS_proj, hεdiag, grassmannProjector_chiralDiag_injective, ← sheetSwap_fixed_affine_iff]
  constructor
  · exact And.left
  · intro hfix
    refine ⟨hfix, Units.ext ?_⟩
    rw [hnNeg, hfix, ← hnU]

/-! ## Node 3: Commutative/Normal Horizon Trap vs. Noncommutative Matrix Escape -/

/-- Horizon Trap for Skew-Adjoint `Pin⁻` Fixed Points:
any skew-adjoint square root of `-1` (such as `±i ∈ ℂ`) automatically lies on `U(A)` and
annihilates the Krein norm `N_ε(z) = 0`. -/
theorem pinMinus_skewAdjoint_hits_horizon (z : Aˣ)
    (hsq : (z : A) * (z : A) = -1) (hskew : star (z : A) = -(z : A)) :
    star (z : A) * (z : A) = 1 ∧ (z : A) * star (z : A) = 1 ∧
      hermKernel gradeEps (z : A) (z : A) = 0 := by
  have hu : star (z : A) * (z : A) = 1 := by rw [hskew, neg_mul, hsq, neg_neg]
  have hstar_inv : star (z : A) = (↑z⁻¹ : A) := by
    have h := congr_arg (· * (↑z⁻¹ : A)) hu
    simpa [mul_assoc] using h
  have hu_right : (z : A) * star (z : A) = 1 := by
    rw [hstar_inv, Units.mul_inv]
  exact ⟨hu, hu_right, by simp [hermKernel, gradeEps, twisted, hu]⟩

/-- Horizon Trap for Self-Adjoint `sheetSwap` Fixed Points:
any self-adjoint involution `z² = 1` (such as `±1 ∈ ℂ`) automatically lies on `U(A)` and
annihilates the Krein norm `N_ε(z) = 0`. -/
theorem sheetSwap_selfAdjoint_hits_horizon (z : Aˣ)
    (hsq : (z : A) * (z : A) = 1) (hsa : star (z : A) = (z : A)) :
    star (z : A) * (z : A) = 1 ∧ (z : A) * star (z : A) = 1 ∧
      hermKernel gradeEps (z : A) (z : A) = 0 := by
  have hu : star (z : A) * (z : A) = 1 := by rw [hsa, hsq]
  have hstar_inv : star (z : A) = (↑z⁻¹ : A) := by
    have h := congr_arg (· * (↑z⁻¹ : A)) hu
    simpa [mul_assoc] using h
  have hu_right : (z : A) * star (z : A) = 1 := by
    rw [hstar_inv, Units.mul_inv]
  exact ⟨hu, hu_right, by simp [hermKernel, gradeEps, twisted, hu]⟩

end CoreDefinitions

/-- Matrix fixed-projector examples with invertible Krein norm:
over a nontrivial `*`-ring `k` with a self-adjoint unit `t : kˣ` such that `s = t² - 1` is a unit
(e.g. `t = 2, s = 3` in `ℚ`, `ℝ`, or `ℂ`), the shears in `A = Block2 k`
  `M_-(t) = !![0, t; -t⁻¹, 0]`  and  `M_+(t) = !![0, t; t⁻¹, 0]`
have invertible Krein norm `N_ε(M_±(t)) = diag(t⁻² - 1, t² - 1)` and give genuine
non-degenerate Krein fixed projectors for `Pin⁻` and `sheetSwap` inside `Block2 (Block2 k)`. -/
theorem matrix_fixed_projectors_escape_krein_horizon {k : Type*} [Ring k] [StarRing k]
    [Nontrivial k]
    (t s : kˣ) (ht : IsSelfAdjoint (t : k)) (hs : (s : k) = (t : k) * (t : k) - 1) :
    ∃ (zMinus zPlus nNorm : (Block2 k)ˣ),
      (nNorm : Block2 k) = hermKernel (gradeEps : Block2 (Block2 k)) (zMinus : Block2 k) (zMinus : Block2 k) ∧
      (nNorm : Block2 k) = hermKernel (gradeEps : Block2 (Block2 k)) (zPlus : Block2 k) (zPlus : Block2 k) ∧
      (bivectorK : Block2 (Block2 k)) *
        grassmannProjector gradeEps (zMinus : Block2 k) nNorm * (-bivectorK) =
        grassmannProjector gradeEps (zMinus : Block2 k) nNorm ∧
      (sheetSwap : Block2 (Block2 k)) *
        grassmannProjector gradeEps (zPlus : Block2 k) nNorm * sheetSwap =
        grassmannProjector gradeEps (zPlus : Block2 k) nNorm := by
  have ht_sa : star (t : k) = (t : k) := ht.star_eq
  have htinv_sa : star ((t⁻¹ : kˣ) : k) = ((t⁻¹ : kˣ) : k) := star_inv_of_selfAdjoint ht
  have hts : (t : k) * (s : k) = (s : k) * (t : k) := by rw [hs]; noncomm_ring
  have ht_sinv : (t : k) * ((s⁻¹ : kˣ) : k) = ((s⁻¹ : kˣ) : k) * (t : k) := by
    have h := congr_arg (fun x => ((s⁻¹ : kˣ) : k) * x * ((s⁻¹ : kˣ) : k)) hts
    simp only [mul_assoc, Units.mul_inv, mul_one] at h
    rw [← mul_assoc ((s⁻¹ : kˣ) : k) (s : k), Units.inv_mul, one_mul] at h
    exact h.symm
  have hcomm_tt : ((s⁻¹ : kˣ) : k) * (t : k) * (t : k) = (t : k) * (t : k) * ((s⁻¹ : kˣ) : k) := by
    calc
      ((s⁻¹ : kˣ) : k) * (t : k) * (t : k) = (t : k) * ((s⁻¹ : kˣ) : k) * (t : k) := by rw [ht_sinv]
      _ = (t : k) * (((s⁻¹ : kˣ) : k) * (t : k)) := by rw [mul_assoc]
      _ = (t : k) * ((t : k) * ((s⁻¹ : kˣ) : k)) := by rw [ht_sinv]
      _ = (t : k) * (t : k) * ((s⁻¹ : kˣ) : k) := by rw [mul_assoc]
  let zMinus : (Block2 k)ˣ :=
    { val := !![(0 : k), (t : k); -((t⁻¹ : kˣ) : k), 0]
      inv := !![(0 : k), -(t : k); ((t⁻¹ : kˣ) : k), 0]
      val_inv := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two]
      inv_val := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two] }
  let zPlus : (Block2 k)ˣ :=
    { val := !![(0 : k), (t : k); ((t⁻¹ : kˣ) : k), 0]
      inv := !![(0 : k), (t : k); ((t⁻¹ : kˣ) : k), 0]
      val_inv := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two]
      inv_val := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two] }
  let nNorm : (Block2 k)ˣ :=
    { val := !![((t⁻¹ : kˣ) : k) * ((t⁻¹ : kˣ) : k) - 1, (0 : k); 0, (t : k) * (t : k) - 1]
      inv := !![-(((s⁻¹ : kˣ) : k) * (t : k) * (t : k)), (0 : k); 0, ((s⁻¹ : kˣ) : k)]
      val_inv := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two]
        · rw [hcomm_tt]
          calc
            -((((t⁻¹ : kˣ) : k) * ((t⁻¹ : kˣ) : k) - 1) * ((t : k) * (t : k) * ((s⁻¹ : kˣ) : k)))
                = -(((t⁻¹ : kˣ) : k) * (((t⁻¹ : kˣ) : k) * (t : k)) * (t : k) * ((s⁻¹ : kˣ) : k)) +
                    (t : k) * (t : k) * ((s⁻¹ : kˣ) : k) := by noncomm_ring
            _ = ((t : k) * (t : k) - 1) * ((s⁻¹ : kˣ) : k) := by
                  rw [Units.inv_mul, mul_one, Units.inv_mul, one_mul]; noncomm_ring
            _ = 1 := by rw [← hs, Units.mul_inv]
        · exact hs.symm
      inv_val := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two]
        · calc
            -((((s⁻¹ : kˣ) : k) * (t : k) * (t : k)) * (((t⁻¹ : kˣ) : k) * ((t⁻¹ : kˣ) : k) - 1))
                = -(((s⁻¹ : kˣ) : k) * (t : k) * ((t : k) * ((t⁻¹ : kˣ) : k)) * ((t⁻¹ : kˣ) : k)) +
                    ((s⁻¹ : kˣ) : k) * (t : k) * (t : k) := by noncomm_ring
            _ = -((s⁻¹ : kˣ) : k) + ((s⁻¹ : kˣ) : k) * (t : k) * (t : k) := by
                  rw [Units.mul_inv, mul_one, mul_assoc ((s⁻¹ : kˣ) : k) (t : k) ((t⁻¹ : kˣ) : k),
                    Units.mul_inv, mul_one]
            _ = ((s⁻¹ : kˣ) : k) * ((t : k) * (t : k) - 1) := by noncomm_ring
            _ = 1 := by rw [← hs, Units.inv_mul]
        · exact hs }
  have hnorm_minus :
      (nNorm : Block2 k) =
        hermKernel (gradeEps : Block2 (Block2 k)) (zMinus : Block2 k) (zMinus : Block2 k) := by
    have hk : hermKernel (gradeEps : Block2 (Block2 k)) (zMinus : Block2 k) (zMinus : Block2 k) =
        (zMinus : Block2 k)ᴴ * (zMinus : Block2 k) - 1 := by
      simp [hermKernel, gradeEps, twisted, Matrix.star_eq_conjTranspose, sub_eq_add_neg]
    rw [hk]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [zMinus, nNorm, Matrix.mul_apply, Fin.sum_univ_two, ht_sa, htinv_sa]
  have hnorm_plus :
      (nNorm : Block2 k) =
        hermKernel (gradeEps : Block2 (Block2 k)) (zPlus : Block2 k) (zPlus : Block2 k) := by
    have hk : hermKernel (gradeEps : Block2 (Block2 k)) (zPlus : Block2 k) (zPlus : Block2 k) =
        (zPlus : Block2 k)ᴴ * (zPlus : Block2 k) - 1 := by
      simp [hermKernel, gradeEps, twisted, Matrix.star_eq_conjTranspose, sub_eq_add_neg]
    rw [hk]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [zPlus, nNorm, Matrix.mul_apply, Fin.sum_univ_two, ht_sa, htinv_sa]
  have hsq_minus : (zMinus : Block2 k) * (zMinus : Block2 k) = -1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [zMinus, Matrix.mul_apply, Fin.sum_univ_two]
  have hsq_plus : (zPlus : Block2 k) * (zPlus : Block2 k) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [zPlus, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨zMinus, zPlus, nNorm, hnorm_minus, hnorm_plus, ?_, ?_⟩
  · exact (pinMinus_krein_projector_fixed_iff zMinus nNorm hnorm_minus).2 hsq_minus
  · exact (sheetSwap_krein_projector_fixed_iff zPlus nNorm hnorm_plus).2 hsq_plus

end InfoGeometry.OperatorAlgebra.GrassmannFixedPointLoci
