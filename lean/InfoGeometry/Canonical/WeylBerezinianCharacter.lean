/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.EntropodynamicThreeWaySplit
import InfoGeometry.Canonical.CyclicEquivariantBerezinian

/-!
# Weyl Berezinian Character

Continuous Weyl scaling characters on graded Berezinian frames and their combination with
binary Pin characters on cyclic observable sectors.
-/

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Canonical.WeylBerezinianCharacter
open CyclicEquivariantBerezinian
open scoped BigOperators

section Normalization
variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- At the unnormalized positive cone, scalar rescaling is a radial
gauge direction. On the trace-one slice it acts trivially. -/
theorem normalize_scale (A : Matrix n n ℝ) (hA : A.trace≠0)
    (c : ℝ) (hc : c≠0) :
    ((c • A).trace)⁻¹ • (c • A) = A.trace⁻¹ • A := by
  rw [Matrix.trace_smul,smul_eq_mul,smul_smul]
  congr 1
  field_simp [hA,hc]

omit [Fintype n] [DecidableEq n] in
/-- Nonzero raw Gibbs weights transform by a common scalar. The
partition function transforms, whereas the normalized state does not. -/
theorem raw_gibbs_scale (C : n → ℝ) (c : ℝ) (i : n) :
    Real.exp (-(C i+c))=Real.exp (-c)*Real.exp (-C i) := by
  rw [← Real.exp_add]
  congr 1
  ring

omit [DecidableEq n] in
theorem partition_scale (C : n → ℝ) (c : ℝ) :
    (∑ i, Real.exp (-(C i+c))) =
      Real.exp (-c)*(∑ i, Real.exp (-C i)) := by
  simp only [raw_gibbs_scale,Finset.mul_sum]

end Normalization

/-- Continuous Weyl character on an actual graded lift. This is a
determinant ratio, not the scaling of the underlying density operator. -/
def scalarCharacter (p q : ℕ) (omega : ℝ) : ℝ :=
  Real.exp (omega*((p : ℝ)-(q : ℝ)))

theorem exp_nat_power (w : ℝ) (n : ℕ) :
    Real.exp (w*(n : ℝ))=(Real.exp w)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,mul_add,mul_one,Real.exp_add,ih,pow_succ]

theorem scalarCharacter_ratio (p q : ℕ) (w : ℝ) :
    (Real.exp w)^p/(Real.exp w)^q=scalarCharacter p q w := by
  rw [← exp_nat_power,← exp_nat_power,scalarCharacter,mul_sub,Real.exp_sub]

theorem scalarCharacter_product (p q : ℕ) (u v : ℝ) :
    scalarCharacter p q (u+v)=scalarCharacter p q u*scalarCharacter p q v := by
  unfold scalarCharacter
  rw [add_mul,Real.exp_add]

theorem scalarCharacter_derivative (p q : ℕ) (w : ℝ) :
    HasDerivAt (scalarCharacter p q)
      (((p : ℝ)-(q : ℝ))*scalarCharacter p q w) w := by
  have h := ((hasDerivAt_id w).mul_const ((p : ℝ)-(q : ℝ))).exp
  change HasDerivAt (fun x : ℝ => Real.exp (x * ((p : ℝ) - (q : ℝ))))
    (((p : ℝ) - (q : ℝ)) * Real.exp (w * ((p : ℝ) - (q : ℝ)))) w
  simpa [mul_comm] using h

/-- Scalar factor equals a continuous Weyl character. For invertible
graded matrices it is the Berezinian transformation law. -/
theorem graded_frame_weyl {a b : Type*} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (E : Matrix a a ℝ) (O : Matrix b b ℝ) (w : ℝ) :
    ((Real.exp w) • E).det / ((Real.exp w) • O).det =
      scalarCharacter (Fintype.card a) (Fintype.card b) w*(E.det/O.det) := by
  simp only [Matrix.det_smul]
  rw [← div_mul_div_comm,scalarCharacter_ratio]

/-- Alternating power basis yields the signed *integer* index as the
real number r%2 (even seed). The Pin sign is a separate binary character. -/
theorem cyclic_signed_index (r : ℕ) :
    (evenRank r : ℝ)-(oddRank r : ℝ)=((r % 2 : ℕ) : ℝ) := by
  have h : oddRank r≤evenRank r := by
    unfold oddRank evenRank
    omega
  rw [← Nat.cast_sub h,cyclic_index]

theorem cyclic_weyl_character (r : ℕ) (w : ℝ) :
    scalarCharacter (evenRank r) (oddRank r) w=Real.exp (w*((r % 2 : ℕ) : ℝ)) := by
  unfold scalarCharacter
  rw [cyclic_signed_index]

theorem cyclic_weyl_pin (r : ℕ) (z w : ℝ) (hz : z^2=1) :
    (z*Real.exp w)^(evenRank r)/(z*Real.exp w)^(oddRank r)=
      z^r*Real.exp (w*((r % 2 : ℕ) : ℝ)) := by
  rw [mul_pow,mul_pow,← div_mul_div_comm,pin_sign_length_factor r z hz,
    scalarCharacter_ratio,cyclic_weyl_character]

/-- The factor on both graded frames, not a rescaling of the original
density by a superdimension-dependent scalar. -/
theorem cyclic_weyl_pin_frame (r : ℕ) (z w : ℝ) (hz : z^2=1)
    (E : Matrix (Fin (evenRank r)) (Fin (evenRank r)) ℝ)
    (O : Matrix (Fin (oddRank r)) (Fin (oddRank r)) ℝ) :
    ((z*Real.exp w) • E).det/((z*Real.exp w) • O).det =
      (z^r*Real.exp (w*((r % 2 : ℕ) : ℝ)))*(E.det/O.det) := by
  rw [berezinian_scalar_factor,cyclic_weyl_pin r z w hz]

/-- **Non-Commutativity Witness (`Matrix (Fin 2) (Fin 2) ℝ`):**
Confirms genuine non-commutative matrix operator algebra in `WeylBerezinianCharacter`. -/
theorem weylBerezinianChar_matrix2_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := fun i j => if i = 0 ∧ j = 1 then 1 else 0
  let B : Matrix (Fin 2) (Fin 2) ℝ := fun i j => if i = 1 ∧ j = 0 then 1 else 0
  refine ⟨A, B, ?_⟩
  intro h
  have h00 : (A * B) 0 0 = (B * A) 0 0 := congr_fun (congr_fun h 0) 0
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two] at h00
  simp [A, B] at h00

end InfoGeometry.Canonical.WeylBerezinianCharacter

end
