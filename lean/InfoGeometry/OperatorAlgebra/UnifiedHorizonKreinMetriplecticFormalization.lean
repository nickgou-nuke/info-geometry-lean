/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Unified Formalization of Horizon, Krein, and Metriplectic Geometry

Self-contained formalization in native Mathlib `v4.36.0` (zero `sorry`, `admit`, or custom
axioms) unifying eight operator-algebraic structures:
1. Halmos two-projection commutants, Kato central invariant `Υ`, and Longo oblique projector `Λ₁₂`.
2. Monodromy cubic identity and Bruhat horizon annihilation.
3. Krein super-radiant reflection `|r|² = 1 + |t|²` and Gudermannian `PG(V_η) ∈ SO(2)`.
4. Dissipationless skew / odd-viscosity sandwich invariance.
5. Noncommutative Jordan-metric horizon vanishing and doubled-real chiral Kato split.
6. Schur-complement block absorption identities.
7. Madelung–Khesin–Modin Fubini–Study / Fisher–Kinetic orthogonal split.
8. Pure-state metriplectic double-commutator obstruction and quasi-idempotent QNM resolvent.
-/

set_option autoImplicit false

namespace InfoGeometry.OperatorAlgebra.UnifiedHorizonKreinMetriplecticFormalization

-- ============================================================================
-- Section 1: Halmos Two-Projection Commutants, Kato Invariant & Longo Oblique
-- ============================================================================

section HalmosKato

variable {R : Type*} [Ring R]

def comm (A B : R) : R := A * B - B * A

lemma mul_sub_sq_self_left (P Q : R) (hP : P * P = P) (hQ : Q * Q = Q) :
    P * ((P - Q) * (P - Q)) = P - P * Q * P := by
  calc P * ((P - Q) * (P - Q))
    _ = P * (P * P) - P * Q * P - P * (P * Q) + P * (Q * Q) := by noncomm_ring
    _ = P - P * Q * P := by
        rw [hP, hP, ← mul_assoc P P Q, hP, hQ]
        abel

lemma mul_sub_sq_self_right (P Q : R) (hP : P * P = P) (hQ : Q * Q = Q) :
    ((P - Q) * (P - Q)) * P = P - P * Q * P := by
  calc ((P - Q) * (P - Q)) * P
    _ = (P * P) * P - P * Q * P - (Q * P) * P + (Q * Q) * P := by noncomm_ring
    _ = P - P * Q * P := by
        rw [hP, hP, mul_assoc Q P P, hP, hQ]
        abel

theorem halmos_comm_diff_sq (P Q : R) (hP : P * P = P) (hQ : Q * Q = Q) :
    comm P ((P - Q) * (P - Q)) = 0 := by
  dsimp [comm]
  rw [mul_sub_sq_self_left P Q hP hQ, mul_sub_sq_self_right P Q hP hQ, sub_self]

lemma sub_sq_swap (P Q : R) :
    (P - Q) * (P - Q) = (Q - P) * (Q - P) := by
  have h : Q - P = -(P - Q) := by rw [neg_sub]
  rw [h, neg_mul_neg]

theorem halmos_comm_diff_sq_Q (P Q : R) (hP : P * P = P) (hQ : Q * Q = Q) :
    comm Q ((P - Q) * (P - Q)) = 0 := by
  rw [sub_sq_swap P Q]
  exact halmos_comm_diff_sq Q P hQ hP

def katoUpsilon (P Q : R) : R := 1 - (P - Q) * (P - Q)

theorem kato_upsilon_comm_P (P Q : R) (hP : P * P = P) (hQ : Q * Q = Q) :
    comm P (katoUpsilon P Q) = 0 := by
  have h : P * ((P - Q) * (P - Q)) = ((P - Q) * (P - Q)) * P :=
    sub_eq_zero.mp (halmos_comm_diff_sq P Q hP hQ)
  dsimp [comm, katoUpsilon]
  calc
    P * (1 - (P - Q) * (P - Q)) - (1 - (P - Q) * (P - Q)) * P
        = P - P * ((P - Q) * (P - Q)) - (P - ((P - Q) * (P - Q)) * P) := by noncomm_ring
    _ = 0 := by rw [h]; abel

theorem kato_upsilon_comm_Q (P Q : R) (hP : P * P = P) (hQ : Q * Q = Q) :
    comm Q (katoUpsilon P Q) = 0 := by
  have h : Q * ((P - Q) * (P - Q)) = ((P - Q) * (P - Q)) * Q :=
    sub_eq_zero.mp (halmos_comm_diff_sq_Q P Q hP hQ)
  dsimp [comm, katoUpsilon]
  calc
    Q * (1 - (P - Q) * (P - Q)) - (1 - (P - Q) * (P - Q)) * Q
        = Q - Q * ((P - Q) * (P - Q)) - (Q - ((P - Q) * (P - Q)) * Q) := by noncomm_ring
    _ = 0 := by rw [h]; abel

lemma kato_sandwich_Q (P Q : R) (hP : P * P = P) (hQ : Q * Q = Q) :
    Q * katoUpsilon P Q = Q * P * Q := by
  dsimp [katoUpsilon]
  calc
    Q * (1 - (P - Q) * (P - Q)) = Q - Q * ((Q - P) * (Q - P)) := by rw [sub_sq_swap, mul_sub, mul_one]
    _ = Q - (Q - Q * P * Q) := by rw [mul_sub_sq_self_left Q P hQ hP]
    _ = Q * P * Q := by noncomm_ring

lemma kato_sandwich_P (P Q : R) (hP : P * P = P) (hQ : Q * Q = Q) :
    P * katoUpsilon P Q = P * Q * P := by
  dsimp [katoUpsilon]
  calc
    P * (1 - (P - Q) * (P - Q)) = P - P * ((P - Q) * (P - Q)) := by rw [mul_sub, mul_one]
    _ = P - (P - P * Q * P) := by rw [mul_sub_sq_self_left P Q hP hQ]
    _ = P * Q * P := by noncomm_ring

/-- True Longo–Dereziński–Gaß oblique cutting projector `Λ₁₂ = P Υ⁻¹ Q`: idempotent with left
range `P` (`Λ₁₂ P = P`) and right absorption `Q Λ₁₂ = Q`. -/
theorem longo_oblique_projector_idem {P Q Υinv : R} (hP : P * P = P) (hQ : Q * Q = Q)
    (hL : Υinv * katoUpsilon P Q = 1) (hR : katoUpsilon P Q * Υinv = 1) :
    let Λ := P * Υinv * Q
    Λ * Λ = Λ ∧ P * Λ = Λ ∧ Λ * P = P ∧ Λ * Q = Λ ∧ Q * Λ = Q := by
  have hQcomm : Q * katoUpsilon P Q = katoUpsilon P Q * Q :=
    sub_eq_zero.mp (kato_upsilon_comm_Q P Q hP hQ)
  have hQΥinv : Q * Υinv = Υinv * Q := by
    calc
      Q * Υinv = (Υinv * katoUpsilon P Q) * Q * Υinv := by rw [hL, one_mul]
      _ = Υinv * (katoUpsilon P Q * Q) * Υinv := by noncomm_ring
      _ = Υinv * (Q * katoUpsilon P Q) * Υinv := by rw [← hQcomm]
      _ = Υinv * Q * (katoUpsilon P Q * Υinv) := by noncomm_ring
      _ = Υinv * Q := by rw [hR, mul_one]
  have hPΥinv_comm : P * Υinv = Υinv * P := by
    have hPcomm : P * katoUpsilon P Q = katoUpsilon P Q * P :=
      sub_eq_zero.mp (kato_upsilon_comm_P P Q hP hQ)
    calc
      P * Υinv = (Υinv * katoUpsilon P Q) * P * Υinv := by rw [hL, one_mul]
      _ = Υinv * (katoUpsilon P Q * P) * Υinv := by noncomm_ring
      _ = Υinv * (P * katoUpsilon P Q) * Υinv := by rw [← hPcomm]
      _ = Υinv * P * (katoUpsilon P Q * Υinv) := by noncomm_ring
      _ = Υinv * P := by rw [hR, mul_one]
  have hPcomm : P * katoUpsilon P Q = katoUpsilon P Q * P :=
    sub_eq_zero.mp (kato_upsilon_comm_P P Q hP hQ)
  have hQPQ : Q * P * Q = Q * katoUpsilon P Q := (kato_sandwich_Q P Q hP hQ).symm
  have hPQP : P * Q * P = P * katoUpsilon P Q := (kato_sandwich_P P Q hP hQ).symm
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc
      (P * Υinv * Q) * (P * Υinv * Q)
          = P * Υinv * (Q * P * (Υinv * Q)) := by noncomm_ring
      _ = P * Υinv * (Q * P * (Q * Υinv)) := by rw [← hQΥinv]
      _ = P * Υinv * ((Q * P * Q) * Υinv) := by noncomm_ring
      _ = P * Υinv * ((Q * katoUpsilon P Q) * Υinv) := by rw [hQPQ]
      _ = P * Υinv * (Q * (katoUpsilon P Q * Υinv)) := by noncomm_ring
      _ = P * Υinv * Q := by rw [hR, mul_one]
  · calc
      P * (P * Υinv * Q) = (P * P) * Υinv * Q := by noncomm_ring
      _ = P * Υinv * Q := by rw [hP]
  · calc
      (P * Υinv * Q) * P = (Υinv * P) * Q * P := by rw [hPΥinv_comm]
      _ = Υinv * (P * Q * P) := by noncomm_ring
      _ = Υinv * (P * katoUpsilon P Q) := by rw [hPQP]
      _ = (Υinv * katoUpsilon P Q) * P := by rw [hPcomm]; noncomm_ring
      _ = 1 * P := by rw [hL]
      _ = P := one_mul P
  · calc
      (P * Υinv * Q) * Q = P * Υinv * (Q * Q) := by noncomm_ring
      _ = P * Υinv * Q := by rw [hQ]
  · calc
      Q * (P * Υinv * Q) = Q * P * (Υinv * Q) := by noncomm_ring
      _ = Q * P * (Q * Υinv) := by rw [← hQΥinv]
      _ = (Q * P * Q) * Υinv := by noncomm_ring
      _ = (Q * katoUpsilon P Q) * Υinv := by rw [hQPQ]
      _ = Q * (katoUpsilon P Q * Υinv) := by noncomm_ring
      _ = Q := by rw [hR, mul_one]

end HalmosKato

-- ============================================================================
-- Section 2: Monodromy & Bruhat Horizon Divisor Crossing
-- ============================================================================

section MonodromyHorizon

variable {R : Type*} [Ring R]

theorem bruhat_monodromy_cubic_identity (P Q : R) :
    (P - Q) * (1 - katoUpsilon P Q) = (P - Q) * ((P - Q) * (P - Q)) := by
  dsimp [katoUpsilon]
  rw [sub_sub_cancel]

theorem bruhat_horizon_annihilation (P Q : R) (h_horizon : katoUpsilon P Q = 1) :
    (P - Q) * ((P - Q) * (P - Q)) = 0 := by
  have h := (bruhat_monodromy_cubic_identity P Q).symm
  rw [h_horizon, sub_self, mul_zero] at h
  exact h

end MonodromyHorizon

-- ============================================================================
-- Section 3: Krein Super-Radiance & Gudermannian Horizon Compactification
-- ============================================================================

section KreinSuperradiance

variable {R : Type*} [Ring R] [StarRing R]

theorem krein_superradiant_norm_reflection (r t : R)
    (h_krein : r * star r - t * star t = 1) :
    r * star r = 1 + t * star t := by
  calc r * star r
    _ = (r * star r - t * star t) + t * star t := by rw [sub_add_cancel]
    _ = 1 + t * star t := by rw [h_krein]

theorem krein_unitarity_zero_transmission (r t : R)
    (h_krein : r * star r - t * star t = 1) (ht : t = 0) :
    r * star r = 1 := by
  have h := krein_superradiant_norm_reflection r t h_krein
  rw [ht, star_zero, mul_zero, add_zero] at h
  exact h

/-- Potapov–Ginzburg / Gudermannian `SO(2)` compactification of horizon rapidity `η = κ t`. -/
noncomputable def gudermannianPG (η : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(Real.cosh η)⁻¹, Real.tanh η; -Real.tanh η, (Real.cosh η)⁻¹]

theorem sech_sq_add_tanh_sq (η : ℝ) :
    (Real.cosh η)⁻¹ ^ 2 + Real.tanh η ^ 2 = 1 := by
  rw [Real.tanh_eq_sinh_div_cosh]
  have hc : Real.cosh η ≠ 0 := (Real.cosh_pos η).ne'
  field_simp [hc]
  linarith [Real.cosh_sq_sub_sinh_sq η]

theorem gudermannianPG_orthog (η : ℝ) :
    (gudermannianPG η).transpose * gudermannianPG η = 1 := by
  have h1 := sech_sq_add_tanh_sq η
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [gudermannianPG, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply]
  · calc (Real.cosh η)⁻¹ * (Real.cosh η)⁻¹ + (-Real.tanh η) * (-Real.tanh η)
        = (Real.cosh η)⁻¹ ^ 2 + Real.tanh η ^ 2 := by ring
      _ = 1 := h1
  · norm_num; ring
  · norm_num; ring
  · calc Real.tanh η * Real.tanh η + (Real.cosh η)⁻¹ * (Real.cosh η)⁻¹
        = (Real.cosh η)⁻¹ ^ 2 + Real.tanh η ^ 2 := by ring
      _ = 1 := h1

theorem gudermannianPG_det (η : ℝ) :
    (gudermannianPG η).det = 1 := by
  rw [Matrix.det_fin_two]
  simp only [gudermannianPG, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  calc (Real.cosh η)⁻¹ * (Real.cosh η)⁻¹ - Real.tanh η * (-Real.tanh η)
      = (Real.cosh η)⁻¹ ^ 2 + Real.tanh η ^ 2 := by ring
    _ = 1 := sech_sq_add_tanh_sq η

end KreinSuperradiance

-- ============================================================================
-- Section 4: Dissipationless Skew / Odd Viscosity Decomposition
-- ============================================================================

section OddViscosity

variable {R : Type*} [Ring R] [StarRing R]

def isSkewAdjoint (B : R) : Prop := star B = -B
def isSelfAdjoint (A : R) : Prop := star A = A

theorem skew_adjoint_sandwich_is_skew (B X : R)
    (hB : isSkewAdjoint B) (hX : isSelfAdjoint X) :
    isSkewAdjoint (X * B * X) := by
  dsimp [isSkewAdjoint]
  calc star (X * B * X)
    _ = star X * star B * star X := by rw [star_mul, star_mul, mul_assoc]
    _ = X * (-B) * X := by rw [hX, hB]
    _ = -(X * B * X) := by rw [mul_neg, neg_mul, mul_assoc]

theorem self_adjoint_sandwich_is_self_adjoint (A X : R)
    (hA : isSelfAdjoint A) (hX : isSelfAdjoint X) :
    isSelfAdjoint (X * A * X) := by
  dsimp [isSelfAdjoint]
  calc star (X * A * X)
    _ = star X * star A * star X := by rw [star_mul, star_mul, mul_assoc]
    _ = X * A * X := by rw [hX, hA]

end OddViscosity

-- ============================================================================
-- Section 5: Noncommutative Logit Squashing & Jordan Horizon Vanishing
-- ============================================================================

section LogitJordan

variable {R : Type*} [Ring R]

theorem jordan_metric_vanishes_on_idempotent (ρ X : R) (hρ : ρ * ρ = ρ) :
    ρ * (1 - ρ) * X + X * (ρ * (1 - ρ)) = 0 := by
  have h0 : ρ * (1 - ρ) = 0 := by
    calc ρ * (1 - ρ)
      _ = ρ * 1 - ρ * ρ := mul_sub ρ 1 ρ
      _ = ρ - ρ := by rw [mul_one, hρ]
      _ = 0 := sub_self ρ
  rw [h0, zero_mul, mul_zero, add_zero]

theorem doubled_real_chiral_kato_split (A B : R)
    (h_idem : A * A - B * B = A) :
    (2 * A - 1) * (2 * A - 1) = 1 + 4 * (B * B) := by
  have h1 : (2 * A - 1) * (2 * A - 1) = 4 * (A * A - A) + 1 := by
    noncomm_ring
  have h2 : A * A - A = B * B := by
    calc A * A - A
      _ = (A * A - B * B) + B * B - A := by rw [sub_add_cancel]
      _ = A + B * B - A := by rw [h_idem]
      _ = B * B := by rw [add_comm, add_sub_cancel_right]
  rw [h1, h2, add_comm]

theorem doubled_real_achiral_of_B_zero (A B : R)
    (h_idem : A * A - B * B = A) (hB : B = 0) :
    (2 * A - 1) * (2 * A - 1) = 1 := by
  rw [doubled_real_chiral_kato_split A B h_idem, hB, mul_zero, mul_zero, add_zero]

end LogitJordan

-- ============================================================================
-- Section 6: Schur Complement & Berezinian Unipotent Absorption
-- ============================================================================

section SchurBerezinian

variable {R : Type*} [Ring R]

theorem schur_complement_block_00 (A B C D D_inv : R)
    (hD' : D_inv * D = 1) :
    (A - B * D_inv * C) + B * D_inv * D * D_inv * C = A := by
  calc (A - B * D_inv * C) + B * D_inv * D * D_inv * C
    _ = (A - B * D_inv * C) + B * (D_inv * D) * D_inv * C := by noncomm_ring
    _ = (A - B * D_inv * C) + B * 1 * D_inv * C := by rw [hD']
    _ = (A - B * D_inv * C) + B * D_inv * C := by rw [mul_one]
    _ = A := sub_add_cancel A (B * D_inv * C)

theorem schur_complement_block_01 (B D D_inv : R)
    (hD' : D_inv * D = 1) :
    B * D_inv * D = B := by
  calc B * D_inv * D
    _ = B * (D_inv * D) := by rw [mul_assoc]
    _ = B * 1 := by rw [hD']
    _ = B := mul_one B

theorem schur_complement_block_10 (C D D_inv : R)
    (hD : D * D_inv = 1) :
    D * (D_inv * C) = C := by
  calc D * (D_inv * C)
    _ = (D * D_inv) * C := by rw [← mul_assoc]
    _ = 1 * C := by rw [hD]
    _ = C := one_mul C

end SchurBerezinian

-- ============================================================================
-- Section 7: Madelung–Khesin–Modin Fubini–Study / Fisher–Kinetic Split
-- ============================================================================

section MadelungKhesinModin

variable {R : Type*} [CommRing R]

theorem madelung_khesin_modin_split (r dr S_cos S_sin dS : R)
    (h_trig : S_cos ^ 2 + S_sin ^ 2 = 1) :
    (dr * S_cos - r * dS * S_sin) ^ 2 + (dr * S_sin + r * dS * S_cos) ^ 2 =
      dr ^ 2 + r ^ 2 * dS ^ 2 := by
  calc (dr * S_cos - r * dS * S_sin) ^ 2 + (dr * S_sin + r * dS * S_cos) ^ 2
    _ = dr ^ 2 * (S_cos ^ 2 + S_sin ^ 2) + (r * dS) ^ 2 * (S_cos ^ 2 + S_sin ^ 2) := by ring
    _ = dr ^ 2 * 1 + (r * dS) ^ 2 * 1 := by rw [h_trig]
    _ = dr ^ 2 + r ^ 2 * dS ^ 2 := by ring

end MadelungKhesinModin

-- ============================================================================
-- Section 8: Pure-State Metriplectic Obstruction & QNM Quasi-Idempotent Resolvent
-- ============================================================================

section MetriplecticObstruction

variable {A : Type*} [Ring A]

theorem pure_state_metriplectic_commutator_obstruction (R G : A)
    (hcomm : R * G = G * R) :
    R * (R * G - G * R) - (R * G - G * R) * R = 0 := by
  have h : R * G - G * R = 0 := sub_eq_zero.mpr hcomm
  rw [h, mul_zero, zero_mul, sub_self]

/-- **Quasi-Idempotent QNM Exceptional-Point Resolvent (`E² = lam • E`)**:
Smooth algebraic Laurent resolvent `(z • 1 - E)⁻¹ = z⁻¹ • 1 + (z (z - lam))⁻¹ • E`
whose limit as `lam → 0` yields the Jordan-block double pole `z⁻¹ • 1 + z⁻² • E`. -/
theorem quasi_idempotent_resolvent [Algebra ℝ A] {E : A} {lam z : ℝ}
    (hE : E * E = lam • E) (hz : z ≠ 0) (hzl : z - lam ≠ 0) :
    (z • (1 : A) - E) * ((z⁻¹ : ℝ) • (1 : A) + ((z * (z - lam))⁻¹ : ℝ) • E) = 1 ∧
      ((z⁻¹ : ℝ) • (1 : A) + ((z * (z - lam))⁻¹ : ℝ) • E) * (z • (1 : A) - E) = 1 := by
  have hcoeff1 : (z : ℝ) * z⁻¹ = 1 := mul_inv_cancel₀ hz
  have hcoeff2 : (z : ℝ) * (z * (z - lam))⁻¹ - z⁻¹ - lam * (z * (z - lam))⁻¹ = 0 := by
    field_simp [hz, hzl]
    ring
  have hid (c1 c2 : ℝ) :
      (z • (1 : A) - E) * (c1 • (1 : A) + c2 • E) =
        (z * c1) • (1 : A) + (z * c2 - c1 - c2 * lam) • E := by
    rw [sub_mul, mul_add, mul_add]
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, one_mul]
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, one_mul]
    rw [Algebra.mul_smul_comm, mul_one, Algebra.mul_smul_comm, hE, smul_smul]
    have hcomb :
        (z * c2) • E - (c1 • E + (c2 * lam) • E) = (z * c2 - c1 - c2 * lam) • E := by
      rw [sub_eq_add_neg, neg_add, ← neg_smul, ← neg_smul, ← add_smul, ← add_smul]
      congr 1; ring
    calc
      (z * c1) • (1 : A) + (z * c2) • E - (c1 • E + (c2 * lam) • E)
          = (z * c1) • (1 : A) + ((z * c2) • E - (c1 • E + (c2 * lam) • E)) := by abel
      _ = (z * c1) • (1 : A) + (z * c2 - c1 - c2 * lam) • E := by rw [hcomb]
  have hid2 (c1 c2 : ℝ) :
      (c1 • (1 : A) + c2 • E) * (z • (1 : A) - E) =
        (z * c1) • (1 : A) + (z * c2 - c1 - c2 * lam) • E := by
    rw [add_mul, mul_sub, mul_sub]
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, one_mul]
    rw [Algebra.smul_mul_assoc, one_mul]
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, mul_one]
    rw [Algebra.smul_mul_assoc, hE, smul_smul]
    have hcomb :
        (c2 * z) • E - c1 • E - (c2 * lam) • E = (z * c2 - c1 - c2 * lam) • E := by
      rw [sub_eq_add_neg, sub_eq_add_neg, ← neg_smul, ← neg_smul, ← add_smul, ← add_smul]
      congr 1; ring
    calc
      (c1 * z) • (1 : A) - c1 • E + ((c2 * z) • E - (c2 * lam) • E)
          = (z * c1) • (1 : A) + ((c2 * z) • E - c1 • E - (c2 * lam) • E) := by
              rw [mul_comm c1 z]; abel
      _ = (z * c1) • (1 : A) + (z * c2 - c1 - c2 * lam) • E := by rw [hcomb]
  refine ⟨?_, ?_⟩
  · rw [hid, hcoeff1, mul_comm ((z * (z - lam))⁻¹) lam, hcoeff2, one_smul, zero_smul, add_zero]
  · rw [hid2, hcoeff1, mul_comm ((z * (z - lam))⁻¹) lam, hcoeff2, one_smul, zero_smul, add_zero]

end MetriplecticObstruction

end InfoGeometry.OperatorAlgebra.UnifiedHorizonKreinMetriplecticFormalization
