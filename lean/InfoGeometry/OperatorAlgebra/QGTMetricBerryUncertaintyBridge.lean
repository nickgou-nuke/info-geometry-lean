/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.OperatorAlgebra.TwinWavesLoxodromicBridge
import InfoGeometry.OperatorAlgebra.SymmetryAdaptedCayleyMetriplectic
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Quantum Geometric Tensor (BKM Metric + Berry Curvature), Robertson–Schrödinger Uncertainty, and Doubled-Real Metriplectic Cranking

This module complements `TwinWavesLoxodromicBridge` and `SymmetryAdaptedCayleyMetriplectic`
with the remaining noncommutative bridges (zero structures, zero wrappers, zero axioms):

1. **Quantum Geometric Tensor (Provost–Vallee) Split & Uncertainty Inequality**:
   For any complex-linear positive `*`-functional `τ : A →ₗ[ℂ] ℂ` and self-adjoint
   generators `X, Y : A`:
   - `qgtMetric τ X Y = (1 / 2) * Re(τ (X * Y + Y * X))` (symmetric Riemannian / BKM metric part),
   - `qgtBerry τ X Y = Im(τ (X * Y - Y * X))` (antisymmetric symplectic / KKS Berry 2-form),
   - `qgt_provost_vallee_split`: `τ (X * Y) = qgtMetric τ X Y + (1 / 2) * qgtBerry τ X Y * I`,
   - `qgt_robertson_schrodinger_uncertainty`:
     `qgtMetric τ X Y ^ 2 + (1 / 4) * qgtBerry τ X Y ^ 2 ≤ qgtMetric τ X X * qgtMetric τ Y Y`.

2. **Doubled-Real Cranking, Cross-Twin Sourcing & Metriplectic Adjoint Parity**:
   - `doubledReal_star` and `doubledReal_self_adjoint_iff`: `Φ(a, b) = !![a, -b; b, a]` is
     self-adjoint iff `star a = a` (time-even) and `star b = -b` (time-odd cranking/chiral block).
   - `doubledReal_commutator_cross_twin_sourcing`: shows how non-zero `B_crank` drives a
     time-even observable `A₀` into the cross-twin sector `[B_crank, A₀]`.
   - `doubledReal_metriplectic_adjoint_split`: lifts `comm_skew_adjoint` and
     `doubleComm_self_adjoint` onto doubled-real cranking states `Φ(R_re, R_im)`.
-/

namespace InfoGeometry.OperatorAlgebra.QGTMetricBerryUncertaintyBridge

open InfoGeometry.OperatorAlgebra.TwinWavesLoxodromicBridge
open InfoGeometry.OperatorAlgebra.SymmetryAdaptedCayleyMetriplectic

/-! ## 1. Quantum Geometric Tensor Split & Robertson–Schrödinger Uncertainty -/

section QuantumGeometricTensor

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

/-- Symmetric (Riemannian / BKM Fisher) half of the operator-algebraic Quantum Geometric Tensor. -/
noncomputable def qgtMetric (τ : A →ₗ[ℂ] ℂ) (X Y : A) : ℝ :=
  (1 / 2 : ℝ) * (τ (X * Y + Y * X)).re

/-- Antisymmetric (symplectic / KKS Berry 2-form) half of the Quantum Geometric Tensor. -/
noncomputable def qgtBerry (τ : A →ₗ[ℂ] ℂ) (X Y : A) : ℝ :=
  (τ (X * Y - Y * X)).im

theorem qgtMetric_symm (τ : A →ₗ[ℂ] ℂ) (X Y : A) :
    qgtMetric τ X Y = qgtMetric τ Y X := by
  simp [qgtMetric, add_comm]

theorem qgtBerry_skew (τ : A →ₗ[ℂ] ℂ) (X Y : A) :
    qgtBerry τ X Y = -qgtBerry τ Y X := by
  have hneg : X * Y - Y * X = -(Y * X - X * Y) := by noncomm_ring
  unfold qgtBerry
  rw [hneg, map_neg, Complex.neg_im]

theorem qgtBerry_self_zero (τ : A →ₗ[ℂ] ℂ) (X : A) :
    qgtBerry τ X X = 0 := by
  simp [qgtBerry]

private lemma complex_state_quad_expand
    (τ : A →ₗ[ℂ] ℂ) (hstar : ∀ z : A, τ (star z) = star (τ z))
    {X Y : A} (hX : star X = X) (hY : star Y = Y)
    (hXXim : (τ (X * X)).im = 0) (hYYim : (τ (Y * Y)).im = 0)
    (c t : ℝ) :
    let w := τ (X * Y)
    let a := (τ (X * X)).re
    let b := (τ (Y * Y)).re
    let Z : A := (c • w) • X + (t : ℂ) • Y
    (τ (star Z * Z)).re =
      c ^ 2 * (w.re ^ 2 + w.im ^ 2) * a + 2 * c * t * (w.re ^ 2 + w.im ^ 2) + t ^ 2 * b := by
  intro w a b Z
  have hτYX : τ (Y * X) = star w := by
    calc
      τ (Y * X) = τ (star (X * Y)) := by rw [star_mul, hX, hY]
      _ = star (τ (X * Y)) := hstar (X * Y)
      _ = star w := rfl
  have hXXeq : τ (X * X) = (a : ℂ) := Complex.ext rfl hXXim
  have hYYeq : τ (Y * Y) = (b : ℂ) := Complex.ext rfl hYYim
  have hZstar : star Z = (c • star w) • X + (t : ℂ) • Y := by
    dsimp [Z]
    rw [star_add, star_smul, star_smul, hX, hY]
    simp [Complex.star_def, mul_comm]
  have hprod : star Z * Z =
      ((c • star w) * (c • w)) • (X * X) +
      ((c • star w) * (t : ℂ)) • (X * Y) +
      ((t : ℂ) * (c • w)) • (Y * X) +
      ((t : ℂ) * (t : ℂ)) • (Y * Y) := by
    rw [hZstar]
    dsimp [Z]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul]
    module
  have hτZ : τ (star Z * Z) =
      ((c • star w) * (c • w)) * (a : ℂ) +
      ((c • star w) * (t : ℂ)) * w +
      ((t : ℂ) * (c • w)) * star w +
      ((t : ℂ) * (t : ℂ)) * (b : ℂ) := by
    rw [hprod]
    simp only [map_add, map_smul, smul_eq_mul, hXXeq, hYYeq, hτYX]
    rfl
  rw [hτZ]
  simp [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.real_smul]
  ring

theorem qgtMetric_diag_nonneg
    (τ : A →ₗ[ℂ] ℂ)
    (hpos : ∀ z : A, 0 ≤ (τ (star z * z)).re ∧ (τ (star z * z)).im = 0)
    {X : A} (hX : star X = X) :
    0 ≤ qgtMetric τ X X ∧ qgtMetric τ X X = (τ (X * X)).re := by
  have heq : qgtMetric τ X X = (τ (X * X)).re := by
    unfold qgtMetric
    have hadd : X * X + X * X = (2 : ℂ) • (X * X) := by
      rw [two_smul]
    rw [hadd, map_smul, smul_eq_mul]
    simp
  refine ⟨?_, heq⟩
  rw [heq]
  have hp := (hpos X).1
  rwa [hX] at hp

/-- **Provost–Vallee Quantum Geometric Tensor Decomposition**:
For self-adjoint `X, Y`, `τ (X * Y) = qgtMetric τ X Y + (1 / 2) * qgtBerry τ X Y * I`. -/
theorem qgt_provost_vallee_split
    (τ : A →ₗ[ℂ] ℂ) (hstar : ∀ z : A, τ (star z) = star (τ z))
    {X Y : A} (hX : star X = X) (hY : star Y = Y) :
    τ (X * Y) = (qgtMetric τ X Y : ℂ) + (((1 / 2 : ℝ) * qgtBerry τ X Y : ℝ) : ℂ) * Complex.I := by
  have hτYX : τ (Y * X) = star (τ (X * Y)) := by
    calc
      τ (Y * X) = τ (star (X * Y)) := by rw [star_mul, hX, hY]
      _ = star (τ (X * Y)) := hstar (X * Y)
  have hm : qgtMetric τ X Y = (τ (X * Y)).re := by
    unfold qgtMetric
    rw [map_add, hτYX]
    simp [Complex.conj_re]
    ring
  have hb : (1 / 2 : ℝ) * qgtBerry τ X Y = (τ (X * Y)).im := by
    unfold qgtBerry
    rw [map_sub, hτYX]
    simp [Complex.conj_im]
    ring
  rw [hm, hb]
  exact (Complex.re_add_im (τ (X * Y))).symm

/-- **Robertson–Schrödinger / BKM–Berry Uncertainty Inequality**:
For any positive `*`-functional `τ` and self-adjoint tangent observables `X, Y`,
`qgtMetric τ X Y ^ 2 + (1 / 4) * qgtBerry τ X Y ^ 2 ≤ qgtMetric τ X X * qgtMetric τ Y Y`. -/
theorem qgt_robertson_schrodinger_uncertainty
    (τ : A →ₗ[ℂ] ℂ)
    (hpos : ∀ z : A, 0 ≤ (τ (star z * z)).re ∧ (τ (star z * z)).im = 0)
    (hstar : ∀ z : A, τ (star z) = star (τ z))
    {X Y : A} (hX : star X = X) (hY : star Y = Y) :
    qgtMetric τ X Y ^ 2 + (1 / 4 : ℝ) * qgtBerry τ X Y ^ 2 ≤
      qgtMetric τ X X * qgtMetric τ Y Y := by
  have hτYX : τ (Y * X) = star (τ (X * Y)) := by
    calc
      τ (Y * X) = τ (star (X * Y)) := by rw [star_mul, hX, hY]
      _ = star (τ (X * Y)) := hstar (X * Y)
  have hmXY : qgtMetric τ X Y = (τ (X * Y)).re := by
    unfold qgtMetric
    rw [map_add, hτYX]
    simp [Complex.conj_re]
    ring
  have hbXY : qgtBerry τ X Y = 2 * (τ (X * Y)).im := by
    unfold qgtBerry
    rw [map_sub, hτYX]
    simp [Complex.conj_im]
    ring
  have hmXX := (qgtMetric_diag_nonneg τ hpos hX).2
  have hmYY := (qgtMetric_diag_nonneg τ hpos hY).2
  have hXXp := hpos X
  have hYYp := hpos Y
  rw [hX] at hXXp
  rw [hY] at hYYp
  set a : ℝ := (τ (X * X)).re
  set b : ℝ := (τ (Y * Y)).re
  set w : ℂ := τ (X * Y)
  have ha0 : 0 ≤ a := hXXp.1
  have hb0 : 0 ≤ b := hYYp.1
  have hcore : w.re ^ 2 + w.im ^ 2 ≤ a * b := by
    by_cases ha_eq : a = 0
    · by_cases hw_eq : w.re ^ 2 + w.im ^ 2 = 0
      · nlinarith
      · have hw_pos : 0 < w.re ^ 2 + w.im ^ 2 :=
          lt_of_le_of_ne (by positivity) (Ne.symm hw_eq)
        have hb1 : 0 < b + 1 := by linarith
        set t : ℝ := (w.re ^ 2 + w.im ^ 2) / (b + 1)
        let Z : A := ((-1 : ℝ) • w) • X + (t : ℂ) • Y
        have hnonneg : 0 ≤ (τ (star Z * Z)).re := (hpos Z).1
        have hexp := complex_state_quad_expand τ hstar hX hY hXXp.2 hYYp.2 (-1) t
        have hineq : 0 ≤ 0 - 2 * t * (w.re ^ 2 + w.im ^ 2) + t ^ 2 * b := by
          rw [hexp] at hnonneg
          have h0 : (τ (X * X)).re = 0 := ha_eq
          rw [h0] at hnonneg
          linarith
        have ht_pos : 0 < t := div_pos hw_pos hb1
        have hclear : 0 ≤ -(w.re ^ 2 + w.im ^ 2) ^ 2 * (b + 2) / (b + 1) ^ 2 := by
          have hid : -2 * t * (w.re ^ 2 + w.im ^ 2) + t ^ 2 * b =
              -(w.re ^ 2 + w.im ^ 2) ^ 2 * (b + 2) / (b + 1) ^ 2 := by
            dsimp [t]
            field_simp
            ring
          linarith
        have hnum_neg : -(w.re ^ 2 + w.im ^ 2) ^ 2 * (b + 2) < 0 := by
          have hsq : 0 < (w.re ^ 2 + w.im ^ 2) ^ 2 := pow_pos hw_pos 2
          have hb2 : 0 < b + 2 := by linarith
          nlinarith
        have hdiv_neg : -(w.re ^ 2 + w.im ^ 2) ^ 2 * (b + 2) / (b + 1) ^ 2 < 0 :=
          div_neg_of_neg_of_pos hnum_neg (pow_pos hb1 2)
        linarith
    · have ha_pos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha_eq)
      let Z : A := ((-1 : ℝ) • w) • X + (a : ℂ) • Y
      have hnonneg : 0 ≤ (τ (star Z * Z)).re := (hpos Z).1
      have hexp := complex_state_quad_expand τ hstar hX hY hXXp.2 hYYp.2 (-1) a
      have hineq : 0 ≤ a * (a * b - (w.re ^ 2 + w.im ^ 2)) := by
        have h1 : 0 ≤ (-1 : ℝ) ^ 2 * (w.re ^ 2 + w.im ^ 2) * a +
            2 * (-1 : ℝ) * a * (w.re ^ 2 + w.im ^ 2) + a ^ 2 * b :=
          hexp.symm ▸ hnonneg
        linarith
      nlinarith
  rw [hmXY, hbXY, hmXX, hmYY]
  nlinarith

/-- Symplectic Berry curvature is bounded by the BKM/Fisher diagonal variance product. -/
theorem qgt_metric_dominates_berry
    (τ : A →ₗ[ℂ] ℂ)
    (hpos : ∀ z : A, 0 ≤ (τ (star z * z)).re ∧ (τ (star z * z)).im = 0)
    (hstar : ∀ z : A, τ (star z) = star (τ z))
    {X Y : A} (hX : star X = X) (hY : star Y = Y) :
    (1 / 4 : ℝ) * qgtBerry τ X Y ^ 2 ≤ qgtMetric τ X X * qgtMetric τ Y Y := by
  have h := qgt_robertson_schrodinger_uncertainty τ hpos hstar hX hY
  have hm2 : 0 ≤ qgtMetric τ X Y ^ 2 := sq_nonneg _
  linarith

end QuantumGeometricTensor

/-! ## 2. Doubled-Real Cranking Self-Adjointness & Cross-Twin Sourcing -/

section DoubledRealCranking

variable {A : Type*} [Ring A] [StarRing A]

/-- Adjoint of the doubled-real Krein matrix `Φ(a, b) = !![a, -b; b, a]`. -/
theorem doubledReal_star (a b : A) :
    star (doubledReal a b) = doubledReal (star a) (-star b) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [doubledReal, Matrix.star_apply]

/-- `Φ(a, b)` is self-adjoint iff `a` is self-adjoint (time-even) and `b` is skew-adjoint
(time-odd cranking / chiral-twin block). -/
theorem doubledReal_self_adjoint_iff (a b : A) :
    star (doubledReal a b) = doubledReal a b ↔ star a = a ∧ star b = -b := by
  rw [doubledReal_star]
  constructor
  · intro h
    have h00 := congr_fun (congr_fun h 0) 0
    have h10 := congr_fun (congr_fun h 1) 0
    simp only [doubledReal, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons] at h00 h10
    exact ⟨h00, neg_eq_iff_eq_neg.mp h10⟩
  · rintro ⟨ha, hb⟩
    rw [ha, hb, neg_neg]

/-- Cranked doubled-real Routhian `Φ(H₀, B_crank)` is Hermitian whenever `star H₀ = H₀`
and the cranking / `J_y` block satisfies `star B_crank = -B_crank`. -/
theorem doubledReal_cranking_routhian_self_adjoint {H₀ B_crank : A}
    (hH : star H₀ = H₀) (hB : star B_crank = -B_crank) :
    star (doubledReal H₀ B_crank) = doubledReal H₀ B_crank :=
  (doubledReal_self_adjoint_iff H₀ B_crank).mpr ⟨hH, hB⟩

/-- Commuting a cranked doubled-real operator `Φ(H₀, B_crank)` against a purely real
observable `Φ(A₀, 0)` injects `[B_crank, A₀]` directly into the cross-twin block. -/
theorem doubledReal_commutator_cross_twin_sourcing (H₀ B_crank A₀ : A) :
    InfoGeometry.OperatorAlgebra.SymmetryAdaptedCayleyMetriplectic.comm
        (doubledReal H₀ B_crank) (doubledReal A₀ 0) =
      doubledReal
        (InfoGeometry.OperatorAlgebra.SymmetryAdaptedCayleyMetriplectic.comm H₀ A₀)
        (InfoGeometry.OperatorAlgebra.SymmetryAdaptedCayleyMetriplectic.comm B_crank A₀) := by
  unfold InfoGeometry.OperatorAlgebra.SymmetryAdaptedCayleyMetriplectic.comm
  rw [doubledReal_mul, doubledReal_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [doubledReal] <;> abel

/-- Metriplectic adjoint-parity split on doubled-real operators `Φ(R_re, R_im)`:
conservative commutator `[Φ(R), Φ(H)]` is skew-adjoint, while Bures–Jordan dissipation
`[Φ(R), [Φ(R), Φ(S)]]` is self-adjoint. -/
theorem doubledReal_metriplectic_adjoint_split
    {R_re R_im H_re H_im S_re S_im : A}
    (hR : star R_re = R_re ∧ star R_im = -R_im)
    (hH : star H_re = H_re ∧ star H_im = -H_im)
    (hS : star S_re = S_re ∧ star S_im = -S_im) :
    star (comm (doubledReal R_re R_im) (doubledReal H_re H_im)) =
      -comm (doubledReal R_re R_im) (doubledReal H_re H_im) ∧
    star (doubleComm (doubledReal R_re R_im) (doubledReal S_re S_im)) =
      doubleComm (doubledReal R_re R_im) (doubledReal S_re S_im) := by
  have hR_sa := (doubledReal_self_adjoint_iff R_re R_im).mpr hR
  have hH_sa := (doubledReal_self_adjoint_iff H_re H_im).mpr hH
  have hS_sa := (doubledReal_self_adjoint_iff S_re S_im).mpr hS
  exact ⟨comm_skew_adjoint hR_sa hH_sa, doubleComm_self_adjoint hR_sa hS_sa⟩

end DoubledRealCranking

end InfoGeometry.OperatorAlgebra.QGTMetricBerryUncertaintyBridge
