/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Rat.Defs
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.Ring

/-!
# Nodal Kernel Scheme Point Counts and Rational Zeta Series

Formalizes Priority 7 of the quotient-preserving structure programme:
1. For the universal kernel locus `X = {(D, t) | D * t = 0}` over any finite
   integral domain `F`, `|X(F)| = 2 * |F| - 1`.
2. In `PowerSeries ℚ`, let `geomSeries q := mk (fun n => q ^ n)` so
   `(1 - C q * X) * geomSeries q = 1`.
3. Define `logZeta q := mk (fun n => if n = 0 then 0 else (2 * q^n - 1) / n)` and
   `nodalZeta q := (1 - X) * (geomSeries q) ^ 2`, corresponding to `(1 - T)/(1 - qT)^2`.
4. Prove the exact rational derivative identity for `logZeta q` and the exact
   logarithmic-derivative ODE `d/dX (nodalZeta q) = nodalZeta q * d/dX (logZeta q)`
   with `constantCoeff (nodalZeta q) = 1`.
-/

namespace InfoGeometry.Algebraic.NodalKernelZeta

/-- Points of the coordinate-axes nodal curve `{(x, y) ∈ R × R | x * y = 0}`. -/
abbrev NodalPoints (R : Type*) [Mul R] [Zero R] :=
  {p : R × R // p.1 * p.2 = 0}

/-- Point count `|X(F)| = 2 * |F| - 1` over any finite integral domain `F`. -/
theorem card_nodalPoints (F : Type*) [CommRing F] [IsDomain F] [Fintype F]
    [DecidableEq F] :
    Fintype.card (NodalPoints F) = 2 * Fintype.card F - 1 := by
  let e : NodalPoints F ≃ F ⊕ {y : F // y ≠ 0} :=
    { toFun := fun p =>
        if hy : p.1.2 = 0 then Sum.inl p.1.1 else Sum.inr ⟨p.1.2, hy⟩
      invFun := Sum.elim (fun x => ⟨(x, 0), mul_zero x⟩)
        (fun y => ⟨(0, y.1), zero_mul y.1⟩)
      left_inv := fun ⟨⟨x, y⟩, hxy⟩ => by
        by_cases hy : y = 0
        · simp only [hy, dite_true, Sum.elim_inl]
        · have hx : x = 0 := (mul_eq_zero.mp hxy).resolve_right hy
          simp only [hy, dite_false, Sum.elim_inr, hx]
      right_inv := fun s => by
        rcases s with x | ⟨y, hy⟩
        · dsimp only [Sum.elim]
          split_ifs with h0
          · rfl
          · exact absurd rfl h0
        · dsimp only [Sum.elim]
          split_ifs with h0
          · exact absurd h0 hy
          · rfl }
  let eOpt : F ≃ Option {y : F // y ≠ 0} :=
    { toFun := fun y => if hy : y = 0 then none else some ⟨y, hy⟩
      invFun := fun
        | none => 0
        | some y => y.1
      left_inv := fun y => by
        dsimp only
        split_ifs with hy
        · exact hy.symm
        · rfl
      right_inv := fun s => by
        rcases s with _ | ⟨y, hy⟩
        · dsimp only
          split_ifs with h0
          · rfl
          · exact absurd rfl h0
        · dsimp only
          split_ifs with h0
          · exact absurd h0 hy
          · rfl }
  have hcard : Fintype.card F = Fintype.card {y : F // y ≠ 0} + 1 := by
    rw [Fintype.card_congr eOpt, Fintype.card_option]
  rw [Fintype.card_congr e, Fintype.card_sum]
  omega

section ZetaSeries

open PowerSeries

/-- The geometric formal power series `∑ q^n X^n` representing `(1 - qX)⁻¹` in `ℚ⟦X⟧`. -/
noncomputable def geomSeries (q : ℚ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => q ^ n

theorem one_sub_C_mul_X_mul_geomSeries (q : ℚ) :
    (1 - PowerSeries.C q * PowerSeries.X) * geomSeries q = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, mul_assoc (PowerSeries.C q)]
  cases n with
  | zero =>
    simp only [geomSeries, PowerSeries.coeff_mk, pow_zero,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul, mul_zero, sub_zero,
      PowerSeries.coeff_one, ↓reduceIte]
  | succ n =>
    simp only [geomSeries, PowerSeries.coeff_mk,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one,
      Nat.add_one_ne_zero, ↓reduceIte]
    ring

theorem one_sub_X_mul_geomSeries_one :
    (1 - PowerSeries.X) * geomSeries 1 = 1 := by
  simpa only [map_one, one_mul] using one_sub_C_mul_X_mul_geomSeries 1

/-- The logarithmic generating series `∑_{n ≥ 1} (2 q^n - 1) / n * X^n`. -/
noncomputable def logZeta (q : ℚ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => if n = 0 then 0 else (2 * q ^ n - 1) / (n : ℚ)

/-- Rational generating function `(1 - X) / (1 - q X)^2` in `ℚ⟦X⟧`. -/
noncomputable def nodalZeta (q : ℚ) : ℚ⟦X⟧ :=
  (1 - PowerSeries.X) * geomSeries q ^ 2

theorem constantCoeff_nodalZeta (q : ℚ) :
    PowerSeries.constantCoeff (nodalZeta q) = 1 := by
  simp only [nodalZeta, geomSeries, map_mul, map_sub, map_pow,
    PowerSeries.constantCoeff_one, PowerSeries.constantCoeff_X, sub_zero,
    PowerSeries.constantCoeff_mk, pow_zero, one_pow, mul_one]

theorem derivative_logZeta_eq (q : ℚ) :
    PowerSeries.derivative (logZeta q) =
      PowerSeries.C (2 * q) * geomSeries q - geomSeries 1 := by
  ext n
  rw [PowerSeries.coeff_derivative, logZeta, PowerSeries.coeff_mk]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
  have hn : ((n : ℚ) + 1) ≠ 0 := by
    have : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    push_cast at this
    exact this
  rw [Nat.cast_succ, div_mul_cancel₀ _ hn]
  simp only [map_sub, PowerSeries.coeff_C_mul, geomSeries, PowerSeries.coeff_mk, one_pow]
  ring

/-- Clearing denominators in `d/dX (logZeta q)`:
`(d/dX logZeta q) * ((1 - X) * (1 - q X)) = (2q - 1) - q X`. -/
theorem derivative_logZeta_mul_denom (q : ℚ) :
    PowerSeries.derivative (logZeta q) *
        ((1 - PowerSeries.X) * (1 - PowerSeries.C q * PowerSeries.X)) =
      PowerSeries.C (2 * q - 1) - PowerSeries.C q * PowerSeries.X := by
  rw [derivative_logZeta_eq, sub_mul]
  calc
    PowerSeries.C (2 * q) * geomSeries q *
          ((1 - PowerSeries.X) * (1 - PowerSeries.C q * PowerSeries.X)) -
        geomSeries 1 * ((1 - PowerSeries.X) * (1 - PowerSeries.C q * PowerSeries.X))
        = PowerSeries.C (2 * q) * (1 - PowerSeries.X) *
              ((1 - PowerSeries.C q * PowerSeries.X) * geomSeries q) -
            (1 - PowerSeries.C q * PowerSeries.X) * ((1 - PowerSeries.X) * geomSeries 1) := by
              ring
    _ = PowerSeries.C (2 * q) * (1 - PowerSeries.X) * 1 -
          (1 - PowerSeries.C q * PowerSeries.X) * 1 := by
              rw [one_sub_C_mul_X_mul_geomSeries, one_sub_X_mul_geomSeries_one]
    _ = PowerSeries.C (2 * q - 1) - PowerSeries.C q * PowerSeries.X := by
          rw [map_sub, map_one, map_mul, map_ofNat]
          ring

private theorem derivative_geomSeries (q : ℚ) :
    PowerSeries.derivative (geomSeries q) = PowerSeries.C q * geomSeries q ^ 2 := by
  have h0 : PowerSeries.derivative ((1 - PowerSeries.C q * PowerSeries.X) * geomSeries q) = 0 := by
    rw [one_sub_C_mul_X_mul_geomSeries, PowerSeries.derivative_one]
  rw [Derivation.leibniz] at h0
  simp only [map_sub, PowerSeries.derivative_one, Derivation.leibniz, PowerSeries.derivative_C,
    PowerSeries.derivative_X, mul_one, zero_sub, smul_eq_mul] at h0
  have h1 : (1 - PowerSeries.C q * PowerSeries.X) * PowerSeries.derivative (geomSeries q) =
      PowerSeries.C q * geomSeries q := by
    apply eq_of_sub_eq_zero
    calc
      (1 - PowerSeries.C q * PowerSeries.X) * PowerSeries.derivative (geomSeries q) -
          PowerSeries.C q * geomSeries q
          = (1 - PowerSeries.C q * PowerSeries.X) * PowerSeries.derivative (geomSeries q) +
              geomSeries q * -(PowerSeries.C q + PowerSeries.X * 0) := by ring
      _ = 0 := h0
  calc
    PowerSeries.derivative (geomSeries q)
        = (geomSeries q * (1 - PowerSeries.C q * PowerSeries.X)) *
            PowerSeries.derivative (geomSeries q) := by
              rw [mul_comm (geomSeries q), one_sub_C_mul_X_mul_geomSeries, one_mul]
    _ = geomSeries q * ((1 - PowerSeries.C q * PowerSeries.X) *
            PowerSeries.derivative (geomSeries q)) := by rw [mul_assoc]
    _ = geomSeries q * (PowerSeries.C q * geomSeries q) := by rw [h1]
    _ = PowerSeries.C q * geomSeries q ^ 2 := by ring

/-- Exact logarithmic-derivative ODE proving `nodalZeta q = exp(logZeta q)`
algebraically in `ℚ⟦X⟧`. -/
theorem derivative_nodalZeta_eq (q : ℚ) :
    PowerSeries.derivative (nodalZeta q) =
      nodalZeta q * PowerSeries.derivative (logZeta q) := by
  dsimp only [nodalZeta]
  rw [Derivation.leibniz, derivative_logZeta_eq]
  have hd_sq : PowerSeries.derivative (geomSeries q ^ 2) =
      2 * geomSeries q * PowerSeries.derivative (geomSeries q) := by
    rw [sq, Derivation.leibniz]
    simp only [smul_eq_mul]
    ring
  rw [map_sub, PowerSeries.derivative_one, PowerSeries.derivative_X, zero_sub, hd_sq,
    derivative_geomSeries]
  simp only [smul_eq_mul]
  calc
    (1 - PowerSeries.X) * (2 * geomSeries q * (PowerSeries.C q * geomSeries q ^ 2)) +
        geomSeries q ^ 2 * (-1)
        = geomSeries q ^ 2 * (PowerSeries.C (2 * q) * (1 - PowerSeries.X) * geomSeries q - 1) := by
            rw [map_mul, map_ofNat]
            ring
    _ = geomSeries q ^ 2 * (PowerSeries.C (2 * q) * (1 - PowerSeries.X) * geomSeries q -
          (1 - PowerSeries.X) * geomSeries 1) := by
            rw [one_sub_X_mul_geomSeries_one]
    _ = (1 - PowerSeries.X) * geomSeries q ^ 2 *
          (PowerSeries.C (2 * q) * geomSeries q - geomSeries 1) := by
            ring

end ZetaSeries

end InfoGeometry.Algebraic.NodalKernelZeta
