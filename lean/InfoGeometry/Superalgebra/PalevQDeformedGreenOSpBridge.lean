/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Palev q-Integers (Scalar Scope)

This file defines the symmetric scalar q-integer
`qNat q m = ∑ k < m, q^(m - 1 - 2k)` over a field and proves its value at
`q = 1`, its telescoping identity, and a root-of-unity vanishing result under
explicit hypotheses.

Palev (1996), Eq. (35), is an operator relation in the presented algebra
`U_q[osp]`, involving the Green generators `a_i⁻`, `a_i⁺` and the elements
`L_i`, `L_i⁻¹`. The scalar identity below matches the quotient numerator only
under the scalar specialization `L_i = q^m`; this file does **not** construct
the presentation or prove Eq. (35), its q-triple relations, or a finite
root-of-unity Fock quotient. The repository's existing
`PalevStoilovaGreenPreoscillator.sylvester_weyl_qComm_pow` proves power-braid
transport from an assumed central-scalar braid, and
`SylvesterWeylBraid.sylvester_weyl_braid_relation` constructs the finite
clock/shift braid. Neither supplies a Green-generator-to-CRT representation;
this file makes no such claim.
-/

open BigOperators

namespace InfoGeometry.Superalgebra.PalevQDeformedGreenOSpBridge

section QuantumSuperInteger

variable {F : Type*} [Field F]

/-- Quantum integer `[m]_q = ∑_{k < m} q^(m - 1 - 2k)`. -/
def qNat (q : F) (m : ℕ) : F :=
  ∑ k ∈ Finset.range m, q ^ ((m : ℤ) - 1 - 2 * (k : ℤ))

/-- Substitution at `q = 1`; this is not by itself an analytic limit theorem
for an operator relation. -/
theorem qNat_one (m : ℕ) : qNat (1 : F) m = (m : F) := by
  unfold qNat
  simp [_root_.one_zpow]

/-- Scalar q-integer numerator identity corresponding to the quotient in
Palev (1996), Eq. (35). This theorem does not state the Green-generator
relation. -/
theorem qDiff_mul_qNat (q : F) (hq : q ≠ 0) (m : ℕ) :
    (q - q⁻¹) * qNat q m = q ^ (m : ℤ) - q ^ (-(m : ℤ)) := by
  induction m with
  | zero =>
      simp [qNat]
  | succ n ih =>
      have hsplit : qNat q (n + 1) = q * qNat q n + q ^ (-(n : ℤ)) := by
        unfold qNat
        rw [Finset.sum_range_succ]
        have hlast : ((n + 1 : ℕ) : ℤ) - 1 - 2 * (n : ℤ) = -(n : ℤ) := by omega
        rw [hlast, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        have hexp : ((n + 1 : ℕ) : ℤ) - 1 - 2 * (k : ℤ) = 1 + ((n : ℤ) - 1 - 2 * (k : ℤ)) := by
          omega
        rw [hexp, zpow_add₀ hq, zpow_one]
      have h1 : q * q ^ (n : ℤ) = q ^ ((n + 1 : ℕ) : ℤ) := by
        have hn1 : ((n + 1 : ℕ) : ℤ) = 1 + (n : ℤ) := by omega
        rw [hn1, zpow_add₀ hq, zpow_one]
      have h2 : q⁻¹ * q ^ (-(n : ℤ)) = q ^ (-((n + 1 : ℕ) : ℤ)) := by
        have hn1 : -((n + 1 : ℕ) : ℤ) = -(n : ℤ) + (-1 : ℤ) := by omega
        rw [hn1, zpow_add₀ hq, _root_.zpow_neg_one, mul_comm]
      calc
        (q - q⁻¹) * qNat q (n + 1)
            = (q - q⁻¹) * (q * qNat q n + q ^ (-(n : ℤ))) := by rw [hsplit]
        _ = q * ((q - q⁻¹) * qNat q n) + (q * q ^ (-(n : ℤ)) - q⁻¹ * q ^ (-(n : ℤ))) := by
              rw [mul_add, mul_left_comm (q - q⁻¹) q (qNat q n), sub_mul q q⁻¹ (q ^ (-(n : ℤ)))]
        _ = q * (q ^ (n : ℤ) - q ^ (-(n : ℤ))) +
              (q * q ^ (-(n : ℤ)) - q⁻¹ * q ^ (-(n : ℤ))) := by rw [ih]
        _ = q * q ^ (n : ℤ) - q⁻¹ * q ^ (-(n : ℤ)) := by
              rw [mul_sub]; abel
        _ = q ^ ((n + 1 : ℕ) : ℤ) - q ^ (-((n + 1 : ℕ) : ℤ)) := by rw [h1, h2]

/-- Scalar q-integer vanishing: if `q ^ (2 * k) = 1` and the denominator
`q - q⁻¹` is nonzero, then `[k]_q = 0`. This is not a Fock-space truncation
or quotient theorem. -/
theorem qNat_root_of_unity_zero (q : F) (hq : q ≠ 0) (hq2 : q - q⁻¹ ≠ 0) (k : ℕ)
    (hroot : q ^ (2 * k) = 1) :
    qNat q k = 0 := by
  have hk : q ^ (k : ℤ) - q ^ (-(k : ℤ)) = 0 := by
    have hpow : q ^ (k : ℤ) * q ^ (k : ℤ) = 1 := by
      rw [← zpow_add₀ hq]
      have h2k : (k : ℤ) + (k : ℤ) = ((2 * k : ℕ) : ℤ) := by omega
      rw [h2k, zpow_natCast, hroot]
    have hinv : q ^ (-(k : ℤ)) = q ^ (k : ℤ) := by
      calc q ^ (-(k : ℤ)) = q ^ (-(k : ℤ)) * 1 := (mul_one _).symm
        _ = q ^ (-(k : ℤ)) * (q ^ (k : ℤ) * q ^ (k : ℤ)) := by rw [hpow]
        _ = (q ^ (-(k : ℤ)) * q ^ (k : ℤ)) * q ^ (k : ℤ) := by rw [mul_assoc]
        _ = 1 * q ^ (k : ℤ) := by rw [← zpow_add₀ hq, neg_add_cancel, zpow_zero]
        _ = q ^ (k : ℤ) := one_mul _
    rw [hinv, sub_self]
  have hmul : (q - q⁻¹) * qNat q k = 0 := by
    rw [qDiff_mul_qNat q hq k, hk]
  exact (mul_eq_zero.mp hmul).resolve_left hq2

end QuantumSuperInteger

end InfoGeometry.Superalgebra.PalevQDeformedGreenOSpBridge
