/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.PureMath.OperatorQuasiModularDerivations

/-!
# Quasi-Modular `sl₂` Lie Triple Completion

Companion module completing the three exact `sl₂` commutator identities on
`MvPolynomial (Fin 3) K` (`[Field K] [CharZero K]`):
- `[W, D] = 2 D` (`comm_weight_ramanujan`),
- `[W, δ] = -2 δ` (`comm_weight_anomaly`),
- `[δ, D] = W` (imported from `OperatorQuasiModularDerivations`),
assembled into `sl2_quasi_modular_triple`.
-/

set_option autoImplicit false

namespace InfoGeometry.PureMath.OperatorQuasiModularSL2

open InfoGeometry.PureMath.OperatorQuasiModularDerivations

variable {K : Type*} [Field K] [CharZero K]

/-- Exact `sl₂` relation `[W, D] = 2 D` on all of `K[e₂, e₄, e₆]`. -/
theorem comm_weight_ramanujan :
    derivComm (weightDeriv (K := K)) ramanujanDeriv = (2 : K) • ramanujanDeriv := by
  apply MvPolynomial.derivation_ext
  intro i
  fin_cases i
  · change derivComm weightDeriv ramanujanDeriv (e2 (K := K)) =
      (2 : K) • ramanujanDeriv (e2 (K := K))
    rw [deriv_comm_apply, ramanujan_e2, weight_e2, weightDeriv.map_smul, ramanujanDeriv.map_smul,
      map_sub, Derivation.leibniz_pow, weight_e2, weight_e4, ramanujan_e2]
    simp only [smul_eq_mul, Algebra.smul_def, map_ofNat]
    ring
  · change derivComm weightDeriv ramanujanDeriv (e4 (K := K)) =
      (2 : K) • ramanujanDeriv (e4 (K := K))
    rw [deriv_comm_apply, ramanujan_e4, weight_e4, weightDeriv.map_smul, ramanujanDeriv.map_smul,
      map_sub, Derivation.leibniz, weight_e2, weight_e4, weight_e6, ramanujan_e4]
    simp only [smul_eq_mul, Algebra.smul_def, map_ofNat]
    ring
  · change derivComm weightDeriv ramanujanDeriv (e6 (K := K)) =
      (2 : K) • ramanujanDeriv (e6 (K := K))
    rw [deriv_comm_apply, ramanujan_e6, weight_e6, weightDeriv.map_smul, ramanujanDeriv.map_smul,
      map_sub, Derivation.leibniz, Derivation.leibniz_pow, weight_e2, weight_e4, weight_e6,
      ramanujan_e6]
    simp only [smul_eq_mul, Algebra.smul_def, map_ofNat]
    ring

/-- Exact `sl₂` relation `[W, δ] = -2 δ` on all of `K[e₂, e₄, e₆]`. -/
theorem comm_weight_anomaly :
    derivComm (weightDeriv (K := K)) anomalyDeriv = (-2 : K) • anomalyDeriv := by
  apply MvPolynomial.derivation_ext
  intro i
  fin_cases i
  · change derivComm weightDeriv anomalyDeriv (e2 (K := K)) =
      (-2 : K) • anomalyDeriv (e2 (K := K))
    rw [deriv_comm_apply, anomaly_e2, weight_e2, weightDeriv.map_smul, anomalyDeriv.map_smul,
      Derivation.map_one_eq_zero, smul_zero, zero_sub, anomaly_e2]
    simp only [Algebra.smul_def, map_neg, map_ofNat]
    ring
  · change derivComm weightDeriv anomalyDeriv (e4 (K := K)) =
      (-2 : K) • anomalyDeriv (e4 (K := K))
    rw [deriv_comm_apply, anomaly_e4, weight_e4, map_zero, anomalyDeriv.map_smul, anomaly_e4,
      smul_zero, sub_self, smul_zero]
  · change derivComm weightDeriv anomalyDeriv (e6 (K := K)) =
      (-2 : K) • anomalyDeriv (e6 (K := K))
    rw [deriv_comm_apply, anomaly_e6, weight_e6, map_zero, anomalyDeriv.map_smul, anomaly_e6,
      smul_zero, sub_self, smul_zero]

/-- Complete `sl₂` Lie triple of derivations on `K[e₂, e₄, e₆]`. -/
theorem sl2_quasi_modular_triple :
    derivComm (weightDeriv (K := K)) ramanujanDeriv = (2 : K) • ramanujanDeriv ∧
    derivComm (weightDeriv (K := K)) anomalyDeriv = (-2 : K) • anomalyDeriv ∧
    derivComm (anomalyDeriv (K := K)) ramanujanDeriv = weightDeriv :=
  ⟨comm_weight_ramanujan, comm_weight_anomaly, comm_anomaly_ramanujan⟩

#print axioms comm_weight_ramanujan
#print axioms comm_weight_anomaly
#print axioms sl2_quasi_modular_triple

end InfoGeometry.PureMath.OperatorQuasiModularSL2
