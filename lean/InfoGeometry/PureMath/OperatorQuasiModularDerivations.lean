/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import InfoGeometry.Noncommutative.HochschildBarAndCyclicAlgebra

/-!
# Quasi-Modular `sl₂` Derivations, Square-Zero Tangents, and Twisted Hochschild Cohomology

Pure algebraic formalization of the following operator-derivation identities:
1. On `MvPolynomial (Fin 3) K`, the Ramanujan, Euler-weight, and anomaly
   derivations form an exact `sl₂` triple `[W,D]=2D`, `[W,δ]=-2δ`, `[δ,D]=W`;
   the Serre expression is annihilated by `δ` under explicit weight and depth
   hypotheses.
2. Over a field, the Möbius derivative and weight-`k + 2` anomaly are
   calculated in Mathlib's native trivial square-zero extension, with the
   modular relation supplied as an explicit coefficient identity.
3. Without assuming `Z * N = N * Z`, the first-order perturbation of `(c Z + d)⁻¹`
   under `N * U * N = 0` yields the map `X ↦ U * c * [N, X] * U`. When its
   left and right coefficients are units, this is a Hochschild 1-cocycle for
   the explicitly defined conjugated bimodule actions; no ordinary-bimodule
   cocycle claim is made.
-/

set_option autoImplicit false

namespace InfoGeometry.PureMath.OperatorQuasiModularDerivations

section QuasiModularSL2

variable {K : Type*} [Field K]

/-- Polynomial ring `K[e₂, e₄, e₆]` realized as `MvPolynomial (Fin 3) K`. -/
abbrev QuasiModPoly (K : Type*) [CommSemiring K] := MvPolynomial (Fin 3) K

/-- First generator `e₂ = X 0`. -/
noncomputable def e2 : QuasiModPoly K := MvPolynomial.X 0

/-- Second generator `e₄ = X 1`. -/
noncomputable def e4 : QuasiModPoly K := MvPolynomial.X 1

/-- Third generator `e₆ = X 2`. -/
noncomputable def e6 : QuasiModPoly K := MvPolynomial.X 2

/-- Ramanujan derivation `D` on `K[e₂, e₄, e₆]`:
    `D e₂ = (e₂² - e₄)/12`, `D e₄ = (e₂ e₄ - e₆)/3`, `D e₆ = (e₂ e₆ - e₄²)/2`. -/
noncomputable def ramanujanDeriv : Derivation K (QuasiModPoly K) (QuasiModPoly K) :=
  ((12 : K)⁻¹ • ((e2 : QuasiModPoly K) ^ 2 - e4)) • MvPolynomial.pderiv 0 +
  ((3 : K)⁻¹ • ((e2 : QuasiModPoly K) * e4 - e6)) • MvPolynomial.pderiv 1 +
  ((2 : K)⁻¹ • ((e2 : QuasiModPoly K) * e6 - e4 ^ 2)) • MvPolynomial.pderiv 2

/-- Euler weight derivation `W` on `K[e₂, e₄, e₆]`:
    `W e₂ = 2 e₂`, `W e₄ = 4 e₄`, `W e₆ = 6 e₆`. -/
noncomputable def weightDeriv : Derivation K (QuasiModPoly K) (QuasiModPoly K) :=
  (2 : K) • ((e2 : QuasiModPoly K) • MvPolynomial.pderiv 0) +
  (4 : K) • ((e4 : QuasiModPoly K) • MvPolynomial.pderiv 1) +
  (6 : K) • ((e6 : QuasiModPoly K) • MvPolynomial.pderiv 2)

/-- Depth-lowering anomaly derivation `δ = 12 ∂/∂e₂` on `K[e₂, e₄, e₆]`. -/
noncomputable def anomalyDeriv : Derivation K (QuasiModPoly K) (QuasiModPoly K) :=
  (12 : K) • MvPolynomial.pderiv 0

/-- The native Lie bracket on derivations, defined by their composition commutator. -/
def derivComm {A : Type*} [CommRing A] [Algebra K A]
    (d₁ d₂ : Derivation K A A) : Derivation K A A := ⁅d₁, d₂⁆

@[simp]
lemma deriv_comm_apply {A : Type*} [CommRing A] [Algebra K A]
    (d₁ d₂ : Derivation K A A) (f : A) :
    derivComm d₁ d₂ f = d₁ (d₂ f) - d₂ (d₁ f) := rfl

lemma ramanujan_e2 :
    ramanujanDeriv (e2 (K := K)) = (12 : K)⁻¹ • (e2 ^ 2 - e4) := by
  simp [ramanujanDeriv, e2, e4, e6, MvPolynomial.pderiv_X]

lemma ramanujan_e4 :
    ramanujanDeriv (e4 (K := K)) = (3 : K)⁻¹ • (e2 * e4 - e6) := by
  simp [ramanujanDeriv, e2, e4, e6, MvPolynomial.pderiv_X]

lemma ramanujan_e6 :
    ramanujanDeriv (e6 (K := K)) = (2 : K)⁻¹ • (e2 * e6 - e4 ^ 2) := by
  simp [ramanujanDeriv, e2, e4, e6, MvPolynomial.pderiv_X]

lemma weight_e2 : weightDeriv (e2 (K := K)) = (2 : K) • e2 := by
  simp [weightDeriv, e2, e4, e6, MvPolynomial.pderiv_X]

lemma weight_e4 : weightDeriv (e4 (K := K)) = (4 : K) • e4 := by
  simp [weightDeriv, e2, e4, e6, MvPolynomial.pderiv_X]

lemma weight_e6 : weightDeriv (e6 (K := K)) = (6 : K) • e6 := by
  simp [weightDeriv, e2, e4, e6, MvPolynomial.pderiv_X]

lemma anomaly_e2 : anomalyDeriv (e2 (K := K)) = (12 : K) • (1 : QuasiModPoly K) := by
  simp [anomalyDeriv, e2, MvPolynomial.pderiv_X]

lemma anomaly_e4 : anomalyDeriv (e4 (K := K)) = 0 := by
  simp [anomalyDeriv, e4, MvPolynomial.pderiv_X]

lemma anomaly_e6 : anomalyDeriv (e6 (K := K)) = 0 := by
  simp [anomalyDeriv, e6, MvPolynomial.pderiv_X]

/-- The Euler derivation raises the Ramanujan derivation's weight by two. -/
theorem comm_weight_ramanujan :
    derivComm (weightDeriv (K := K)) ramanujanDeriv = (2 : K) • ramanujanDeriv := by
  apply MvPolynomial.derivation_ext
  intro i
  fin_cases i
  · change derivComm weightDeriv ramanujanDeriv (e2 (K := K)) =
      (2 : K) • ramanujanDeriv (e2 (K := K))
    rw [deriv_comm_apply, ramanujan_e2, weight_e2, weightDeriv.map_smul,
      ramanujanDeriv.map_smul, map_sub, Derivation.leibniz_pow, weight_e2, weight_e4,
      ramanujan_e2]
    simp only [Algebra.smul_def, map_ofNat, Algebra.algebraMap_self_apply]
    ring
  · change derivComm weightDeriv ramanujanDeriv (e4 (K := K)) =
      (2 : K) • ramanujanDeriv (e4 (K := K))
    rw [deriv_comm_apply, ramanujan_e4, weight_e4, weightDeriv.map_smul,
      ramanujanDeriv.map_smul, map_sub, Derivation.leibniz, weight_e2, weight_e4,
      weight_e6, ramanujan_e4]
    simp only [Algebra.smul_def, map_ofNat, Algebra.algebraMap_self_apply]
    ring
  · change derivComm weightDeriv ramanujanDeriv (e6 (K := K)) =
      (2 : K) • ramanujanDeriv (e6 (K := K))
    rw [deriv_comm_apply, ramanujan_e6, weight_e6, weightDeriv.map_smul,
      ramanujanDeriv.map_smul, map_sub, Derivation.leibniz, Derivation.leibniz_pow,
      weight_e2, weight_e4, weight_e6, ramanujan_e6]
    simp only [Algebra.smul_def, map_ofNat, Algebra.algebraMap_self_apply]
    ring

/-- The Euler derivation lowers the anomaly derivation's weight by two. -/
theorem comm_weight_anomaly [CharZero K] :
    derivComm (weightDeriv (K := K)) anomalyDeriv = (-2 : K) • anomalyDeriv := by
  apply MvPolynomial.derivation_ext
  intro i
  fin_cases i
  · change derivComm weightDeriv anomalyDeriv (e2 (K := K)) =
      (-2 : K) • anomalyDeriv (e2 (K := K))
    rw [deriv_comm_apply, anomaly_e2, weight_e2, weightDeriv.map_smul,
      anomalyDeriv.map_smul, Derivation.map_one_eq_zero, anomaly_e2]
    simp [Algebra.smul_def]
  · change derivComm weightDeriv anomalyDeriv (e4 (K := K)) =
      (-2 : K) • anomalyDeriv (e4 (K := K))
    rw [deriv_comm_apply, anomaly_e4, weight_e4, map_zero, anomalyDeriv.map_smul,
      anomaly_e4]
    simp
  · change derivComm weightDeriv anomalyDeriv (e6 (K := K)) =
      (-2 : K) • anomalyDeriv (e6 (K := K))
    rw [deriv_comm_apply, anomaly_e6, weight_e6, map_zero, anomalyDeriv.map_smul,
      anomaly_e6]
    simp

/-- Exact `sl₂` relation `[δ, D] = W` on all of `K[e₂, e₄, e₆]`. -/
theorem comm_anomaly_ramanujan [CharZero K] :
    derivComm (anomalyDeriv (K := K)) ramanujanDeriv = weightDeriv := by
  have h12 : algebraMap K (QuasiModPoly K) (12 : K)⁻¹ * algebraMap K (QuasiModPoly K) 12 = 1 := by
    rw [← map_mul, show (12 : K)⁻¹ * 12 = 1 by norm_num, map_one]
  have h3 : algebraMap K (QuasiModPoly K) (3 : K)⁻¹ * algebraMap K (QuasiModPoly K) 12 = 4 := by
    rw [← map_mul, show (3 : K)⁻¹ * 12 = 4 by norm_num, map_ofNat]
  have h2 : algebraMap K (QuasiModPoly K) (2 : K)⁻¹ * algebraMap K (QuasiModPoly K) 12 = 6 := by
    rw [← map_mul, show (2 : K)⁻¹ * 12 = 6 by norm_num, map_ofNat]
  apply MvPolynomial.derivation_ext
  intro i
  fin_cases i
  · change derivComm anomalyDeriv ramanujanDeriv (e2 (K := K)) =
      weightDeriv (e2 (K := K))
    rw [deriv_comm_apply, ramanujan_e2, anomaly_e2, weight_e2, anomalyDeriv.map_smul,
      ramanujanDeriv.map_smul, map_sub, Derivation.leibniz_pow, anomaly_e2, anomaly_e4,
      Derivation.map_one_eq_zero]
    simp only [smul_eq_mul, pow_one, Nat.succ_sub_one, mul_zero, sub_zero,
      Algebra.smul_def, map_ofNat]
    calc
      algebraMap K (QuasiModPoly K) (12 : K)⁻¹ *
          (2 * (e2 (K := K) * (algebraMap K (QuasiModPoly K) 12 * 1)))
          = 2 * (algebraMap K (QuasiModPoly K) (12 : K)⁻¹ * algebraMap K (QuasiModPoly K) 12) *
              e2 := by ring
      _ = 2 * e2 := by rw [h12]; ring
  · change derivComm anomalyDeriv ramanujanDeriv (e4 (K := K)) =
      weightDeriv (e4 (K := K))
    rw [deriv_comm_apply, ramanujan_e4, anomaly_e4, weight_e4, anomalyDeriv.map_smul,
      map_zero, map_sub, Derivation.leibniz, anomaly_e2, anomaly_e4, anomaly_e6]
    simp only [smul_eq_mul, mul_zero, zero_add, sub_zero, Algebra.smul_def, map_ofNat]
    calc
      algebraMap K (QuasiModPoly K) (3 : K)⁻¹ *
          (e4 (K := K) * (algebraMap K (QuasiModPoly K) 12 * 1))
          = (algebraMap K (QuasiModPoly K) (3 : K)⁻¹ * algebraMap K (QuasiModPoly K) 12) * e4 := by
              ring
      _ = 4 * e4 := by rw [h3]
  · change derivComm anomalyDeriv ramanujanDeriv (e6 (K := K)) =
      weightDeriv (e6 (K := K))
    rw [deriv_comm_apply, ramanujan_e6, anomaly_e6, weight_e6, anomalyDeriv.map_smul,
      map_zero, map_sub, Derivation.leibniz, Derivation.leibniz_pow, anomaly_e2, anomaly_e4,
      anomaly_e6]
    simp only [smul_eq_mul, mul_zero, zero_add, sub_zero, Algebra.smul_def,
      map_ofNat]
    calc
      algebraMap K (QuasiModPoly K) (2 : K)⁻¹ *
          (e6 (K := K) * (algebraMap K (QuasiModPoly K) 12 * 1))
          = (algebraMap K (QuasiModPoly K) (2 : K)⁻¹ * algebraMap K (QuasiModPoly K) 12) * e6 := by
              ring
      _ = 6 * e6 := by rw [h2]

/-- Complete `sl₂` Lie triple of derivations on `K[e₂, e₄, e₆]`. -/
theorem sl2_quasi_modular_triple [CharZero K] :
    derivComm (weightDeriv (K := K)) ramanujanDeriv = (2 : K) • ramanujanDeriv ∧
    derivComm (weightDeriv (K := K)) anomalyDeriv = (-2 : K) • anomalyDeriv ∧
    derivComm (anomalyDeriv (K := K)) ramanujanDeriv = weightDeriv :=
  ⟨comm_weight_ramanujan, comm_weight_anomaly, comm_anomaly_ramanujan⟩

/-- The Ramanujan raising relation represented in the associative endomorphism
ring of the polynomial algebra. The Lie bracket here is the commutator in
`Module.End K (QuasiModPoly K)`, so this is an operator-algebra identity, not
only an equality in the derivation type. -/
theorem end_comm_weight_ramanujan :
    ⁅(↑(weightDeriv (K := K)) : Module.End K (QuasiModPoly K)),
      (↑(ramanujanDeriv (K := K)) : Module.End K (QuasiModPoly K))⁆ =
        (2 : K) • (↑(ramanujanDeriv (K := K)) : Module.End K (QuasiModPoly K)) := by
  change ((⁅(weightDeriv (K := K)), (ramanujanDeriv (K := K))⁆ :
    Derivation K (QuasiModPoly K) (QuasiModPoly K)) : Module.End K (QuasiModPoly K)) = _
  exact congrArg (fun d : Derivation K (QuasiModPoly K) (QuasiModPoly K) =>
    (↑d : Module.End K (QuasiModPoly K))) (comm_weight_ramanujan (K := K))

/-- The Ramanujan lowering relation represented in the associative
endomorphism ring of the polynomial algebra. -/
theorem end_comm_weight_anomaly [CharZero K] :
    ⁅(↑(weightDeriv (K := K)) : Module.End K (QuasiModPoly K)),
      (↑(anomalyDeriv (K := K)) : Module.End K (QuasiModPoly K))⁆ =
        (-2 : K) • (↑(anomalyDeriv (K := K)) : Module.End K (QuasiModPoly K)) := by
  change ((⁅(weightDeriv (K := K)), (anomalyDeriv (K := K))⁆ :
    Derivation K (QuasiModPoly K) (QuasiModPoly K)) : Module.End K (QuasiModPoly K)) = _
  exact congrArg (fun d : Derivation K (QuasiModPoly K) (QuasiModPoly K) =>
    (↑d : Module.End K (QuasiModPoly K))) (comm_weight_anomaly (K := K))

/-- The anomaly/Ramanujan commutator is the weight operator inside the
associative endomorphism ring of the polynomial algebra. -/
theorem end_comm_anomaly_ramanujan [CharZero K] :
    ⁅(↑(anomalyDeriv (K := K)) : Module.End K (QuasiModPoly K)),
      (↑(ramanujanDeriv (K := K)) : Module.End K (QuasiModPoly K))⁆ =
        (↑(weightDeriv (K := K)) : Module.End K (QuasiModPoly K)) := by
  change ((⁅(anomalyDeriv (K := K)), (ramanujanDeriv (K := K))⁆ :
    Derivation K (QuasiModPoly K) (QuasiModPoly K)) : Module.End K (QuasiModPoly K)) = _
  exact congrArg (fun d : Derivation K (QuasiModPoly K) (QuasiModPoly K) =>
    (↑d : Module.End K (QuasiModPoly K))) (comm_anomaly_ramanujan (K := K))

/-- Serre covariant derivative `ϑ_k f = D f - (k / 12) • (e₂ * f)`. -/
noncomputable def serreDeriv (k : K) (f : QuasiModPoly K) : QuasiModPoly K :=
  ramanujanDeriv f - (k / 12 : K) • (e2 * f)

/-- `serreDeriv k` preserves `ker(anomalyDeriv)` on weight-`k` elements. -/
theorem anomaly_serre_deriv_eq_zero [CharZero K] (k : K) (f : QuasiModPoly K)
    (hw : weightDeriv f = k • f) (ha : anomalyDeriv f = 0) :
    anomalyDeriv (serreDeriv k f) = 0 := by
  have hcomm : anomalyDeriv (ramanujanDeriv f) - ramanujanDeriv (anomalyDeriv f) =
      weightDeriv f := by
    have h := congrArg (fun d : Derivation K (QuasiModPoly K) (QuasiModPoly K) => d f)
      (comm_anomaly_ramanujan (K := K))
    simpa only [deriv_comm_apply] using h
  have hDr : anomalyDeriv (ramanujanDeriv f) = k • f := by
    rw [ha, map_zero, sub_zero, hw] at hcomm
    exact hcomm
  unfold serreDeriv
  rw [map_sub, hDr, anomalyDeriv.map_smul, Derivation.leibniz, anomaly_e2, ha]
  simp only [smul_eq_mul, mul_zero, zero_add, Algebra.smul_def]
  have hk12 : algebraMap K (QuasiModPoly K) (k / 12) * algebraMap K (QuasiModPoly K) 12 =
      algebraMap K (QuasiModPoly K) k := by
    rw [← map_mul, div_mul_cancel₀ _ (by norm_num)]
  calc
    algebraMap K (QuasiModPoly K) k * f -
        algebraMap K (QuasiModPoly K) (k / 12) * (f * (algebraMap K (QuasiModPoly K) 12 * 1))
        = (algebraMap K (QuasiModPoly K) k -
            algebraMap K (QuasiModPoly K) (k / 12) * algebraMap K (QuasiModPoly K) 12) *
            f := by
          ring
    _ = 0 := by rw [hk12, sub_self, zero_mul]

/-- The Serre-corrected derivation raises Euler weight by two.  This is the
weight part of covariance: if `f` is homogeneous of weight `k`, then
`D f - (k / 12) e₂ f` is homogeneous of weight `k + 2`.  The proof uses the
proved commutator `[W,D] = 2D` and the derivation rule for multiplication. -/
theorem weight_serre_deriv (k : K) (f : QuasiModPoly K)
    (hw : weightDeriv f = k • f) :
    weightDeriv (serreDeriv k f) = (k + 2) • serreDeriv k f := by
  have hcomm := congrArg
    (fun d : Derivation K (QuasiModPoly K) (QuasiModPoly K) => d f)
    (comm_weight_ramanujan (K := K))
  have hscaled : ((2 : K) • ramanujanDeriv) f =
      (2 : K) • ramanujanDeriv f := rfl
  have hWD : weightDeriv (ramanujanDeriv f) - ramanujanDeriv (weightDeriv f) =
      (2 : K) • ramanujanDeriv f := by
    simpa only [deriv_comm_apply, hscaled] using hcomm
  have hD : weightDeriv (ramanujanDeriv f) = (k + 2) • ramanujanDeriv f := by
    have h' : weightDeriv (ramanujanDeriv f) - k • ramanujanDeriv f =
        (2 : K) • ramanujanDeriv f := by
      rw [hw, ramanujanDeriv.map_smul] at hWD
      exact hWD
    calc
      weightDeriv (ramanujanDeriv f) =
          (weightDeriv (ramanujanDeriv f) - k • ramanujanDeriv f) +
            k • ramanujanDeriv f := (sub_add_cancel _ _).symm
      _ = (2 : K) • ramanujanDeriv f + k • ramanujanDeriv f := by rw [h']
      _ = (k + 2) • ramanujanDeriv f := by
        rw [← add_smul]
        congr 1
        ring
  have hE2f : weightDeriv (e2 (K := K) * f) =
      (k + 2) • (e2 (K := K) * f) := by
    rw [weightDeriv.leibniz, weight_e2, hw]
    simp only [Algebra.smul_def]
    simp only [Algebra.algebraMap_self_apply]
    simp only [map_add, map_ofNat]
    ring
  unfold serreDeriv
  rw [map_sub, hD, weightDeriv.map_smul, hE2f]
  simp only [Algebra.smul_def]
  ring

end QuasiModularSL2

section InversePerturbation

variable {R : Type*} [Ring R]

/-- Exact one-step resolvent expansion in an associative ring. For `A⁻¹ = U`
and a right inverse `V` of `A + K`, the first-order truncation has the
displayed quadratic remainder; no commutation assumption is used. -/
theorem inverse_perturbation_remainder {A K U V : R}
    (hUA : U * A = 1) (hAV : (A + K) * V = 1) :
    V = U - U * K * U + U * K * U * K * V := by
  have hfirst : V = U - U * K * V := by
    calc
      V = (U * A) * V := by rw [hUA]; simp
      _ = U * (A * V) := by rw [mul_assoc]
      _ = U * ((A + K) * V) - U * K * V := by noncomm_ring
      _ = U - U * K * V := by rw [hAV]; noncomm_ring
  have hsub : U * K * V = U * K * U - U * K * U * K * V := by
    calc
      U * K * V = U * K * (U - U * K * V) := congrArg (fun x => U * K * x) hfirst
      _ = U * K * U - U * K * U * K * V := by noncomm_ring
  calc
    V = U - U * K * V := hfirst
    _ = U - (U * K * U - U * K * U * K * V) := by rw [hsub]
    _ = U - U * K * U + U * K * U * K * V := by noncomm_ring

/-- The familiar first-order inverse truncation is exact when its quadratic
remainder vanishes. A square-zero perturbation alone does not supply this
condition unless it also interacts suitably with the unperturbed inverse. -/
theorem inverse_perturbation_truncated {A K U V : R}
    (hUA : U * A = 1) (hAV : (A + K) * V = 1)
    (hrem : U * K * U * K = 0) :
    V = U - U * K * U := by
  rw [inverse_perturbation_remainder hUA hAV, hrem, zero_mul, add_zero]

/-- A square-zero perturbation does not by itself make the first-order
resolvent truncation exact. This explicit witness in `M₂(ℚ)` has inverse data,
`K² = 0`, and a nonzero quadratic resolvent remainder. -/
theorem square_zero_not_enough_for_inverse_truncation :
    ∃ A K U V : Matrix (Fin 2) (Fin 2) ℚ,
      U * A = 1 ∧ A * U = 1 ∧ (A + K) * V = 1 ∧
        V * (A + K) = 1 ∧ K * K = 0 ∧ V ≠ U - U * K * U := by
  let A : Matrix (Fin 2) (Fin 2) ℚ :=
    Matrix.of fun i j => if i = 0 ∧ j = 0 then 1 else
      if i = 1 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then 1 else 0
  let K : Matrix (Fin 2) (Fin 2) ℚ :=
    Matrix.of fun i j => if i = 0 ∧ j = 1 then 2 else 0
  let U : Matrix (Fin 2) (Fin 2) ℚ :=
    Matrix.of fun i j => if i = 0 ∧ j = 0 then 1 else
      if i = 1 ∧ j = 0 then -1 else if i = 1 ∧ j = 1 then 1 else 0
  let V : Matrix (Fin 2) (Fin 2) ℚ :=
    Matrix.of fun i j => if i = 0 ∧ j = 0 then -1 else
      if i = 0 ∧ j = 1 then 2 else if i = 1 ∧ j = 0 then 1 else
      if i = 1 ∧ j = 1 then -1 else 0
  refine ⟨A, K, U, V, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, U, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, U, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, K, V, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, K, V, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [K, Matrix.mul_apply]
  · intro h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ => M 0 1) h
    norm_num [A, K, U, V, Matrix.sub_apply, Matrix.mul_apply,
      Fin.sum_univ_two] at h01

/-- Iterated general-order noncommutative Duhamel resolvent expansion over `[Ring R]`.
For any `A, K, U, V : R` with `U * A = 1` and `(A + K) * V = 1`, expanding `V` to order `m`
leaves the exact `m`-th order remainder `(-1)^m • ((U * K)^m * V)`. -/
theorem inverse_perturbation_iterated {A K U V : R}
    (hUA : U * A = 1) (hAV : (A + K) * V = 1) :
    ∀ m : ℕ,
      V = (∑ j ∈ Finset.range m, (-1 : ℤ) ^ j • ((U * K) ^ j * U)) +
        (-1 : ℤ) ^ m • ((U * K) ^ m * V)
  | 0 => by simp
  | m + 1 => by
      have ih := inverse_perturbation_iterated hUA hAV m
      have hstep : V = U - U * K * V := by
        calc
          V = (U * A) * V := by rw [hUA, one_mul]
          _ = U * ((A + K) * V) - U * K * V := by noncomm_ring
          _ = U - U * K * V := by rw [hAV, mul_one]
      have hrem :
          (-1 : ℤ) ^ m • ((U * K) ^ m * V) =
            (-1 : ℤ) ^ m • ((U * K) ^ m * U) +
              (-1 : ℤ) ^ (m + 1) • ((U * K) ^ (m + 1) * V) := by
        calc
          (-1 : ℤ) ^ m • ((U * K) ^ m * V)
              = (-1 : ℤ) ^ m • ((U * K) ^ m * (U - U * K * V)) := by
                  conv_lhs => rw [hstep]
          _ = (-1 : ℤ) ^ m • ((U * K) ^ m * U - (U * K) ^ m * (U * K * V)) := by
                rw [mul_sub]
          _ = (-1 : ℤ) ^ m • ((U * K) ^ m * U) -
                (-1 : ℤ) ^ m • ((U * K) ^ m * (U * K * V)) := by
                rw [smul_sub]
          _ = (-1 : ℤ) ^ m • ((U * K) ^ m * U) +
                (-1 : ℤ) ^ (m + 1) • ((U * K) ^ (m + 1) * V) := by
                rw [pow_succ (-1 : ℤ) m, mul_smul, pow_succ (U * K) m]
                simp [sub_eq_add_neg, mul_assoc]
      rw [Finset.sum_range_succ, add_assoc, ← hrem]
      exact ih

/-- Non-commutativity witness on `Matrix (Fin 2) (Fin 2) ℚ`. -/
theorem mat2_rat_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℚ, A * B ≠ B * A := by
  refine ⟨Matrix.of fun i j => if i = 0 ∧ j = 0 then 1 else 0,
          Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0, ?_⟩
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ => M 0 1) h
  simp [Matrix.mul_apply] at h01

end InversePerturbation

section GeneralRingDrazinMobius

variable {R : Type*} [Ring R]

/-- A two-sided inverse of an element commutes with every element commuting
with the element being inverted. -/
theorem inverse_commutes_of_commutes {A B U : R}
    (hUA : U * A = 1) (hAU : A * U = 1) (hAB : A * B = B * A) :
    U * B = B * U := by
  calc
    U * B = U * B * (A * U) := by rw [hAU]; noncomm_ring
    _ = U * (B * A) * U := by noncomm_ring
    _ = U * (A * B) * U := by rw [hAB]
    _ = (U * A) * B * U := by noncomm_ring
    _ = B * U := by rw [hUA]; noncomm_ring

private lemma comm_denom_c {c d Z : R} (hcZ : Commute c Z) (hcd : Commute c d) :
    (c * Z + d) * c = c * (c * Z + d) := by
  calc
    (c * Z + d) * c = c * (Z * c) + d * c := by noncomm_ring
    _ = c * (c * Z) + c * d := by rw [hcZ.symm.eq, hcd.symm.eq]
    _ = c * (c * Z + d) := by noncomm_ring

private lemma comm_denom_n {c d Z N : R}
    (hZN : Commute Z N) (hcN : Commute c N) (hdN : Commute d N) :
    (c * Z + d) * N = N * (c * Z + d) := by
  calc
    (c * Z + d) * N = c * (Z * N) + d * N := by noncomm_ring
    _ = (c * N) * Z + N * d := by rw [hZN.eq, hdN.eq]; noncomm_ring
    _ = N * (c * Z + d) := by rw [hcN.eq]; noncomm_ring

/-- Left exact Möbius inverse along a commuting square-zero direction over a general ring. -/
theorem drazin_mobius_inv_left {c d Z N U : R}
    (hN : N ^ 2 = 0) (hZN : Commute Z N) (hcZ : Commute c Z)
    (hcN : Commute c N) (hcd : Commute c d) (hdN : Commute d N)
    (hUL : U * (c * Z + d) = 1) (hUR : (c * Z + d) * U = 1) :
    (U - c * U ^ 2 * N) * (c * (Z + N) + d) = 1 := by
  have hUc : U * c = c * U :=
    inverse_commutes_of_commutes hUL hUR (comm_denom_c hcZ hcd)
  have hUN : U * N = N * U :=
    inverse_commutes_of_commutes hUL hUR (comm_denom_n hZN hcN hdN)
  have hAN : (c * Z + d) * N = N * (c * Z + d) := comm_denom_n hZN hcN hdN
  have hU2cN : c * U ^ 2 * N * (c * Z + d) = c * U * N := by
    calc
      c * U ^ 2 * N * (c * Z + d)
          = c * U ^ 2 * (N * (c * Z + d)) := by noncomm_ring
      _ = c * U ^ 2 * ((c * Z + d) * N) := by rw [← hAN]
      _ = c * U * (U * (c * Z + d)) * N := by rw [sq]; noncomm_ring
      _ = c * U * N := by rw [hUL, mul_one]
  have hUcN : U * (c * N) = c * U * N := by
    calc
      U * (c * N) = (U * c) * N := by rw [← mul_assoc]
      _ = c * U * N := by rw [hUc]
  have hquad : c * U ^ 2 * N * (c * N) = 0 := by
    have hN2 : N * N = 0 := by simpa [sq] using hN
    calc
      c * U ^ 2 * N * (c * N) = c * U ^ 2 * (N * c) * N := by noncomm_ring
      _ = c * U ^ 2 * (c * N) * N := by rw [hcN.symm.eq]
      _ = c * U ^ 2 * c * (N * N) := by noncomm_ring
      _ = 0 := by rw [hN2, mul_zero]
  calc
    (U - c * U ^ 2 * N) * (c * (Z + N) + d)
        = (U - c * U ^ 2 * N) * ((c * Z + d) + c * N) := by noncomm_ring
    _ = U * (c * Z + d) + U * (c * N) - c * U ^ 2 * N * (c * Z + d) -
          c * U ^ 2 * N * (c * N) := by noncomm_ring
    _ = 1 + c * U * N - c * U * N - 0 := by rw [hUL, hUcN, hU2cN, hquad]
    _ = 1 := by noncomm_ring

/-- Right exact Möbius inverse along a commuting square-zero direction over a general ring. -/
theorem drazin_mobius_inv_right {c d Z N U : R}
    (hN : N ^ 2 = 0) (hZN : Commute Z N) (hcZ : Commute c Z)
    (hcN : Commute c N) (hcd : Commute c d) (hdN : Commute d N)
    (hUL : U * (c * Z + d) = 1) (hUR : (c * Z + d) * U = 1) :
    (c * (Z + N) + d) * (U - c * U ^ 2 * N) = 1 := by
  have hUc : U * c = c * U :=
    inverse_commutes_of_commutes hUL hUR (comm_denom_c hcZ hcd)
  have hUN : U * N = N * U :=
    inverse_commutes_of_commutes hUL hUR (comm_denom_n hZN hcN hdN)
  have hAc : (c * Z + d) * c = c * (c * Z + d) := comm_denom_c hcZ hcd
  have hAcU2 : (c * Z + d) * (c * U ^ 2 * N) = c * U * N := by
    calc
      (c * Z + d) * (c * U ^ 2 * N)
          = ((c * Z + d) * c) * U ^ 2 * N := by noncomm_ring
      _ = c * ((c * Z + d) * U) * U * N := by rw [hAc, sq]; noncomm_ring
      _ = c * U * N := by rw [hUR, mul_one]
  have hcNU : c * N * U = c * U * N := by
    calc
      c * N * U = c * (N * U) := by rw [mul_assoc]
      _ = c * (U * N) := by rw [← hUN]
      _ = c * U * N := by rw [← mul_assoc]
  have hquad : c * N * (c * U ^ 2 * N) = 0 := by
    have hN2 : N * N = 0 := by simpa [sq] using hN
    have hNU2 : N * U ^ 2 = U ^ 2 * N := by
      calc
        N * U ^ 2 = (N * U) * U := by rw [sq, ← mul_assoc]
        _ = (U * N) * U := by rw [← hUN]
        _ = U * (N * U) := by rw [mul_assoc]
        _ = U * (U * N) := by rw [← hUN]
        _ = U ^ 2 * N := by rw [sq, ← mul_assoc]
    calc
      c * N * (c * U ^ 2 * N) = c * (N * c) * U ^ 2 * N := by noncomm_ring
      _ = c * (c * N) * U ^ 2 * N := by rw [hcN.symm.eq]
      _ = c * c * (N * U ^ 2) * N := by noncomm_ring
      _ = c * c * (U ^ 2 * N) * N := by rw [hNU2]
      _ = c * c * U ^ 2 * (N * N) := by noncomm_ring
      _ = 0 := by rw [hN2, mul_zero]
  calc
    (c * (Z + N) + d) * (U - c * U ^ 2 * N)
        = ((c * Z + d) + c * N) * (U - c * U ^ 2 * N) := by noncomm_ring
    _ = (c * Z + d) * U - (c * Z + d) * (c * U ^ 2 * N) + c * N * U -
          c * N * (c * U ^ 2 * N) := by noncomm_ring
    _ = 1 - c * U * N + c * U * N - 0 := by rw [hUR, hAcU2, hcNU, hquad]
    _ = 1 := by noncomm_ring

/-- Exact Möbius shift along a commuting square-zero direction over a general `[Ring R]`.
Requires no commutation assumptions on `a` or `b`. -/
theorem drazin_mobius_shift {a b c d Z N U : R}
    (hdet : a * d - b * c = 1) (hN : N ^ 2 = 0)
    (hZN : Commute Z N) (hcZ : Commute c Z) (hcN : Commute c N)
    (hcd : Commute c d) (hdN : Commute d N)
    (hUL : U * (c * Z + d) = 1) (hUR : (c * Z + d) * U = 1) :
    (a * (Z + N) + b) * (U - c * U ^ 2 * N) = (a * Z + b) * U + U ^ 2 * N := by
  have hUc : U * c = c * U :=
    inverse_commutes_of_commutes hUL hUR (comm_denom_c hcZ hcd)
  have hUN : U * N = N * U :=
    inverse_commutes_of_commutes hUL hUR (comm_denom_n hZN hcN hdN)
  have hN2 : N * N = 0 := by simpa [sq] using hN
  have haNU : a * N * U = a * U * N := by
    calc
      a * N * U = a * (N * U) := by rw [mul_assoc]
      _ = a * (U * N) := by rw [← hUN]
      _ = a * U * N := by rw [← mul_assoc]
  have hquad : a * N * (c * U ^ 2 * N) = 0 := by
    have hNU2 : N * U ^ 2 = U ^ 2 * N := by
      calc
        N * U ^ 2 = (N * U) * U := by rw [sq, ← mul_assoc]
        _ = (U * N) * U := by rw [← hUN]
        _ = U * (N * U) := by rw [mul_assoc]
        _ = U * (U * N) := by rw [← hUN]
        _ = U ^ 2 * N := by rw [sq, ← mul_assoc]
    calc
      a * N * (c * U ^ 2 * N) = a * (N * c) * U ^ 2 * N := by noncomm_ring
      _ = a * (c * N) * U ^ 2 * N := by rw [hcN.symm.eq]
      _ = a * c * (N * U ^ 2) * N := by noncomm_ring
      _ = a * c * (U ^ 2 * N) * N := by rw [hNU2]
      _ = a * c * U ^ 2 * (N * N) := by noncomm_ring
      _ = 0 := by rw [hN2, mul_zero]
  have hnum : a * (c * Z + d) - (a * Z + b) * c = 1 := by
    calc
      a * (c * Z + d) - (a * Z + b) * c
          = a * (c * Z) + a * d - a * (Z * c) - b * c := by noncomm_ring
      _ = a * (c * Z) + a * d - a * (c * Z) - b * c := by rw [hcZ.symm.eq]
      _ = a * d - b * c := by noncomm_ring
      _ = 1 := hdet
  have hcoeff : a * U - (a * Z + b) * c * U ^ 2 = U ^ 2 := by
    calc
      a * U - (a * Z + b) * c * U ^ 2
          = a * ((c * Z + d) * U) * U - (a * Z + b) * c * U ^ 2 := by rw [hUR, mul_one]
      _ = (a * (c * Z + d) - (a * Z + b) * c) * U ^ 2 := by rw [sq]; noncomm_ring
      _ = U ^ 2 := by rw [hnum, one_mul]
  calc
    (a * (Z + N) + b) * (U - c * U ^ 2 * N)
        = (a * Z + b) * U + (a * U - (a * Z + b) * c * U ^ 2) * N -
            a * N * (c * U ^ 2 * N) := by
          calc
            (a * (Z + N) + b) * (U - c * U ^ 2 * N)
                = (a * Z + b) * U + a * N * U - (a * Z + b) * c * U ^ 2 * N -
                    a * N * (c * U ^ 2 * N) := by noncomm_ring
            _ = (a * Z + b) * U + (a * U - (a * Z + b) * c * U ^ 2) * N -
                    a * N * (c * U ^ 2 * N) := by
                  rw [haNU]
                  noncomm_ring
    _ = (a * Z + b) * U + U ^ 2 * N - 0 := by rw [hcoeff, hquad]
    _ = (a * Z + b) * U + U ^ 2 * N := by noncomm_ring

/-- Zero-power case of the first-order nilpotent binomial formula over `[Ring R]`. -/
theorem drazin_pow_first_order_zero (A N : R) :
    (A + N) ^ 0 = A ^ 0 := by
  simp

/-- First-order binomial truncation `(A + N)^k = A^k + k * A^(k-1) * N` for commuting
`A, N` with `N^2 = 0` over a general `[Ring R]` (`1 ≤ k`). -/
theorem drazin_pow_first_order {A N : R}
    (hAN : Commute A N) (hN : N ^ 2 = 0) :
    ∀ k : ℕ, 1 ≤ k → (A + N) ^ k = A ^ k + (k : R) * A ^ (k - 1) * N
  | 0, hk => by omega
  | 1, _ => by simp
  | k + 2, _ => by
      have ih := drazin_pow_first_order hAN hN (k + 1) (by omega)
      rw [pow_succ, ih]
      simp only [Nat.add_sub_cancel]
      have hNA : N * A = A * N := hAN.symm.eq
      have hN2 : N * N = 0 := by simpa [sq] using hN
      have hNATerm : (↑(k + 1) : R) * A ^ k * N * A =
          (↑(k + 1) : R) * A ^ (k + 1) * N := by
        calc
          (↑(k + 1) : R) * A ^ k * N * A
              = (↑(k + 1) : R) * A ^ k * (N * A) := by noncomm_ring
          _ = (↑(k + 1) : R) * A ^ k * (A * N) := by rw [hNA]
          _ = (↑(k + 1) : R) * (A ^ k * A) * N := by noncomm_ring
          _ = (↑(k + 1) : R) * A ^ (k + 1) * N := by rw [← pow_succ]
      have hN2Term : (↑(k + 1) : R) * A ^ k * N * N = 0 := by
        calc
          (↑(k + 1) : R) * A ^ k * N * N
              = (↑(k + 1) : R) * A ^ k * (N * N) := by noncomm_ring
          _ = 0 := by rw [hN2, mul_zero]
      calc
        (A ^ (k + 1) + (↑(k + 1) : R) * A ^ k * N) * (A + N)
            = A ^ (k + 1) * A + A ^ (k + 1) * N +
                (↑(k + 1) : R) * A ^ k * N * A +
                (↑(k + 1) : R) * A ^ k * N * N := by noncomm_ring
        _ = A ^ (k + 2) + A ^ (k + 1) * N +
                (↑(k + 1) : R) * A ^ (k + 1) * N + 0 := by
              rw [← pow_succ, hNATerm, hN2Term]
        _ = A ^ (k + 2) + ((↑(k + 2) : R) * A ^ (k + 1) * N) := by
              push_cast
              noncomm_ring

/-- Full `ℕ`-indexed first-order binomial truncation `(A + N)^k = A^k + k * A^(k-1) * N`. -/
theorem drazin_pow_first_order_all {A N : R}
    (hAN : Commute A N) (hN : N ^ 2 = 0) :
    ∀ k : ℕ, (A + N) ^ k = A ^ k + (k : R) * A ^ (k - 1) * N
  | 0 => by simp
  | k + 1 => drazin_pow_first_order hAN hN (k + 1) (Nat.succ_pos k)

/-- Scaled first-order binomial truncation `(A + c * N)^k = A^k + k * c * A^(k-1) * N`. -/
theorem drazin_pow_first_order_scaled {A c N : R}
    (hAN : Commute A N) (hcA : Commute c A) (hcN : Commute c N) (hN : N ^ 2 = 0)
    (k : ℕ) :
    (A + c * N) ^ k = A ^ k + (k : R) * c * A ^ (k - 1) * N := by
  have hAcN : Commute A (c * N) := hcA.symm.mul_right hAN
  have hcN2 : (c * N) ^ 2 = 0 := by
    calc
      (c * N) ^ 2 = c * (N * c) * N := by rw [sq]; noncomm_ring
      _ = c * (c * N) * N := by rw [hcN.symm.eq]
      _ = c * c * (N ^ 2) := by rw [sq]; noncomm_ring
      _ = 0 := by rw [hN, mul_zero]
  have hpow := drazin_pow_first_order_all hAcN hcN2 k
  have hcAk : A ^ (k - 1) * c = c * A ^ (k - 1) := (hcA.pow_right (k - 1)).symm
  calc
    (A + c * N) ^ k = A ^ k + (k : R) * A ^ (k - 1) * (c * N) := hpow
    _ = A ^ k + (k : R) * (A ^ (k - 1) * c) * N := by noncomm_ring
    _ = A ^ k + (k : R) * c * A ^ (k - 1) * N := by rw [hcAk]; noncomm_ring

/-- Exact `N`-coefficient identity for Case A over `[Ring R]`: combining
`drazin_mobius_shift` and `drazin_pow_first_order_scaled`, modular covariance
at `Z + N` forces the weight-`k + 2` derivative anomaly multiplied by `N`. -/
theorem drazin_quasimodular_n_coeff
    {a b c d Z N U F F' Fγ Fγ' : R} (k : ℕ)
    (hdet : a * d - b * c = 1) (hN : N ^ 2 = 0)
    (hZN : Commute Z N) (hcZ : Commute c Z) (hcN : Commute c N)
    (hcd : Commute c d) (hdN : Commute d N)
    (hFN : Commute F N) (hF'N : Commute F' N)
    (hAF : Commute (c * Z + d) F) (hAF' : Commute (c * Z + d) F')
    (hUL : U * (c * Z + d) = 1) (hUR : (c * Z + d) * U = 1)
    (hbase : Fγ = (c * Z + d) ^ k * F)
    (hmod : Fγ + Fγ' * ((a * (Z + N) + b) * (U - c * U ^ 2 * N) - (a * Z + b) * U) =
      (c * (Z + N) + d) ^ k * (F + F' * N)) :
    Fγ' * N =
      ((c * Z + d) ^ (k + 2) * F' + (k : R) * c * (c * Z + d) ^ (k + 1) * F) * N := by
  let A : R := c * Z + d
  have hAN : Commute A N := comm_denom_n hZN hcN hdN
  have hcA : Commute c A := (comm_denom_c hcZ hcd).symm
  have hmob : (a * (Z + N) + b) * (U - c * U ^ 2 * N) - (a * Z + b) * U = U ^ 2 * N := by
    rw [drazin_mobius_shift hdet hN hZN hcZ hcN hcd hdN hUL hUR]
    noncomm_ring
  have hpow : (c * (Z + N) + d) ^ k = A ^ k + (k : R) * c * A ^ (k - 1) * N := by
    calc
      (c * (Z + N) + d) ^ k = (A + c * N) ^ k := by dsimp [A]; noncomm_ring
      _ = A ^ k + (k : R) * c * A ^ (k - 1) * N :=
            drazin_pow_first_order_scaled hAN hcA hcN hN k
  have hN2 : N * N = 0 := by simpa [sq] using hN
  have hNF : N * F = F * N := hFN.symm.eq
  have hNF'N : N * (F' * N) = 0 := by
    calc
      N * (F' * N) = (N * F') * N := by rw [← mul_assoc]
      _ = (F' * N) * N := by rw [hF'N.symm.eq]
      _ = F' * (N * N) := by rw [mul_assoc]
      _ = 0 := by rw [hN2, mul_zero]
  have hrhs : (c * (Z + N) + d) ^ k * (F + F' * N) =
      A ^ k * F + (A ^ k * F' + (k : R) * c * A ^ (k - 1) * F) * N := by
    rw [hpow]
    calc
      (A ^ k + (k : R) * c * A ^ (k - 1) * N) * (F + F' * N)
          = A ^ k * F + A ^ k * F' * N + (k : R) * c * A ^ (k - 1) * (N * F) +
              (k : R) * c * A ^ (k - 1) * (N * (F' * N)) := by noncomm_ring
      _ = A ^ k * F + (A ^ k * F' + (k : R) * c * A ^ (k - 1) * F) * N := by
            rw [hNF, hNF'N]
            noncomm_ring
  have hsum : Fγ + Fγ' * (U ^ 2 * N) =
      Fγ + (A ^ k * F' + (k : R) * c * A ^ (k - 1) * F) * N := by
    rw [← hmob, hmod, hrhs, ← hbase]
  have hdiff : Fγ' * (U ^ 2 * N) = (A ^ k * F' + (k : R) * c * A ^ (k - 1) * F) * N :=
    add_left_cancel hsum
  have hmulA2 := congrArg (fun x => x * A ^ 2) hdiff
  have hNA2 : N * A ^ 2 = A ^ 2 * N := by
    simp only [pow_two]
    calc
      N * (A * A) = (N * A) * A := by noncomm_ring
      _ = (A * N) * A := by rw [hAN.eq.symm]
      _ = A * (N * A) := by noncomm_ring
      _ = A * (A * N) := by rw [hAN.eq.symm]
      _ = (A * A) * N := by noncomm_ring
  have hUA2 : U ^ 2 * A ^ 2 = 1 := by
    have hUA : U * A = 1 := by simpa [A] using hUL
    calc
      U ^ 2 * A ^ 2 = U * (U * A) * A := by
        simp only [pow_two]
        noncomm_ring
      _ = U * A := by
        nth_rewrite 1 [hUA]
        simp
      _ = 1 := hUA
  have hLHS : Fγ' * (U ^ 2 * N) * A ^ 2 = Fγ' * N := by
    calc
      Fγ' * (U ^ 2 * N) * A ^ 2 = Fγ' * U ^ 2 * (N * A ^ 2) := by noncomm_ring
      _ = Fγ' * U ^ 2 * (A ^ 2 * N) := by rw [hNA2]
      _ = Fγ' * (U ^ 2 * A ^ 2) * N := by noncomm_ring
      _ = Fγ' * N := by rw [hUA2, mul_one]
  have hF'A2 : F' * A ^ 2 = A ^ 2 * F' := by
    simp only [pow_two]
    calc
      F' * (A * A) = (F' * A) * A := by noncomm_ring
      _ = (A * F') * A := by rw [hAF'.eq.symm]
      _ = A * (F' * A) := by noncomm_ring
      _ = A * (A * F') := by rw [hAF'.eq.symm]
      _ = (A * A) * F' := by noncomm_ring
  have hFA2 : F * A ^ 2 = A ^ 2 * F := by
    simp only [pow_two]
    calc
      F * (A * A) = (F * A) * A := by noncomm_ring
      _ = (A * F) * A := by rw [hAF.eq.symm]
      _ = A * (F * A) := by noncomm_ring
      _ = A * (A * F) := by rw [hAF.eq.symm]
      _ = (A * A) * F := by noncomm_ring
  have hRHS : (A ^ k * F' + (k : R) * c * A ^ (k - 1) * F) * N * A ^ 2 =
      (A ^ (k + 2) * F' + (k : R) * c * A ^ (k + 1) * F) * N := by
    calc
      (A ^ k * F' + (k : R) * c * A ^ (k - 1) * F) * N * A ^ 2
          = (A ^ k * F' + (k : R) * c * A ^ (k - 1) * F) * (N * A ^ 2) := by noncomm_ring
      _ = (A ^ k * F' + (k : R) * c * A ^ (k - 1) * F) * (A ^ 2 * N) := by rw [hNA2]
      _ = (A ^ k * (F' * A ^ 2) + (k : R) * c * A ^ (k - 1) * (F * A ^ 2)) * N := by
            noncomm_ring
      _ = (A ^ k * (A ^ 2 * F') + (k : R) * c * A ^ (k - 1) * (A ^ 2 * F)) * N := by
            rw [hF'A2, hFA2]
      _ = (A ^ (k + 2) * F' + (k : R) * c * A ^ (k + 1) * F) * N := by
            cases k with
            | zero =>
              simp only [pow_zero, one_mul, Nat.cast_zero, zero_mul, add_zero]
            | succ m =>
              simp only [Nat.succ_sub_one, ← mul_assoc, ← pow_add]
              noncomm_ring
  calc
    Fγ' * N = Fγ' * (U ^ 2 * N) * A ^ 2 := hLHS.symm
    _ = (A ^ k * F' + (k : R) * c * A ^ (k - 1) * F) * N * A ^ 2 := hmulA2
    _ = (A ^ (k + 2) * F' + (k : R) * c * A ^ (k + 1) * F) * N := hRHS

/-- Case A quasi-modular derivative anomaly over a general `[Ring R]` via the
native trivial square-zero extension `TrivSqZeroExt R R`: combining
`drazin_mobius_shift` and `drazin_pow_first_order_scaled` in `TrivSqZeroExt R R`
and projecting `snd` yields `Fγ' = (cZ + d)^(k+2) F' + k c (cZ + d)^(k+1) F`. -/
theorem drazin_quasimodular_deriv_anomaly
    {a b c d Z U F F' Fγ Fγ' : R} (k : ℕ)
    (hdet : a * d - b * c = 1) (hcZ : Commute c Z) (hcd : Commute c d)
    (hAF : Commute (c * Z + d) F) (hAF' : Commute (c * Z + d) F')
    (hUL : U * (c * Z + d) = 1) (hUR : (c * Z + d) * U = 1)
    (hbase : Fγ = (c * Z + d) ^ k * F)
    (hmod :
      let ι := TrivSqZeroExt.inlHom R R
      let ε : TrivSqZeroExt R R := TrivSqZeroExt.inr 1
      ι Fγ + ι Fγ' * ((ι a * (ι Z + ε) + ι b) * (ι U - ι c * ι U ^ 2 * ε) -
        (ι a * ι Z + ι b) * ι U) =
      (ι c * (ι Z + ε) + ι d) ^ k * (ι F + ι F' * ε)) :
    Fγ' = (c * Z + d) ^ (k + 2) * F' + (k : R) * c * (c * Z + d) ^ (k + 1) * F := by
  let ι := TrivSqZeroExt.inlHom R R
  let ε : TrivSqZeroExt R R := TrivSqZeroExt.inr 1
  have hε2 : ε ^ 2 = 0 := by
    change TrivSqZeroExt.inr (1 : R) ^ 2 = 0
    rw [sq, TrivSqZeroExt.inr_mul_inr]
  have hcommε : ∀ x : R, Commute (ι x) ε := fun x => by
    change TrivSqZeroExt.inl x * TrivSqZeroExt.inr (1 : R) =
      TrivSqZeroExt.inr (1 : R) * TrivSqZeroExt.inl x
    rw [TrivSqZeroExt.inl_mul_inr, TrivSqZeroExt.inr_mul_inl, smul_eq_mul,
      op_smul_eq_mul, mul_one, one_mul]
  have hdet' : ι a * ι d - ι b * ι c = 1 := by
    simpa only [map_sub, map_mul, map_one] using congrArg ι hdet
  have hcZ' : Commute (ι c) (ι Z) := hcZ.map ι
  have hcd' : Commute (ι c) (ι d) := hcd.map ι
  have hAF'1 : Commute (ι c * ι Z + ι d) (ι F) := by
    simpa only [map_add, map_mul] using hAF.map ι
  have hAF'2 : Commute (ι c * ι Z + ι d) (ι F') := by
    simpa only [map_add, map_mul] using hAF'.map ι
  have hUL' : ι U * (ι c * ι Z + ι d) = 1 := by
    simpa only [map_add, map_mul, map_one] using congrArg ι hUL
  have hUR' : (ι c * ι Z + ι d) * ι U = 1 := by
    simpa only [map_add, map_mul, map_one] using congrArg ι hUR
  have hbase' : ι Fγ = (ι c * ι Z + ι d) ^ k * ι F := by
    simpa only [map_pow, map_add, map_mul] using congrArg ι hbase
  have hNcoeff := drazin_quasimodular_n_coeff (R := TrivSqZeroExt R R) k
    hdet' hε2 (hcommε Z) hcZ' (hcommε c) hcd' (hcommε d) (hcommε F) (hcommε F')
    hAF'1 hAF'2 hUL' hUR' hbase' hmod
  have hsnd := congrArg TrivSqZeroExt.snd hNcoeff
  have hsnd_mul : ∀ x : R, (ι x * ε).snd = x := fun x => by
    change (TrivSqZeroExt.inl x * TrivSqZeroExt.inr (1 : R)).snd = x
    simp
  have hRHS_eq : ((ι c * ι Z + ι d) ^ (k + 2) * ι F' +
      (k : TrivSqZeroExt R R) * ι c * (ι c * ι Z + ι d) ^ (k + 1) * ι F) =
      ι ((c * Z + d) ^ (k + 2) * F' + (k : R) * c * (c * Z + d) ^ (k + 1) * F) := by
    simp only [map_add, map_mul, map_pow, map_natCast]
  rw [hRHS_eq, hsnd_mul, hsnd_mul] at hsnd
  exact hsnd

/-- Case A quasi-modular derivative anomaly over `[Ring R]` under right-regularity of `N`. -/
theorem drazin_quasimodular_deriv_anomaly_of_regular
    {a b c d Z N U F F' Fγ Fγ' : R} (k : ℕ)
    (hdet : a * d - b * c = 1) (hN : N ^ 2 = 0)
    (hZN : Commute Z N) (hcZ : Commute c Z) (hcN : Commute c N)
    (hcd : Commute c d) (hdN : Commute d N)
    (hFN : Commute F N) (hF'N : Commute F' N)
    (hAF : Commute (c * Z + d) F) (hAF' : Commute (c * Z + d) F')
    (hUL : U * (c * Z + d) = 1) (hUR : (c * Z + d) * U = 1)
    (hbase : Fγ = (c * Z + d) ^ k * F)
    (hmod : Fγ + Fγ' * ((a * (Z + N) + b) * (U - c * U ^ 2 * N) - (a * Z + b) * U) =
      (c * (Z + N) + d) ^ k * (F + F' * N))
    (hreg : ∀ x y : R, x * N = y * N → x = y) :
    Fγ' = (c * Z + d) ^ (k + 2) * F' + (k : R) * c * (c * Z + d) ^ (k + 1) * F :=
  hreg _ _ (drazin_quasimodular_n_coeff k hdet hN hZN hcZ hcN hcd hdN hFN hF'N
    hAF hAF' hUL hUR hbase hmod)

/-- Commuting nilpotent binomial formula `(u + N)^(k + 1) = u^(k + 1) + (k + 1) * u^k * N`
over a general `[Ring R]` under `u * N = N * u` and `N * N = 0`. -/
theorem pow_add_nilpotent_comm (u N : R) (k : ℕ)
    (hcomm : u * N = N * u) (hN : N * N = 0) :
    (u + N) ^ (k + 1) = u ^ (k + 1) + ((k + 1 : ℕ) : R) * u ^ k * N := by
  have hN2 : N ^ 2 = 0 := by simpa [sq] using hN
  simpa only [Nat.succ_sub_one] using
    drazin_pow_first_order hcomm hN2 (k + 1) (Nat.succ_pos k)

end GeneralRingDrazinMobius

section AlgebraMobiusDrazin

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- Noncommutative Case B Möbius perturbation under `N * u_inv * N = 0`, without requiring
`Z * N = N * Z` or `N * N = 0`. Yields both two-sided inverse identities and the exact
first-order Möbius shift `u_inv * N * u_inv`. -/
theorem mobius_add_nilpotent
    (a b c d : R) (hdet : a * d - b * c = 1)
    (Z N u_inv : A)
    (huL : u_inv * (c • Z + d • (1 : A)) = 1)
    (huR : (c • Z + d • (1 : A)) * u_inv = 1)
    (hNuN : N * u_inv * N = 0) :
    let u : A := c • Z + d • (1 : A)
    (u + c • N) * (u_inv - c • (u_inv * N * u_inv)) = 1 ∧
      (u_inv - c • (u_inv * N * u_inv)) * (u + c • N) = 1 ∧
      (a • (Z + N) + b • (1 : A)) * (u_inv - c • (u_inv * N * u_inv)) =
        (a • Z + b • (1 : A)) * u_inv + u_inv * N * u_inv := by
  intro u
  let ι : R →+* A := algebraMap R A
  let B : A := ι a * Z + ι b
  have hu_def : u = ι c * Z + ι d := by
    dsimp [u]
    simp only [Algebra.smul_def, mul_one, ι]
  have hB_def : a • Z + b • (1 : A) = B := by
    dsimp [B]
    simp only [Algebra.smul_def, mul_one, ι]
  have hcN_eq : c • N = ι c * N := Algebra.smul_def c N
  have haN_eq : a • N = ι a * N := Algebra.smul_def a N
  have h_pert_eq : c • (u_inv * N * u_inv) = ι c * (u_inv * N * u_inv) :=
    Algebra.smul_def c _
  have huL' : u_inv * u = 1 := huL
  have huR' : u * u_inv = 1 := huR
  have hinvR : (u + c • N) * (u_inv - c • (u_inv * N * u_inv)) = 1 := by
    rw [hcN_eq, h_pert_eq]
    have hcu : u * ι c = ι c * u := (Algebra.commutes c u).symm
    have hcN : N * ι c = ι c * N := (Algebra.commutes c N).symm
    have hcancel : ι c * u * (u_inv * N * u_inv) = ι c * N * u_inv := by
      calc
        ι c * u * (u_inv * N * u_inv) = ι c * (u * u_inv) * N * u_inv := by noncomm_ring
        _ = ι c * N * u_inv := by rw [huR']; noncomm_ring
    have hquad : ι c * N * (ι c * (u_inv * N * u_inv)) = 0 := by
      calc
        ι c * N * (ι c * (u_inv * N * u_inv)) = ι c * (N * ι c) * (u_inv * N * u_inv) := by
          noncomm_ring
        _ = ι c * (ι c * N) * (u_inv * N * u_inv) := by rw [hcN]
        _ = ι c * ι c * (N * u_inv * N) * u_inv := by noncomm_ring
        _ = 0 := by rw [hNuN]; simp
    calc
      (u + ι c * N) * (u_inv - ι c * (u_inv * N * u_inv))
          = u * u_inv - (u * ι c) * (u_inv * N * u_inv) + ι c * N * u_inv -
              ι c * N * (ι c * (u_inv * N * u_inv)) := by noncomm_ring
      _ = u * u_inv - ι c * N * u_inv + ι c * N * u_inv - 0 := by
          rw [hcu, hcancel, hquad]
      _ = 1 := by rw [huR']; simp
  have hinvL : (u_inv - c • (u_inv * N * u_inv)) * (u + c • N) = 1 := by
    rw [hcN_eq, h_pert_eq]
    have hcU : u_inv * ι c = ι c * u_inv := (Algebra.commutes c u_inv).symm
    have hcN : N * ι c = ι c * N := (Algebra.commutes c N).symm
    calc
      (u_inv - ι c * (u_inv * N * u_inv)) * (u + ι c * N)
          = u_inv * u + (u_inv * ι c) * N -
              ι c * (u_inv * N * (u_inv * u)) -
              ι c * u_inv * ((N * u_inv) * (ι c * N)) := by noncomm_ring
      _ = 1 + ι c * u_inv * N - ι c * (u_inv * N) -
            ι c * u_inv * ((N * u_inv * N) * ι c) := by
          have hNuN_c : N * u_inv * (ι c * N) = (N * u_inv * N) * ι c := by
            calc
              N * u_inv * (ι c * N) = N * u_inv * (N * ι c) := by rw [hcN]
              _ = (N * u_inv * N) * ι c := by noncomm_ring
          rw [hcU, huL', hNuN_c]
          noncomm_ring
      _ = 1 := by rw [hNuN]; noncomm_ring
  have hBu : B * u = u * B := by
    rw [hu_def]
    dsimp [B]
    have hac : ι a * ι c = ι c * ι a := by rw [← map_mul, mul_comm a c, map_mul]
    have had : ι a * ι d = ι d * ι a := by rw [← map_mul, mul_comm a d, map_mul]
    have hbc : ι b * ι c = ι c * ι b := by rw [← map_mul, mul_comm b c, map_mul]
    have hbd : ι b * ι d = ι d * ι b := by rw [← map_mul, mul_comm b d, map_mul]
    have hcZ : Z * ι c = ι c * Z := (Algebra.commutes c Z).symm
    have hdZ : Z * ι d = ι d * Z := (Algebra.commutes d Z).symm
    have haZ : Z * ι a = ι a * Z := (Algebra.commutes a Z).symm
    have hbZ : Z * ι b = ι b * Z := (Algebra.commutes b Z).symm
    calc
      (ι a * Z + ι b) * (ι c * Z + ι d)
          = ι a * (Z * ι c) * Z + ι a * (Z * ι d) +
              ι b * (ι c * Z) + ι b * ι d := by noncomm_ring
      _ = (ι a * ι c) * (Z * Z) + (ι a * ι d) * Z +
              (ι b * ι c) * Z + ι b * ι d := by rw [hcZ, hdZ]; noncomm_ring
      _ = (ι c * ι a) * (Z * Z) + (ι d * ι a) * Z +
              (ι c * ι b) * Z + ι d * ι b := by rw [hac, had, hbc, hbd]
      _ = ι c * (Z * (ι a * Z)) + ι d * (ι a * Z) +
              ι c * (Z * ι b) + ι d * ι b := by
            have h1 : (ι c * ι a) * (Z * Z) = ι c * (Z * (ι a * Z)) := by
              calc
                (ι c * ι a) * (Z * Z) = ι c * ((ι a * Z) * Z) := by noncomm_ring
                _ = ι c * ((Z * ι a) * Z) := by rw [← haZ]
                _ = ι c * (Z * (ι a * Z)) := by rw [mul_assoc Z (ι a) Z]
            have h3 : (ι c * ι b) * Z = ι c * (Z * ι b) := by
              rw [mul_assoc, ← hbZ, ← mul_assoc]
            rw [h1, h3]
            noncomm_ring
      _ = (ι c * Z + ι d) * (ι a * Z + ι b) := by noncomm_ring
  have hBuinv : B * u_inv = u_inv * B :=
    (inverse_commutes_of_commutes huL' huR' hBu.symm).symm
  have hdetAlg : ι a * u - ι c * B = 1 := by
    rw [hu_def]
    dsimp [B]
    have hca : ι c * ι a = ι a * ι c := by rw [← map_mul, mul_comm c a, map_mul]
    have hcb : ι c * ι b = ι b * ι c := by rw [← map_mul, mul_comm c b, map_mul]
    have hdet' : ι a * ι d - ι b * ι c = 1 := by
      simpa only [map_sub, map_mul, map_one] using congrArg ι hdet
    calc
      ι a * (ι c * Z + ι d) - ι c * (ι a * Z + ι b)
          = (ι a * ι c) * Z + ι a * ι d - (ι c * ι a) * Z - ι c * ι b := by
            noncomm_ring
      _ = ι a * ι d - ι b * ι c := by rw [hca, hcb]; noncomm_ring
      _ = 1 := hdet'
  have hlin : ι a * (N * u_inv) - ι c * (B * (u_inv * N * u_inv)) = u_inv * N * u_inv := by
    calc
      ι a * (N * u_inv) - ι c * (B * (u_inv * N * u_inv))
          = (ι a * 1) * N * u_inv - ι c * ((B * u_inv) * N * u_inv) := by
            noncomm_ring
      _ = (ι a * (u_inv * u)) * N * u_inv - ι c * ((u_inv * B) * N * u_inv) := by
            rw [huL', hBuinv]
      _ = ((ι a * u_inv) * u) * N * u_inv - (ι c * u_inv) * B * N * u_inv := by
            noncomm_ring
      _ = ((u_inv * ι a) * u) * N * u_inv - (u_inv * ι c) * B * N * u_inv := by
            rw [← Algebra.commutes a u_inv, ← Algebra.commutes c u_inv]
      _ = u_inv * (ι a * u - ι c * B) * N * u_inv := by noncomm_ring
      _ = u_inv * N * u_inv := by rw [hdetAlg, mul_one]
  have hshift :
      (a • (Z + N) + b • (1 : A)) * (u_inv - c • (u_inv * N * u_inv)) =
        (a • Z + b • (1 : A)) * u_inv + u_inv * N * u_inv := by
    have hZadd : a • (Z + N) + b • (1 : A) = B + ι a * N := by
      rw [smul_add, add_right_comm, hB_def, haN_eq]
    rw [hZadd, hB_def, h_pert_eq]
    have hcB : B * ι c = ι c * B := (Algebra.commutes c B).symm
    have hlast : ι a * N * (ι c * (u_inv * N * u_inv)) = 0 := by
      calc
        ι a * N * (ι c * (u_inv * N * u_inv))
            = ι a * (N * ι c) * u_inv * N * u_inv := by noncomm_ring
        _ = ι a * (ι c * N) * u_inv * N * u_inv := by rw [← Algebra.commutes c N]
        _ = ι a * ι c * (N * u_inv * N) * u_inv := by noncomm_ring
        _ = 0 := by rw [hNuN]; noncomm_ring
    calc
      (B + ι a * N) * (u_inv - ι c * (u_inv * N * u_inv))
          = B * u_inv + (ι a * (N * u_inv) - (B * ι c) * (u_inv * N * u_inv)) -
              ι a * N * (ι c * (u_inv * N * u_inv)) := by noncomm_ring
      _ = B * u_inv + (ι a * (N * u_inv) - ι c * (B * (u_inv * N * u_inv))) -
              ι a * N * (ι c * (u_inv * N * u_inv)) := by
            rw [hcB]; noncomm_ring
      _ = B * u_inv + u_inv * N * u_inv - 0 := by rw [hlin, hlast]
      _ = B * u_inv + u_inv * N * u_inv := by noncomm_ring
  exact ⟨hinvR, hinvL, hshift⟩

/-- Specialization of `mobius_add_nilpotent` to a commuting square-zero Drazin radical
`Z * N = N * Z`, `N * N = 0`, recovering `(u_inv * u_inv) * N` and `N * u_inv * N = 0`. -/
theorem mobius_add_drazin_comm
    (a b c d : R) (hdet : a * d - b * c = 1)
    (Z N u_inv : A)
    (huL : u_inv * (c • Z + d • (1 : A)) = 1)
    (huR : (c • Z + d • (1 : A)) * u_inv = 1)
    (hZN : Z * N = N * Z) (hN : N * N = 0) :
    let u : A := c • Z + d • (1 : A)
    N * u_inv * N = 0 ∧
      (u + c • N) * (u_inv - c • (u_inv * u_inv * N)) = 1 ∧
      (u_inv - c • (u_inv * u_inv * N)) * (u + c • N) = 1 ∧
      (a • (Z + N) + b • (1 : A)) * (u_inv - c • (u_inv * u_inv * N)) =
        (a • Z + b • (1 : A)) * u_inv + (u_inv * u_inv) * N := by
  intro u
  have huN : u * N = N * u := by
    dsimp [u]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hZN]
  have hNuinv : u_inv * N = N * u_inv := inverse_commutes_of_commutes huL huR huN
  have hNuN : N * u_inv * N = 0 := by
    calc
      N * u_inv * N = u_inv * N * N := by rw [hNuinv]
      _ = u_inv * (N * N) := by rw [mul_assoc]
      _ = 0 := by rw [hN, mul_zero]
  have hm := mobius_add_nilpotent a b c d hdet Z N u_inv huL huR hNuN
  have hterm : u_inv * N * u_inv = (u_inv * u_inv) * N := by
    calc
      u_inv * N * u_inv = u_inv * (N * u_inv) := by rw [mul_assoc]
      _ = u_inv * (u_inv * N) := by rw [hNuinv]
      _ = (u_inv * u_inv) * N := by rw [← mul_assoc]
  rw [hterm] at hm
  exact ⟨hNuN, hm.1, hm.2.1, hm.2.2⟩

/-- Peirce off-diagonal nilpotent cancellation: if `N = P₁ * N₀ * P₂` and
`P₂ * u_inv * P₁ = 0`, then `N * u_inv * N = 0` without requiring `[Z, N] = 0`. -/
theorem peirce_off_diagonal_nu_n_eq_zero
    {P₁ P₂ N₀ N u_inv : A} (hN : N = P₁ * N₀ * P₂) (hP : P₂ * u_inv * P₁ = 0) :
    N * u_inv * N = 0 := by
  rw [hN]
  calc
    P₁ * N₀ * P₂ * u_inv * (P₁ * N₀ * P₂)
        = P₁ * N₀ * (P₂ * u_inv * P₁) * N₀ * P₂ := by noncomm_ring
    _ = 0 := by rw [hP]; noncomm_ring

/-- Concrete off-diagonal Peirce nilpotent witness in `M₂(ℚ)` where `[Z, N] ≠ 0`,
`N = P₁ * N * P₂`, `P₂ * u_inv * P₁ = 0`, `N * u_inv * N = 0`, and `mobius_add_nilpotent`
holds exactly. -/
theorem mobius_add_nilpotent_peirce_witness :
    ∃ P₁ P₂ Z N u_inv : Matrix (Fin 2) (Fin 2) ℚ,
      N = P₁ * N * P₂ ∧ P₂ * u_inv * P₁ = 0 ∧ Z * N ≠ N * Z ∧
        u_inv * (Z + 1) = 1 ∧ (Z + 1) * u_inv = 1 ∧ N * u_inv * N = 0 := by
  let P₁ : Matrix (Fin 2) (Fin 2) ℚ :=
    Matrix.of fun i j => if i = 0 ∧ j = 0 then 1 else 0
  let P₂ : Matrix (Fin 2) (Fin 2) ℚ :=
    Matrix.of fun i j => if i = 1 ∧ j = 1 then 1 else 0
  let Z : Matrix (Fin 2) (Fin 2) ℚ :=
    Matrix.of fun i j => if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then 2 else 0
  let N : Matrix (Fin 2) (Fin 2) ℚ :=
    Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0
  let u_inv : Matrix (Fin 2) (Fin 2) ℚ :=
    Matrix.of fun i j =>
      if i = 0 ∧ j = 0 then (1 / 2 : ℚ) else
        if i = 1 ∧ j = 1 then (1 / 3 : ℚ) else 0
  have hN : N = P₁ * N * P₂ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P₁, P₂, N, Matrix.mul_apply, Fin.sum_univ_two]
  have hP : P₂ * u_inv * P₁ = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P₁, P₂, u_inv, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨P₁, P₂, Z, N, u_inv, hN, hP, ?_, ?_, ?_,
    peirce_off_diagonal_nu_n_eq_zero hN hP⟩
  · intro h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ => M 0 1) h
    norm_num [Z, N, Matrix.mul_apply, Fin.sum_univ_two] at h01
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Z, u_inv, Matrix.mul_apply] <;> norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Z, u_inv, Matrix.mul_apply] <;> norm_num

end AlgebraMobiusDrazin

section CommutingSquareZeroMobius

variable {K : Type*} [Field K]
variable {R : Type*} [Ring R] [Algebra K R]

/-- Exact Möbius variation along a commuting square-zero direction in an
associative algebra.  If `N² = 0`, `ZN = NZ`, and `U` is a two-sided inverse
of `cZ+d`, then the fractional-linear image of `Z+N` is the image of `Z`
plus `(cZ+d)⁻² N`.  No commutativity of the ambient algebra is assumed. -/
theorem commuting_square_zero_mobius_tangent
    (a b c d : K) (Z N U : R)
    (hdet : a * d - b * c = 1)
    (hZN : Z * N = N * Z) (hN : N * N = 0)
    (hUL : U * (algebraMap K R c * Z + algebraMap K R d) = 1)
    (hUR : (algebraMap K R c * Z + algebraMap K R d) * U = 1) :
    (algebraMap K R a * (Z + N) + algebraMap K R b) *
        (U - U * (algebraMap K R c * N) * U) =
      (algebraMap K R a * Z + algebraMap K R b) * U + U * U * N := by
  let ι : K →+* R := algebraMap K R
  have hdet' : ι a * ι d - ι b * ι c = 1 := by
    simpa only [map_sub, map_mul, map_one] using congrArg ι hdet
  have hN2 : N ^ 2 = 0 := by simpa [sq] using hN
  have hcZ : Commute (ι c) Z := Algebra.commutes c Z
  have hcN : Commute (ι c) N := Algebra.commutes c N
  have hcd : Commute (ι c) (ι d) := Algebra.commutes c (ι d)
  have hdN : Commute (ι d) N := Algebra.commutes d N
  have hUc : U * ι c = ι c * U := (Algebra.commutes c U).symm
  have hshift := drazin_mobius_shift hdet' hN2 hZN hcZ hcN hcd hdN hUL hUR
  have hAN : (ι c * Z + ι d) * N = N * (ι c * Z + ι d) := by
    calc
      (ι c * Z + ι d) * N = ι c * (Z * N) + ι d * N := by noncomm_ring
      _ = (ι c * N) * Z + N * ι d := by rw [hZN, hdN.eq]; noncomm_ring
      _ = N * (ι c * Z + ι d) := by rw [hcN.eq]; noncomm_ring
  have hUN := inverse_commutes_of_commutes hUL hUR hAN
  have hinv : U - U * (ι c * N) * U = U - ι c * U ^ 2 * N := by
    congr 1
    calc
      U * (ι c * N) * U = (U * ι c) * N * U := by noncomm_ring
      _ = ι c * U * N * U := by rw [hUc]
      _ = ι c * U * (N * U) := by noncomm_ring
      _ = ι c * U * (U * N) := by rw [← hUN]
      _ = ι c * U ^ 2 * N := by simp only [pow_two]; noncomm_ring
  rw [hinv]
  simpa only [ι, pow_two] using hshift
end CommutingSquareZeroMobius

section DualNumberQuasiModularAnomaly

variable {K : Type*} [Field K]

/-- A value and its first-order coefficient in the native trivial square-zero extension. -/
def dualTangent (x dx : K) : DualNumber K :=
  TrivSqZeroExt.inl x + TrivSqZeroExt.inr dx

@[simp]
theorem dual_tangent_fst (x dx : K) : TrivSqZeroExt.fst (dualTangent x dx) = x := by
  simp [dualTangent]

@[simp]
theorem dual_tangent_snd (x dx : K) : TrivSqZeroExt.snd (dualTangent x dx) = dx := by
  simp [dualTangent]

theorem dual_tangent_mul (x dx y dy : K) :
    dualTangent x dx * dualTangent y dy = dualTangent (x * y) (x * dy + y * dx) := by
  apply TrivSqZeroExt.ext <;> simp [dualTangent, smul_eq_mul]
  ring

/-- Evaluate a multivariate polynomial on first-order dual-number values of
its variables. -/
noncomputable def dualEvalPolynomial (p : QuasiModPoly K) (x dx : Fin 3 → K) : DualNumber K :=
  p.eval₂ (algebraMap K (DualNumber K)) (fun i => dualTangent (x i) (dx i))

/-- Directional derivative of a polynomial at `x` in direction `dx`, expressed
through Mathlib's partial derivatives. -/
noncomputable def polynomialDirectionalDerivative (p : QuasiModPoly K) (x dx : Fin 3 → K) : K :=
  ∑ i : Fin 3, dx i * (MvPolynomial.pderiv i p).eval x

theorem dual_tangent_add (x dx y dy : K) :
    dualTangent x dx + dualTangent y dy = dualTangent (x + y) (dx + dy) := by
  apply TrivSqZeroExt.ext <;> simp [dualTangent]

/-- Constructive multivariate first-order Taylor formula in the native
commutative square-zero extension, with the differential expressed by the
three Mathlib partial derivatives. -/
theorem dual_eval_polynomial_eq_directional_taylor
    (p : QuasiModPoly K) (x dx : Fin 3 → K) :
    dualEvalPolynomial p x dx =
      dualTangent (p.eval x) (polynomialDirectionalDerivative p x dx) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
      simp [dualEvalPolynomial, polynomialDirectionalDerivative, dualTangent,
        TrivSqZeroExt.algebraMap_eq_inl]
  | add p q hp hq =>
      have hdir : polynomialDirectionalDerivative (p + q) x dx =
          polynomialDirectionalDerivative p x dx + polynomialDirectionalDerivative q x dx := by
        simp only [polynomialDirectionalDerivative]
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j hj
        simp only [map_add, mul_add]
      calc
        dualEvalPolynomial (p + q) x dx =
            dualEvalPolynomial p x dx + dualEvalPolynomial q x dx := by
              simp [dualEvalPolynomial]
        _ = dualTangent (p.eval x) (polynomialDirectionalDerivative p x dx) +
              dualTangent (q.eval x) (polynomialDirectionalDerivative q x dx) := by
              rw [hp, hq]
        _ = dualTangent ((p + q).eval x)
              (polynomialDirectionalDerivative (p + q) x dx) := by
              rw [MvPolynomial.eval_add, hdir]
              exact dual_tangent_add _ _ _ _
  | mul_X p i hp =>
      have hbase : (p * MvPolynomial.X i).eval x = p.eval x * x i := by simp
      have hdir : polynomialDirectionalDerivative (p * MvPolynomial.X i) x dx =
          polynomialDirectionalDerivative p x dx * x i + p.eval x * dx i := by
        classical
        simp only [polynomialDirectionalDerivative, MvPolynomial.pderiv_mul,
          map_add, MvPolynomial.pderiv_X, Pi.single_apply,
          MvPolynomial.eval_mul, MvPolynomial.eval_X]
        simp only [mul_add]
        rw [Finset.sum_add_distrib]
        have hfirst :
            (∑ j : Fin 3, dx j * (MvPolynomial.eval x (MvPolynomial.pderiv j p) * x i)) =
              (∑ j : Fin 3, dx j * MvPolynomial.eval x (MvPolynomial.pderiv j p)) * x i := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro j hj
          ring
        have hsecond :
            (∑ j : Fin 3, dx j * (MvPolynomial.eval x p *
              MvPolynomial.eval x (if i = j then (1 : QuasiModPoly K) else 0))) =
              MvPolynomial.eval x p * dx i := by
          have hterm (j : Fin 3) :
              dx j * (MvPolynomial.eval x p *
                MvPolynomial.eval x (if i = j then (1 : QuasiModPoly K) else 0)) =
                (if j = i then MvPolynomial.eval x p * dx i else 0) := by
            by_cases hji : j = i
            · subst j
              simp [mul_comm]
            · have hij : i ≠ j := Ne.symm hji
              simp [hij, hji]
          simp_rw [hterm]
          simp
        rw [hfirst, hsecond]
      rw [show dualEvalPolynomial (p * MvPolynomial.X i) x dx =
          dualEvalPolynomial p x dx * dualTangent (x i) (dx i) by
        simp [dualEvalPolynomial]]
      rw [hp, dual_tangent_mul]
      apply congrArg₂ dualTangent
      · exact hbase.symm
      · rw [hdir]
        ring

/-- The Ramanujan derivation is the directional derivative along its values
on the three polynomial generators. This identifies the algebraic derivation
with the tangent direction used by the dual-number Taylor expansion. -/
theorem ramanujan_eval_eq_directional_derivative
    (p : QuasiModPoly K) (x : Fin 3 → K) :
    (ramanujanDeriv p).eval x =
      polynomialDirectionalDerivative p x
        (fun i => (ramanujanDeriv (MvPolynomial.X i)).eval x) := by
  classical
  simp [ramanujanDeriv, polynomialDirectionalDerivative, e2, e4, e6,
    MvPolynomial.pderiv_X, Pi.single_apply, Fin.sum_univ_three]
  ring

/-- The native dual-number evaluation along the Ramanujan vector field has
first-order coefficient exactly the value of the Ramanujan derivation. -/
theorem dual_eval_ramanujan_tangent (p : QuasiModPoly K) (x : Fin 3 → K) :
    dualEvalPolynomial p x (fun i => (ramanujanDeriv (MvPolynomial.X i)).eval x) =
      dualTangent (MvPolynomial.eval x p) (MvPolynomial.eval x (ramanujanDeriv p)) := by
  rw [dual_eval_polynomial_eq_directional_taylor]
  rw [← ramanujan_eval_eq_directional_derivative]

/-- Exact finite Taylor expansion of a power in the native dual-number ring. -/
theorem dual_tangent_pow (x dx : K) : ∀ n : ℕ,
    dualTangent x dx ^ n = dualTangent (x ^ n) ((n : K) * x ^ (n - 1) * dx)
  | 0 => by simp [dualTangent]
  | n + 1 => by
      rw [pow_succ, dual_tangent_pow x dx n, dual_tangent_mul]
      apply TrivSqZeroExt.ext
      · simp [dualTangent, pow_succ]
      · cases n with
        | zero => simp [dualTangent]
        | succ m =>
          simp only [dualTangent, Nat.succ_sub_one, Nat.cast_succ,
            TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr]
          ring

/-- A first-order quotient rule computed in `K[ε]`, with `ε² = 0`. -/
theorem dual_mobius_tangent (a b c d z : K) (hdet : a * d - b * c = 1)
    (hA : c * z + d ≠ 0) :
    dualTangent (a * z + b) a * (dualTangent (c * z + d) c)⁻¹ =
      dualTangent ((a * z + b) / (c * z + d)) (((c * z + d)⁻¹) ^ 2) := by
  have hInv : (dualTangent (c * z + d) c)⁻¹ =
      dualTangent ((c * z + d)⁻¹) (-c * (c * z + d)⁻¹ ^ 2) := by
    apply TrivSqZeroExt.ext
    · simp [dualTangent]
    · simp [dualTangent, TrivSqZeroExt.snd_inv, smul_eq_mul]
      field_simp [hA]
  rw [hInv, dual_tangent_mul]
  apply TrivSqZeroExt.ext
  · simp [dualTangent, div_eq_mul_inv]
  · simp only [dual_tangent_snd]
    calc
      (a * z + b) * (-c * (c * z + d)⁻¹ ^ 2) + (c * z + d)⁻¹ * a
          = (a * (c * z + d) - (a * z + b) * c) * (c * z + d)⁻¹ ^ 2 := by
              field_simp [hA]
              ring
      _ = (a * d - b * c) * (c * z + d)⁻¹ ^ 2 := by ring
      _ = (c * z + d)⁻¹ ^ 2 := by rw [hdet, one_mul]

/-- The derivative anomaly follows by taking the square-zero coefficient of
the modular transformation identity. Unlike cancellation of right
multiplication by a nilpotent, `snd` is an actual coefficient projection. -/
theorem dual_number_quasimodular_anomaly
    (A c f f' fγ fγ' : K) {k : ℕ} (hA : A ≠ 0)
    (hmod : dualTangent fγ (fγ' * (A⁻¹) ^ 2) =
      dualTangent A c ^ k * dualTangent f f') :
    fγ' = A ^ (k + 2) * f' + (k : K) * c * A ^ (k + 1) * f := by
  have hsnd := congrArg TrivSqZeroExt.snd hmod
  rw [dual_tangent_snd, dual_tangent_pow, dual_tangent_mul, dual_tangent_snd] at hsnd
  cases k with
  | zero =>
    simp only [pow_zero, one_mul, Nat.cast_zero, zero_mul, mul_zero, add_zero, zero_add] at hsnd ⊢
    calc
      fγ' = fγ' * (A⁻¹) ^ 2 * A ^ 2 := by field_simp [hA]
      _ = f' * A ^ 2 := by rw [hsnd]
      _ = A ^ 2 * f' := by ring
  | succ m =>
    simp only [Nat.succ_sub_one] at hsnd
    calc
      fγ' = fγ' * (A⁻¹) ^ 2 * A ^ 2 := by field_simp [hA]
      _ = (A ^ (m + 1) * f' + f * ((↑(m + 1) : K) * A ^ m * c)) * A ^ 2 := by rw [hsnd]
      _ = A ^ (m + 3) * f' + (↑(m + 1) : K) * c * A ^ (m + 2) * f := by ring

end DualNumberQuasiModularAnomaly

section NoncommHochschildCocycle

variable {R : Type*} [Ring R]

/-- Left action twisted by conjugation with a unit `u`. -/
def conjugateLeftAction (u : Rˣ) (x m : R) : R :=
  ((u : R) * x * (↑(u⁻¹) : R)) * m

/-- Right action twisted by conjugation with a unit `v`. -/
def conjugateRightAction (v : Rˣ) (m y : R) : R :=
  m * ((↑(v⁻¹) : R) * y * (v : R))

/-- The Hochschild differential for the bimodule whose left and right actions
are conjugated by the units `u` and `v`. -/
def twistedHochschildD1 (u v : Rˣ) (f : R → R) (x y : R) : R :=
  conjugateLeftAction u x (f y) - f (x * y) + conjugateRightAction v (f x) y

theorem conjugate_left_action_one (u : Rˣ) (m : R) :
    conjugateLeftAction u 1 m = m := by
  simp [conjugateLeftAction]

theorem conjugate_left_action_mul (u : Rˣ) (x y m : R) :
    conjugateLeftAction u (x * y) m = conjugateLeftAction u x
      (conjugateLeftAction u y m) := by
  simp only [conjugateLeftAction, mul_assoc]
  apply congrArg (fun t => (u : R) * (x * t))
  symm
  calc
    (↑(u⁻¹) : R) * ((u : R) * (y * ((↑(u⁻¹) : R) * m))) =
        ((↑(u⁻¹) : R) * (u : R)) * (y * ((↑(u⁻¹) : R) * m)) := by
          rw [← mul_assoc]
    _ = y * ((↑(u⁻¹) : R) * m) := by rw [u.inv_mul, one_mul]

theorem conjugate_right_action_one (v : Rˣ) (m : R) :
    conjugateRightAction v m 1 = m := by
  simp [conjugateRightAction]

theorem conjugate_right_action_mul (v : Rˣ) (m x y : R) :
    conjugateRightAction v (conjugateRightAction v m x) y =
      conjugateRightAction v m (x * y) := by
  simp only [conjugateRightAction, mul_assoc]
  apply congrArg (fun t => m * ((↑(v⁻¹) : R) * (x * t)))
  calc
    (v : R) * ((↑(v⁻¹) : R) * (y * (v : R))) =
        ((v : R) * (↑(v⁻¹) : R)) * (y * (v : R)) := by
          rw [← mul_assoc]
    _ = y * (v : R) := by rw [v.mul_inv, one_mul]

theorem conjugate_actions_commute (u v : Rˣ) (x y m : R) :
    conjugateLeftAction u x (conjugateRightAction v m y) =
      conjugateRightAction v (conjugateLeftAction u x m) y := by
  simp [conjugateLeftAction, conjugateRightAction, mul_assoc]

/-- With both twisting units equal to one, this differential is precisely the
ordinary Hochschild differential used by the repository's cochain complex. -/
theorem twisted_hochschild_d1_one_eq_native (f : R → R) (x y : R) :
    twistedHochschildD1 (1 : Rˣ) 1 f x y =
      InfoGeometry.Noncommutative.HochschildBarAndCyclicAlgebra.hochschildD1 f x y := by
  simp [twistedHochschildD1, conjugateLeftAction, conjugateRightAction,
    InfoGeometry.Noncommutative.HochschildBarAndCyclicAlgebra.hochschildD1]

/-- Left exact first-order inverse for noncommuting `Z, N` under `N * U * N = 0`. -/
theorem noncomm_perturbation_inv_left {c d Z N U : R}
    (hcU : c * U = U * c) (hcN : c * N = N * c)
    (hUL : U * (c * Z + d) = 1) (hNUN : N * U * N = 0) :
    (U - U * (c * N) * U) * ((c * Z + d) + c * N) = 1 := by
  have hsq : U * (c * N) * U * (c * N) = 0 := by
    calc
      U * (c * N) * U * (c * N) = U * c * (N * (U * c)) * N := by noncomm_ring
      _ = U * c * (N * (c * U)) * N := by rw [hcU]
      _ = U * c * ((N * c) * U) * N := by noncomm_ring
      _ = U * c * ((c * N) * U) * N := by rw [hcN]
      _ = U * c * c * (N * U * N) := by noncomm_ring
      _ = 0 := by rw [hNUN, mul_zero]
  calc
    (U - U * (c * N) * U) * ((c * Z + d) + c * N)
        = U * (c * Z + d) + U * (c * N) - U * (c * N) * (U * (c * Z + d)) -
            U * (c * N) * U * (c * N) := by noncomm_ring
    _ = 1 + U * (c * N) - U * (c * N) * 1 - 0 := by rw [hUL, hsq]
    _ = 1 := by noncomm_ring

/-- Right exact first-order inverse for noncommuting `Z, N` under `N * U * N = 0`. -/
theorem noncomm_perturbation_inv_right {c d Z N U : R}
    (hcU : c * U = U * c) (hcN : c * N = N * c)
    (hUR : (c * Z + d) * U = 1) (hNUN : N * U * N = 0) :
    ((c * Z + d) + c * N) * (U - U * (c * N) * U) = 1 := by
  have hsq : c * N * (U * (c * N) * U) = 0 := by
    calc
      c * N * (U * (c * N) * U) = c * (N * (U * c)) * N * U := by noncomm_ring
      _ = c * (N * (c * U)) * N * U := by rw [hcU]
      _ = c * ((N * c) * U) * N * U := by noncomm_ring
      _ = c * ((c * N) * U) * N * U := by rw [hcN]
      _ = c * c * (N * U * N) * U := by noncomm_ring
      _ = 0 := by rw [hNUN, mul_zero, zero_mul]
  calc
    ((c * Z + d) + c * N) * (U - U * (c * N) * U)
        = (c * Z + d) * U - ((c * Z + d) * U) * (c * N) * U + c * N * U -
            c * N * (U * (c * N) * U) := by noncomm_ring
    _ = 1 - 1 * (c * N) * U + c * N * U - 0 := by rw [hUR, hsq]
    _ = 1 := by noncomm_ring

/-- Noncommutative bimodule Hochschild 1-cocycle `X ↦ U * c * [N, X] * U`. -/
def bimoduleHochschildCocycle (U c N X : R) : R :=
  U * c * (N * X - X * N) * U

/-- Exact Leibniz / bimodule 1-cocycle identity for `bimoduleHochschildCocycle`. -/
theorem bimodule_hochschild_leibniz (U c N X Y : R) :
    bimoduleHochschildCocycle U c N (X * Y) =
      U * c * (N * X - X * N) * Y * U + U * c * X * (N * Y - Y * N) * U := by
  dsimp [bimoduleHochschildCocycle]
  noncomm_ring

/-- The weighted commutator is a Hochschild 1-cocycle for the conjugated
left/right bimodule actions. The units `u` and `v` are part of the theorem:
without them these actions need not be defined. -/
theorem weighted_inner_is_twisted_hochschild_cocycle
    (u v : Rˣ) (N x y : R) :
    twistedHochschildD1 u v
      (fun z => (u : R) * (N * z - z * N) * (v : R)) x y = 0 := by
  have hleft : conjugateLeftAction u x
      ((u : R) * (N * y - y * N) * (v : R)) =
        (u : R) * x * (N * y - y * N) * (v : R) := by
    unfold conjugateLeftAction
    calc
      ((u : R) * x * (↑(u⁻¹) : R)) *
          ((u : R) * (N * y - y * N) * (v : R)) =
        (u : R) * x * ((↑(u⁻¹) : R) * (u : R)) *
          (N * y - y * N) * (v : R) := by noncomm_ring
      _ = (u : R) * x * (N * y - y * N) * (v : R) := by
        rw [Units.inv_mul]
        noncomm_ring
  have hright : conjugateRightAction v
      ((u : R) * (N * x - x * N) * (v : R)) y =
        (u : R) * (N * x - x * N) * y * (v : R) := by
    unfold conjugateRightAction
    calc
      ((u : R) * (N * x - x * N) * (v : R)) *
          ((↑(v⁻¹) : R) * y * (v : R)) =
        (u : R) * (N * x - x * N) * ((v : R) *
          (↑(v⁻¹) : R)) * y * (v : R) := by noncomm_ring
      _ = (u : R) * (N * x - x * N) * y * (v : R) := by
        rw [Units.mul_inv]
        noncomm_ring
  rw [twistedHochschildD1, hleft, hright]
  noncomm_ring

/-- The preceding twisted cocycle theorem specializes to the resolvent-weighted
commutator `U c [N,·] U` whenever the left weight `U c` and right weight `U`
are units. This records exactly the coefficient conditions needed for a
genuine bimodule cocycle statement. -/
theorem bimodule_hochschild_cocycle_is_twisted_cocycle
    (U c : R) (N : R) (u v : Rˣ)
    (hu : (u : R) = U * c) (hv : (v : R) = U) (x y : R) :
    twistedHochschildD1 u v (bimoduleHochschildCocycle U c N) x y = 0 := by
  change twistedHochschildD1 u v
    (fun z => U * c * (N * z - z * N) * U) x y = 0
  simpa [hu, hv] using
    weighted_inner_is_twisted_hochschild_cocycle u v N x y

/-- Non-commutativity witness on `Matrix (Fin 2) (Fin 2) ℤ`. -/
theorem mat2_int_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℤ, A * B ≠ B * A := by
  refine ⟨Matrix.of fun i j => if i = 0 ∧ j = 0 then 1 else 0,
          Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0, ?_⟩
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 1) h
  simp [Matrix.mul_apply] at h01

end NoncommHochschildCocycle

#print axioms comm_anomaly_ramanujan
#print axioms end_comm_weight_ramanujan
#print axioms end_comm_weight_anomaly
#print axioms end_comm_anomaly_ramanujan
#print axioms comm_weight_ramanujan
#print axioms comm_weight_anomaly
#print axioms sl2_quasi_modular_triple
#print axioms anomaly_serre_deriv_eq_zero
#print axioms weight_serre_deriv
#print axioms inverse_perturbation_remainder
#print axioms inverse_perturbation_truncated
#print axioms inverse_perturbation_iterated
#print axioms square_zero_not_enough_for_inverse_truncation
#print axioms mat2_rat_noncomm_witness
#print axioms drazin_mobius_inv_left
#print axioms drazin_mobius_inv_right
#print axioms drazin_mobius_shift
#print axioms drazin_pow_first_order_zero
#print axioms drazin_pow_first_order
#print axioms drazin_pow_first_order_all
#print axioms drazin_pow_first_order_scaled
#print axioms drazin_quasimodular_n_coeff
#print axioms drazin_quasimodular_deriv_anomaly
#print axioms drazin_quasimodular_deriv_anomaly_of_regular
#print axioms pow_add_nilpotent_comm
#print axioms mobius_add_nilpotent
#print axioms mobius_add_drazin_comm
#print axioms peirce_off_diagonal_nu_n_eq_zero
#print axioms mobius_add_nilpotent_peirce_witness
#print axioms commuting_square_zero_mobius_tangent
#print axioms dual_eval_polynomial_eq_directional_taylor
#print axioms ramanujan_eval_eq_directional_derivative
#print axioms dual_eval_ramanujan_tangent
#print axioms dual_tangent_pow
#print axioms dual_mobius_tangent
#print axioms dual_number_quasimodular_anomaly
#print axioms noncomm_perturbation_inv_left
#print axioms noncomm_perturbation_inv_right
#print axioms bimodule_hochschild_leibniz
#print axioms conjugate_left_action_one
#print axioms conjugate_left_action_mul
#print axioms conjugate_right_action_one
#print axioms conjugate_right_action_mul
#print axioms conjugate_actions_commute
#print axioms twisted_hochschild_d1_one_eq_native
#print axioms weighted_inner_is_twisted_hochschild_cocycle
#print axioms bimodule_hochschild_cocycle_is_twisted_cocycle
#print axioms mat2_int_noncomm_witness

end InfoGeometry.PureMath.OperatorQuasiModularDerivations
