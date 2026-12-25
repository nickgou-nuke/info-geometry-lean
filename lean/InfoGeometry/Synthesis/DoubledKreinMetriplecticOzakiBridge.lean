/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Star.Basic
import Mathlib.Algebra.Star.Module
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import InfoGeometry.OperatorAlgebra.SymmetryAdaptedCayleyMetriplectic
import InfoGeometry.SuperGrassmannian.SuperMetriplecticGrassmannian
import InfoGeometry.Nuclear.RelativisticNambuPeirceKreinRHB
import InfoGeometry.Nuclear.DualFAMContourCayleyBridge
import InfoGeometry.Canonical.OzakiCantorProfinitePeirceBridge
import InfoGeometry.Canonical.OzakiIICRTExactness
import InfoGeometry.Nuclear.SuperGrassmannianKreinCayleyBridge

set_option autoImplicit false

/-!
# Doubled-Real Krein Metriplectic Cayley Rotor & Ozaki-I/II CRT Peirce Bridge

Minimal zero-duplication synthesis connecting the seven canonical Lean 4.36.0 owners:
- `InfoGeometry.OperatorAlgebra.SymmetryAdaptedCayleyMetriplectic`
- `InfoGeometry.SuperGrassmannian.SuperMetriplecticGrassmannian`
- `InfoGeometry.Nuclear.RelativisticNambuPeirceKreinRHB`
- `InfoGeometry.Nuclear.DualFAMContourCayleyBridge`
- `InfoGeometry.Canonical.OzakiCantorProfinitePeirceBridge`
- `InfoGeometry.Canonical.OzakiIICRTExactness`
- `InfoGeometry.Nuclear.SuperGrassmannianKreinCayleyBridge`

It formalizes:
1. **Sign-Corrected Metriplectic Bracket**: `[Ω_eff, R] = -[R, [R, H]]` for `Ω_eff = [R, H]`,
   `[K, R] - [R, [R, H]] = [K + [R, H], R]`, Cayley generator matching, and the exact discrete
   Cayley retraction tangent difference identity.
2. **$J$-Commutant Symmetrization**: `jSymmetrize J X = (1/2) • (X + J * X * J)` and
   `omegaComm J R H = jSymmetrize J (comm R H)`, proving `[Ω_comm, J] = 0`,
   `Ω_comm^♯ = Ω_comm⋆ = -Ω_comm`, trace energy descent `τ (H * [Ω_comm, R]) ≤ 0` even when
   `[H, J] ≠ 0`, strict descent, the `Ω_eff` `J`-commuting trace guard, and simultaneous Cayley
   unitarity, Krein-unitarity, `J`-commutation, Grassmannian idempotency, and Dirac `SeaGap` lock.
3. **Cross-Module Unification**: Direct bridges to `SuperGrassmannianKreinCayleyBridge` (metric
   preservation & block Schur LDU), `SuperMetriplecticGrassmannian` (`NambuMat n` trace descent
   and Frobenius norm), `RelativisticNambuPeirceKreinRHB` (`beta4`, `eta_doubled`, `K_parakahler`,
   and `(++, -+, +-, --)` Peirce parity compression), `DualFAMContourCayleyBridge` (TD-RHB Cayley
   lock and resolvent identity), and `OzakiCantorProfinitePeirceBridge` / `OzakiIICRTExactness`
   (GB10 15-modulus CRT Peirce idempotents and Garner exact recovery).
-/

noncomputable section

namespace InfoGeometry.Synthesis.DoubledKreinMetriplecticOzakiBridge

open scoped BigOperators
open Matrix
open InfoGeometry.OperatorAlgebra.SymmetryAdaptedCayleyMetriplectic
open InfoGeometry.SuperGrassmannian
open InfoGeometry.Nuclear.RelativisticNambuPeirceKreinRHB
open InfoGeometry.Nuclear.DualFAMContourCayleyBridge
open InfoGeometry.Canonical.OzakiCantorProfinitePeirceBridge
open InfoGeometry.Canonical.OzakiIICRTExactness

/-! ## Section 1: Sign-Corrected Metriplectic Bracket & Cayley Retraction Tangent -/

section SignCorrectedMetriplectic

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A]

omit [StarRing A] [Algebra ℝ A] in
/-- Left-commutator sign law: `[ [R, H], R ] = -[R, [R, H]]`. -/
theorem comm_left_eq_neg_doubleComm (R H : A) :
    comm (comm R H) R = -doubleComm R H := by
  unfold doubleComm InfoGeometry.OperatorAlgebra.SymmetryAdaptedCayleyMetriplectic.comm
  noncomm_ring

omit [StarRing A] [Algebra ℝ A] in
/-- Sign-corrected metriplectic flow identity:
`[K, R] - [R, [R, H]] = [K + [R, H], R]`. -/
theorem metriplectic_flow_eq_comm_add (K R H : A) :
    comm K R - doubleComm R H = comm (K + comm R H) R := by
  unfold doubleComm InfoGeometry.OperatorAlgebra.SymmetryAdaptedCayleyMetriplectic.comm
  noncomm_ring

omit [StarRing A] in
/-- Cayley descent generator match: for `Ω_tot = K - α • [R, H]`,
`[R, Ω_tot] = [R, K] + α • [[R, H], R] = [R, K] - α • [R, [R, H]]`. -/
theorem cayley_descent_generator_match (K R H : A) (α : ℝ) :
    comm R (K - α • comm R H) = comm R K + α • comm (comm R H) R := by
  unfold InfoGeometry.OperatorAlgebra.SymmetryAdaptedCayleyMetriplectic.comm
  rw [mul_sub, sub_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
  have h1 : R * K - α • (R * (R * H - H * R)) - (K * R - α • ((R * H - H * R) * R)) =
      (R * K - K * R) - (α • (R * (R * H - H * R)) - α • ((R * H - H * R) * R)) := by abel
  rw [h1, ← smul_sub, sub_eq_add_neg, ← smul_neg]
  congr 2
  noncomm_ring

omit [Algebra ℝ A] in
private lemma cayleyTransform_star_mul_one_sub {K inv1pK : A}
    (hR : (1 + K) * inv1pK = 1) (hK : star K = -K) :
    star (cayleyTransform K inv1pK) * (1 - K) = 1 + K := by
  have hstar_1pK : star (1 + K) = 1 - K := by
    rw [star_add, star_one, hK, sub_eq_add_neg]
  have hstar_1mK : star (1 - K) = 1 + K := by
    rw [star_sub, star_one, hK, sub_neg_eq_add]
  have hstar_R : star inv1pK * (1 - K) = 1 := by
    calc
      star inv1pK * (1 - K) = star inv1pK * star (1 + K) := by rw [hstar_1pK]
      _ = star ((1 + K) * inv1pK) := (star_mul _ _).symm
      _ = star 1 := by rw [hR]
      _ = 1 := star_one A
  unfold cayleyTransform
  rw [star_mul, hstar_1mK]
  calc
    star inv1pK * (1 + K) * (1 - K)
        = star inv1pK * ((1 + K) * (1 - K)) := by simp only [mul_assoc]
    _ = star inv1pK * ((1 - K) * (1 + K)) := by
          have hcomm : (1 + K) * (1 - K) = (1 - K) * (1 + K) := by noncomm_ring
          rw [hcomm]
    _ = (star inv1pK * (1 - K)) * (1 + K) := by simp only [mul_assoc]
    _ = 1 * (1 + K) := by rw [hstar_R]
    _ = 1 + K := one_mul _

/-- Exact discrete Cayley retraction difference identity:
`(1 + K) * (C * R * star C - R) * (1 - K) = (2 : ℝ) • [R, K]` for `C = (1 - K) * (1 + K)⁻¹`. -/
theorem cayley_retraction_exact_diff {K inv1pK R : A}
    (hL : inv1pK * (1 + K) = 1) (hR : (1 + K) * inv1pK = 1) (hK : star K = -K) :
    (1 + K) * (cayleyTransform K inv1pK * R * star (cayleyTransform K inv1pK) - R) * (1 - K) =
      (2 : ℝ) • comm R K := by
  have hcomm_inv : cayleyTransform K inv1pK = inv1pK * (1 - K) :=
    cayleyTransform_comm_inv hL hR
  have hleft : (1 + K) * cayleyTransform K inv1pK = 1 - K := by
    rw [hcomm_inv]
    calc
      (1 + K) * (inv1pK * (1 - K)) = ((1 + K) * inv1pK) * (1 - K) := by simp only [mul_assoc]
      _ = 1 * (1 - K) := by rw [hR]
      _ = 1 - K := one_mul _
  have hright : star (cayleyTransform K inv1pK) * (1 - K) = 1 + K :=
    cayleyTransform_star_mul_one_sub hR hK
  calc
    (1 + K) * (cayleyTransform K inv1pK * R * star (cayleyTransform K inv1pK) - R) * (1 - K)
        = ((1 + K) * cayleyTransform K inv1pK) * R * (star (cayleyTransform K inv1pK) * (1 - K)) -
            (1 + K) * R * (1 - K) := by noncomm_ring
    _ = (1 - K) * R * (1 + K) - (1 + K) * R * (1 - K) := by rw [hleft, hright]
    _ = (R * K - K * R) + (R * K - K * R) := by noncomm_ring
    _ = (2 : ℝ) • comm R K := by
          unfold InfoGeometry.OperatorAlgebra.SymmetryAdaptedCayleyMetriplectic.comm
          rw [two_smul]

end SignCorrectedMetriplectic

/-! ## Section 2: `J`-Commutant Symmetrization, Trace Descent & Simultaneous Lock -/

section JCommutantSymmetrization

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A]

omit [StarRing A] in
/-- `J`-commutant symmetrization `jSymmetrize J X := (1 / 2) • (X + J * X * J)`. -/
def jSymmetrize (J X : A) : A := (1 / 2 : ℝ) • (X + J * X * J)

omit [StarRing A] in
/-- `J`-commutant-symmetrized metriplectic rotor generator
`Ω_comm := jSymmetrize J [R, H]`. -/
def omegaComm (J R H : A) : A := jSymmetrize J (comm R H)

omit [StarRing A] in
/-- For any operator `J` commuting with `R` (`J * R = R * J`),
symmetrizing `[R, H]` equals taking the commutator with the symmetrized Hamiltonian:
`Ω_comm = [R, jSymmetrize J H]`. -/
theorem omegaComm_eq_comm_jSymmetrize {J R H : A}
    (hJR : J * R = R * J) :
    omegaComm J R H = comm R (jSymmetrize J H) := by
  unfold omegaComm jSymmetrize InfoGeometry.OperatorAlgebra.SymmetryAdaptedCayleyMetriplectic.comm
  rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_sub]
  congr 1
  have h1 : R * (J * H * J) = J * (R * H) * J := by
    calc
      R * (J * H * J) = (R * J) * H * J := by noncomm_ring
      _ = (J * R) * H * J := by rw [← hJR]
      _ = J * (R * H) * J := by noncomm_ring
  have h2 : (J * H * J) * R = J * (H * R) * J := by
    calc
      (J * H * J) * R = J * H * (J * R) := by noncomm_ring
      _ = J * H * (R * J) := by rw [hJR]
      _ = J * (H * R) * J := by noncomm_ring
  calc
    R * H - H * R + J * (R * H - H * R) * J
        = (R * H + J * (R * H) * J) - (H * R + J * (H * R) * J) := by noncomm_ring
    _ = (R * H + R * (J * H * J)) - (H * R + (J * H * J) * R) := by rw [← h1, ← h2]
    _ = R * (H + J * H * J) - (H + J * H * J) * R := by noncomm_ring

omit [StarRing A] in
/-- `jSymmetrize J X` strictly commutes with `J` whenever `J² = 1`. -/
theorem jSymmetrize_comm_J {J X : A} (hJsq : J * J = 1) :
    J * jSymmetrize J X = jSymmetrize J X * J := by
  unfold jSymmetrize
  rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
  congr 1
  calc
    J * (X + J * X * J) = J * X + (J * J) * X * J := by noncomm_ring
    _ = J * X + 1 * X * J := by rw [hJsq]
    _ = X * J + J * X * 1 := by noncomm_ring
    _ = X * J + J * X * (J * J) := by rw [hJsq]
    _ = (X + J * X * J) * J := by noncomm_ring

omit [StarRing A] in
/-- `Ω_comm = omegaComm J R H` strictly commutes with `J` whenever `J² = 1`. -/
theorem omegaComm_comm_J {J R H : A} (hJsq : J * J = 1) :
    J * omegaComm J R H = omegaComm J R H * J :=
  jSymmetrize_comm_J hJsq

private lemma star_half_smul (X : A) :
    star ((1 / 2 : ℝ) • X) = (1 / 2 : ℝ) • star X := by
  have h2 : (1 / 2 : ℝ) • (star ((1 / 2 : ℝ) • X) + star ((1 / 2 : ℝ) • X)) =
      star ((1 / 2 : ℝ) • X) := by
    rw [← two_smul ℝ, smul_smul]
    norm_num
  calc
    star ((1 / 2 : ℝ) • X)
        = (1 / 2 : ℝ) • (star ((1 / 2 : ℝ) • X) + star ((1 / 2 : ℝ) • X)) := h2.symm
    _ = (1 / 2 : ℝ) • star ((1 / 2 : ℝ) • X + (1 / 2 : ℝ) • X) := by rw [star_add]
    _ = (1 / 2 : ℝ) • star X := by
          congr 2
          rw [← two_smul ℝ, smul_smul]
          norm_num

private lemma kreinAdjoint_half_smul (J X : A) :
    kreinAdjoint J ((1 / 2 : ℝ) • X) = (1 / 2 : ℝ) • kreinAdjoint J X := by
  unfold kreinAdjoint
  rw [star_half_smul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]

/-- Symmetrizing a Krein-self-adjoint operator `H` (`H^♯ = H`) yields a simultaneously
Krein-self-adjoint and Euclidean-self-adjoint operator `jSymmetrize J H`. -/
theorem jSymmetrize_krein_and_star_selfAdjoint {J H : A}
    (hJsq : J * J = 1) (hJstar : star J = J) (hH : kreinAdjoint J H = H) :
    kreinAdjoint J (jSymmetrize J H) = jSymmetrize J H ∧
    star (jSymmetrize J H) = jSymmetrize J H := by
  have hJHJ : kreinAdjoint J (J * H * J) = J * H * J := by
    calc
      kreinAdjoint J (J * H * J)
          = J * (star J * (star H * star J)) * J := by
              unfold kreinAdjoint
              rw [star_mul, star_mul]
      _ = J * (J * star H * J) * J := by rw [hJstar]; noncomm_ring
      _ = J * kreinAdjoint J H * J := rfl
      _ = J * H * J := by rw [hH]
  have hksym : kreinAdjoint J (jSymmetrize J H) = jSymmetrize J H := by
    unfold jSymmetrize
    rw [kreinAdjoint_half_smul, kreinAdjoint_add, hH, hJHJ]
  have hcommJ : J * jSymmetrize J H = jSymmetrize J H * J := jSymmetrize_comm_J hJsq
  have hstar : star (jSymmetrize J H) = jSymmetrize J H := by
    calc
      star (jSymmetrize J H)
          = (J * J) * star (jSymmetrize J H) * (J * J) := by rw [hJsq]; noncomm_ring
      _ = J * kreinAdjoint J (jSymmetrize J H) * J := by
            unfold kreinAdjoint
            noncomm_ring
      _ = J * jSymmetrize J H * J := by rw [hksym]
      _ = jSymmetrize J H * (J * J) := by rw [hcommJ]; noncomm_ring
      _ = jSymmetrize J H := by rw [hJsq, mul_one]
  exact ⟨hksym, hstar⟩

/-- `Ω_comm = omegaComm J R H` is simultaneously Krein-skew (`Ω_comm^♯ = -Ω_comm`) and
Euclidean skew-adjoint (`star Ω_comm = -Ω_comm`). -/
theorem omegaComm_krein_and_star_skew {J R H : A}
    (hJsq : J * J = 1) (hJstar : star J = J) (hJR : J * R = R * J)
    (hR : kreinAdjoint J R = R) (hH : kreinAdjoint J H = H) :
    kreinAdjoint J (omegaComm J R H) = -omegaComm J R H ∧
    star (omegaComm J R H) = -omegaComm J R H := by
  have heq : omegaComm J R H = comm R (jSymmetrize J H) :=
    omegaComm_eq_comm_jSymmetrize hJR
  have hHe := (jSymmetrize_krein_and_star_selfAdjoint hJsq hJstar hH).1
  have hkskew : kreinAdjoint J (omegaComm J R H) = -omegaComm J R H := by
    rw [heq]
    exact krein_boost_comm_is_skew hJsq hR hHe
  have hcommJ : J * omegaComm J R H = omegaComm J R H * J := omegaComm_comm_J hJsq
  have hstar : star (omegaComm J R H) = -omegaComm J R H := by
    calc
      star (omegaComm J R H)
          = (J * J) * star (omegaComm J R H) * (J * J) := by rw [hJsq]; noncomm_ring
      _ = J * kreinAdjoint J (omegaComm J R H) * J := by
            unfold kreinAdjoint
            noncomm_ring
      _ = J * (-omegaComm J R H) * J := by rw [hkskew]
      _ = -(J * omegaComm J R H * J) := by noncomm_ring
      _ = -(omegaComm J R H * (J * J)) := by rw [hcommJ]; noncomm_ring
      _ = -omegaComm J R H := by rw [hJsq, mul_one]
  exact ⟨hkskew, hstar⟩

omit [StarRing A] in
/-- Energy expectation invariance under `J`-symmetrization of the Hamiltonian whenever `[R, J] = 0`:
`τ (jSymmetrize J H * R) = τ (H * R)`. -/
theorem jSymmetrize_trace_eq (τ : A →ₗ[ℝ] ℝ)
    (hcyc : ∀ X Y : A, τ (X * Y) = τ (Y * X))
    {J R H : A} (hJsq : J * J = 1) (hJR : J * R = R * J) :
    τ (jSymmetrize J H * R) = τ (H * R) := by
  have hJHJR : τ ((J * H * J) * R) = τ (H * R) := by
    calc
      τ ((J * H * J) * R)
          = τ (J * (H * (J * R))) := by noncomm_ring
      _ = τ ((H * (J * R)) * J) := hcyc J (H * (J * R))
      _ = τ ((H * (R * J)) * J) := by rw [hJR]
      _ = τ (H * R * (J * J)) := by noncomm_ring
      _ = τ (H * R) := by rw [hJsq, mul_one]
  unfold jSymmetrize
  rw [Algebra.smul_mul_assoc, map_smul, add_mul, map_add, hJHJR, smul_eq_mul]
  ring

/-- **Symmetric Energy-Descent Law for `Ω_comm` (even when `[H, J] ≠ 0`)**:
Under `[R, J] = 0`, `R⋆ = R`, and `H^♯ = H`, the symmetrized generator `Ω_comm` satisfies
`τ (H * [Ω_comm, R]) = -τ (Ω_comm⋆ * Ω_comm) ≤ 0`. -/
theorem omegaComm_trace_descent (τ : A →ₗ[ℝ] ℝ)
    (hcyc : ∀ X Y : A, τ (X * Y) = τ (Y * X))
    (hpos : ∀ X : A, 0 ≤ τ (star X * X))
    {J R H : A} (hJsq : J * J = 1) (hJstar : star J = J)
    (hJR : J * R = R * J) (hR : star R = R) (hH : kreinAdjoint J H = H) :
    τ (H * comm (omegaComm J R H) R) = -τ (star (omegaComm J R H) * omegaComm J R H) ∧
    τ (H * comm (omegaComm J R H) R) ≤ 0 := by
  have hR_krein : kreinAdjoint J R = R := by
    unfold kreinAdjoint
    calc
      J * star R * J = J * R * J := by rw [hR]
      _ = R * (J * J) := by rw [hJR]; noncomm_ring
      _ = R := by rw [hJsq, mul_one]
  have hΩ_skew : star (omegaComm J R H) = -omegaComm J R H :=
    (omegaComm_krein_and_star_skew hJsq hJstar hJR hR_krein hH).2
  have hΩ_commJ : J * omegaComm J R H = omegaComm J R H * J :=
    omegaComm_comm_J hJsq
  have h_cyclic : τ (H * comm (omegaComm J R H) R) = τ (comm R H * omegaComm J R H) := by
    unfold InfoGeometry.OperatorAlgebra.SymmetryAdaptedCayleyMetriplectic.comm
    have ha : H * (omegaComm J R H * R - R * omegaComm J R H) =
        (H * omegaComm J R H) * R - (H * R) * omegaComm J R H := by noncomm_ring
    rw [ha, map_sub, hcyc (H * omegaComm J R H) R, ← map_sub]
    have hb : R * (H * omegaComm J R H) - (H * R) * omegaComm J R H =
        (R * H - H * R) * omegaComm J R H := by noncomm_ring
    rw [hb]
  have h_conj : τ ((J * comm R H * J) * omegaComm J R H) = τ (comm R H * omegaComm J R H) := by
    calc
      τ ((J * comm R H * J) * omegaComm J R H)
          = τ (J * (comm R H * (J * omegaComm J R H))) := by noncomm_ring
      _ = τ (J * (comm R H * (omegaComm J R H * J))) := by rw [hΩ_commJ]
      _ = τ ((comm R H * (omegaComm J R H * J)) * J) := hcyc J _
      _ = τ ((comm R H * omegaComm J R H) * (J * J)) := by noncomm_ring
      _ = τ (comm R H * omegaComm J R H) := by rw [hJsq, mul_one]
  have h_sq : τ (omegaComm J R H * omegaComm J R H) = τ (comm R H * omegaComm J R H) := by
    conv_lhs => arg 2; arg 1; unfold omegaComm jSymmetrize
    rw [Algebra.smul_mul_assoc, map_smul, add_mul, map_add, h_conj, smul_eq_mul]
    ring
  have h_neg : τ (omegaComm J R H * omegaComm J R H) =
      -τ (star (omegaComm J R H) * omegaComm J R H) := by
    rw [hΩ_skew]
    have hc : -omegaComm J R H * omegaComm J R H = -(omegaComm J R H * omegaComm J R H) := by
      noncomm_ring
    rw [hc, map_neg, neg_neg]
  have h_eq : τ (H * comm (omegaComm J R H) R) =
      -τ (star (omegaComm J R H) * omegaComm J R H) :=
    h_cyclic.trans (h_sq.symm.trans h_neg)
  refine ⟨h_eq, ?_⟩
  rw [h_eq]
  exact neg_nonpos.mpr (hpos (omegaComm J R H))

/-- **Guard 1 (`Ω_eff` Trace Descent under `[Ω_eff, J] = 0`)**:
If `Ω_eff = [R, H]` commutes with `J` (without requiring `[H, J] = 0`), then
`Ω_eff⋆ = -Ω_eff` and `τ (H * [Ω_eff, R]) = τ (Ω_eff²) = -τ (Ω_eff⋆ * Ω_eff) ≤ 0`. -/
theorem omegaEff_trace_descent_of_comm_J (τ : A →ₗ[ℝ] ℝ)
    (hcyc : ∀ X Y : A, τ (X * Y) = τ (Y * X))
    (hpos : ∀ X : A, 0 ≤ τ (star X * X))
    {J R H : A} (hJsq : J * J = 1) (hJstar : star J = J)
    (hR : kreinAdjoint J R = R) (hH : kreinAdjoint J H = H)
    (hΩJ : J * comm R H = comm R H * J) :
    star (comm R H) = -comm R H ∧
    τ (H * comm (comm R H) R) = τ (comm R H * comm R H) ∧
    τ (H * comm (comm R H) R) = -τ (star (comm R H) * comm R H) ∧
    τ (H * comm (comm R H) R) ≤ 0 := by
  have hkskew : kreinAdjoint J (comm R H) = -comm R H :=
    krein_boost_comm_is_skew hJsq hR hH
  have h_neg_star : -star (comm R H) = comm R H := by
    calc
      -star (comm R H) = star (-comm R H) := (star_neg _).symm
      _ = star (kreinAdjoint J (comm R H)) := by rw [hkskew]
      _ = star (J * star (comm R H) * J) := rfl
      _ = star J * star (star (comm R H)) * star J := by rw [star_mul, star_mul, mul_assoc]
      _ = J * comm R H * J := by rw [hJstar, star_star]
      _ = comm R H * (J * J) := by rw [hΩJ]; noncomm_ring
      _ = comm R H := by rw [hJsq, mul_one]
  have hstar : star (comm R H) = -comm R H := neg_eq_iff_eq_neg.mp h_neg_star
  have htr_sq : τ (H * comm (comm R H) R) = τ (comm R H * comm R H) := by
    unfold InfoGeometry.OperatorAlgebra.SymmetryAdaptedCayleyMetriplectic.comm
    have ha : H * ((R * H - H * R) * R - R * (R * H - H * R)) =
        (H * (R * H - H * R)) * R - (H * R) * (R * H - H * R) := by noncomm_ring
    rw [ha, map_sub, hcyc (H * (R * H - H * R)) R, ← map_sub]
    have hb : R * (H * (R * H - H * R)) - H * R * (R * H - H * R) =
        (R * H - H * R) * (R * H - H * R) := by noncomm_ring
    rw [hb]
  have htr_neg : τ (H * comm (comm R H) R) = -τ (star (comm R H) * comm R H) := by
    rw [htr_sq, hstar]
    have hc : -comm R H * comm R H = -(comm R H * comm R H) := by noncomm_ring
    rw [hc, map_neg, neg_neg]
  refine ⟨hstar, htr_sq, htr_neg, ?_⟩
  rw [htr_neg]
  exact neg_nonpos.mpr (hpos (comm R H))

/-- Strict energy descent whenever `Ω_comm` has strictly positive Frobenius norm squared. -/
theorem omegaComm_trace_strict_descent (τ : A →ₗ[ℝ] ℝ)
    (hcyc : ∀ X Y : A, τ (X * Y) = τ (Y * X))
    (hpos : ∀ X : A, 0 ≤ τ (star X * X))
    {J R H : A} (hJsq : J * J = 1) (hJstar : star J = J)
    (hJR : J * R = R * J) (hR : star R = R) (hH : kreinAdjoint J H = H)
    (hstrict : 0 < τ (star (omegaComm J R H) * omegaComm J R H)) :
    τ (H * comm (omegaComm J R H) R) < 0 := by
  rw [(omegaComm_trace_descent τ hcyc hpos hJsq hJstar hJR hR hH).1]
  exact neg_lt_zero.mpr hstrict

section StarModuleCayleyLock

variable [StarModule ℝ A]

/-- Specialization of `cayley_retraction_exact_diff` to the pure `Ω_comm` descent step
`K = -(τ / 2) • omegaComm J R H`, yielding `τ • [Ω_comm, R] = -(τ • [R, [R, H_comm]])`. -/
theorem cayley_retraction_omegaComm_exact_diff {J R H inv1pK : A} (τ : ℝ)
    (hJsq : J * J = 1) (hJstar : star J = J) (hJR : J * R = R * J)
    (hR : kreinAdjoint J R = R) (hH : kreinAdjoint J H = H)
    (hL : inv1pK * (1 + (-(τ / 2 : ℝ) • omegaComm J R H)) = 1)
    (hRinv : (1 + (-(τ / 2 : ℝ) • omegaComm J R H)) * inv1pK = 1) :
    let K := -(τ / 2 : ℝ) • omegaComm J R H
    let C := cayleyTransform K inv1pK
    (1 + K) * (C * R * star C - R) * (1 - K) = τ • comm (omegaComm J R H) R ∧
    τ • comm (omegaComm J R H) R = -(τ • doubleComm R (jSymmetrize J H)) := by
  intro K C
  have hΩstar : star (omegaComm J R H) = -omegaComm J R H :=
    (omegaComm_krein_and_star_skew hJsq hJstar hJR hR hH).2
  have hKstar : star K = -K := by
    dsimp [K]
    rw [star_smul, star_trivial, hΩstar, smul_neg, neg_smul, neg_neg]
  have hdiff := cayley_retraction_exact_diff (R := R) hL hRinv hKstar
  have h2comm : (2 : ℝ) • comm R K = τ • comm (omegaComm J R H) R := by
    dsimp [K]
    unfold InfoGeometry.OperatorAlgebra.SymmetryAdaptedCayleyMetriplectic.comm
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_sub, smul_smul]
    have hcoeff : (2 : ℝ) * -(τ / 2) = -τ := by ring
    rw [hcoeff, neg_smul, ← smul_neg]
    congr 1
    noncomm_ring
  refine ⟨hdiff.trans h2comm, ?_⟩
  rw [omegaComm_eq_comm_jSymmetrize hJR, comm_left_eq_neg_doubleComm, smul_neg]

/-- **Simultaneous Cayley Rotor Algebraic Lock (`Ω_tot = K_s - α • Ω_comm`)**:
Simultaneously certifies Euclidean unitarity, Krein-unitarity, `J`-commutation, Grassmannian
idempotency `R'² = R'`, Euclidean & Krein self-adjointness `R'⋆ = R'^♯ = R'`, `[J, R'] = 0`,
and Dirac-sea orthogonality `R' * P_sea = 0`. -/
theorem omegaComm_cayley_simultaneous_lock {J K_s R H P_sea inv1pΩ : A} (α : ℝ)
    (hJsq : J * J = 1) (hJstar : star J = J) (hH : kreinAdjoint J H = H)
    (hRidem : R * R = R) (hRstar : star R = R) (hJR : J * R = R * J)
    (hRsea : R * P_sea = 0) (hPksym : kreinAdjoint J P_sea = P_sea)
    (hJKs : J * K_s = K_s * J) (hKs_star : star K_s = -K_s)
    (hPΩ : P_sea * (K_s - α • omegaComm J R H) = (K_s - α • omegaComm J R H) * P_sea)
    (hL : inv1pΩ * (1 + (K_s - α • omegaComm J R H)) = 1)
    (hRinv : (1 + (K_s - α • omegaComm J R H)) * inv1pΩ = 1) :
    let Ω_tot := K_s - α • omegaComm J R H
    let C := cayleyTransform Ω_tot inv1pΩ
    let R' := C * R * kreinAdjoint J C
    (C * star C = 1 ∧ star C * C = 1) ∧
    (C * kreinAdjoint J C = 1 ∧ kreinAdjoint J C * C = 1) ∧
    J * C = C * J ∧
    (R' * R' = R' ∧ star R' = R' ∧ kreinAdjoint J R' = R' ∧
      J * R' = R' * J ∧ R' * P_sea = 0) := by
  intro Ω_tot C R'
  have hR_krein : kreinAdjoint J R = R := by
    unfold kreinAdjoint
    calc
      J * star R * J = J * R * J := by rw [hRstar]
      _ = R * (J * J) := by rw [hJR]; noncomm_ring
      _ = R := by rw [hJsq, mul_one]
  have hΩ_skew := omegaComm_krein_and_star_skew hJsq hJstar hJR hR_krein hH
  have hΩ_commJ : J * omegaComm J R H = omegaComm J R H * J := omegaComm_comm_J hJsq
  have hΩtot_star : star Ω_tot = -Ω_tot := by
    dsimp [Ω_tot]
    rw [star_sub, hKs_star, star_smul, star_trivial, hΩ_skew.2, smul_neg, sub_neg_eq_add]
    abel
  have hΩtot_commJ : J * Ω_tot = Ω_tot * J := by
    dsimp [Ω_tot]
    rw [mul_sub, sub_mul, hJKs, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hΩ_commJ]
  have hΩtot_krein : kreinAdjoint J Ω_tot = -Ω_tot := by
    unfold kreinAdjoint
    calc
      J * star Ω_tot * J = J * (-Ω_tot) * J := by rw [hΩtot_star]
      _ = -(J * Ω_tot * J) := by noncomm_ring
      _ = -(Ω_tot * (J * J)) := by rw [hΩtot_commJ]; noncomm_ring
      _ = -Ω_tot := by rw [hJsq, mul_one]
  have hCu : C * star C = 1 ∧ star C * C = 1 :=
    cayleyTransform_unitary hΩtot_star hL hRinv
  have hCku : C * kreinAdjoint J C = 1 ∧ kreinAdjoint J C * C = 1 :=
    cayleyTransform_krein_unitary hJsq hΩtot_krein hL hRinv
  have hJC : J * C = C * J :=
    cayleyTransform_comm_symmetry hΩtot_commJ hL hRinv
  have hPC : P_sea * C = C * P_sea :=
    cayleyTransform_comm_symmetry hPΩ hL hRinv
  have hLock := krein_cayley_preserves_grassmannian_and_seagap
    hJsq hJstar hCku.2 hRidem hR_krein hJC hJR hPC hPksym hRsea
  have hJCstar : J * star C = star C * J := by
    calc
      J * star C = star J * star C := by rw [hJstar]
      _ = star (C * J) := (star_mul C J).symm
      _ = star (J * C) := by rw [hJC]
      _ = star C * star J := star_mul J C
      _ = star C * J := by rw [hJstar]
  have hC_krein_eq_star : kreinAdjoint J C = star C := by
    unfold kreinAdjoint
    calc
      J * star C * J = (star C * J) * J := by rw [hJCstar]
      _ = star C * (J * J) := by noncomm_ring
      _ = star C := by rw [hJsq, mul_one]
  have hR'_star : star R' = R' := by
    dsimp [R']
    rw [hC_krein_eq_star, star_mul, star_mul, star_star, hRstar, mul_assoc]
  exact ⟨hCu, hCku, hJC, hLock.1, hR'_star, hLock.2.1, hLock.2.2.1, hLock.2.2.2⟩

/-- Pure `Ω_comm` descent specialization (`K_s = 0`, `α = -(τ₀ / 2 : ℝ)`) of
`omegaComm_cayley_simultaneous_lock`. -/
theorem omegaComm_cayley_descent_lock {J R H P_sea inv1pΩ : A} (τ₀ : ℝ)
    (hJsq : J * J = 1) (hJstar : star J = J) (hH : kreinAdjoint J H = H)
    (hRidem : R * R = R) (hRstar : star R = R) (hJR : J * R = R * J)
    (hRsea : R * P_sea = 0) (hPksym : kreinAdjoint J P_sea = P_sea)
    (hPΩ : P_sea * omegaComm J R H = omegaComm J R H * P_sea)
    (hL : inv1pΩ * (1 + (-(τ₀ / 2 : ℝ) • omegaComm J R H)) = 1)
    (hRinv : (1 + (-(τ₀ / 2 : ℝ) • omegaComm J R H)) * inv1pΩ = 1) :
    let Ω_desc := -(τ₀ / 2 : ℝ) • omegaComm J R H
    let C := cayleyTransform Ω_desc inv1pΩ
    let R' := C * R * kreinAdjoint J C
    (C * star C = 1 ∧ star C * C = 1) ∧
    (C * kreinAdjoint J C = 1 ∧ kreinAdjoint J C * C = 1) ∧
    J * C = C * J ∧
    (R' * R' = R' ∧ star R' = R' ∧ kreinAdjoint J R' = R' ∧
      J * R' = R' * J ∧ R' * P_sea = 0) := by
  have hPΩ0 : P_sea * ((0 : A) - (τ₀ / 2 : ℝ) • omegaComm J R H) =
      ((0 : A) - (τ₀ / 2 : ℝ) • omegaComm J R H) * P_sea := by
    rw [zero_sub, mul_neg, neg_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hPΩ]
  have hL0 : inv1pΩ * (1 + ((0 : A) - (τ₀ / 2 : ℝ) • omegaComm J R H)) = 1 := by
    simpa [zero_sub, neg_smul] using hL
  have hR0 : (1 + ((0 : A) - (τ₀ / 2 : ℝ) • omegaComm J R H)) * inv1pΩ = 1 := by
    simpa [zero_sub, neg_smul] using hRinv
  simpa [zero_sub, neg_smul] using
    omegaComm_cayley_simultaneous_lock (J := J) (K_s := (0 : A)) (R := R) (H := H)
      (P_sea := P_sea) (inv1pΩ := inv1pΩ) (τ₀ / 2 : ℝ)
      hJsq hJstar hH hRidem hRstar hJR hRsea hPksym
      (by simp) (by simp) hPΩ0 hL0 hR0

end StarModuleCayleyLock

end JCommutantSymmetrization

/-! ## Section 3: Cross-Module Unifying Bridges to All 7 Preexisting Owners -/

section SuperGrassmannianKreinCayleyBridgeLink

/-- Definitionally identifies `SuperGrassmannianKreinCayleyBridge.cayley` with
`SymmetryAdaptedCayleyMetriplectic.cayleyTransform`. -/
theorem cayley_bridge_eq {A : Type*} [Ring A] (Ω inv1pΩ : A) :
    InfoGeometry.Nuclear.SuperGrassmannianKreinCayleyBridge.cayley Ω inv1pΩ =
      cayleyTransform Ω inv1pΩ :=
  rfl

/-- Equivalence between `G`-skewness (`G * Ω + Ω⋆ * G = 0`) and Krein-skewness
(`kreinAdjoint G Ω = -Ω`) for any involutive metric `G² = 1`. -/
theorem gSkew_iff_kreinAdjoint_skew {A : Type*} [Ring A] [StarRing A] {G Ω : A}
    (hGsq : G * G = 1) :
    G * Ω + star Ω * G = 0 ↔ kreinAdjoint G Ω = -Ω := by
  constructor
  · intro h
    have hs : star Ω * G = -(G * Ω) := eq_neg_of_add_eq_zero_right h
    unfold kreinAdjoint
    calc
      G * star Ω * G = G * (star Ω * G) := by noncomm_ring
      _ = G * (-(G * Ω)) := by rw [hs]
      _ = -(G * G * Ω) := by noncomm_ring
      _ = -Ω := by rw [hGsq, one_mul]
  · intro hk
    have h1 : G * kreinAdjoint G Ω = G * (-Ω) := congrArg (G * ·) hk
    have h2 : G * kreinAdjoint G Ω = star Ω * G := by
      unfold kreinAdjoint
      calc
        G * (G * star Ω * G) = (G * G) * star Ω * G := by noncomm_ring
        _ = star Ω * G := by rw [hGsq, one_mul]
    rw [h2] at h1
    rw [h1]
    noncomm_ring

/-- Connects `omegaComm` directly to `SuperGrassmannianKreinCayleyBridge.krein_cayley_preserves_metric`,
`krein_cayley_comm_complex_structure`, `krein_cayley_preserves_super_idempotency`, and
`block_supermatrix_ldu_schur`. -/
theorem omegaComm_krein_cayley_metric_preserved {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    {J R H inv1pΩ a b c : A}
    (hJsq : J * J = 1) (hJstar : star J = J) (hJR : J * R = R * J)
    (hR : kreinAdjoint J R = R) (hH : kreinAdjoint J H = H)
    (hRidem : R * R = R)
    (hL : inv1pΩ * (1 + omegaComm J R H) = 1)
    (hRinv : (1 + omegaComm J R H) * inv1pΩ = 1) :
    let Ω := omegaComm J R H
    let C := cayleyTransform Ω inv1pΩ
    J * Ω + star Ω * J = 0 ∧
    star C * J * C = J ∧
    J * C = C * J ∧
    (∀ Cinv : A, Cinv * C = 1 → (C * R * Cinv) * (C * R * Cinv) = C * R * Cinv) ∧
    (!![1, b * inv1pΩ; 0, 1] : Matrix (Fin 2) (Fin 2) A) *
      !![a - b * inv1pΩ * c, 0; 0, 1 + Ω] *
      !![1, 0; inv1pΩ * c, 1] =
    !![a, b; c, 1 + Ω] := by
  intro Ω C
  have hkskew : kreinAdjoint J Ω = -Ω :=
    (omegaComm_krein_and_star_skew hJsq hJstar hJR hR hH).1
  have hGskew : J * Ω + star Ω * J = 0 :=
    (gSkew_iff_kreinAdjoint_skew hJsq).mpr hkskew
  have hmetric : star C * J * C = J := by
    dsimp only [C]
    rw [← cayley_bridge_eq Ω inv1pΩ]
    exact InfoGeometry.Nuclear.SuperGrassmannianKreinCayleyBridge.krein_cayley_preserves_metric
      hGskew hRinv
  have hJC : J * C = C * J := by
    dsimp only [C]
    rw [← cayley_bridge_eq Ω inv1pΩ]
    exact InfoGeometry.Nuclear.SuperGrassmannianKreinCayleyBridge.krein_cayley_comm_complex_structure
      (omegaComm_comm_J hJsq) hL hRinv
  have hschur :=
    InfoGeometry.Nuclear.SuperGrassmannianKreinCayleyBridge.block_supermatrix_ldu_schur
      a b c (1 + Ω) inv1pΩ hRinv hL
  have hidem : ∀ Cinv : A, Cinv * C = 1 → (C * R * Cinv) * (C * R * Cinv) = C * R * Cinv :=
    fun _ hCL =>
      InfoGeometry.Nuclear.SuperGrassmannianKreinCayleyBridge.krein_cayley_preserves_super_idempotency
        hCL hRidem
  exact ⟨hGskew, hmetric, hJC, hidem, hschur⟩

end SuperGrassmannianKreinCayleyBridgeLink

section SuperMetriplecticGrassmannianLink

/-- Real trace linear functional on `NambuMat n = Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ`. -/
def nambuTraceLinearMap (n : ℕ) : NambuMat n →ₗ[ℝ] ℝ where
  toFun := Matrix.trace
  map_add' := Matrix.trace_add
  map_smul' c X := by
    rw [Matrix.trace_smul]
    rfl

/-- On `NambuMat n`, `Tr(X⋆ * X)` equals the Frobenius inner product `frobInner X X`. -/
theorem nambuTrace_star_mul_self (n : ℕ) (X : NambuMat n) :
    nambuTraceLinearMap n (star X * X) = frobInner X X := by
  have hstar : star X = Xᵀ := by
    ext i j
    simp [Matrix.star_apply]
  change (star X * X).trace = frobInner X X
  rw [hstar]
  rfl

/-- Positivity of the trace inner product `0 ≤ Tr(X⋆ * X)` on `NambuMat n`. -/
theorem nambuTrace_star_mul_self_nonneg (n : ℕ) (X : NambuMat n) :
    0 ≤ nambuTraceLinearMap n (star X * X) := by
  rw [nambuTrace_star_mul_self]
  exact frobInner_self_nonneg X

/-- Explicit non-commutativity witness on `NambuMat n` (`2n × 2n` real matrices) for `1 ≤ n`. -/
theorem nambuMat_noncomm_witness {n : ℕ} (hn : 1 ≤ n) :
    ∃ X Y : NambuMat n, X * Y ≠ Y * X := by
  let i₀ : Fin n ⊕ Fin n := Sum.inl ⟨0, hn⟩
  let i₁ : Fin n ⊕ Fin n := Sum.inr ⟨0, hn⟩
  have hi : i₀ ≠ i₁ := by simp [i₀, i₁]
  let X : NambuMat n := fun i j => if i = i₀ ∧ j = i₁ then 1 else 0
  let Y : NambuMat n := fun i j => if i = i₁ ∧ j = i₀ then 1 else 0
  have hXY : (X * Y) i₀ i₀ = 1 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single i₁]
    · simp [X, Y, i₀, i₁]
    · intro k _ hk
      simp [X, i₀, i₁, hk]
    · simp
  have hYX : (Y * X) i₀ i₀ = 0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    simp [X, Y, i₀, i₁, hi]
  refine ⟨X, Y, ?_⟩
  intro heq
  have hval := congrArg (fun M : NambuMat n => M i₀ i₀) heq
  rw [hXY, hYX] at hval
  exact one_ne_zero hval

/-- Instantiation of `omegaComm_trace_descent` onto `NambuMat n` connecting directly to
`SuperMetriplecticGrassmannian.frobInner`. -/
theorem nambuMat_omegaComm_energy_descent {n : ℕ} {J R H : NambuMat n}
    (hJsq : J * J = 1) (hJstar : star J = J)
    (hJR : J * R = R * J) (hR : star R = R) (hH : kreinAdjoint J H = H) :
    nambuTraceLinearMap n (H * comm (omegaComm J R H) R) =
      -frobInner (omegaComm J R H) (omegaComm J R H) ∧
    nambuTraceLinearMap n (H * comm (omegaComm J R H) R) ≤ 0 := by
  have hcyc : ∀ X Y : NambuMat n, nambuTraceLinearMap n (X * Y) = nambuTraceLinearMap n (Y * X) :=
    Matrix.trace_mul_comm
  have hdesc := omegaComm_trace_descent (nambuTraceLinearMap n) hcyc
    (nambuTrace_star_mul_self_nonneg n) hJsq hJstar hJR hR hH
  rw [nambuTrace_star_mul_self] at hdesc
  exact hdesc

end SuperMetriplecticGrassmannianLink

section RelativisticNambuPeirceKreinRHBLink

/-- Explicit non-commutativity witness on `Matrix (Fin 4) (Fin 4) ℝ`. -/
theorem nambu4_real_noncomm_witness :
    ∃ X Y : Matrix (Fin 4) (Fin 4) ℝ, X * Y ≠ Y * X :=
  nambu4_matrix_noncomm_witness

/-- `beta4` on `Matrix (Fin 4) (Fin 4) ℝ` is a self-adjoint Krein involution (`J² = 1`, `J⋆ = J`). -/
theorem beta4_krein_symmetry :
    (beta4 : Matrix (Fin 4) (Fin 4) ℝ) * beta4 = 1 ∧
    star (beta4 : Matrix (Fin 4) (Fin 4) ℝ) = beta4 := by
  refine ⟨beta4_sq, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [beta4, Matrix.star_apply]

/-- `eta_doubled η` satisfies `J² = 1` and `J⋆ = J` whenever `η² = 1` and `η⋆ = η`. -/
theorem eta_doubled_krein_symmetry {A : Type*} [Ring A] [StarRing A] {η : A}
    (hηsq : η * η = 1) (hηstar : star η = η) :
    eta_doubled η * eta_doubled η = 1 ∧ star (eta_doubled η) = eta_doubled η := by
  refine ⟨eta_doubled_sq hηsq, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [eta_doubled, Matrix.star_apply, hηstar]

/-- `K_parakahler η` satisfies `K² = 1` and `K⋆ = K` whenever `η² = 1` and `η⋆ = η`. -/
theorem K_parakahler_krein_symmetry {A : Type*} [Ring A] [StarRing A] {η : A}
    (hηsq : η * η = 1) (hηstar : star η = η) :
    K_parakahler η * K_parakahler η = 1 ∧ star (K_parakahler η) = K_parakahler η := by
  refine ⟨K_parakahler_sq hηsq, ?_⟩
  have hK : K_parakahler η = !![0, η; η, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [K_parakahler, J_doubled, eta_doubled, eta_conj, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hK]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply, hηstar]

/-- `J`-commutant symmetrization under `beta4` compresses any `4 × 4` Nambu-Dirac operator
onto the `(++, +-)` and `(-+, --)` Peirce parity sectors from `peirce4_ortho` and
`peirce4_complete`. -/
theorem jSymmetrize_beta4_eq_peirce4_even (X : Matrix (Fin 4) (Fin 4) ℝ) :
    let P_pos : Matrix (Fin 4) (Fin 4) ℝ := pPP + pPM
    let P_neg : Matrix (Fin 4) (Fin 4) ℝ := pMP + pMM
    P_pos + P_neg = 1 ∧
    P_pos * P_neg = 0 ∧
    jSymmetrize (beta4 : Matrix (Fin 4) (Fin 4) ℝ) X =
      P_pos * X * P_pos + P_neg * X * P_neg := by
  intro P_pos P_neg
  have hcomp : P_pos + P_neg = 1 := by
    dsimp [P_pos, P_neg]
    calc
      pPP + pPM + (pMP + pMM) = pPP + pMP + pPM + pMM := by abel
      _ = 1 := peirce4_complete
  have horth : P_pos * P_neg = 0 := by
    have h4 := (peirce4_ortho (A := ℝ))
    have hPM_MP : (pPM : Matrix (Fin 4) (Fin 4) ℝ) * pMP = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [pPM, pMP, Matrix.mul_apply, Fin.sum_univ_four]
    calc
      P_pos * P_neg
          = ((pPP : Matrix (Fin 4) (Fin 4) ℝ) + pPM) * (pMP + pMM) := rfl
      _ = (pPP : Matrix (Fin 4) (Fin 4) ℝ) * pMP + (pPP : Matrix (Fin 4) (Fin 4) ℝ) * pMM +
            (pPM : Matrix (Fin 4) (Fin 4) ℝ) * pMP + (pPM : Matrix (Fin 4) (Fin 4) ℝ) * pMM := by
          noncomm_ring
      _ = 0 + 0 + 0 + 0 := by
          rw [h4.1, h4.2.2.1, hPM_MP, h4.2.2.2.2.2]
      _ = 0 := by simp
  have hbeta : (beta4 : Matrix (Fin 4) (Fin 4) ℝ) = P_pos - P_neg := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P_pos, P_neg, beta4, pPP, pMP, pPM, pMM]
  have hsym : jSymmetrize (beta4 : Matrix (Fin 4) (Fin 4) ℝ) X =
      P_pos * X * P_pos + P_neg * X * P_neg := by
    unfold jSymmetrize
    have hX : X = (P_pos + P_neg) * X * (P_pos + P_neg) := by rw [hcomp, one_mul, mul_one]
    have h1 : X + beta4 * X * beta4 = (2 : ℝ) • (P_pos * X * P_pos + P_neg * X * P_neg) := by
      conv_lhs => arg 1; rw [hX]
      rw [hbeta, two_smul]
      noncomm_ring
    rw [h1, smul_smul]
    norm_num
  exact ⟨hcomp, horth, hsym⟩

/-- Instantiates `omegaComm_krein_and_star_skew` on doubled-real `Matrix (Fin 2) (Fin 2) A`
with fundamental symmetry `K_parakahler η` (or `eta_doubled η`). -/
theorem doubledReal_omegaComm_krein_skew {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    {η : A} {R H : Matrix (Fin 2) (Fin 2) A}
    (hηsq : η * η = 1) (hηstar : star η = η)
    (hJR : K_parakahler η * R = R * K_parakahler η)
    (hR : kreinAdjoint (K_parakahler η) R = R)
    (hH : kreinAdjoint (K_parakahler η) H = H) :
    kreinAdjoint (K_parakahler η) (omegaComm (K_parakahler η) R H) =
      -omegaComm (K_parakahler η) R H ∧
    star (omegaComm (K_parakahler η) R H) = -omegaComm (K_parakahler η) R H := by
  have hK := K_parakahler_krein_symmetry hηsq hηstar
  exact omegaComm_krein_and_star_skew hK.1 hK.2 hJR hR hH

end RelativisticNambuPeirceKreinRHBLink

section DualFAMContourCayleyBridgeLink

/-- Connects `DualFAMContourCayleyBridge.cayley_unitary_of_skew`,
`tdrhb_cayley_preserves_idem`, `tdrhb_cayley_preserves_hermitian`,
`tdrhb_cayley_preserves_krein_comm`, and `resolvent_first_identity` to
`cayleyTransform (omegaComm J R H) inv1pΩ`. -/
theorem tdrhb_cayley_omegaComm_lock {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    {J R H inv1pΩ z w H_fam Rz Rw : A}
    (hJsq : J * J = 1) (hJstar : star J = J)
    (hJR : J * R = R * J) (hRstar : star R = R) (hH : kreinAdjoint J H = H)
    (hRidem : R * R = R)
    (hL : inv1pΩ * (1 + omegaComm J R H) = 1)
    (hRinv : (1 + omegaComm J R H) * inv1pΩ = 1)
    (hz : (z - H_fam) * Rz = 1) (hw : Rw * (w - H_fam) = 1) :
    let C := cayleyTransform (omegaComm J R H) inv1pΩ
    (C * star C = 1 ∧ star C * C = 1) ∧
    (C * R * star C) * (C * R * star C) = C * R * star C ∧
    star (C * R * star C) = C * R * star C ∧
    (C * R * star C) * J = J * (C * R * star C) ∧
    Rz - Rw = Rw * ((w - z) * Rz) := by
  intro C
  have hR_krein : kreinAdjoint J R = R := by
    unfold kreinAdjoint
    calc
      J * star R * J = J * R * J := by rw [hRstar]
      _ = R * (J * J) := by rw [hJR]; noncomm_ring
      _ = R := by rw [hJsq, mul_one]
  have hΩstar : star (omegaComm J R H) = -omegaComm J R H :=
    (omegaComm_krein_and_star_skew hJsq hJstar hJR hR_krein hH).2
  have hCu : C * star C = 1 ∧ star C * C = 1 :=
    cayley_unitary_of_skew (omegaComm J R H) inv1pΩ hΩstar hL hRinv
  have hJC : J * C = C * J := cayleyTransform_comm_symmetry (omegaComm_comm_J hJsq) hL hRinv
  have hJCstar : star C * J = J * star C := by
    calc
      star C * J = star C * star J := by rw [hJstar]
      _ = star (J * C) := (star_mul J C).symm
      _ = star (C * J) := by rw [hJC]
      _ = star J * star C := star_mul C J
      _ = J * star C := by rw [hJstar]
  have hidem := tdrhb_cayley_preserves_idem C R hCu.2 hRidem
  have hherm := tdrhb_cayley_preserves_hermitian C R hRstar
  have hkcomm := tdrhb_cayley_preserves_krein_comm C R J hJR.symm hJC.symm hJCstar
  have hres := resolvent_first_identity z w H_fam Rz Rw hz hw
  exact ⟨hCu, hidem, hherm, hkcomm, hres⟩

end DualFAMContourCayleyBridgeLink

section OzakiCRTBridgeLink

/-- Packages the GB10 15-modulus CRT Peirce idempotent partition (`e_j² = e_j`,
`e_j * e_k = 0`, `∑ e_j = 1`), the matrix-ring splitting isomorphism `gb10Moduli15_matrixEquiv n`,
exact Garner integer dot-product recovery for `|C| ≤ 2^113`, and the non-commutativity witness
on `Matrix (Fin n) (Fin n) (ZMod P)` for `2 ≤ n`. -/
theorem gb10Moduli15_crt_peirce_exact_bridge (n : ℕ) (hn : 2 ≤ n) (C : ℤ) (hC : |C| ≤ 2 ^ 113) :
    (∀ j : Fin gb10Moduli15.length,
      gb10Moduli15_peircePartition.proj j * gb10Moduli15_peircePartition.proj j =
        gb10Moduli15_peircePartition.proj j) ∧
    (∀ i j : Fin gb10Moduli15.length, i ≠ j →
      gb10Moduli15_peircePartition.proj i * gb10Moduli15_peircePartition.proj j = 0) ∧
    (∑ j : Fin gb10Moduli15.length, gb10Moduli15_peircePartition.proj j) = 1 ∧
    symmetricCenter gb10Moduli15.prod
      (garnerReconstruct gb10Moduli15 (gb10Moduli15.map fun m => C % (m : ℤ))) = C ∧
    (∃ A B : Matrix (Fin n) (Fin n)
        (ZMod (∏ j : Fin gb10Moduli15.length, listModuli gb10Moduli15 j)),
      A * B ≠ B * A ∧
        gb10Moduli15_matrixEquiv n A * gb10Moduli15_matrixEquiv n B ≠
          gb10Moduli15_matrixEquiv n B * gb10Moduli15_matrixEquiv n A) := by
  refine ⟨gb10Moduli15_peircePartition.idem, fun i j hij =>
    gb10Moduli15_peircePartition.orthog hij, gb10Moduli15_peircePartition.complete,
    gb10Moduli15_exact_fmd_recovery C hC, ?_⟩
  exact crtMatrixProdEquiv_noncomm_witness (listModuli gb10Moduli15)
    (listModuli_pos gb10Moduli15_pos)
    (listModuli_pairwise_coprime gb10Moduli15_pairwise_coprime)
    hn gb10Moduli15_prod_gt_one

end OzakiCRTBridgeLink

end InfoGeometry.Synthesis.DoubledKreinMetriplecticOzakiBridge
