/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import InfoGeometry.PureMath.BicomplexLoxodromicKreinBlock

set_option autoImplicit false

/-!
# Unified Rieffel–Van Daele, Halmos–Bogoliubov, and Squared Drazin S-Resolvent Bridge

Complements `InfoGeometry.PureMath.BicomplexLoxodromicKreinBlock`,
`InfoGeometry.Supergeometry.BerezinianDecomposition`, `InfoGeometry.NCG.SuperLogDetBarrier`,
and `InfoGeometry.Canonical.TomitaTakesakiCommutantBridge` without duplicating them:

1. **Ring-Universal Halmos & Rieffel–Van Daele Identities**:
   `halmos_two_idempotents`, `rieffel_vanDaele_pauli_barrier`, and the maximally mixed
   tracial orthogonality (`PQ = QP = 0`, `P + Q = 1` → `(P - Q)² = 1`).
2. **Cl(1,1) ⊗ ℂ Tomita Modular Reflection on `BicomplexLoxodromicKreinBlock`**:
   `{eta4, jPara} = 0`, `[iOsc, eta4] = 0`, and
   `eta4 * (ch • 1 + sh • jPara) * eta4 = ch • 1 + (-sh) • jPara`.
3. **Halmos ↔ Bogoliubov ↔ Majorana Star ↔ Modular Surprisal Lift**:
   Explicit 2D Halmos plane `(P, Q(θ))`, `(P - Q(θ))² = sin²(θ) • I₂`,
   Bogoliubov `(u = cos(θ/2), v = sin(θ/2))`, Majorana coordinate `z = v/u`, and
   vacuum normalization `log(1 + exp(-ε)) = -log(1 - v²)`.
4. **Squared Drazin S-Resolvent Index-2 → Index-1 Reduction in `[Ring R]`**:
   `GroupInverse.comm_of_comm` (Drazin 1958), `GroupInverse.toIndex2Drazin`,
   `Index2DrazinRing.toNegSqGroupInverse`, and `sResolvent_zero_eq_neg_drazin`.
-/

namespace InfoGeometry.Synthesis.RieffelVanDaeleHalmosBogoliubovBridge

open InfoGeometry.PureMath.BicomplexLoxodromicKreinBlock

section RingUniversalHalmos

variable {R : Type*} [Ring R]

/-- Halmos's two-projection identity for any two idempotents in an arbitrary associative ring:
    `(P - Q)² + (P + Q - 1)² = 1`. -/
theorem halmos_two_idempotents (P Q : R)
    (hP : P * P = P) (hQ : Q * Q = Q) :
    (P - Q) * (P - Q) + (P + Q - 1) * (P + Q - 1) = 1 := by
  calc (P - Q) * (P - Q) + (P + Q - 1) * (P + Q - 1)
      = 2 * (P * P) + 2 * (Q * Q) + 1 - 2 * P - 2 * Q := by noncomm_ring
    _ = 2 * P + 2 * Q + 1 - 2 * P - 2 * Q := by rw [hP, hQ]
    _ = 1 := by noncomm_ring

/-- Ring-universal Rieffel–Van Daele identity relating the quadratic Pauli variance
    `(P + Q)(2 - (P + Q))` to the phase operator `(P - Q)²`. -/
theorem rieffel_vanDaele_pauli_barrier (P Q : R)
    (hP : P * P = P) (hQ : Q * Q = Q) :
    (P + Q) * (2 - (P + Q)) = (P - Q) * (P - Q) := by
  have h := halmos_two_idempotents P Q hP hQ
  calc (P + Q) * (2 - (P + Q))
      = 1 - (P + Q - 1) * (P + Q - 1) := by noncomm_ring
    _ = ((P - Q) * (P - Q) + (P + Q - 1) * (P + Q - 1)) -
        (P + Q - 1) * (P + Q - 1) := by rw [h]
    _ = (P - Q) * (P - Q) := by noncomm_ring

/-- Maximally mixed tracial state (`P + Q = 1` with idempotents): `(P - Q)² = 1`. -/
theorem halmos_tracial_phase_sq_one (P Q : R)
    (hP : P * P = P) (hQ : Q * Q = Q) (hsum : P + Q = 1) :
    (P - Q) * (P - Q) = 1 := by
  have h := halmos_two_idempotents P Q hP hQ
  rw [hsum, sub_self, mul_zero, add_zero] at h
  exact h

end RingUniversalHalmos

section TomitaCliffordReflection

/-- `eta4` (Tomita sheet-swap `J_swap`) anticommutes with `jPara` (sheet-grading). -/
theorem eta4_anticomm_jPara : eta4 * jPara + jPara * eta4 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [eta4, jPara, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

/-- `iOsc` commutes with `eta4`. -/
theorem iOsc_comm_eta4 : iOsc * eta4 = eta4 * iOsc := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [iOsc, eta4, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

/-- Conjugation of `jPara` by `eta4` strictly inverts `jPara`: `eta4 * jPara * eta4 = -jPara`. -/
theorem eta4_conjugate_jPara : eta4 * jPara * eta4 = -jPara := by
  have hanti : eta4 * jPara = -(jPara * eta4) :=
    eq_neg_of_add_eq_zero_left eta4_anticomm_jPara
  calc eta4 * jPara * eta4
      = -(jPara * eta4) * eta4 := by rw [hanti]
    _ = -jPara * (eta4 * eta4) := by noncomm_ring
    _ = -jPara * 1 := by rw [eta4_symm_involution.2]
    _ = -jPara := by rw [mul_one]

/-- **Tomita Modular Reflection Law** on `BicomplexLoxodromicKreinBlock`:
    `eta4 * (ch • 1 + sh • jPara) * eta4 = ch • 1 + (-sh) • jPara`. -/
theorem tomita_modular_reflection (ch sh : ℝ) :
    let Delta_half : M4 := ch • (1 : M4) + sh • jPara
    let Delta_inv_half : M4 := ch • (1 : M4) + (-sh) • jPara
    eta4 * Delta_half * eta4 = Delta_inv_half := by
  intro Delta_half Delta_inv_half
  dsimp [Delta_half, Delta_inv_half]
  rw [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      mul_one, eta4_symm_involution.2]
  rw [eta4_conjugate_jPara, smul_neg, neg_smul]

end TomitaCliffordReflection

section HalmosBogoliubovLift

abbrev M2 := Matrix (Fin 2) (Fin 2) ℝ

def halmosP : M2 := !![1, 0; 0, 0]

noncomputable def halmosQ (θ : ℝ) : M2 :=
  !![Real.cos θ ^ 2, Real.cos θ * Real.sin θ;
     Real.cos θ * Real.sin θ, Real.sin θ ^ 2]

theorem halmosP_sq : halmosP * halmosP = halmosP := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [halmosP, Matrix.mul_apply, Fin.sum_univ_two]

def halmosSwap : M2 := !![0, 1; 1, 0]

/-- Closed T16 non-commutativity witness on `M2`. -/
theorem halmos_noncomm : halmosP * halmosSwap ≠ halmosSwap * halmosP := by
  intro h
  have h01 := congrArg (fun M : M2 => M 0 1) h
  norm_num [halmosP, halmosSwap, Matrix.mul_apply, Fin.sum_univ_two] at h01

theorem halmosQ_sq (θ : ℝ) : halmosQ θ * halmosQ θ = halmosQ θ := by
  have hsc : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [halmosQ, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination (Real.cos θ ^ 2) * hsc
  · linear_combination (Real.cos θ * Real.sin θ) * hsc
  · linear_combination (Real.cos θ * Real.sin θ) * hsc
  · linear_combination (Real.sin θ ^ 2) * hsc

/-- **Halmos 2D Plane Phase Identity**: `(P - Q(θ))² = sin²(θ) • I₂`. -/
theorem halmos_plane_diff_sq (θ : ℝ) :
    (halmosP - halmosQ θ) * (halmosP - halmosQ θ) = (Real.sin θ ^ 2) • (1 : M2) := by
  have hsc : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [halmosP, halmosQ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  · linear_combination (Real.cos θ ^ 2 - 1) * hsc
  · linear_combination (Real.cos θ * Real.sin θ) * hsc
  · linear_combination (Real.cos θ * Real.sin θ) * hsc
  · linear_combination (Real.sin θ ^ 2) * hsc

/-- **Bogoliubov Angle ↔ Halmos Angle Identities** (`u = cos(θ/2)`, `v = sin(θ/2)`):
    `v² = (1 - cos θ)/2`, `u² v² = sin²(θ)/4`, and `2 u v = sin θ`. -/
theorem bogoliubov_halmos_identities (θ : ℝ) :
    let u := Real.cos (θ / 2)
    let v := Real.sin (θ / 2)
    v ^ 2 = (1 - Real.cos θ) / 2 ∧
    u ^ 2 * v ^ 2 = Real.sin θ ^ 2 / 4 ∧
    2 * u * v = Real.sin θ := by
  intro u v
  have hcos : Real.cos θ = u ^ 2 - v ^ 2 := by
    have h2 : Real.cos θ = 2 * u ^ 2 - 1 := by
      simpa [u, show 2 * (θ / 2) = θ by ring] using Real.cos_two_mul (θ / 2)
    have hsc0 : u ^ 2 + v ^ 2 = 1 := Real.cos_sq_add_sin_sq (θ / 2)
    linarith
  have hsin : Real.sin θ = 2 * v * u := by
    simpa [u, v, show 2 * (θ / 2) = θ by ring] using Real.sin_two_mul (θ / 2)
  have hsc : u ^ 2 + v ^ 2 = 1 := Real.cos_sq_add_sin_sq (θ / 2)
  refine ⟨?_, ?_, ?_⟩
  · linarith
  · rw [hsin]; ring
  · linarith

/-- **Modular Surprisal ↔ Pauli/Dikin Vacuum Normalization**:
    With `u = cos(θ/2) ≠ 0`, `v = sin(θ/2) ≠ 0`, and `ε = 2 * log(u / v)`,
    `log(1 + exp(-ε)) = -log(1 - v²)`. -/
theorem modular_surprisal_eq_pauli_barrier (θ : ℝ)
    (hu : 0 < Real.cos (θ / 2)) (hv : 0 < Real.sin (θ / 2)) :
    let u := Real.cos (θ / 2)
    let v := Real.sin (θ / 2)
    let ε := 2 * Real.log (u / v)
    Real.log (1 + Real.exp (-ε)) = -Real.log (1 - v ^ 2) := by
  intro u v ε
  have hsc : u ^ 2 + v ^ 2 = 1 := Real.cos_sq_add_sin_sq (θ / 2)
  have h1mv2 : 1 - v ^ 2 = u ^ 2 := by linarith
  have h_exp : Real.exp (-ε) = v ^ 2 / u ^ 2 := by
    dsimp [ε]
    rw [show -(2 * Real.log (u / v)) = 2 * Real.log (v / u) by
      rw [Real.log_div hu.ne' hv.ne', Real.log_div hv.ne' hu.ne']; ring]
    rw [show (2 : ℝ) * Real.log (v / u) = Real.log ((v / u) ^ 2) by
      rw [Real.log_pow]; ring]
    rw [Real.exp_log (by positivity)]
    ring
  rw [h_exp, h1mv2]
  have h_sum : 1 + v ^ 2 / u ^ 2 = (u ^ 2)⁻¹ := by
    rw [one_add_div (pow_ne_zero 2 hu.ne'), hsc, one_div]
  rw [h_sum, Real.log_inv]

end HalmosBogoliubovLift

section SquaredDrazinSResolvent

/-- Index-1 Drazin (group) inverse data in an arbitrary associative ring `R`. -/
structure GroupInverse {R : Type*} [Ring R] (B : R) where
  inv : R
  comm : B * inv = inv * B
  refl : inv * B * inv = inv
  idx1 : B * (1 - B * inv) = 0

/-- Index-2 Drazin inverse data in an arbitrary associative ring `R`. -/
structure Index2DrazinRing {R : Type*} [Ring R] (A : R) where
  inv : R
  comm : A * inv = inv * A
  refl : inv * A * inv = inv
  idx2 : A * A * (1 - A * inv) = 0

/-- Drazin's 1958 Commutant Theorem (Index-1 case):
    any element `A` commuting with `B` automatically commutes with `B^D`. -/
theorem GroupInverse.comm_of_comm {R : Type*} [Ring R] {B : R}
    (G : GroupInverse B) {A : R} (hAB : A * B = B * A) :
    A * G.inv = G.inv * A := by
  have hBB : B * B * G.inv = B := by
    calc B * B * G.inv = B - B * (1 - B * G.inv) := by noncomm_ring
      _ = B - 0 := by rw [G.idx1]
      _ = B := sub_zero B
  have hxBB : G.inv * (B * B) = B := by
    calc G.inv * (B * B) = (G.inv * B) * B := by noncomm_ring
      _ = (B * G.inv) * B := by rw [G.comm]
      _ = B * (G.inv * B) := by noncomm_ring
      _ = B * (B * G.inv) := by rw [G.comm]
      _ = B * B * G.inv := by noncomm_ring
      _ = B := hBB
  have hPA1 : (B * G.inv) * A * (1 - B * G.inv) = 0 := by
    calc (B * G.inv) * A * (1 - B * G.inv)
        = (G.inv * B) * A * (1 - B * G.inv) := by rw [G.comm]
      _ = G.inv * (B * A) * (1 - B * G.inv) := by noncomm_ring
      _ = G.inv * (A * B) * (1 - B * G.inv) := by rw [← hAB]
      _ = G.inv * A * (B * (1 - B * G.inv)) := by noncomm_ring
      _ = G.inv * A * 0 := by rw [G.idx1]
      _ = 0 := mul_zero _
  have hleft : 1 - B * G.inv = 1 - G.inv * B := by rw [G.comm]
  have hPA2 : (1 - B * G.inv) * A * (B * G.inv) = 0 := by
    calc (1 - B * G.inv) * A * (B * G.inv)
        = (1 - G.inv * B) * A * (B * G.inv) := by rw [hleft]
      _ = (1 - G.inv * B) * (A * B) * G.inv := by noncomm_ring
      _ = (1 - G.inv * B) * (B * A) * G.inv := by rw [hAB]
      _ = (B - G.inv * (B * B)) * A * G.inv := by noncomm_ring
      _ = (B - B) * A * G.inv := by rw [hxBB]
      _ = 0 := by noncomm_ring
  have hPA : (B * G.inv) * A = A * (B * G.inv) := by
    calc (B * G.inv) * A
        = (B * G.inv) * A * (B * G.inv) + (B * G.inv) * A * (1 - B * G.inv) := by noncomm_ring
      _ = (B * G.inv) * A * (B * G.inv) + 0 := by rw [hPA1]
      _ = (B * G.inv) * A * (B * G.inv) + (1 - B * G.inv) * A * (B * G.inv) := by rw [← hPA2]
      _ = A * (B * G.inv) := by noncomm_ring
  have hGA : G.inv * A = A * G.inv := by
    calc G.inv * A = (G.inv * B * G.inv) * A := by rw [G.refl]
      _ = G.inv * ((B * G.inv) * A) := by noncomm_ring
      _ = G.inv * (A * (B * G.inv)) := by rw [hPA]
      _ = G.inv * (A * B) * G.inv := by noncomm_ring
      _ = G.inv * (B * A) * G.inv := by rw [hAB]
      _ = (G.inv * B) * A * G.inv := by noncomm_ring
      _ = (B * G.inv) * A * G.inv := by rw [← G.comm]
      _ = ((B * G.inv) * A) * G.inv := by noncomm_ring
      _ = (A * (B * G.inv)) * G.inv := by rw [hPA]
      _ = A * ((B * G.inv) * G.inv) := by noncomm_ring
      _ = A * ((G.inv * B) * G.inv) := by rw [G.comm]
      _ = A * G.inv := by rw [G.refl]
  exact hGA.symm

/-- Colombo–Sabadini–Struppa quadratic pseudo-S-resolvent operator at `s = 0`: `Q₀(A) = A²`. -/
def Q0 {R : Type*} [Ring R] (A : R) : R := A * A

/-- Right Drazin-regularized S-resolvent at `s = 0`: `S_R^D(0, A) = -A Q₀(A)^D`. -/
def sResolventZeroDrazin {R : Type*} [Ring R] (A Q0_D : R) : R := -(A * Q0_D)

/-- **Forward S-Resolvent / Squared Drazin Theorem**:
    Given an index-1 group inverse `G` of `B = -A² = -Q₀(A)`, setting
    `A^D := -A * B^D = -S_R^D(0, A)` constructs the exact index-2 Drazin inverse of `A`. -/
def GroupInverse.toIndex2Drazin {R : Type*} [Ring R] (A : R)
    (G : GroupInverse (-(A * A))) : Index2DrazinRing A :=
  let hAB : A * (-(A * A)) = (-(A * A)) * A := by noncomm_ring
  let hAG : A * G.inv = G.inv * A := G.comm_of_comm hAB
  { inv := -(A * G.inv)
    comm := by
      calc A * -(A * G.inv) = -(A * (A * G.inv)) := by noncomm_ring
        _ = -(A * (G.inv * A)) := by rw [hAG]
        _ = -(A * G.inv) * A := by noncomm_ring
    refl := by
      have hP : A * -(A * G.inv) = (-(A * A)) * G.inv := by noncomm_ring
      have hcomm : A * -(A * G.inv) = -(A * G.inv) * A := by
        calc A * -(A * G.inv) = -(A * (A * G.inv)) := by noncomm_ring
          _ = -(A * (G.inv * A)) := by rw [hAG]
          _ = -(A * G.inv) * A := by noncomm_ring
      calc -(A * G.inv) * A * -(A * G.inv)
          = (A * -(A * G.inv)) * -(A * G.inv) := by rw [← hcomm]
        _ = ((-(A * A)) * G.inv) * -(A * G.inv) := by rw [hP]
        _ = ((-(A * A)) * G.inv) * -(G.inv * A) := by rw [hAG]
        _ = -((((-(A * A)) * G.inv) * G.inv) * A) := by noncomm_ring
        _ = -(((G.inv * (-(A * A)) * G.inv)) * A) := by rw [G.comm]
        _ = -(G.inv * A) := by rw [G.refl]
        _ = -(A * G.inv) := by rw [hAG]
    idx2 := by
      calc A * A * (1 - A * -(A * G.inv))
          = -((-(A * A)) * (1 - (-(A * A)) * G.inv)) := by noncomm_ring
        _ = -0 := by rw [G.idx1]
        _ = 0 := neg_zero }

/-- **Converse Index-Drop Theorem**:
    Every index-2 Drazin inverse `A^D` induces an exact index-1 group inverse
    `B^D = -(A^D)²` on `B = -A²`. -/
def Index2DrazinRing.toNegSqGroupInverse {R : Type*} [Ring R] {A : R}
    (D : Index2DrazinRing A) : GroupInverse (-(A * A)) :=
  let hA2_inv2 : (-(A * A)) * -(D.inv * D.inv) = A * D.inv := by
    calc (-(A * A)) * -(D.inv * D.inv)
        = A * (A * D.inv) * D.inv := by noncomm_ring
      _ = A * (D.inv * A) * D.inv := by rw [D.comm]
      _ = A * (D.inv * A * D.inv) := by noncomm_ring
      _ = A * D.inv := by rw [D.refl]
  let hinv2_A2 : -(D.inv * D.inv) * (-(A * A)) = A * D.inv := by
    calc -(D.inv * D.inv) * (-(A * A))
        = D.inv * (D.inv * A) * A := by noncomm_ring
      _ = D.inv * (A * D.inv) * A := by rw [← D.comm]
      _ = (D.inv * A * D.inv) * A := by noncomm_ring
      _ = D.inv * A := by rw [D.refl]
      _ = A * D.inv := by rw [← D.comm]
  { inv := -(D.inv * D.inv)
    comm := by rw [hA2_inv2, hinv2_A2]
    refl := by
      calc -(D.inv * D.inv) * (-(A * A)) * -(D.inv * D.inv)
          = (A * D.inv) * -(D.inv * D.inv) := by rw [hinv2_A2]
        _ = (D.inv * A) * -(D.inv * D.inv) := by rw [D.comm]
        _ = -((D.inv * A * D.inv) * D.inv) := by noncomm_ring
        _ = -(D.inv * D.inv) := by rw [D.refl]
    idx1 := by
      calc (-(A * A)) * (1 - (-(A * A)) * -(D.inv * D.inv))
          = (-(A * A)) * (1 - A * D.inv) := by rw [hA2_inv2]
        _ = -(A * A * (1 - A * D.inv)) := by noncomm_ring
        _ = -0 := by rw [D.idx2]
        _ = 0 := neg_zero }

/-- Exact S-resolvent sign identity at `s = 0` (`Q₀(A)^D = -B^D`):
    `A^D = -S_R^D(0, A) = A * Q₀(A)^D = -A * B^D`. -/
theorem sResolvent_zero_eq_neg_drazin {R : Type*} [Ring R] (A : R)
    (G : GroupInverse (-(A * A))) :
    (G.toIndex2Drazin A).inv = -sResolventZeroDrazin A (-G.inv) := by
  dsimp [GroupInverse.toIndex2Drazin, sResolventZeroDrazin]
  noncomm_ring

/-- Constructive inhabitant witness for `GroupInverse (1 : ℝ)`. -/
instance instInhabitedGroupInverseOne : Inhabited (GroupInverse (1 : ℝ)) where
  default := { inv := 1, comm := rfl, refl := by norm_num, idx1 := by norm_num }

/-- Constructive inhabitant witness for `Index2DrazinRing (0 : ℝ)`. -/
instance instInhabitedIndex2DrazinRingZero : Inhabited (Index2DrazinRing (0 : ℝ)) where
  default := { inv := 0, comm := rfl, refl := by norm_num, idx2 := by norm_num }

end SquaredDrazinSResolvent

section MassieuThermodynamicHierarchy

/-- Level-0 Massieu free entropy `Φ(β, m) = log(1 + exp(-β * m))` for a fermionic mode. -/
noncomputable def massieuFreeEntropy (β m : ℝ) : ℝ :=
  Real.log (1 + Real.exp (-β * m))

/-- Fermi–Dirac occupation `n_F(β, m) = exp(-β * m) / (1 + exp(-β * m))`. -/
noncomputable def fermiOccupation (β m : ℝ) : ℝ :=
  Real.exp (-β * m) / (1 + Real.exp (-β * m))

/-- Level-1 Souriau–Clausius energy readout: `∂_β Φ(β, m) = -m * n_F(β, m)`. -/
theorem massieuFreeEntropy_hasDerivAt_beta (β m : ℝ) :
    HasDerivAt (fun b => massieuFreeEntropy b m) (-m * fermiOccupation β m) β := by
  have hlin : HasDerivAt (fun b => -b * m) (-m) β := by
    simpa [neg_mul] using ((hasDerivAt_id β).neg.mul_const m)
  have hexp : HasDerivAt (fun b => Real.exp (-b * m)) (Real.exp (-β * m) * (-m)) β :=
    hlin.exp
  have hsum : HasDerivAt (fun b => 1 + Real.exp (-b * m)) (0 + Real.exp (-β * m) * (-m)) β :=
    (hasDerivAt_const β (1 : ℝ)).add hexp
  have hpos : 1 + Real.exp (-β * m) ≠ 0 := by positivity
  have hlog : HasDerivAt (fun b => Real.log (1 + Real.exp (-b * m)))
      ((0 + Real.exp (-β * m) * (-m)) / (1 + Real.exp (-β * m))) β :=
    hsum.log hpos
  exact hlog.congr_deriv (by unfold fermiOccupation; ring)

/-- Subtlety A: `∂_m Φ(β, m) = -β * n_F(β, m)` (increasing static gap `m` at fixed `β > 0`
    suppresses thermal occupation and decreases `Φ`). -/
theorem massieuFreeEntropy_hasDerivAt_gap (β m : ℝ) :
    HasDerivAt (fun g => massieuFreeEntropy β g) (-β * fermiOccupation β m) m := by
  have hlin : HasDerivAt (fun g => -β * g) (-β) m := by
    simpa using ((hasDerivAt_id m).const_mul (-β))
  have hexp : HasDerivAt (fun g => Real.exp (-β * g)) (Real.exp (-β * m) * (-β)) m :=
    hlin.exp
  have hsum : HasDerivAt (fun g => 1 + Real.exp (-β * g)) (0 + Real.exp (-β * m) * (-β)) m :=
    (hasDerivAt_const m (1 : ℝ)).add hexp
  have hpos : 1 + Real.exp (-β * m) ≠ 0 := by positivity
  have hlog : HasDerivAt (fun g => Real.log (1 + Real.exp (-β * g)))
      ((0 + Real.exp (-β * m) * (-β)) / (1 + Real.exp (-β * m))) m :=
    hsum.log hpos
  exact hlog.congr_deriv (by unfold fermiOccupation; ring)

theorem massieuFreeEntropy_strictAnti_gap {β m₁ m₂ : ℝ} (hβ : 0 < β) (hm : m₁ < m₂) :
    massieuFreeEntropy β m₂ < massieuFreeEntropy β m₁ := by
  unfold massieuFreeEntropy
  apply Real.log_lt_log (by positivity)
  have hlt : -β * m₂ < -β * m₁ := by nlinarith [hβ, hm]
  linarith [Real.exp_lt_exp.mpr hlt]

/-- Subtlety B: `T = 0` pure-state Kähler overlap potential
    `Φ_overlap(θ) = -log(1 - sin²(θ/2))`, vanishing at `θ = 0` (`W_exc = 0`). -/
noncomputable def pureOverlapFreeEntropy (θ : ℝ) : ℝ :=
  -Real.log (1 - Real.sin (θ / 2) ^ 2)

theorem pureOverlapFreeEntropy_zero : pureOverlapFreeEntropy 0 = 0 := by
  simp [pureOverlapFreeEntropy]

theorem pureOverlapFreeEntropy_nonneg (θ : ℝ) (hcos : Real.cos (θ / 2) ≠ 0) :
    0 ≤ pureOverlapFreeEntropy θ := by
  unfold pureOverlapFreeEntropy
  have hsc : Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq (θ / 2)
  have h1 : 1 - Real.sin (θ / 2) ^ 2 = Real.cos (θ / 2) ^ 2 := by linarith
  have hpos : 0 < 1 - Real.sin (θ / 2) ^ 2 := by rw [h1]; exact sq_pos_of_ne_zero hcos
  have hle : 1 - Real.sin (θ / 2) ^ 2 ≤ 1 := by
    have hsq : 0 ≤ Real.sin (θ / 2) ^ 2 := sq_nonneg _
    linarith
  have hlog : Real.log (1 - Real.sin (θ / 2) ^ 2) ≤ 0 := Real.log_nonpos hpos.le hle
  linarith

end MassieuThermodynamicHierarchy

section AxiomChecks

#print axioms halmos_two_idempotents
#print axioms rieffel_vanDaele_pauli_barrier
#print axioms halmos_tracial_phase_sq_one
#print axioms eta4_anticomm_jPara
#print axioms iOsc_comm_eta4
#print axioms eta4_conjugate_jPara
#print axioms tomita_modular_reflection
#print axioms M2
#print axioms halmosP
#print axioms halmosQ
#print axioms halmosP_sq
#print axioms halmosSwap
#print axioms halmos_noncomm
#print axioms halmosQ_sq
#print axioms halmos_plane_diff_sq
#print axioms bogoliubov_halmos_identities
#print axioms modular_surprisal_eq_pauli_barrier
#print axioms GroupInverse
#print axioms GroupInverse.mk
#print axioms GroupInverse.inv
#print axioms GroupInverse.comm
#print axioms GroupInverse.refl
#print axioms GroupInverse.idx1
#print axioms Index2DrazinRing
#print axioms Index2DrazinRing.mk
#print axioms Index2DrazinRing.inv
#print axioms Index2DrazinRing.comm
#print axioms Index2DrazinRing.refl
#print axioms Index2DrazinRing.idx2
#print axioms GroupInverse.comm_of_comm
#print axioms Q0
#print axioms sResolventZeroDrazin
#print axioms GroupInverse.toIndex2Drazin
#print axioms Index2DrazinRing.toNegSqGroupInverse
#print axioms sResolvent_zero_eq_neg_drazin
#print axioms instInhabitedGroupInverseOne
#print axioms instInhabitedIndex2DrazinRingZero
#print axioms massieuFreeEntropy
#print axioms fermiOccupation
#print axioms massieuFreeEntropy_hasDerivAt_beta
#print axioms massieuFreeEntropy_hasDerivAt_gap
#print axioms massieuFreeEntropy_strictAnti_gap
#print axioms pureOverlapFreeEntropy
#print axioms pureOverlapFreeEntropy_zero
#print axioms pureOverlapFreeEntropy_nonneg

end AxiomChecks

end InfoGeometry.Synthesis.RieffelVanDaeleHalmosBogoliubovBridge
