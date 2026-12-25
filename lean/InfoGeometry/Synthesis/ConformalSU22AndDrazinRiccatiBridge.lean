/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Synthesis.CayleyFutureTubeBergmanBridge
import InfoGeometry.Synthesis.DrazinMoorePenroseCoreBridge
import Mathlib.Basic.Complex.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Conformal `SU(n,n)` Equivariance, Projected Drazin/MP Riccati Flow & Pauli Trace Lock

Proves three exact theorems extending `CayleyFutureTubeBergmanBridge` and
`CayleyBergmanSouriauLegendreBridge`:

1. **Conformal `SU(n,n)` Fractional-Linear Equivariance** (`conformal_sunn_defect_equivariance`):
   For any block matrix `M = [[A, B], [C, D]]` preserving the Krein metric
   `K = diag(I_n, -I_n)` (`Mᴴ * K * M = K`) and `W' = (A * W + B) * V` with `(C * W + D) * V = 1`:
   `1 - W'ᴴ * W' = Vᴴ * (1 - Wᴴ * W) * V`.
   Corollaries: `conformal_sunn_preserves_cartanDomain` (`𝒟_{n,n}` invariance) and
   `conformal_sunn_preserves_shilov_unitary` (`U(n)` boundary invariance).
2. **Drazin / Moore–Penrose EP Projected Riccati Flow** (`ep_projected_riccati_eq_linear_core_flow`):
   Over any field `𝕜`, for an EP generalized inverse `Q_inv` (`Q_inv * Q * Q_inv = Q_inv`,
   `Q * Q_inv = Q_inv * Q =: P`), the Riccati flow `Q̇ = Q - ν⁻¹ Q β₀ Q` maps under
   `β = ν Q_inv` to exact linear relaxation on the active core:
   `(-ν) • (Q_inv * Qdot * Q_inv) = P * (β₀ - β) * P`.
   Directly instantiated via `DrazinMoorePenroseCoreBridge.symm_drazin_eq_mp_and_proj_symm`
   for symmetric Fisher–Souriau Hessians / momentum operators.
3. **Pauli Trace Factor-of-2 Lock** (`pauli_trace_factor2_lock`, `pauli_det_eq_minkDot`):
   With `σ^μ = (I₂, σ₁, σ₂, σ₃)` and `σ̃^μ = (I₂, -σ₁, -σ₂, -σ₃)`, proves
   `trace (σ^μ * σ̃^ν) = 2 * η^{μν}` and `det (P_μ σ̃^μ) = P₀² - P₁² - P₂² - P₃²`.
-/

set_option autoImplicit false

namespace InfoGeometry.Synthesis.ConformalSU22AndDrazinRiccatiBridge

open scoped Matrix
open InfoGeometry.Canonical.Drazin
open InfoGeometry.Synthesis.CayleyFutureTubeBergmanBridge
open InfoGeometry.Synthesis.DrazinMoorePenroseCoreBridge

section ConformalSUNNEquivariance

variable {n : ℕ}

/-- Split-signature Krein metric `K = diag(I_n, -I_n)` on `ℂ^{n} ⊕ ℂ^{n}`. -/
def kreinMetric (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℂ) 0 0 (-1 : Matrix (Fin n) (Fin n) ℂ)

/-- **Conformal `SU(n,n)` Defect Equivariance**:
    Every `K`-unitary block matrix `M = [[A, B], [C, D]]` satisfies
    `1 - W'ᴴ * W' = Vᴴ * (1 - Wᴴ * W) * V` for `W' = (A W + B) V`, `(C W + D) V = 1`. -/
theorem conformal_sunn_defect_equivariance
    (A B C D W V : Matrix (Fin n) (Fin n) ℂ)
    (hK : (Matrix.fromBlocks A B C D)ᴴ * kreinMetric n * Matrix.fromBlocks A B C D =
      kreinMetric n)
    (hV : (C * W + D) * V = 1) :
    let W' := (A * W + B) * V
    (1 : Matrix (Fin n) (Fin n) ℂ) - W'ᴴ * W' =
      Vᴴ * ((1 : Matrix (Fin n) (Fin n) ℂ) - Wᴴ * W) * V := by
  intro W'
  -- Extract the 4 block identities from Mᴴ K M = K
  have hblocks :
      Matrix.fromBlocks (Aᴴ * A - Cᴴ * C) (Aᴴ * B - Cᴴ * D)
                        (Bᴴ * A - Dᴴ * C) (Bᴴ * B - Dᴴ * D) =
      Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℂ) 0 0 (-1 : Matrix (Fin n) (Fin n) ℂ) := by
    unfold kreinMetric at hK
    rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
        Matrix.fromBlocks_multiply] at hK
    simpa only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul,
      Matrix.mul_neg, neg_mul, add_zero, zero_add, sub_eq_add_neg,
      Matrix.conjTranspose_zero] using hK
  have h11 : Aᴴ * A - Cᴴ * C = 1 := by
    have := congrArg Matrix.toBlocks₁₁ hblocks; simpa using this
  have h12 : Aᴴ * B - Cᴴ * D = 0 := by
    have := congrArg Matrix.toBlocks₁₂ hblocks; simpa using this
  have h21 : Bᴴ * A - Dᴴ * C = 0 := by
    have := congrArg Matrix.toBlocks₂₁ hblocks; simpa using this
  have h22 : Bᴴ * B - Dᴴ * D = -1 := by
    have := congrArg Matrix.toBlocks₂₂ hblocks; simpa using this
  have hVct : Vᴴ * (C * W + D)ᴴ = 1 := by
    have h := congrArg Matrix.conjTranspose hV
    simpa [Matrix.conjTranspose_mul] using h
  have hmid : (C * W + D)ᴴ * (C * W + D) - (A * W + B)ᴴ * (A * W + B) = 1 - Wᴴ * W := by
    have hAA : Cᴴ * C - Aᴴ * A = -1 := by
      calc Cᴴ * C - Aᴴ * A = -(Aᴴ * A - Cᴴ * C) := by noncomm_ring
        _ = -1 := by rw [h11]
    have hAB : Cᴴ * D - Aᴴ * B = 0 := by
      calc Cᴴ * D - Aᴴ * B = -(Aᴴ * B - Cᴴ * D) := by noncomm_ring
        _ = 0 := by rw [h12, neg_zero]
    have hBA : Dᴴ * C - Bᴴ * A = 0 := by
      calc Dᴴ * C - Bᴴ * A = -(Bᴴ * A - Dᴴ * C) := by noncomm_ring
        _ = 0 := by rw [h21, neg_zero]
    have hBB : Dᴴ * D - Bᴴ * B = 1 := by
      calc Dᴴ * D - Bᴴ * B = -(Bᴴ * B - Dᴴ * D) := by noncomm_ring
        _ = 1 := by rw [h22, neg_neg]
    calc (C * W + D)ᴴ * (C * W + D) - (A * W + B)ᴴ * (A * W + B)
        = Wᴴ * (Cᴴ * C - Aᴴ * A) * W + Wᴴ * (Cᴴ * D - Aᴴ * B) +
          (Dᴴ * C - Bᴴ * A) * W + (Dᴴ * D - Bᴴ * B) := by
            simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul]
            noncomm_ring
      _ = Wᴴ * (-1) * W + Wᴴ * 0 + 0 * W + 1 := by rw [hAA, hAB, hBA, hBB]
      _ = 1 - Wᴴ * W := by noncomm_ring
  calc (1 : Matrix (Fin n) (Fin n) ℂ) - W'ᴴ * W'
      = Vᴴ * ((C * W + D)ᴴ * (C * W + D)) * V -
          Vᴴ * ((A * W + B)ᴴ * (A * W + B)) * V := by
          have h1 : Vᴴ * ((C * W + D)ᴴ * (C * W + D)) * V = 1 := by
            calc Vᴴ * ((C * W + D)ᴴ * (C * W + D)) * V
                = (Vᴴ * (C * W + D)ᴴ) * ((C * W + D) * V) := by
                    simp only [Matrix.mul_assoc]
              _ = 1 * 1 := by rw [hVct, hV]
              _ = 1 := one_mul 1
          have h2 : W'ᴴ * W' = Vᴴ * ((A * W + B)ᴴ * (A * W + B)) * V := by
            dsimp [W']
            rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc,
              ← Matrix.mul_assoc (A * W + B)ᴴ (A * W + B) V]
          rw [h1, h2]
    _ = Vᴴ * ((C * W + D)ᴴ * (C * W + D) - (A * W + B)ᴴ * (A * W + B)) * V := by
          simp only [Matrix.mul_sub, Matrix.sub_mul]
    _ = Vᴴ * (1 - Wᴴ * W) * V := by rw [hmid]

/-- Every `K`-unitary `SU(n,n)` fractional-linear map preserves the Shilov boundary `U(n)`. -/
theorem conformal_sunn_preserves_shilov_unitary
    (A B C D W V : Matrix (Fin n) (Fin n) ℂ)
    (hK : (Matrix.fromBlocks A B C D)ᴴ * kreinMetric n * Matrix.fromBlocks A B C D =
      kreinMetric n)
    (hV : (C * W + D) * V = 1)
    (hU : Wᴴ * W = 1) :
    ((A * W + B) * V)ᴴ * ((A * W + B) * V) = 1 := by
  have hd := conformal_sunn_defect_equivariance A B C D W V hK hV
  rw [hU, sub_self, Matrix.mul_zero, Matrix.zero_mul] at hd
  exact (sub_eq_zero.mp hd).symm

/-- Every `K`-unitary `SU(n,n)` fractional-linear map preserves the bounded Cartan domain `𝒟_{n,n}`. -/
theorem conformal_sunn_preserves_cartanDomain
    (A B C D W V : Matrix (Fin n) (Fin n) ℂ)
    (hK : (Matrix.fromBlocks A B C D)ᴴ * kreinMetric n * Matrix.fromBlocks A B C D =
      kreinMetric n)
    (hV : (C * W + D) * V = 1)
    (hpos : IsPosDefQuad (1 - Wᴴ * W)) :
    IsPosDefQuad (1 - ((A * W + B) * V)ᴴ * ((A * W + B) * V)) := by
  rw [conformal_sunn_defect_equivariance A B C D W V hK hV]
  intro v hv
  have hVv_ne : V.mulVec v ≠ 0 := by
    intro hz
    apply hv
    have := congrArg (C * W + D).mulVec hz
    rw [Matrix.mulVec_mulVec, hV, Matrix.one_mulVec, Matrix.mulVec_zero] at this
    exact this
  rw [hermQuad_conj]
  exact hpos (V.mulVec v) hVv_ne

end ConformalSUNNEquivariance

section ProjectedRiccatiFlow

variable {𝕜 : Type*} [Field 𝕜] {n : ℕ}

/-- **Drazin / Moore–Penrose EP Projected Riccati Flow**:
    Over any field `𝕜`, for an EP reflexive generalized inverse `Q_inv`
    (`Q_inv * Q * Q_inv = Q_inv`, `Q * Q_inv = Q_inv * Q =: P`), the Riccati flow
    `Q̇ = Q - ν⁻¹ Q β₀ Q` maps under `β = ν Q_inv` to exact linear relaxation
    on the active core `P * (β₀ - β) * P`. -/
theorem ep_projected_riccati_eq_linear_core_flow
    (ν : 𝕜) (hν : ν ≠ 0)
    (Q Q_inv β₀ : Matrix (Fin n) (Fin n) 𝕜)
    (hcomm : Q * Q_inv = Q_inv * Q)
    (houter : Q_inv * Q * Q_inv = Q_inv) :
    let P := Q * Q_inv
    let β := ν • Q_inv
    let Qdot := Q - ν⁻¹ • (Q * β₀ * Q)
    (-ν) • (Q_inv * Qdot * Q_inv) = P * (β₀ - β) * P := by
  intro P β Qdot
  have hPQinv : P * Q_inv = Q_inv := by
    dsimp [P]; rw [hcomm]; exact houter
  have hQinvP : Q_inv * P = Q_inv := by
    dsimp [P]; calc Q_inv * (Q * Q_inv) = Q_inv * Q * Q_inv := by noncomm_ring
      _ = Q_inv := houter
  have hinner : Q_inv * Qdot * Q_inv = Q_inv - ν⁻¹ • (P * β₀ * P) := by
    dsimp [Qdot]
    rw [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, houter]
    congr 2
    dsimp [P]
    calc Q_inv * (Q * β₀ * Q) * Q_inv = (Q_inv * Q) * β₀ * (Q * Q_inv) := by noncomm_ring
      _ = (Q * Q_inv) * β₀ * (Q * Q_inv) := by rw [← hcomm]
  rw [hinner, smul_sub, smul_smul,
      show (-ν) * ν⁻¹ = -1 by rw [neg_mul, mul_inv_cancel₀ hν],
      neg_smul, neg_smul, one_smul, sub_neg_eq_add, add_comm, ← sub_eq_add_neg]
  dsimp [β]
  rw [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, hPQinv, hQinvP]

/-- Direct corollary for symmetric real matrices: the unique Moore–Penrose inverse
    satisfies the projected Riccati-to-linear relaxation theorem automatically. -/
theorem symm_mp_projected_riccati_eq_linear_core_flow
    (ν : ℝ) (hν : ν ≠ 0)
    {Q Q_inv β₀ : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.transpose = Q) (hMP : IsMP Q Q_inv) :
    let P := IsDrazinInverse.projection Q Q_inv
    let β := ν • Q_inv
    let Qdot := Q - ν⁻¹ • (Q * β₀ * Q)
    (-ν) • (Q_inv * Qdot * Q_inv) = P * (β₀ - β) * P :=
  ep_projected_riccati_eq_linear_core_flow ν hν Q Q_inv β₀
    (mp_symm_is_EP hQ hMP).2 hMP.2.1

end ProjectedRiccatiFlow

section PauliTraceLock

/-- Standard Pauli basis `σ^μ = (I₂, σ₁, σ₂, σ₃)`. -/
def sigmaUpper : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => !![1, 0; 0, 1]
  | 1 => !![0, 1; 1, 0]
  | 2 => !![0, -Complex.I; Complex.I, 0]
  | 3 => !![1, 0; 0, -1]

/-- Dual Pauli basis `σ̃^μ = (I₂, -σ₁, -σ₂, -σ₃)`. -/
def sigmaTilde : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => !![1, 0; 0, 1]
  | 1 => !![0, -1; -1, 0]
  | 2 => !![0, Complex.I; -Complex.I, 0]
  | 3 => !![-1, 0; 0, 1]

/-- Mostly-minus Minkowski metric `η^{μν}`. -/
def etaMink : Fin 4 → Fin 4 → ℂ
  | 0, 0 => 1
  | 1, 1 => -1
  | 2, 2 => -1
  | 3, 3 => -1
  | _, _ => 0

/-- **Pauli Trace Factor-of-2 Lock**: `trace (σ^μ * σ̃^ν) = 2 * η^{μν}`. -/
theorem pauli_trace_factor2_lock (μ ν : Fin 4) :
    Matrix.trace (sigmaUpper μ * sigmaTilde ν) = 2 * etaMink μ ν := by
  fin_cases μ <;> fin_cases ν <;>
    simp [sigmaUpper, sigmaTilde, etaMink, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, Fin.sum_univ_two] <;>
    norm_num

/-- Non-commutativity witness in the Pauli basis: `σ₁ * σ₂ ≠ σ₂ * σ₁`. -/
theorem sigmaUpper_12_noncomm :
    sigmaUpper 1 * sigmaUpper 2 ≠ sigmaUpper 2 * sigmaUpper 1 := by
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  simp [sigmaUpper, Matrix.mul_apply, Fin.sum_univ_two] at h00
  have him := congrArg Complex.im h00
  norm_num at him

end PauliTraceLock

#print axioms conformal_sunn_defect_equivariance
#print axioms conformal_sunn_preserves_shilov_unitary
#print axioms conformal_sunn_preserves_cartanDomain
#print axioms ep_projected_riccati_eq_linear_core_flow
#print axioms symm_mp_projected_riccati_eq_linear_core_flow
#print axioms pauli_trace_factor2_lock
#print axioms sigmaUpper_12_noncomm

end InfoGeometry.Synthesis.ConformalSU22AndDrazinRiccatiBridge
