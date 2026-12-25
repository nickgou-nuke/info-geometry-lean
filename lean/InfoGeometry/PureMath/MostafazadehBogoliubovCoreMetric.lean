/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

set_option autoImplicit false

/-!
# Frame Transport, Nevanlinna–Mostafazadeh Core Metric, and Operator Supercharges

Pure noncommutative ring and matrix theorems in `InfoGeometry.PureMath`:
1. Closed non-commutativity witnesses for `Matrix (Fin 2) (Fin 2) ℝ` and
   `Matrix (Fin 4) (Fin 4) ℝ`.
2. Similarity transport of `M = P * H` under a `P`-preserving automorphism
   `U_dag * P * U = P`, and equivariant conjugation of its index-2 Drazin inverse,
   core projector, and nilpotent radical.
3. Nevanlinna–Mostafazadeh core involution `C = M * S` (`C^2 = P_core`) and
   symmetric positive-core metric `η = P * C = H * S` satisfying pseudo-symmetry
   `η * M = Mᵀ * η` and (on the invertible core) `B_sqrt * H_inv * P = C`.
4. Left-invertibility obstruction from a nontrivial kernel vector of `H`.
5. Noncommutative tensor-factor operator anticommutator under the CAR relation,
   and an explicit `4 × 4` noncommutative matrix realization of nilpotent odd
   generators whose anticommutator is a nonzero central even translation.
-/

namespace InfoGeometry.PureMath.MostafazadehBogoliubovCoreMetric

open scoped Matrix

/-! ### 1. Non-commutativity witnesses -/

theorem mat2_real_noncomm :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A := by
  refine ⟨!![0, 1; 0, 0], !![0, 0; 1, 0], ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
  norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h00

def superQ1Mat : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 1, 0, 0;
     0, 0, 0, 0;
     0, 0, 0, 1;
     0, 0, 0, 0]

def superQ2Mat : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 2, 0;
     0, 0, 0, 1;
     0, 0, 0, 0;
     0, 0, 0, 0]

def superPOp : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 0, 3;
     0, 0, 0, 0;
     0, 0, 0, 0;
     0, 0, 0, 0]

theorem mat4_real_noncomm :
    superQ1Mat * superQ2Mat ≠ superQ2Mat * superQ1Mat := by
  intro h
  have h03 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 0 3) h
  norm_num [superQ1Mat, superQ2Mat, Matrix.mul_apply, Fin.sum_univ_four] at h03

/-! ### 2. Frame transport and Drazin conjugation -/

theorem frame_transport_similarity {A : Type*} [Ring A]
    (P H U U_dag U_inv : A)
    (hP2 : P * P = 1)
    (hU_pres : U_dag * P * U = P)
    (hUU_inv : U * U_inv = 1) :
    P * (U_dag * H * U) = U_inv * (P * H) * U := by
  have hUdagP : U_dag * P = P * U_inv := by
    calc U_dag * P = U_dag * P * (U * U_inv) := by rw [hUU_inv, mul_one]
      _ = (U_dag * P * U) * U_inv := by noncomm_ring
      _ = P * U_inv := by rw [hU_pres]
  have hPUdagP : P * U_dag * P = U_inv := by
    calc P * U_dag * P = P * (U_dag * P) := by noncomm_ring
      _ = P * (P * U_inv) := by rw [hUdagP]
      _ = (P * P) * U_inv := by noncomm_ring
      _ = U_inv := by rw [hP2, one_mul]
  calc P * (U_dag * H * U) = P * U_dag * (1 * H) * U := by noncomm_ring
    _ = P * U_dag * ((P * P) * H) * U := by rw [hP2]
    _ = (P * U_dag * P) * (P * H) * U := by noncomm_ring
    _ = U_inv * (P * H) * U := by rw [hPUdagP]

theorem frame_transport_drazin_conjugation {A : Type*} [Ring A]
    (P H U U_dag U_inv M_D : A)
    (hP2 : P * P = 1)
    (hU_pres : U_dag * P * U = P)
    (hUU_inv : U * U_inv = 1)
    (h_comm : (P * H) * M_D = M_D * (P * H))
    (h_d2 : M_D * (P * H) * M_D = M_D)
    (h_idx2 : (P * H) * (P * H) * M_D * (P * H) = (P * H) * (P * H)) :
    let M : A := P * H
    let M' : A := P * (U_dag * H * U)
    let M_D' : A := U_inv * M_D * U
    M' * M_D' = M_D' * M' ∧
    M_D' * M' * M_D' = M_D' ∧
    M' * M' * M_D' * M' = M' * M' ∧
    M' * M_D' = U_inv * (M * M_D) * U ∧
    M' * (1 - M' * M_D') = U_inv * (M * (1 - M * M_D)) * U := by
  intro M M' M_D'
  have hsim : M' = U_inv * M * U := frame_transport_similarity P H U U_dag U_inv hP2 hU_pres hUU_inv
  have hcore : M' * M_D' = U_inv * (M * M_D) * U := by
    rw [hsim]
    dsimp only [M_D']
    calc (U_inv * M * U) * (U_inv * M_D * U)
        = U_inv * M * (U * U_inv) * M_D * U := by noncomm_ring
      _ = U_inv * M * 1 * M_D * U := by rw [hUU_inv]
      _ = U_inv * (M * M_D) * U := by noncomm_ring
  have hcore_rev : M_D' * M' = U_inv * (M_D * M) * U := by
    rw [hsim]
    dsimp only [M_D']
    calc (U_inv * M_D * U) * (U_inv * M * U)
        = U_inv * M_D * (U * U_inv) * M * U := by noncomm_ring
      _ = U_inv * M_D * 1 * M * U := by rw [hUU_inv]
      _ = U_inv * (M_D * M) * U := by noncomm_ring
  have hcomm' : M' * M_D' = M_D' * M' := by
    rw [hcore, hcore_rev, h_comm]
  have hd2' : M_D' * M' * M_D' = M_D' := by
    rw [hcore_rev]
    dsimp only [M_D']
    calc (U_inv * (M_D * M) * U) * (U_inv * M_D * U)
        = U_inv * (M_D * M) * (U * U_inv) * M_D * U := by noncomm_ring
      _ = U_inv * (M_D * M) * 1 * M_D * U := by rw [hUU_inv]
      _ = U_inv * (M_D * M * M_D) * U := by noncomm_ring
      _ = U_inv * M_D * U := by rw [h_d2]
  have hidx2' : M' * M' * M_D' * M' = M' * M' := by
    rw [hsim, show (U_inv * M * U) * (U_inv * M * U) = U_inv * (M * M) * U by
      calc (U_inv * M * U) * (U_inv * M * U)
          = U_inv * M * (U * U_inv) * M * U := by noncomm_ring
        _ = U_inv * M * 1 * M * U := by rw [hUU_inv]
        _ = U_inv * (M * M) * U := by noncomm_ring]
    dsimp only [M_D']
    calc (U_inv * (M * M) * U) * (U_inv * M_D * U) * (U_inv * M * U)
        = U_inv * (M * M) * (U * U_inv) * M_D * (U * U_inv) * M * U := by noncomm_ring
      _ = U_inv * (M * M) * 1 * M_D * 1 * M * U := by rw [hUU_inv]
      _ = U_inv * (M * M * M_D * M) * U := by noncomm_ring
      _ = U_inv * (M * M) * U := by rw [h_idx2]
  have hrad' : M' * (1 - M' * M_D') = U_inv * (M * (1 - M * M_D)) * U := by
    rw [hcore, hsim]
    calc (U_inv * M * U) * (1 - U_inv * (M * M_D) * U)
        = U_inv * M * U - U_inv * M * (U * U_inv) * (M * M_D) * U := by noncomm_ring
      _ = U_inv * M * U - U_inv * M * 1 * (M * M_D) * U := by rw [hUU_inv]
      _ = U_inv * (M * (1 - M * M_D)) * U := by noncomm_ring
  exact ⟨hcomm', hd2', hidx2', hcore, hrad'⟩

/-! ### 3. Nevanlinna–Mostafazadeh core involution and pseudo-symmetry -/

theorem core_involution_and_pseudo_symmetry {n : ℕ}
    (P H B_D S : Matrix (Fin n) (Fin n) ℝ)
    (hP2 : P * P = 1)
    (hPt : P.transpose = P)
    (hHt : H.transpose = H)
    (hS2 : S * S = B_D)
    (hSM : S * (P * H) = (P * H) * S)
    (hHS_symm : (H * S).transpose = H * S) :
    let M : Matrix (Fin n) (Fin n) ℝ := P * H
    let B : Matrix (Fin n) (Fin n) ℝ := M * M
    let P_core : Matrix (Fin n) (Fin n) ℝ := B * B_D
    let C : Matrix (Fin n) (Fin n) ℝ := M * S
    let eta : Matrix (Fin n) (Fin n) ℝ := P * C
    C * C = P_core ∧
    eta = H * S ∧
    eta.transpose = eta ∧
    eta * M = M.transpose * eta := by
  intro M B P_core C eta
  have hC2 : C * C = P_core := by
    dsimp only [C, P_core, B]
    calc (M * S) * (M * S) = M * (S * M) * S := by noncomm_ring
      _ = M * (M * S) * S := by rw [hSM]
      _ = (M * M) * (S * S) := by noncomm_ring
      _ = M * M * B_D := by rw [hS2]
  have heta : eta = H * S := by
    dsimp only [eta, C, M]
    calc P * (P * H * S) = (P * P) * (H * S) := by noncomm_ring
      _ = 1 * (H * S) := by rw [hP2]
      _ = H * S := Matrix.one_mul _
  have heta_sym : eta.transpose = eta := by
    rw [heta, hHS_symm]
  have hpseudo : eta * M = M.transpose * eta := by
    have hMt : M.transpose = H * P := by
      dsimp only [M]
      rw [Matrix.transpose_mul, hHt, hPt]
    rw [heta, hMt]
    calc (H * S) * M = H * (S * M) := by noncomm_ring
      _ = H * (M * S) := by rw [hSM]
      _ = H * ((P * H) * S) := rfl
      _ = (H * P) * (H * S) := by noncomm_ring
  exact ⟨hC2, heta, heta_sym, hpseudo⟩

theorem core_metric_inv_mul_p_eq_c {n : ℕ}
    (P H H_inv S B_sqrt : Matrix (Fin n) (Fin n) ℝ)
    (hP2 : P * P = 1)
    (hHHinv : H * H_inv = 1)
    (hBsqrt2 : B_sqrt * B_sqrt = (P * H) * (P * H))
    (hBS : B_sqrt * S = 1)
    (hSM : S * (P * H) = (P * H) * S) :
    (B_sqrt * H_inv) * P = (P * H) * S := by
  let M : Matrix (Fin n) (Fin n) ℝ := P * H
  have hMinv : M * (H_inv * P) = 1 := by
    dsimp only [M]
    calc (P * H) * (H_inv * P) = P * (H * H_inv) * P := by noncomm_ring
      _ = P * 1 * P := by rw [hHHinv]
      _ = P * P := by noncomm_ring
      _ = 1 := hP2
  have hCM : (M * S) * M = B_sqrt := by
    calc (M * S) * M = M * (S * M) := by noncomm_ring
      _ = M * (M * S) := by rw [hSM]
      _ = (M * M) * S := by noncomm_ring
      _ = (B_sqrt * B_sqrt) * S := by rw [hBsqrt2]
      _ = B_sqrt * (B_sqrt * S) := by noncomm_ring
      _ = B_sqrt := by rw [hBS, Matrix.mul_one]
  calc (B_sqrt * H_inv) * P = B_sqrt * (H_inv * P) := by noncomm_ring
    _ = ((M * S) * M) * (H_inv * P) := by rw [hCM]
    _ = (M * S) * (M * (H_inv * P)) := by noncomm_ring
    _ = (M * S) * 1 := by rw [hMinv]
    _ = M * S := Matrix.mul_one _

/-! ### 4. Zero-stiffness singular obstruction -/

theorem kernel_vector_obstructs_left_inverse {n : ℕ}
    (P H : Matrix (Fin n) (Fin n) ℝ)
    (q : Fin n → ℝ)
    (hq_ne : q ≠ 0)
    (hker : H.mulVec q = 0) :
    (P * H).mulVec q = 0 ∧ ¬ ∃ H_inv : Matrix (Fin n) (Fin n) ℝ, H_inv * H = 1 := by
  refine ⟨?_, ?_⟩
  · rw [← Matrix.mulVec_mulVec, hker, Matrix.mulVec_zero]
  · rintro ⟨H_inv, hinv⟩
    apply hq_ne
    calc q = (1 : Matrix (Fin n) (Fin n) ℝ).mulVec q := (Matrix.one_mulVec q).symm
      _ = (H_inv * H).mulVec q := by rw [hinv]
      _ = H_inv.mulVec (H.mulVec q) := (Matrix.mulVec_mulVec q H_inv H).symm
      _ = H_inv.mulVec 0 := by rw [hker]
      _ = 0 := Matrix.mulVec_zero _

/-! ### 5. Noncommutative operator supercharge anticommutator -/

theorem noncomm_tensor_supercharge_car {A : Type*} [Ring A]
    (ω π_op a_dag a_ann : A)
    (h_adag_pi : a_dag * π_op = π_op * a_dag)
    (h_a_omega : a_ann * ω = ω * a_ann)
    (h_twistor_comm : ω * π_op = π_op * ω)
    (h_car : a_dag * a_ann + a_ann * a_dag = 1) :
    (ω * a_dag) * (π_op * a_ann) + (π_op * a_ann) * (ω * a_dag) = ω * π_op := by
  calc (ω * a_dag) * (π_op * a_ann) + (π_op * a_ann) * (ω * a_dag)
      = ω * (a_dag * π_op) * a_ann + π_op * (a_ann * ω) * a_dag := by noncomm_ring
    _ = ω * (π_op * a_dag) * a_ann + π_op * (ω * a_ann) * a_dag := by
          rw [h_adag_pi, h_a_omega]
    _ = (ω * π_op) * (a_dag * a_ann) + (π_op * ω) * (a_ann * a_dag) := by noncomm_ring
    _ = (ω * π_op) * (a_dag * a_ann) + (ω * π_op) * (a_ann * a_dag) := by rw [← h_twistor_comm]
    _ = (ω * π_op) * (a_dag * a_ann + a_ann * a_dag) := (mul_add _ _ _).symm
    _ = (ω * π_op) * 1 := by rw [h_car]
    _ = ω * π_op := mul_one _

theorem mat4_nilpotent_supercharge_algebra :
    superQ1Mat * superQ1Mat = 0 ∧
    superQ2Mat * superQ2Mat = 0 ∧
    superQ1Mat * superQ2Mat + superQ2Mat * superQ1Mat = superPOp ∧
    superPOp ≠ 0 ∧
    superQ1Mat * superPOp = superPOp * superQ1Mat ∧
    superQ2Mat * superPOp = superPOp * superQ2Mat := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [superQ1Mat, Matrix.mul_apply, Fin.sum_univ_four]
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [superQ2Mat, Matrix.mul_apply, Fin.sum_univ_four]
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [superQ1Mat, superQ2Mat, superPOp, Matrix.mul_apply, Fin.sum_univ_four]
  · intro h
    have h03 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 0 3) h
    norm_num [superPOp] at h03
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [superQ1Mat, superPOp, Matrix.mul_apply, Fin.sum_univ_four]
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [superQ2Mat, superPOp, Matrix.mul_apply, Fin.sum_univ_four]

/-! ### 6. Core-radical decoupling, positive-definiteness on `im(P_core)`, and Hilbert similarity -/

private lemma real_dotProduct_self_nonneg {n : ℕ} (v : Fin n → ℝ) :
    0 ≤ v ⬝ᵥ v := by
  unfold dotProduct
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

private lemma real_dotProduct_self_eq_zero_iff {n : ℕ} (v : Fin n → ℝ) :
    v ⬝ᵥ v = 0 ↔ v = 0 := by
  constructor
  · intro h
    unfold dotProduct at h
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg (v i))] at h
    ext i
    exact mul_self_eq_zero.mp (h i (Finset.mem_univ i))
  · intro h
    subst h
    simp

/-- Complete Mostafazadeh–Krein core-radical decoupling, positive-definiteness on
`im(P_core)`, and exact Hilbert-space similarity without any false `Sᵀ = S` assumption. -/
theorem core_rad_decoupling_and_positivity {n : ℕ}
    (P R P_core B_D S T W W_D : Matrix (Fin n) (Fin n) ℝ)
    (hP2 : P * P = 1)
    (hPt : P.transpose = P)
    (hP_core2 : P_core * P_core = P_core)
    (hMP : (P * (R.transpose * R)) * P_core = P_core * (P * (R.transpose * R)))
    (hPPc : P * P_core = P_core.transpose * P)
    (hBD : (P_core * (P * (R.transpose * R))) * (P_core * (P * (R.transpose * R))) * B_D = P_core)
    (hT2 : T * T = S)
    (hS2 : S * S = B_D)
    (hTPc : T * P_core = T)
    (hPcT : P_core * T = T)
    (hTM : T * (P_core * (P * (R.transpose * R))) = (P_core * (P * (R.transpose * R))) * T)
    (hPT : P * T = T.transpose * P)
    (hW_eta : P * ((P_core * (P * (R.transpose * R))) * S) = W.transpose * W)
    (hW_gen : W * W_D * W = W)
    (hWWd_sym : (W * W_D).transpose = W * W_D)
    (hM_WdW : (P_core * (P * (R.transpose * R))) * (W_D * W) = P_core * (P * (R.transpose * R))) :
    let H : Matrix (Fin n) (Fin n) ℝ := R.transpose * R
    let M : Matrix (Fin n) (Fin n) ℝ := P * H
    let Q_rad : Matrix (Fin n) (Fin n) ℝ := 1 - P_core
    let M_core : Matrix (Fin n) (Fin n) ℝ := P_core * M
    let H_core : Matrix (Fin n) (Fin n) ℝ := P * M_core
    let C : Matrix (Fin n) (Fin n) ℝ := M_core * S
    let eta_plus : Matrix (Fin n) (Fin n) ℝ := P * C
    C * C = P_core ∧
    C * Q_rad = 0 ∧
    Q_rad * C = 0 ∧
    eta_plus = H_core * S ∧
    eta_plus = T.transpose * H_core * T ∧
    eta_plus.transpose = eta_plus ∧
    eta_plus * Q_rad = 0 ∧
    Q_rad.transpose * eta_plus = 0 ∧
    eta_plus * M_core = M_core.transpose * eta_plus ∧
    (∀ v : Fin n → ℝ, P_core.mulVec v = v → v ≠ 0 → 0 < v ⬝ᵥ (eta_plus.mulVec v)) ∧
    (W * M_core * W_D).transpose = W * M_core * W_D ∧
    (∀ v : Fin n → ℝ, (W * M_core * W_D).mulVec (W.mulVec v) = W.mulVec (M_core.mulVec v)) := by
  intro H M Q_rad M_core H_core C eta_plus
  have hHt : H.transpose = H := by
    dsimp [H]
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hSPc : S * P_core = S := by
    calc S * P_core = (T * T) * P_core := by rw [hT2]
      _ = T * (T * P_core) := by noncomm_ring
      _ = T * T := by rw [hTPc]
      _ = S := hT2
  have hSMc : S * M_core = M_core * S := by
    calc S * M_core = (T * T) * M_core := by rw [hT2]
      _ = T * (T * M_core) := by noncomm_ring
      _ = T * (M_core * T) := by rw [hTM]
      _ = (T * M_core) * T := by noncomm_ring
      _ = (M_core * T) * T := by rw [hTM]
      _ = M_core * (T * T) := by noncomm_ring
      _ = M_core * S := by rw [hT2]
  have hHcore_eq_PcH : H_core = P_core.transpose * H := by
    dsimp [H_core, M_core, M, H]
    calc P * (P_core * (P * (R.transpose * R)))
        = (P * P_core) * (P * (R.transpose * R)) := by noncomm_ring
      _ = (P_core.transpose * P) * (P * (R.transpose * R)) := by rw [hPPc]
      _ = P_core.transpose * (P * P) * (R.transpose * R) := by noncomm_ring
      _ = P_core.transpose * 1 * (R.transpose * R) := by rw [hP2]
      _ = P_core.transpose * (R.transpose * R) := by noncomm_ring
  have hHcore_eq_HPc : H_core = H * P_core := by
    dsimp [H_core, M_core, M, H]
    calc P * (P_core * (P * (R.transpose * R)))
        = P * ((P * (R.transpose * R)) * P_core) := by rw [← hMP]
      _ = (P * P) * (R.transpose * R) * P_core := by noncomm_ring
      _ = 1 * (R.transpose * R) * P_core := by rw [hP2]
      _ = (R.transpose * R) * P_core := by noncomm_ring
  have hHcore_sym : H_core.transpose = H_core := by
    calc H_core.transpose = (H * P_core).transpose := by rw [hHcore_eq_HPc]
      _ = P_core.transpose * H.transpose := Matrix.transpose_mul _ _
      _ = P_core.transpose * H := by rw [hHt]
      _ = H_core := hHcore_eq_PcH.symm
  have hMc_t : M_core.transpose = H_core * P := by
    have hPMc : P * H_core = M_core := by
      dsimp [H_core]
      calc P * (P * M_core) = (P * P) * M_core := by noncomm_ring
        _ = 1 * M_core := by rw [hP2]
        _ = M_core := Matrix.one_mul _
    calc M_core.transpose = (P * H_core).transpose := by rw [hPMc]
      _ = H_core.transpose * P.transpose := Matrix.transpose_mul _ _
      _ = H_core * P := by rw [hHcore_sym, hPt]
  have hC2 : C * C = P_core := by
    dsimp [C]
    calc (M_core * S) * (M_core * S)
        = M_core * (S * M_core) * S := by noncomm_ring
      _ = M_core * (M_core * S) * S := by rw [hSMc]
      _ = (M_core * M_core) * (S * S) := by noncomm_ring
      _ = (M_core * M_core) * B_D := by rw [hS2]
      _ = P_core := hBD
  have hCQ : C * Q_rad = 0 := by
    dsimp [C, Q_rad]
    calc (M_core * S) * (1 - P_core)
        = M_core * (S - S * P_core) := by noncomm_ring
      _ = M_core * (S - S) := by rw [hSPc]
      _ = 0 := by simp
  have hQC : Q_rad * C = 0 := by
    dsimp [C, Q_rad, M_core]
    calc (1 - P_core) * (P_core * M * S)
        = (P_core - P_core * P_core) * M * S := by noncomm_ring
      _ = (P_core - P_core) * M * S := by rw [hP_core2]
      _ = 0 := by simp
  have heta_HS : eta_plus = H_core * S := by
    dsimp [eta_plus, C, H_core]
    noncomm_ring
  have heta_THT : eta_plus = T.transpose * H_core * T := by
    rw [heta_HS]
    calc H_core * S = H_core * (T * T) := by rw [hT2]
      _ = (P * M_core) * T * T := by dsimp [H_core]; noncomm_ring
      _ = P * (M_core * T) * T := by noncomm_ring
      _ = P * (T * M_core) * T := by rw [← hTM]
      _ = (P * T) * M_core * T := by noncomm_ring
      _ = (T.transpose * P) * M_core * T := by rw [hPT]
      _ = T.transpose * H_core * T := by dsimp [H_core]; noncomm_ring
  have heta_sym : eta_plus.transpose = eta_plus := by
    rw [heta_THT, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hHcore_sym]
    noncomm_ring
  have heta_Q : eta_plus * Q_rad = 0 := by
    dsimp [eta_plus]
    rw [Matrix.mul_assoc, hCQ, Matrix.mul_zero]
  have hQt_eta : Q_rad.transpose * eta_plus = 0 := by
    calc Q_rad.transpose * eta_plus
        = Q_rad.transpose * eta_plus.transpose := by rw [heta_sym]
      _ = (eta_plus * Q_rad).transpose := (Matrix.transpose_mul _ _).symm
      _ = (0 : Matrix (Fin n) (Fin n) ℝ).transpose := by rw [heta_Q]
      _ = 0 := Matrix.transpose_zero
  have heta_inter : eta_plus * M_core = M_core.transpose * eta_plus := by
    rw [heta_HS, hMc_t]
    calc (H_core * S) * M_core = H_core * (S * M_core) := by noncomm_ring
      _ = H_core * (M_core * S) := by rw [hSMc]
      _ = H_core * (1 * (M_core * S)) := by noncomm_ring
      _ = H_core * ((P * P) * (M_core * S)) := by rw [hP2]
      _ = (H_core * P) * (P * (M_core * S)) := by noncomm_ring
      _ = (H_core * P) * (H_core * S) := by rw [show P * (M_core * S) = H_core * S from heta_HS]
  have hpos : ∀ v : Fin n → ℝ, P_core.mulVec v = v → v ≠ 0 → 0 < v ⬝ᵥ (eta_plus.mulVec v) := by
    intro v hv_core hv_ne
    let u : Fin n → ℝ := T.mulVec v
    have hPu : P_core.mulVec u = u := by
      dsimp [u]
      rw [Matrix.mulVec_mulVec, hPcT]
    have hquad : v ⬝ᵥ (eta_plus.mulVec v) = (R.mulVec u) ⬝ᵥ (R.mulVec u) := by
      rw [heta_THT]
      calc v ⬝ᵥ ((T.transpose * H_core * T).mulVec v)
          = v ⬝ᵥ (T.transpose.mulVec (H_core.mulVec (T.mulVec v))) := by
              rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        _ = (v ᵥ* T.transpose) ⬝ᵥ (H_core.mulVec u) := by
              rw [Matrix.dotProduct_mulVec]
        _ = u ⬝ᵥ (H_core.mulVec u) := by
              have hTv : v ᵥ* T.transpose = T.mulVec v := by
                rw [← Matrix.mulVec_transpose, Matrix.transpose_transpose]
              rw [hTv]
        _ = u ⬝ᵥ ((P_core.transpose * H).mulVec u) := by rw [hHcore_eq_PcH]
        _ = (u ᵥ* P_core.transpose) ⬝ᵥ (H.mulVec u) := by
              rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
        _ = u ⬝ᵥ ((R.transpose * R).mulVec u) := by
              have hPcu : u ᵥ* P_core.transpose = P_core.mulVec u := by
                rw [← Matrix.mulVec_transpose, Matrix.transpose_transpose]
              rw [hPcu, hPu]
        _ = (u ᵥ* R.transpose) ⬝ᵥ (R.mulVec u) := by
              rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
        _ = (R.mulVec u) ⬝ᵥ (R.mulVec u) := by
              have hRu : u ᵥ* R.transpose = R.mulVec u := by
                rw [← Matrix.mulVec_transpose, Matrix.transpose_transpose]
              rw [hRu]
    rw [hquad]
    have hnonneg : 0 ≤ (R.mulVec u) ⬝ᵥ (R.mulVec u) := real_dotProduct_self_nonneg _
    refine lt_of_le_of_ne hnonneg ?_
    intro hzero
    have hRu0 : R.mulVec u = 0 := (real_dotProduct_self_eq_zero_iff _).mp hzero.symm
    have hMc_u : M_core.mulVec u = 0 := by
      dsimp [M_core, M, H]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        hRu0, Matrix.mulVec_zero, Matrix.mulVec_zero, Matrix.mulVec_zero]
    have hBc_u : (M_core * M_core).mulVec u = 0 := by
      rw [← Matrix.mulVec_mulVec, hMc_u, Matrix.mulVec_zero]
    have hTB : T * (M_core * M_core) = (M_core * M_core) * T := by
      calc T * (M_core * M_core) = (T * M_core) * M_core := (Matrix.mul_assoc _ _ _).symm
        _ = (M_core * T) * M_core := by rw [hTM]
        _ = M_core * (T * M_core) := Matrix.mul_assoc _ _ _
        _ = M_core * (M_core * T) := by rw [hTM]
        _ = (M_core * M_core) * T := (Matrix.mul_assoc _ _ _).symm
    have hv0 : v = 0 := by
      calc v = P_core.mulVec v := hv_core.symm
        _ = ((M_core * M_core) * B_D).mulVec v := by rw [hBD]
        _ = ((M_core * M_core) * (S * S)).mulVec v := by rw [hS2]
        _ = ((M_core * M_core) * ((T * T) * (T * T))).mulVec v := by rw [hT2]
        _ = (((M_core * M_core) * (T * T * T)) * T).mulVec v := by
              congr 1; simp only [Matrix.mul_assoc]
        _ = ((M_core * M_core) * (T * T * T)).mulVec u := by
              rw [← Matrix.mulVec_mulVec]
        _ = ((T * T * T) * (M_core * M_core)).mulVec u := by
              have h3 : (M_core * M_core) * (T * T * T) = (T * T * T) * (M_core * M_core) := by
                calc (M_core * M_core) * (T * T * T)
                    = ((M_core * M_core) * T) * (T * T) := by
                        simp only [Matrix.mul_assoc]
                  _ = (T * (M_core * M_core)) * (T * T) := by rw [← hTB]
                  _ = T * ((M_core * M_core) * T) * T := by
                        simp only [Matrix.mul_assoc]
                  _ = T * (T * (M_core * M_core)) * T := by rw [← hTB]
                  _ = (T * T) * ((M_core * M_core) * T) := by
                        simp only [Matrix.mul_assoc]
                  _ = (T * T) * (T * (M_core * M_core)) := by rw [← hTB]
                  _ = (T * T * T) * (M_core * M_core) := by
                        simp only [Matrix.mul_assoc]
              rw [h3]
        _ = (T * T * T).mulVec ((M_core * M_core).mulVec u) := by
              rw [← Matrix.mulVec_mulVec]
        _ = (T * T * T).mulVec 0 := by rw [hBc_u]
        _ = 0 := Matrix.mulVec_zero _
    exact hv_ne hv0
  have hWt_WWd : W.transpose * (W * W_D) = W.transpose := by
    have htr := congrArg Matrix.transpose hW_gen
    rw [Matrix.transpose_mul, hWWd_sym] at htr
    exact htr
  have heta_Wd : eta_plus * W_D = W.transpose := by
    dsimp [eta_plus, C]
    rw [hW_eta, Matrix.mul_assoc, hWt_WWd]
  have hWdt_eta : W_D.transpose * eta_plus = W := by
    calc W_D.transpose * eta_plus
        = W_D.transpose * eta_plus.transpose := by rw [heta_sym]
      _ = (eta_plus * W_D).transpose := (Matrix.transpose_mul _ _).symm
      _ = W.transpose.transpose := by rw [heta_Wd]
      _ = W := Matrix.transpose_transpose W
  have hsim_sym : (W * M_core * W_D).transpose = W * M_core * W_D := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, ← Matrix.mul_assoc]
    calc W_D.transpose * M_core.transpose * W.transpose
        = W_D.transpose * M_core.transpose * (eta_plus * W_D) := by rw [← heta_Wd]
      _ = W_D.transpose * (M_core.transpose * eta_plus) * W_D := by noncomm_ring
      _ = W_D.transpose * (eta_plus * M_core) * W_D := by rw [← heta_inter]
      _ = (W_D.transpose * eta_plus) * M_core * W_D := by noncomm_ring
      _ = W * M_core * W_D := by rw [hWdt_eta]
  have hsim_act : ∀ v : Fin n → ℝ,
      (W * M_core * W_D).mulVec (W.mulVec v) = W.mulVec (M_core.mulVec v) := by
    intro v
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have hmat : (W * M_core * W_D) * W = W * M_core := by
      calc (W * M_core * W_D) * W
          = W * (M_core * (W_D * W)) := by noncomm_ring
        _ = W * M_core := by rw [hM_WdW]
    rw [hmat]
  exact ⟨hC2, hCQ, hQC, heta_HS, heta_THT, heta_sym, heta_Q, hQt_eta, heta_inter,
    hpos, hsim_sym, hsim_act⟩

/-- Concrete `4 × 4` witness with 2D elliptic core (`ω = 2`) and 2D Goldstone Jordan
block (`N_rad ≠ 0`, `N_rad² = 0`) showing that bare `H_core` fails both the
involution law `M_core² = P_core` and invertibility `∃ H_inv, H_inv * H_core = 1`. -/
theorem bare_h_core_fails_involution_and_metric :
    ∃ (P R P_core : Matrix (Fin 4) (Fin 4) ℝ),
      let H := R.transpose * R
      let M := P * H
      let Q_rad := 1 - P_core
      let M_core := P_core * M
      let H_core := P * M_core
      let N_rad := M * Q_rad
      P * P = 1 ∧
      P.transpose = P ∧
      P_core * P_core = P_core ∧
      M * P_core = P_core * M ∧
      M_core * M_core = (4 : ℝ) • P_core ∧
      N_rad ≠ 0 ∧
      N_rad * N_rad = 0 ∧
      M_core * M_core ≠ P_core ∧
      ¬ ∃ H_inv : Matrix (Fin 4) (Fin 4) ℝ, H_inv * H_core = 1 := by
  let P : Matrix (Fin 4) (Fin 4) ℝ :=
    !![1, 0, 0, 0;
       0, -1, 0, 0;
       0, 0, 1, 0;
       0, 0, 0, -1]
  let R : Matrix (Fin 4) (Fin 4) ℝ :=
    !![3 / 2, 1 / 2, 0, 0;
       1 / 2, 3 / 2, 0, 0;
       0, 0, 1, 1;
       0, 0, 0, 0]
  let P_core : Matrix (Fin 4) (Fin 4) ℝ :=
    !![1, 0, 0, 0;
       0, 1, 0, 0;
       0, 0, 0, 0;
       0, 0, 0, 0]
  let H_lit : Matrix (Fin 4) (Fin 4) ℝ :=
    !![5 / 2, 3 / 2, 0, 0;
       3 / 2, 5 / 2, 0, 0;
       0, 0, 1, 1;
       0, 0, 1, 1]
  let M_lit : Matrix (Fin 4) (Fin 4) ℝ :=
    !![5 / 2, 3 / 2, 0, 0;
       -3 / 2, -5 / 2, 0, 0;
       0, 0, 1, 1;
       0, 0, -1, -1]
  let M_core_lit : Matrix (Fin 4) (Fin 4) ℝ :=
    !![5 / 2, 3 / 2, 0, 0;
       -3 / 2, -5 / 2, 0, 0;
       0, 0, 0, 0;
       0, 0, 0, 0]
  let H_core_lit : Matrix (Fin 4) (Fin 4) ℝ :=
    !![5 / 2, 3 / 2, 0, 0;
       3 / 2, 5 / 2, 0, 0;
       0, 0, 0, 0;
       0, 0, 0, 0]
  let N_rad_lit : Matrix (Fin 4) (Fin 4) ℝ :=
    !![0, 0, 0, 0;
       0, 0, 0, 0;
       0, 0, 1, 1;
       0, 0, -1, -1]
  have hH : R.transpose * R = H_lit := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [R, H_lit, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  have hM : P * (R.transpose * R) = M_lit := by
    rw [hH]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, H_lit, M_lit, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  have hMc : P_core * (P * (R.transpose * R)) = M_core_lit := by
    rw [hM]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P_core, M_lit, M_core_lit, Matrix.mul_apply, Fin.sum_univ_four]
  have hHc : P * (P_core * (P * (R.transpose * R))) = H_core_lit := by
    rw [hMc]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, M_core_lit, H_core_lit, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  have hQ : (1 : Matrix (Fin 4) (Fin 4) ℝ) - P_core =
      !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P_core]
  have hN : (P * (R.transpose * R)) * (1 - P_core) = N_rad_lit := by
    rw [hM, hQ]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M_lit, N_rad_lit, Matrix.mul_apply, Fin.sum_univ_four]
  refine ⟨P, R, P_core, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, Matrix.mul_apply, Fin.sum_univ_four]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [P]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [P_core, Matrix.mul_apply, Fin.sum_univ_four]
  · rw [hM]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M_lit, P_core, Matrix.mul_apply, Fin.sum_univ_four]
  · rw [hMc]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M_core_lit, P_core, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  · rw [hN]
    intro h
    have h22 := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℝ => A 2 2) h
    norm_num [N_rad_lit] at h22
  · rw [hN]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [N_rad_lit, Matrix.mul_apply, Fin.sum_univ_four]
  · rw [hMc]
    intro h
    have h00 := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℝ => A 0 0) h
    norm_num [M_core_lit, P_core, Matrix.mul_apply, Fin.sum_univ_four] at h00
  · rw [hHc]
    refine (kernel_vector_obstructs_left_inverse P H_core_lit ![0, 0, 1, 0] ?_ ?_).2
    · intro h
      have h2 := congrFun h 2
      norm_num at h2
    · ext i; fin_cases i <;>
        simp [H_core_lit, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

end InfoGeometry.PureMath.MostafazadehBogoliubovCoreMetric
