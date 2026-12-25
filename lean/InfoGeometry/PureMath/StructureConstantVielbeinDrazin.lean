/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

set_option autoImplicit false

/-!
# Structure-Constant Vielbeins, Euler Scaling, and Drazin Core–Radical Split

Formalizes the finite-dimensional matrix algebra of structure-constant vielbeins
`E_a^{core} = ad_β^D * f_a` and `E_a^{rad} = Q_{rad} * f_a` for an adjoint
operator `ad_β = ∑ a, β a • adOp a` with Drazin split `(ad_β^D, P_{core}, Q_{rad}, N_{rad})`:
1. `euler_scaling_vielbein_core`: `∑ a, β a • E_a^{core} = P_{core}`.
2. `euler_scaling_trace_core`: `∑ a, β a * Tr(E_a^{core}) = Tr(P_{core})` (and `= n` when `P_{core} = 1`).
3. `koszulVielbeinMetric_symm` & `koszulVielbeinMetric_quad_nonneg`:
   `g_{ab} = Tr(E_a^{core} * E_b^{core})` is symmetric and positive semidefinite for symmetric `E_a^{core}`.
4. `vielbeinRad_euler_nilpotent`: `∑ a, β a • (ad_β * E_a^{rad}) = N_{rad}` and `N_{rad}² = 0`.
5. `sl2_raw_drazin_vielbein_degenerate`: explicit `3 × 3` `sl(2)` adjoint counterexample
   showing Cartan kernel singularity (`ad_β *ᵥ h = 0`), asymmetric `E_a^{core}`, and trace
   degeneracy (`g_{00} = 0`, `g_{11} = 0`, `g_{01} = 0`) of the raw full-space Drazin vielbein.
6. `nilradicalVielbein` & `nilradicalKoszulMetric`: positive-nilradical (`n_+`) restriction
   where `ad_β|_{n_+}` is invertible, proving symmetry and PSD of `Tr(E_aᵀ E_b)` without
   requiring `E_aᵀ = E_a`, plus the Cartan diagonal root formula `∑_k α_{k,a} α_{k,b} / α_k(β)²`.
7. `coneVielbeinLeft`, `coneVielbeinSym`, `coneBkmMetric`, `coneAmariOp`, `coneRiemannCurvature`:
   symmetric-cone quadratic-representation (`P_β`) realization, BKM/Dikin metric symmetry and
   PSD (`Tr(Y U Y V) = Tr(E_sym U * E_sym V)`), Shima–Koszul curvature
   `R(U, V)W = -(1/4)[T_U, T_V]W`, first Bianchi identity, and non-positive sectional curvature.
-/

namespace InfoGeometry.PureMath.StructureConstantVielbeinDrazin

open scoped BigOperators
open Matrix

section DrazinVielbein

variable {d n : ℕ}

/-- Core structure-constant vielbein `E_a^{core} = M_D * f_a`. -/
def vielbeinCore (M_D : Matrix (Fin n) (Fin n) ℝ)
    (adOp : Fin d → Matrix (Fin n) (Fin n) ℝ) (a : Fin d) : Matrix (Fin n) (Fin n) ℝ :=
  M_D * adOp a

/-- Radical structure-constant vielbein `E_a^{rad} = Q_{rad} * f_a`. -/
def vielbeinRad (Q_rad : Matrix (Fin n) (Fin n) ℝ)
    (adOp : Fin d → Matrix (Fin n) (Fin n) ℝ) (a : Fin d) : Matrix (Fin n) (Fin n) ℝ :=
  Q_rad * adOp a

/-- Koszul–Fisher metric factored through structure-constant vielbeins:
    `g_{ab} = Tr(E_a^{core} * E_b^{core})`. -/
def koszulVielbeinMetric (M_D : Matrix (Fin n) (Fin n) ℝ)
    (adOp : Fin d → Matrix (Fin n) (Fin n) ℝ) (a b : Fin d) : ℝ :=
  Matrix.trace (vielbeinCore M_D adOp a * vielbeinCore M_D adOp b)

/-- **Euler / Weyl Scaling Law on the Core**:
    `∑ a, β a • E_a^{core} = P_{core}` when `M_D * ad_β = P_{core}`. -/
theorem euler_scaling_vielbein_core
    (adOp : Fin d → Matrix (Fin n) (Fin n) ℝ) (β : Fin d → ℝ)
    (M_D P_core : Matrix (Fin n) (Fin n) ℝ)
    (h_core : M_D * (∑ a : Fin d, β a • adOp a) = P_core) :
    ∑ a : Fin d, β a • vielbeinCore M_D adOp a = P_core := by
  calc
    ∑ a : Fin d, β a • (M_D * adOp a)
        = ∑ a : Fin d, M_D * (β a • adOp a) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Matrix.mul_smul]
    _ = M_D * (∑ a : Fin d, β a • adOp a) := (Matrix.mul_sum Finset.univ (fun a => β a • adOp a) M_D).symm
    _ = P_core := h_core

/-- **Scale-Free Euler Trace Identity**:
    `∑ a, β a * Tr(E_a^{core}) = Tr(P_{core})`. -/
theorem euler_scaling_trace_core
    (adOp : Fin d → Matrix (Fin n) (Fin n) ℝ) (β : Fin d → ℝ)
    (M_D P_core : Matrix (Fin n) (Fin n) ℝ)
    (h_core : M_D * (∑ a : Fin d, β a • adOp a) = P_core) :
    ∑ a : Fin d, β a * Matrix.trace (vielbeinCore M_D adOp a) = Matrix.trace P_core := by
  have hsum := euler_scaling_vielbein_core adOp β M_D P_core h_core
  have htr := congrArg Matrix.trace hsum
  rw [Matrix.trace_sum] at htr
  simpa [Matrix.trace_smul, smul_eq_mul] using htr

/-- **Invertible Positive-Root Specialization (`P_{core} = 1`)**:
    `∑ a, β a * Tr(E_a^{core}) = n` (`dim n_+`). -/
theorem euler_scaling_trace_invertible
    (adOp : Fin d → Matrix (Fin n) (Fin n) ℝ) (β : Fin d → ℝ)
    (M_D : Matrix (Fin n) (Fin n) ℝ)
    (h_inv : M_D * (∑ a : Fin d, β a • adOp a) = (1 : Matrix (Fin n) (Fin n) ℝ)) :
    ∑ a : Fin d, β a * Matrix.trace (vielbeinCore M_D adOp a) = (n : ℝ) := by
  rw [euler_scaling_trace_core adOp β M_D 1 h_inv, Matrix.trace_one, Fintype.card_fin]

/-- **Metric Symmetry**: `g_{ab} = g_{ba}`. -/
theorem koszulVielbeinMetric_symm
    (M_D : Matrix (Fin n) (Fin n) ℝ) (adOp : Fin d → Matrix (Fin n) (Fin n) ℝ) (a b : Fin d) :
    koszulVielbeinMetric M_D adOp a b = koszulVielbeinMetric M_D adOp b a := by
  unfold koszulVielbeinMetric
  exact Matrix.trace_mul_comm _ _

/-- **Metric Positive Semidefiniteness**:
    When each `E_a^{core}` is symmetric, `∑ a, ∑ b, v a * v b * g_{ab} = Tr(Vᵀ * V) ≥ 0`. -/
theorem koszulVielbeinMetric_quad_nonneg
    (M_D : Matrix (Fin n) (Fin n) ℝ) (adOp : Fin d → Matrix (Fin n) (Fin n) ℝ)
    (hsymm : ∀ a : Fin d, (vielbeinCore M_D adOp a)ᵀ = vielbeinCore M_D adOp a)
    (v : Fin d → ℝ) :
    0 ≤ ∑ a : Fin d, ∑ b : Fin d, v a * v b * koszulVielbeinMetric M_D adOp a b := by
  let V : Matrix (Fin n) (Fin n) ℝ := ∑ a : Fin d, v a • vielbeinCore M_D adOp a
  have hV_symm : Vᵀ = V := by
    dsimp [V]
    rw [Matrix.transpose_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.transpose_smul, hsymm a]
  have hquad : ∑ a : Fin d, ∑ b : Fin d, v a * v b * koszulVielbeinMetric M_D adOp a b =
      Matrix.trace (Vᵀ * V) := by
    rw [hV_symm]
    dsimp [V, koszulVielbeinMetric]
    rw [Matrix.sum_mul]
    simp only [Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [mul_comm (v a) (v b)]
  rw [hquad]
  unfold Matrix.trace Matrix.diag
  refine Finset.sum_nonneg fun j _ => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [Matrix.transpose_apply]
  exact mul_self_nonneg (V i j)

/-- **Radical Euler Law**:
    `∑ a, β a • E_a^{rad} = Q_{rad} * ad_β` and `ad_β * (∑ a, β a • E_a^{rad}) = ad_β * N_{rad}`.
    In particular, for any index-2 Drazin split (`N_{rad} = Q_{rad} * ad_β`, `N_{rad}² = 0`),
    `∑ a, β a • E_a^{rad} = N_{rad}` and `N_{rad} * N_{rad} = 0`. -/
theorem vielbeinRad_euler_nilpotent
    (adOp : Fin d → Matrix (Fin n) (Fin n) ℝ) (β : Fin d → ℝ)
    (Q_rad N_rad : Matrix (Fin n) (Fin n) ℝ)
    (h_rad : Q_rad * (∑ a : Fin d, β a • adOp a) = N_rad)
    (h_nilp : N_rad * N_rad = 0) :
    (∑ a : Fin d, β a • vielbeinRad Q_rad adOp a = N_rad) ∧ N_rad * N_rad = 0 := by
  refine ⟨?_, h_nilp⟩
  calc
    ∑ a : Fin d, β a • (Q_rad * adOp a)
        = ∑ a : Fin d, Q_rad * (β a • adOp a) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Matrix.mul_smul]
    _ = Q_rad * (∑ a : Fin d, β a • adOp a) := (Matrix.mul_sum Finset.univ (fun a => β a • adOp a) Q_rad).symm
    _ = N_rad := h_rad

end DrazinVielbein

section ConcreteWitness

abbrev M2R := Matrix (Fin 2) (Fin 2) ℝ

def matX2R : M2R := !![0, 1; 1, 0]
def matZ2R : M2R := !![1, 0; 0, -1]

theorem m2r_noncomm_witness : matX2R * matZ2R ≠ matZ2R * matX2R := by
  intro h
  have h01 := congrArg (fun M : M2R => M 0 1) h
  norm_num [matX2R, matZ2R, Matrix.mul_apply, Fin.sum_univ_two] at h01

end ConcreteWitness

/-! ### 2. `sl(2)` Raw Drazin Vielbein Degeneracy Counterexample -/

section Sl2Counterexample

/-- Adjoint matrices of `sl(2)` in Chevalley basis `(e_+, e_-, h)` (indices `0, 1, 2`):
`[h, e_+] = 2 e_+`, `[h, e_-] = -2 e_-`, `[e_+, e_-] = h`. -/
def sl2AdOp : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ
  | 0 => !![0, 0, -2; 0, 0, 0; 0, 1, 0]
  | 1 => !![0, 0, 0; 0, 0, 2; -1, 0, 0]
  | 2 => !![2, 0, 0; 0, -2, 0; 0, 0, 0]

/-- Lie bracket relations for `sl2AdOp`:
`[ad_h, ad_{e_+}] = 2 ad_{e_+}`, `[ad_h, ad_{e_-}] = -2 ad_{e_-}`, `[ad_{e_+}, ad_{e_-}] = ad_h`. -/
theorem sl2AdOp_brackets :
    sl2AdOp 2 * sl2AdOp 0 - sl2AdOp 0 * sl2AdOp 2 = (2 : ℝ) • sl2AdOp 0 ∧
    sl2AdOp 2 * sl2AdOp 1 - sl2AdOp 1 * sl2AdOp 2 = (-2 : ℝ) • sl2AdOp 1 ∧
    sl2AdOp 0 * sl2AdOp 1 - sl2AdOp 1 * sl2AdOp 0 = sl2AdOp 2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [sl2AdOp, Matrix.mul_apply, Fin.sum_univ_three])

/-- **Breakdown of Raw Full-Space Drazin Vielbein on `sl(2)`**:
For Cartan `β = ![0, 0, b₀]` (`b₀ ≠ 0`), `ad_β = b₀ • ad_h` has a nontrivial Cartan kernel
(`ad_β *ᵥ h = 0`), its raw Drazin inverse `M_D = diag((2 b₀)⁻¹, -(2 b₀)⁻¹, 0)` produces
asymmetric root vielbeins `(E_0)ᵀ ≠ E_0`, `(E_1)ᵀ ≠ E_1`, and the resulting trace metric
collapses identically on the root subspace: `g_{00} = 0`, `g_{11} = 0`, `g_{01} = 0`. -/
theorem sl2_raw_drazin_vielbein_degenerate (b₀ : ℝ) (hb₀ : b₀ ≠ 0) :
    let β : Fin 3 → ℝ := ![0, 0, b₀]
    let ad_β : Matrix (Fin 3) (Fin 3) ℝ := ∑ a : Fin 3, β a • sl2AdOp a
    let hVec : Fin 3 → ℝ := ![0, 0, 1]
    let M_D : Matrix (Fin 3) (Fin 3) ℝ :=
      !![(2 * b₀)⁻¹, 0, 0; 0, -(2 * b₀)⁻¹, 0; 0, 0, 0]
    let P_core : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 1, 0; 0, 0, 0]
    hVec ≠ 0 ∧
    ad_β *ᵥ hVec = 0 ∧
    M_D * ad_β = P_core ∧
    ad_β * M_D = P_core ∧
    M_D * ad_β * M_D = M_D ∧
    (vielbeinCore M_D sl2AdOp 0)ᵀ ≠ vielbeinCore M_D sl2AdOp 0 ∧
    (vielbeinCore M_D sl2AdOp 1)ᵀ ≠ vielbeinCore M_D sl2AdOp 1 ∧
    koszulVielbeinMetric M_D sl2AdOp 0 0 = 0 ∧
    koszulVielbeinMetric M_D sl2AdOp 1 1 = 0 ∧
    koszulVielbeinMetric M_D sl2AdOp 0 1 = 0 := by
  intro β ad_β hVec M_D P_core
  have had_β : ad_β = !![2 * b₀, 0, 0; 0, -2 * b₀, 0; 0, 0, 0] := by
    dsimp [ad_β, β]
    rw [Fin.sum_univ_three]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sl2AdOp] <;> ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h2 := congrFun h 2
    norm_num [hVec] at h2
  · rw [had_β]
    ext i
    fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, hVec, Fin.sum_univ_three]
  · rw [had_β]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M_D, P_core, Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp [hb₀]
  · rw [had_β]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M_D, P_core, Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp [hb₀]
  · rw [had_β]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M_D, Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp [hb₀]
  · intro h
    have h02 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 2) h
    simp [vielbeinCore, M_D, sl2AdOp, Matrix.mul_apply, Fin.sum_univ_three] at h02
    exact hb₀ h02
  · intro h
    have h12 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 1 2) h
    simp [vielbeinCore, M_D, sl2AdOp, Matrix.mul_apply, Fin.sum_univ_three] at h12
    exact hb₀ h12
  · unfold koszulVielbeinMetric vielbeinCore
    simp [M_D, sl2AdOp, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three]
  · unfold koszulVielbeinMetric vielbeinCore
    simp [M_D, sl2AdOp, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three]
  · unfold koszulVielbeinMetric vielbeinCore
    simp [M_D, sl2AdOp, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three]

end Sl2Counterexample

/-! ### 3. Positive-Nilradical (`n_+`) Vielbein and Cartan-Root Koszul Metric -/

section NilradicalVielbein

variable {d n : ℕ}

/-- Positive-nilradical structure-constant vielbein:
`E_a^+ = (ad_β|_{n_+})^{-1} * (ad_a|_{n_+})`. -/
def nilradicalVielbein (ad_β_inv : Matrix (Fin n) (Fin n) ℝ)
    (adOp_np : Fin d → Matrix (Fin n) (Fin n) ℝ) (a : Fin d) : Matrix (Fin n) (Fin n) ℝ :=
  ad_β_inv * adOp_np a

/-- Positive-nilradical Frobenius Koszul metric `g_{ab}^{n_+} = Tr((E_a^+)ᵀ * E_b^+)`.
Unlike `Tr(E_a * E_b)`, this is symmetric and positive semidefinite without assuming `E_aᵀ = E_a`. -/
def nilradicalKoszulMetric (ad_β_inv : Matrix (Fin n) (Fin n) ℝ)
    (adOp_np : Fin d → Matrix (Fin n) (Fin n) ℝ) (a b : Fin d) : ℝ :=
  Matrix.trace ((nilradicalVielbein ad_β_inv adOp_np a)ᵀ * nilradicalVielbein ad_β_inv adOp_np b)

/-- Euler scaling on the positive nilradical `n_+`:
when `ad_β_inv * (∑ a, β a • adOp_np a) = 1`, `∑ a, β a • E_a^+ = 1` and
`∑ a, β a * Tr(E_a^+) = dim(n_+) = n`. -/
theorem nilradicalVielbein_euler
    (adOp_np : Fin d → Matrix (Fin n) (Fin n) ℝ) (β : Fin d → ℝ)
    (ad_β_inv : Matrix (Fin n) (Fin n) ℝ)
    (h_inv : ad_β_inv * (∑ a : Fin d, β a • adOp_np a) = (1 : Matrix (Fin n) (Fin n) ℝ)) :
    (∑ a : Fin d, β a • nilradicalVielbein ad_β_inv adOp_np a = 1) ∧
    (∑ a : Fin d, β a * Matrix.trace (nilradicalVielbein ad_β_inv adOp_np a) = (n : ℝ)) :=
  ⟨euler_scaling_vielbein_core adOp_np β ad_β_inv 1 h_inv,
   euler_scaling_trace_invertible adOp_np β ad_β_inv h_inv⟩

/-- Symmetry of `nilradicalKoszulMetric` without requiring `(E_a^+)ᵀ = E_a^+`. -/
theorem nilradicalKoszulMetric_symm
    (ad_β_inv : Matrix (Fin n) (Fin n) ℝ) (adOp_np : Fin d → Matrix (Fin n) (Fin n) ℝ)
    (a b : Fin d) :
    nilradicalKoszulMetric ad_β_inv adOp_np a b = nilradicalKoszulMetric ad_β_inv adOp_np b a := by
  unfold nilradicalKoszulMetric
  rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Positive semidefiniteness of `nilradicalKoszulMetric` for arbitrary (non-symmetric) `E_a^+`:
`∑ a, ∑ b, v a * v b * Tr((E_a^+)ᵀ E_b^+) = Tr(Vᵀ * V) ≥ 0`. -/
theorem nilradicalKoszulMetric_quad_nonneg
    (ad_β_inv : Matrix (Fin n) (Fin n) ℝ) (adOp_np : Fin d → Matrix (Fin n) (Fin n) ℝ)
    (v : Fin d → ℝ) :
    0 ≤ ∑ a : Fin d, ∑ b : Fin d, v a * v b * nilradicalKoszulMetric ad_β_inv adOp_np a b := by
  let V : Matrix (Fin n) (Fin n) ℝ := ∑ a : Fin d, v a • nilradicalVielbein ad_β_inv adOp_np a
  have hquad :
      ∑ a : Fin d, ∑ b : Fin d, v a * v b * nilradicalKoszulMetric ad_β_inv adOp_np a b =
        Matrix.trace (Vᵀ * V) := by
    dsimp [V, nilradicalKoszulMetric]
    rw [Matrix.transpose_sum, Matrix.sum_mul]
    simp only [Matrix.transpose_smul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [mul_comm (v a) (v b)]
  rw [hquad]
  unfold Matrix.trace Matrix.diag
  refine Finset.sum_nonneg fun j _ => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [Matrix.transpose_apply]
  exact mul_self_nonneg (V i j)

/-- **Cartan Diagonal Root Formula on `n_+`**:
In a positive-root eigenbasis `(e_{α_k})_{k : Fin n}` of `n_+`, Cartan elements act
diagonally by `α k a` and `ad_β|_{n_+}` acts diagonally by `α_k(β) = ∑ c, α k c * β c`.
Then `nilradicalKoszulMetric` equals `∑ k, (α k a * α k b) / α_k(β)²`. -/
theorem nilradicalKoszulMetric_cartan_root_formula
    (α : Fin n → Fin d → ℝ) (β : Fin d → ℝ) (a b : Fin d) :
    let ad_β_inv : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.diagonal (fun k : Fin n => (∑ c : Fin d, α k c * β c)⁻¹)
    let adOp_np : Fin d → Matrix (Fin n) (Fin n) ℝ :=
      fun c => Matrix.diagonal (fun k : Fin n => α k c)
    nilradicalKoszulMetric ad_β_inv adOp_np a b =
      ∑ k : Fin n, (α k a * α k b) / (∑ c : Fin d, α k c * β c) ^ 2 := by
  intro ad_β_inv adOp_np
  unfold nilradicalKoszulMetric nilradicalVielbein
  have hE : ∀ c : Fin d, ad_β_inv * adOp_np c =
      Matrix.diagonal (fun k : Fin n => (∑ r : Fin d, α k r * β r)⁻¹ * α k c) := fun c =>
    Matrix.diagonal_mul_diagonal _ _
  rw [hE a, hE b, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [div_eq_mul_inv, sq, _root_.mul_inv_rev]
  have hsum : (∑ r : Fin d, α k r * β r) = ∑ r : Fin d, β r * α k r :=
    Finset.sum_congr rfl fun r _ => mul_comm _ _
  rw [hsum]
  ac_rfl

end NilradicalVielbein

/-! ### 4. Symmetric-Cone Realization: `P_β` Vielbeins, BKM/Dikin Metric, & Riemann Curvature -/

section SymmetricConeVielbeinAndCurvature

variable {n : ℕ}

/-- Asymmetric left cone vielbein `E_a^{left}(β) = Y * U_a` (`Y = β⁻¹`). -/
def coneVielbeinLeft (Y U : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Y * U

/-- Symmetric cone vielbein `E_a^{sym}(β) = S * U_a * S = P_{β^{-1/2}}(U_a)` (`S² = Y = β⁻¹`). -/
def coneVielbeinSym (S U : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  S * U * S

/-- BKM / Dikin metric at `Y = β⁻¹`: `g_β(U, V) = Tr(Y * U * Y * V)`. -/
def coneBkmMetric (Y U V : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Matrix.trace (Y * U * Y * V)

/-- Amari–Jordan `(1,2)` operator `T_U(W) = U * Y * W + W * Y * U` at `Y = β⁻¹`. -/
def coneAmariOp (Y U W : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  U * Y * W + W * Y * U

/-- Symmetric-space Levi–Civita Riemann curvature on the cone at `Y = β⁻¹`:
`R(U, V)W = -(1/4) • [[U, V]_Y, W]_Y` where `[U, V]_Y = U Y V - V Y U`. -/
noncomputable def coneRiemannCurvature (Y U V W : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (-1 / 4 : ℝ) • ((U * Y * V - V * Y * U) * Y * W - W * Y * (U * Y * V - V * Y * U))

theorem coneVielbeinSym_isSymm (S U : Matrix (Fin n) (Fin n) ℝ)
    (hS : Sᵀ = S) (hU : Uᵀ = U) :
    (coneVielbeinSym S U)ᵀ = coneVielbeinSym S U := by
  unfold coneVielbeinSym
  rw [Matrix.transpose_mul, Matrix.transpose_mul, hS, hU, mul_assoc]

theorem coneBkmMetric_eq_trace_left (Y U V : Matrix (Fin n) (Fin n) ℝ) :
    coneBkmMetric Y U V = Matrix.trace (coneVielbeinLeft Y U * coneVielbeinLeft Y V) := by
  unfold coneBkmMetric coneVielbeinLeft
  simp only [mul_assoc]

theorem coneBkmMetric_eq_trace_sym (Y S U V : Matrix (Fin n) (Fin n) ℝ)
    (hSS : S * S = Y) :
    coneBkmMetric Y U V = Matrix.trace (coneVielbeinSym S U * coneVielbeinSym S V) := by
  unfold coneBkmMetric coneVielbeinSym
  rw [← hSS]
  calc
    Matrix.trace ((S * S) * U * (S * S) * V)
        = Matrix.trace (S * (S * U * S * S * V)) := by simp only [mul_assoc]
    _ = Matrix.trace ((S * U * S * S * V) * S) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace ((S * U * S) * (S * V * S)) := by simp only [mul_assoc]

theorem coneBkmMetric_symm (Y U V : Matrix (Fin n) (Fin n) ℝ) :
    coneBkmMetric Y U V = coneBkmMetric Y V U := by
  rw [coneBkmMetric_eq_trace_left, coneBkmMetric_eq_trace_left]
  exact Matrix.trace_mul_comm _ _

theorem coneBkmMetric_self_nonneg (Y S U : Matrix (Fin n) (Fin n) ℝ)
    (hSS : S * S = Y) (hS : Sᵀ = S) (hU : Uᵀ = U) :
    0 ≤ coneBkmMetric Y U U := by
  rw [coneBkmMetric_eq_trace_sym Y S U U hSS]
  have hsym : (coneVielbeinSym S U)ᵀ = coneVielbeinSym S U := coneVielbeinSym_isSymm S U hS hU
  have htr :
      Matrix.trace (coneVielbeinSym S U * coneVielbeinSym S U) =
        Matrix.trace ((coneVielbeinSym S U)ᵀ * coneVielbeinSym S U) := by
    rw [hsym]
  rw [htr]
  unfold Matrix.trace Matrix.diag
  refine Finset.sum_nonneg fun j _ => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [Matrix.transpose_apply]
  exact mul_self_nonneg (coneVielbeinSym S U i j)

theorem coneBkmMetric_quad_nonneg {d : ℕ}
    (Y S : Matrix (Fin n) (Fin n) ℝ) (U : Fin d → Matrix (Fin n) (Fin n) ℝ)
    (hSS : S * S = Y) (hS : Sᵀ = S) (hU : ∀ a : Fin d, (U a)ᵀ = U a)
    (v : Fin d → ℝ) :
    0 ≤ ∑ a : Fin d, ∑ b : Fin d, v a * v b * coneBkmMetric Y (U a) (U b) := by
  let V : Matrix (Fin n) (Fin n) ℝ := ∑ a : Fin d, v a • U a
  have hV_symm : Vᵀ = V := by
    dsimp [V]
    rw [Matrix.transpose_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.transpose_smul, hU a]
  have hquad :
      coneBkmMetric Y V V =
        ∑ a : Fin d, ∑ b : Fin d, v a * v b * coneBkmMetric Y (U a) (U b) := by
    dsimp [V, coneBkmMetric]
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ac_rfl
  rw [← hquad]
  exact coneBkmMetric_self_nonneg Y S V hSS hS hV_symm

/-- **Shima–Koszul Curvature Commutator Identity**:
`coneRiemannCurvature Y U V W = -(1/4) • [T_U, T_V] W`. -/
theorem coneRiemannCurvature_eq_neg_quarter_comm (Y U V W : Matrix (Fin n) (Fin n) ℝ) :
    coneRiemannCurvature Y U V W =
      (-1 / 4 : ℝ) • (coneAmariOp Y U (coneAmariOp Y V W) - coneAmariOp Y V (coneAmariOp Y U W)) := by
  unfold coneRiemannCurvature coneAmariOp
  congr 1
  noncomm_ring

/-- **First Bianchi Identity** for `coneRiemannCurvature`:
`R(U, V)W + R(V, W)U + R(W, U)V = 0`. -/
theorem coneRiemannCurvature_bianchi (Y U V W : Matrix (Fin n) (Fin n) ℝ) :
    coneRiemannCurvature Y U V W + coneRiemannCurvature Y V W U + coneRiemannCurvature Y W U V = 0 := by
  unfold coneRiemannCurvature
  rw [← smul_add, ← smul_add]
  have h0 :
      ((U * Y * V - V * Y * U) * Y * W - W * Y * (U * Y * V - V * Y * U)) +
        ((V * Y * W - W * Y * V) * Y * U - U * Y * (V * Y * W - W * Y * V)) +
        ((W * Y * U - U * Y * W) * Y * V - V * Y * (W * Y * U - U * Y * W)) = 0 := by
    noncomm_ring
  rw [h0, smul_zero]

/-- **Non-Positive Sectional Curvature** on the symmetric cone:
`g_β(R(U, V)V, U) = Tr(Y * R(U, V)V * Y * U) = -(1/4) Tr(Cᵀ * C) ≤ 0`
where `C = S (U Y V - V Y U) S` (`S² = Y`). -/
theorem coneRiemannCurvature_sectional_nonpos (Y S U V : Matrix (Fin n) (Fin n) ℝ)
    (hSS : S * S = Y) (hS : Sᵀ = S) (hU : Uᵀ = U) (hV : Vᵀ = V) :
    Matrix.trace (Y * coneRiemannCurvature Y U V V * Y * U) ≤ 0 := by
  let Uhat := S * U * S
  let Vhat := S * V * S
  let C := Uhat * Vhat - Vhat * Uhat
  have hUhat : Uhatᵀ = Uhat := by
    dsimp [Uhat]; rw [Matrix.transpose_mul, Matrix.transpose_mul, hS, hU, mul_assoc]
  have hVhat : Vhatᵀ = Vhat := by
    dsimp [Vhat]; rw [Matrix.transpose_mul, Matrix.transpose_mul, hS, hV, mul_assoc]
  have hC : Cᵀ = -C := by
    have hUV_t : (Uhat * Vhat)ᵀ = Vhat * Uhat := by
      rw [Matrix.transpose_mul, hUhat, hVhat]
    have hVU_t : (Vhat * Uhat)ᵀ = Uhat * Vhat := by
      rw [Matrix.transpose_mul, hVhat, hUhat]
    dsimp [C]
    rw [Matrix.transpose_sub, hUV_t, hVU_t]
    noncomm_ring
  have htr :
      Matrix.trace (Y * coneRiemannCurvature Y U V V * Y * U) =
        (-1 / 4 : ℝ) * Matrix.trace (Cᵀ * C) := by
    unfold coneRiemannCurvature
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    congr 1
    rw [← hSS]
    have hcycle :
        Matrix.trace ((S * S) * ((U * (S * S) * V - V * (S * S) * U) * (S * S) * V -
            V * (S * S) * (U * (S * S) * V - V * (S * S) * U)) * (S * S) * U) =
          Matrix.trace ((C * Vhat - Vhat * C) * Uhat) := by
      have hLHS :
          Matrix.trace ((S * S) * ((U * (S * S) * V - V * (S * S) * U) * (S * S) * V -
              V * (S * S) * (U * (S * S) * V - V * (S * S) * U)) * (S * S) * U) =
            Matrix.trace (S * ((S * ((U * (S * S) * V - V * (S * S) * U) * (S * S) * V -
              V * (S * S) * (U * (S * S) * V - V * (S * S) * U)) * S) * (S * U))) := by
        congr 1
        noncomm_ring
      rw [hLHS, Matrix.trace_mul_comm S _]
      congr 1
      dsimp [C, Uhat, Vhat]
      noncomm_ring
    rw [hcycle]
    have hcomm : Matrix.trace ((C * Vhat - Vhat * C) * Uhat) = -Matrix.trace (C * C) := by
      have h1 : (C * Vhat - Vhat * C) * Uhat = C * (Vhat * Uhat) - (Vhat * C) * Uhat := by
        noncomm_ring
      rw [h1, Matrix.trace_sub, Matrix.trace_mul_comm (Vhat * C) Uhat]
      have h2 : Uhat * (Vhat * C) = (Uhat * Vhat) * C := by noncomm_ring
      rw [h2, Matrix.trace_mul_comm (Uhat * Vhat) C, ← Matrix.trace_sub, ← Matrix.mul_sub]
      have h3 : C * (Vhat * Uhat - Uhat * Vhat) = -(C * C) := by
        dsimp [C]; noncomm_ring
      rw [h3, Matrix.trace_neg]
    have hCC : Cᵀ * C = -(C * C) := by rw [hC, Matrix.neg_mul]
    rw [hcomm, ← Matrix.trace_neg, ← hCC]
  rw [htr]
  have hsq : 0 ≤ Matrix.trace (Cᵀ * C) := by
    unfold Matrix.trace Matrix.diag
    refine Finset.sum_nonneg fun j _ => ?_
    rw [Matrix.mul_apply]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [Matrix.transpose_apply]
    exact mul_self_nonneg (C i j)
  linarith

/-- Explicit `2 × 2` witness with strictly negative sectional curvature `g_I(R(X, Z)Z, X) = -2 < 0`. -/
theorem coneRiemannCurvature_strict_neg_witness :
    Matrix.trace (1 * coneRiemannCurvature 1 matZ2R matX2R matX2R * 1 * matZ2R) = -2 := by
  unfold coneRiemannCurvature
  rw [one_mul, mul_one, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  have htr :
      Matrix.trace (((matZ2R * 1 * matX2R - matX2R * 1 * matZ2R) * 1 * matX2R -
        matX2R * 1 * (matZ2R * 1 * matX2R - matX2R * 1 * matZ2R)) * matZ2R) = 8 := by
    norm_num [matX2R, matZ2R, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
  rw [htr]
  norm_num

end SymmetricConeVielbeinAndCurvature

#print axioms euler_scaling_vielbein_core
#print axioms euler_scaling_trace_core
#print axioms euler_scaling_trace_invertible
#print axioms koszulVielbeinMetric_symm
#print axioms koszulVielbeinMetric_quad_nonneg
#print axioms vielbeinRad_euler_nilpotent
#print axioms sl2AdOp_brackets
#print axioms sl2_raw_drazin_vielbein_degenerate
#print axioms nilradicalVielbein_euler
#print axioms nilradicalKoszulMetric_symm
#print axioms nilradicalKoszulMetric_quad_nonneg
#print axioms nilradicalKoszulMetric_cartan_root_formula
#print axioms coneVielbeinSym_isSymm
#print axioms coneBkmMetric_eq_trace_left
#print axioms coneBkmMetric_eq_trace_sym
#print axioms coneBkmMetric_symm
#print axioms coneBkmMetric_self_nonneg
#print axioms coneBkmMetric_quad_nonneg
#print axioms coneRiemannCurvature_eq_neg_quarter_comm
#print axioms coneRiemannCurvature_bianchi
#print axioms coneRiemannCurvature_sectional_nonpos
#print axioms coneRiemannCurvature_strict_neg_witness

end InfoGeometry.PureMath.StructureConstantVielbeinDrazin

private theorem noncomm_witness_mat_3_Real :
    ∃ X Y : Matrix (Fin 3) (Fin 3) ℝ, X * Y ≠ Y * X := by
  let X : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0
  let Y : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => if i = 1 ∧ j = 0 then 1 else 0
  refine ⟨X, Y, ?_⟩
  intro h
  have h00 : (X * Y) 0 0 = (Y * X) 0 0 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 0) h
  rw [Matrix.mul_apply, Matrix.mul_apply] at h00
  have h1 : (∑ k : Fin 3, X 0 k * Y k 0) = 1 := by
    rw [Finset.sum_eq_single (1 : Fin 3)]
    · simp [X, Y]
    · intro k _ hk; simp [X, Y, hk]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have h0 : (∑ k : Fin 3, Y 0 k * X k 0) = 0 := by
    simp [X, Y]
  rw [h1, h0] at h00
  exact one_ne_zero h00
