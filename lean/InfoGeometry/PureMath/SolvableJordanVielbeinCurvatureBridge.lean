/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.PureMath.StructureConstantVielbeinScaleBridge
import InfoGeometry.PureMath.ReductiveHomogeneousNomizuSuperGrassmannian
import InfoGeometry.PureMath.WeylDikinAnomalyClock
import InfoGeometry.PureMath.HessianCurvatureJordan
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing

set_option autoImplicit false

/-!
# Solvable & Jordan Vielbein Cones, Adjoint Singularity Trap, and Curvature

Pure-mathematical bridge in `InfoGeometry.PureMath`:
1. **Universal Lie Adjoint Singularity Trap**:
   Proves `adMat L β *ᵥ β = 0` for any `LieStructureConstants d` (`ad_mat_mul_vec_self_eq_zero`)
   and hence non-left-invertibility (`ad_mat_not_left_invertible`) whenever `β ≠ 0`,
   with explicit witnesses for `su(2)`, `sl(2, ℝ)`, and the full adjoint of `b_+(2)`.
2. **Non-Singular `d = 3` Cone (a): Upper-Triangular Solvable Cone `b_+(2)`**:
   Uses the left-regular associative representation `L_a` on `(E₁₁, E₂₂, E₁₂)` where
   `det L_β = β₀² β₁ ≠ 0` on `β₀ > 0, β₁ > 0`, giving `E_a = A_solv⁻¹ L_a` with
   `∑ β_a • E_a = 1`, `vielbeinMetric E` Euler contractions (`= 3`), `S₃`-symmetric
   `amariTensor E` with Euler contraction `-2 g_{ab}`, and `[E₀, E₂] ≠ 0`.
3. **Non-Singular Cone (b): Cartan Cone `h^+` on Positive-Root Nilradical `n_+` of `sl(3, ℝ)`**:
   Shows `ad_{H(β)}|_{n_+}` (`β ∈ h^+`, `H(β) ∉ n_+`) has determinant `β₀ β₁ (β₀ + β₁) > 0`,
   and its matrix-vielbein metric equals `koszulConeMetric` with quadratic contraction `= 3`.
4. **Non-Singular `d = 3` Cone (c): Jordan Quadratic Representation `P_β` on `Sym^+(2)`**:
   Proves `det(sym2QuadRep x y z) = (x y - z²)³`, `det(sym2LeftRep x y z) = (1/2)(x+y)(x y - z²)`,
   the Jordan identity `P_x = 2 L_x² - L_{x²}`, and instantiates `Sym^+(2)` vielbeins
   with `∑ β_a • E_a = 1`, quadratic metric contraction `= 3`, `S₃`-symmetric `amariTensor`,
   nonzero skewness, and `[E₀, E₂] ≠ 0`.
-/

noncomputable section

namespace InfoGeometry.PureMath.SolvableJordanVielbeinCurvatureBridge

open scoped Matrix BigOperators
open InfoGeometry.PureMath.StructureConstantVielbeinScaleBridge
open InfoGeometry.PureMath.ReductiveHomogeneousNomizuSuperGrassmannian
open InfoGeometry.PureMath.WeylDikinAnomalyClock

/-! ### 1. Universal Lie Adjoint Singularity Trap (`ad_β(β) = 0`) -/

theorem ad_mat_mul_vec_self_eq_zero {d : ℕ}
    (L : LieStructureConstants d) (β : Fin d → ℝ) :
    adMat L β *ᵥ β = 0 := by
  ext c
  simp only [Matrix.mulVec, dotProduct, adMat, Matrix.of_apply, Pi.zero_apply]
  have hsum :
      (∑ b : Fin d, (∑ a : Fin d, β a * L.f a b c) * β b) =
        -(∑ b : Fin d, (∑ a : Fin d, β a * L.f a b c) * β b) := by
    calc ∑ b : Fin d, (∑ a : Fin d, β a * L.f a b c) * β b
        = ∑ b : Fin d, ∑ a : Fin d, β a * L.f a b c * β b := by
            refine Finset.sum_congr rfl fun b _ => Finset.sum_mul _ _ _
      _ = ∑ a : Fin d, ∑ b : Fin d, β a * L.f a b c * β b := Finset.sum_comm
      _ = ∑ a : Fin d, ∑ b : Fin d, -(β b * L.f b a c * β a) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            rw [L.f_antisymm a b c]
            ring
      _ = -(∑ a : Fin d, ∑ b : Fin d, β b * L.f b a c * β a) := by
            simp only [Finset.sum_neg_distrib]
      _ = -(∑ a : Fin d, (∑ b : Fin d, β b * L.f b a c) * β a) := by
            congr 1
            refine Finset.sum_congr rfl fun a _ => (Finset.sum_mul _ _ _).symm
  linarith

theorem ad_mat_not_left_invertible {d : ℕ}
    (L : LieStructureConstants d) (β : Fin d → ℝ) (hβ : β ≠ 0) :
    ¬ ∃ A_inv : Matrix (Fin d) (Fin d) ℝ, A_inv * adMat L β = 1 := by
  rintro ⟨A_inv, hInv⟩
  have hmul : (A_inv * adMat L β) *ᵥ β = (1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ β :=
    congrArg (fun M => M *ᵥ β) hInv
  rw [← Matrix.mulVec_mulVec, ad_mat_mul_vec_self_eq_zero, Matrix.mulVec_zero, Matrix.one_mulVec] at hmul
  exact hβ hmul.symm

/-- Structure constants of `sl(2, ℝ)` in basis `(H, E, F)` with
`[H, E] = 2 E`, `[H, F] = -2 F`, `[E, F] = H`. -/
def sl2StructureConstants : LieStructureConstants 3 where
  f a b c :=
    if a = 0 ∧ b = 1 ∧ c = 1 then 2
    else if a = 1 ∧ b = 0 ∧ c = 1 then -2
    else if a = 0 ∧ b = 2 ∧ c = 2 then -2
    else if a = 2 ∧ b = 0 ∧ c = 2 then 2
    else if a = 1 ∧ b = 2 ∧ c = 0 then 1
    else if a = 2 ∧ b = 1 ∧ c = 0 then -1
    else 0
  f_antisymm a b c := by
    fin_cases a <;> fin_cases b <;> fin_cases c <;> norm_num

/-- Lie-algebra structure constants of the 3D upper-triangular Borel `b_+(2)` in basis
`(E₁₁, E₂₂, E₁₂)` with `[E₁₁, E₁₂] = E₁₂` and `[E₂₂, E₁₂] = -E₁₂`. -/
def b2LieStructureConstants : LieStructureConstants 3 where
  f a b c :=
    if a = 0 ∧ b = 2 ∧ c = 2 then 1
    else if a = 2 ∧ b = 0 ∧ c = 2 then -1
    else if a = 1 ∧ b = 2 ∧ c = 2 then -1
    else if a = 2 ∧ b = 1 ∧ c = 2 then 1
    else 0
  f_antisymm a b c := by
    fin_cases a <;> fin_cases b <;> fin_cases c <;> norm_num

theorem su2_ad_mat_singular_witness :
    let β : Fin 3 → ℝ := ![1, 0, 0]
    adMat su2StructureConstants β *ᵥ β = 0 ∧
      Matrix.det (adMat su2StructureConstants β) = 0 ∧
      ¬ ∃ A_inv : Matrix (Fin 3) (Fin 3) ℝ, A_inv * adMat su2StructureConstants β = 1 := by
  intro β
  have hβ : β ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    norm_num [β] at h0
  have hdet : Matrix.det (adMat su2StructureConstants β) = 0 := by
    rw [Matrix.det_fin_three]
    norm_num [adMat, su2StructureConstants, β, Fin.sum_univ_three]
  exact ⟨ad_mat_mul_vec_self_eq_zero su2StructureConstants β, hdet,
    ad_mat_not_left_invertible su2StructureConstants β hβ⟩

theorem sl2_ad_mat_singular_witness :
    let β : Fin 3 → ℝ := ![1, 0, 0]
    adMat sl2StructureConstants β *ᵥ β = 0 ∧
      Matrix.det (adMat sl2StructureConstants β) = 0 ∧
      (¬ ∃ A_inv : Matrix (Fin 3) (Fin 3) ℝ, A_inv * adMat sl2StructureConstants β = 1) ∧
      adMat sl2StructureConstants ![1, 0, 0] * adMat sl2StructureConstants ![0, 1, 0] ≠
        adMat sl2StructureConstants ![0, 1, 0] * adMat sl2StructureConstants ![1, 0, 0] := by
  intro β
  have hβ : β ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    norm_num [β] at h0
  have hdet : Matrix.det (adMat sl2StructureConstants β) = 0 := by
    rw [Matrix.det_fin_three]
    norm_num [adMat, sl2StructureConstants, β, Fin.sum_univ_three]
  have hnc :
      adMat sl2StructureConstants ![1, 0, 0] * adMat sl2StructureConstants ![0, 1, 0] ≠
        adMat sl2StructureConstants ![0, 1, 0] * adMat sl2StructureConstants ![1, 0, 0] := by
    intro h
    have h10 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 1 0) h
    norm_num [adMat, sl2StructureConstants, Matrix.mul_apply, Fin.sum_univ_three] at h10
  exact ⟨ad_mat_mul_vec_self_eq_zero sl2StructureConstants β, hdet,
    ad_mat_not_left_invertible sl2StructureConstants β hβ, hnc⟩

theorem b2_lie_ad_mat_singular_witness :
    let β : Fin 3 → ℝ := ![1, 2, 1]
    adMat b2LieStructureConstants β *ᵥ β = 0 ∧
      ¬ ∃ A_inv : Matrix (Fin 3) (Fin 3) ℝ, A_inv * adMat b2LieStructureConstants β = 1 := by
  intro β
  have hβ : β ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    norm_num [β] at h0
  exact ⟨ad_mat_mul_vec_self_eq_zero b2LieStructureConstants β,
    ad_mat_not_left_invertible b2LieStructureConstants β hβ⟩

/-! ### 2. Alternative (a): 3D Upper-Triangular Solvable Cone `b_+(2)` (Left-Regular Rep) -/

/-- Left-regular multiplication matrices `L_a` for the 3D upper-triangular associative
algebra `b_+(2)` in basis `(E₁₁, E₂₂, E₁₂)`. -/
def solvB2Basis : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ
  | 0 => !![1, 0, 0; 0, 0, 0; 0, 0, 1]
  | 1 => !![0, 0, 0; 0, 1, 0; 0, 0, 0]
  | 2 => !![0, 0, 0; 0, 0, 0; 0, 1, 0]

/-- Pencil `L_β = ∑ a, β_a L_a` on `b_+(2)`. -/
def solvB2Pencil (β : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ∑ a : Fin 3, β a • solvB2Basis a

/-- Explicit inverse `L_β⁻¹` on the open cone `β₀ ≠ 0, β₁ ≠ 0`. -/
def solvB2PencilInv (β : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(β 0)⁻¹, 0, 0; 0, (β 1)⁻¹, 0; 0, -(β 2 / (β 0 * β 1)), (β 0)⁻¹]

/-- Structure-constant vielbeins `E_a = L_β⁻¹ L_a` on `b_+(2)`. -/
def solvB2Vielbein (β : Fin 3 → ℝ) (a : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  solvB2PencilInv β * solvB2Basis a

lemma solv_b2_pencil_eq (β : Fin 3 → ℝ) :
    solvB2Pencil β = !![β 0, 0, 0; 0, β 1, 0; 0, β 2, β 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [solvB2Pencil, solvB2Basis, Fin.sum_univ_three]

theorem solv_b2_pencil_det (β : Fin 3 → ℝ) :
    Matrix.det (solvB2Pencil β) = β 0 ^ 2 * β 1 := by
  rw [solv_b2_pencil_eq, Matrix.det_fin_three]
  norm_num
  ring

theorem solv_b2_cone_det_pos (β : Fin 3 → ℝ) (h0 : 0 < β 0) (h1 : 0 < β 1) :
    0 < Matrix.det (solvB2Pencil β) := by
  rw [solv_b2_pencil_det]
  exact mul_pos (sq_pos_of_pos h0) h1

theorem solv_b2_pencil_inv_mul (β : Fin 3 → ℝ) (h0 : β 0 ≠ 0) (h1 : β 1 ≠ 0) :
    solvB2PencilInv β * solvB2Pencil β = 1 := by
  rw [solv_b2_pencil_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [solvB2PencilInv, Matrix.mul_apply, Fin.sum_univ_three, h0, h1]
  field_simp [h0, h1]
  ring

theorem solv_b2_vielbein_euler (β : Fin 3 → ℝ) (h0 : β 0 ≠ 0) (h1 : β 1 ≠ 0) :
    ∑ a : Fin 3, β a • solvB2Vielbein β a = 1 :=
  pencil_vielbein_contraction solvB2Basis β (solvB2Pencil β) (solvB2PencilInv β)
    rfl (solv_b2_pencil_inv_mul β h0 h1)

theorem solv_b2_vielbein_metric_euler (β : Fin 3 → ℝ) (h0 : β 0 ≠ 0) (h1 : β 1 ≠ 0) :
    (∀ b : Fin 3, ∑ a : Fin 3, β a * vielbeinMetric (solvB2Vielbein β) a b =
      (solvB2Vielbein β b).trace) ∧
    ∑ a : Fin 3, ∑ b : Fin 3, β a * β b * vielbeinMetric (solvB2Vielbein β) a b = 3 := by
  have heuler := solv_b2_vielbein_euler β h0 h1
  exact ⟨fun b => vielbein_metric_euler_contract (solvB2Vielbein β) β heuler b,
    by simpa using vielbein_metric_quad_contract (solvB2Vielbein β) β heuler⟩

theorem solv_b2_amari_symm_and_euler (β : Fin 3 → ℝ) (h0 : β 0 ≠ 0) (h1 : β 1 ≠ 0)
    (a b c : Fin 3) :
    amariTensor (solvB2Vielbein β) a b c = amariTensor (solvB2Vielbein β) b a c ∧
    amariTensor (solvB2Vielbein β) a b c = amariTensor (solvB2Vielbein β) a c b ∧
    ∑ k : Fin 3, β k * amariTensor (solvB2Vielbein β) a b k =
      -2 * vielbeinMetric (solvB2Vielbein β) a b := by
  have heuler := solv_b2_vielbein_euler β h0 h1
  exact ⟨amari_chentsov_symm_ab (solvB2Vielbein β) a b c,
    amari_chentsov_symm_bc (solvB2Vielbein β) a b c,
    amari_chentsov_euler_contract (solvB2Vielbein β) β heuler a b⟩

theorem solv_b2_amari_nonzero (β : Fin 3 → ℝ) (h0 : β 0 ≠ 0) :
    amariTensor (solvB2Vielbein β) 0 0 0 = -4 / β 0 ^ 3 ∧
      amariTensor (solvB2Vielbein β) 0 0 0 ≠ 0 := by
  have hval : amariTensor (solvB2Vielbein β) 0 0 0 = -4 / β 0 ^ 3 := by
    unfold amariTensor solvB2Vielbein solvB2PencilInv solvB2Basis
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three]
    field_simp [h0]
    ring
  refine ⟨hval, ?_⟩
  rw [hval]
  exact div_ne_zero (by norm_num) (pow_ne_zero 3 h0)

theorem solv_b2_curvature_noncomm (β : Fin 3 → ℝ) (h0 : β 0 ≠ 0) :
    solvB2Vielbein β 0 * solvB2Vielbein β 2 ≠
      solvB2Vielbein β 2 * solvB2Vielbein β 0 := by
  intro h
  have h21 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 2 1) h
  have hinv2 : (β 0)⁻¹ * (β 0)⁻¹ = 0 := by
    simpa [solvB2Vielbein, solvB2PencilInv, solvB2Basis,
      Matrix.mul_apply, Fin.sum_univ_three] using h21
  exact (inv_ne_zero h0) (mul_self_eq_zero.mp hinv2)

/-! ### 3. Alternative (b): Cartan Cone `h^+` on Positive-Root Nilradical `n_+` of `sl(3, ℝ)` -/

/-- Traceless Cartan element `H(β) ∈ sl(3, ℝ)` parameterized by simple-root values
`β = (α₁(H), α₂(H))`. -/
def sl3CartanDiag (β : Fin 2 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(2 * β 0 + β 1) / 3, 0, 0;
     0, (-β 0 + β 1) / 3, 0;
     0, 0, -(β 0 + 2 * β 1) / 3]

theorem sl3_cartan_trace_zero (β : Fin 2 → ℝ) :
    (sl3CartanDiag β).trace = 0 := by
  simp [sl3CartanDiag, Matrix.trace, Matrix.diag, Fin.sum_univ_three]
  ring

/-- Root-vector basis `(E₁₂, E₂₃, E₁₃)` of the positive-root nilradical `n_+ ⊂ sl(3, ℝ)`. -/
def sl3NilradicalBasis : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ
  | 0 => !![0, 1, 0; 0, 0, 0; 0, 0, 0]
  | 1 => !![0, 0, 0; 0, 0, 1; 0, 0, 0]
  | 2 => !![0, 0, 1; 0, 0, 0; 0, 0, 0]

/-- Positive roots `(α₁, α₂, α₁ + α₂)` of `sl(3, ℝ)`. -/
def sl3PosRoots : Fin 3 → Fin 2 → ℝ :=
  ![ ![1, 0], ![0, 1], ![1, 1] ]

theorem sl3_cartan_ad_eigenvalues (β : Fin 2 → ℝ) (k : Fin 3) :
    sl3CartanDiag β * sl3NilradicalBasis k - sl3NilradicalBasis k * sl3CartanDiag β =
      rootVal sl3PosRoots β k • sl3NilradicalBasis k := by
  fin_cases k
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sl3CartanDiag, sl3NilradicalBasis, rootVal, sl3PosRoots]
    ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sl3CartanDiag, sl3NilradicalBasis, rootVal, sl3PosRoots]
    ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sl3CartanDiag, sl3NilradicalBasis, rootVal, sl3PosRoots]
    ring

/-- Because `H(β) ∉ n_+` for every `β ≠ 0`, `ad_{H(β)}` escapes the `ad_β(β) = 0` kernel trap
when restricted to `n_+`. -/
theorem sl3_cartan_not_in_nilradical (β : Fin 2 → ℝ) (hβ : β ≠ 0) :
    ¬ ∃ c : Fin 3 → ℝ, sl3CartanDiag β = ∑ k : Fin 3, c k • sl3NilradicalBasis k := by
  rintro ⟨c, hc⟩
  have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 0) hc
  have h11 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 1 1) hc
  simp [sl3CartanDiag, sl3NilradicalBasis, Fin.sum_univ_three] at h00 h11
  have hb0 : β 0 = 0 := by linarith
  have hb1 : β 1 = 0 := by linarith
  apply hβ
  ext i
  fin_cases i
  · exact hb0
  · exact hb1

/-- Restricted adjoint matrices `ad_{H_a}|_{n_+}` in the root-vector basis `(E₁₂, E₂₃, E₁₃)`. -/
def sl3NilAdBasis : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ
  | 0 => !![1, 0, 0; 0, 0, 0; 0, 0, 1]
  | 1 => !![0, 0, 0; 0, 1, 0; 0, 0, 1]

/-- Restricted adjoint operator `ad_{H(β)}|_{n_+}`. -/
def sl3NilAd (β : Fin 2 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ∑ a : Fin 2, β a • sl3NilAdBasis a

/-- Inverse `(ad_{H(β)}|_{n_+})⁻¹` on the positive Weyl chamber `β₀ > 0, β₁ > 0`. -/
def sl3NilAdInv (β : Fin 2 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(β 0)⁻¹, 0, 0; 0, (β 1)⁻¹, 0; 0, 0, (β 0 + β 1)⁻¹]

/-- Cartan–nilradical vielbeins `E_a = (ad_{H(β)}|_{n_+})⁻¹ ad_{H_a}|_{n_+}`. -/
def sl3CartanVielbein (β : Fin 2 → ℝ) (a : Fin 2) : Matrix (Fin 3) (Fin 3) ℝ :=
  sl3NilAdInv β * sl3NilAdBasis a

lemma sl3_nil_ad_eq (β : Fin 2 → ℝ) :
    sl3NilAd β = !![β 0, 0, 0; 0, β 1, 0; 0, 0, β 0 + β 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl3NilAd, sl3NilAdBasis, Fin.sum_univ_two]

theorem sl3_nil_ad_det (β : Fin 2 → ℝ) :
    Matrix.det (sl3NilAd β) = β 0 * β 1 * (β 0 + β 1) := by
  rw [sl3_nil_ad_eq, Matrix.det_fin_three]
  norm_num

theorem sl3_nil_ad_chamber_det_pos (β : Fin 2 → ℝ) (h0 : 0 < β 0) (h1 : 0 < β 1) :
    0 < Matrix.det (sl3NilAd β) := by
  rw [sl3_nil_ad_det]
  exact mul_pos (mul_pos h0 h1) (add_pos h0 h1)

theorem sl3_nil_ad_inv_mul (β : Fin 2 → ℝ)
    (h0 : β 0 ≠ 0) (h1 : β 1 ≠ 0) (h01 : β 0 + β 1 ≠ 0) :
    sl3NilAdInv β * sl3NilAd β = 1 := by
  rw [sl3_nil_ad_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl3NilAdInv, Matrix.mul_apply, Fin.sum_univ_three, h0, h1, h01]

theorem sl3_cartan_vielbein_euler (β : Fin 2 → ℝ)
    (h0 : β 0 ≠ 0) (h1 : β 1 ≠ 0) (h01 : β 0 + β 1 ≠ 0) :
    ∑ a : Fin 2, β a • sl3CartanVielbein β a = 1 :=
  pencil_vielbein_contraction sl3NilAdBasis β (sl3NilAd β) (sl3NilAdInv β)
    rfl (sl3_nil_ad_inv_mul β h0 h1 h01)

theorem sl3_cartan_vielbein_metric_eq_koszul (β : Fin 2 → ℝ) (a b : Fin 2) :
    vielbeinMetric (sl3CartanVielbein β) a b = koszulConeMetric sl3PosRoots β a b := by
  unfold vielbeinMetric sl3CartanVielbein sl3NilAdInv sl3NilAdBasis koszulConeMetric
    rootVal sl3PosRoots
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two,
      sq, div_eq_mul_inv]

theorem sl3_cartan_vielbein_quad_contract (β : Fin 2 → ℝ)
    (h0 : β 0 ≠ 0) (h1 : β 1 ≠ 0) (h01 : β 0 + β 1 ≠ 0) :
    ∑ a : Fin 2, ∑ b : Fin 2, β a * β b * vielbeinMetric (sl3CartanVielbein β) a b = 3 := by
  have hne : ∀ k : Fin 3, rootVal sl3PosRoots β k ≠ 0 := by
    intro k
    fin_cases k <;> simp [rootVal, sl3PosRoots, Fin.sum_univ_two, h0, h1, h01]
  have hrew :
      (∑ a : Fin 2, ∑ b : Fin 2, β a * β b * vielbeinMetric (sl3CartanVielbein β) a b) =
        ∑ a : Fin 2, ∑ b : Fin 2, β a * koszulConeMetric sl3PosRoots β a b * β b := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [sl3_cartan_vielbein_metric_eq_koszul]
    ring
  rw [hrew]
  simpa using koszul_cone_metric_quad_contract sl3PosRoots β hne

/-! ### 4. Alternative (c): Jordan Quadratic Representation `P_β` on `Sym^+(2)` (`d = 3`) -/

/-- Jordan quadratic representation `P_β(X) = β X β` on `Sym(2)` in basis
`(E₁₁, E₂₂, E₁₂ + E₂₁)` with coordinates `(x, y, z) ↔ [[x, z], [z, y]]`. -/
def sym2QuadRep (x y z : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![x ^ 2, z ^ 2, 2 * x * z;
     z ^ 2, y ^ 2, 2 * y * z;
     x * z, y * z, x * y + z ^ 2]

/-- Exact determinant formula `det(P_β) = (det β)^{n+1} = (x y - z²)³` for `Sym^+(2)`. -/
theorem sym2_quad_rep_det (x y z : ℝ) :
    Matrix.det (sym2QuadRep x y z) = (x * y - z ^ 2) ^ 3 := by
  rw [sym2QuadRep, Matrix.det_fin_three]
  norm_num
  ring

theorem sym2_quad_rep_pos_det (x y z : ℝ) (hdet : 0 < x * y - z ^ 2) :
    0 < Matrix.det (sym2QuadRep x y z) := by
  rw [sym2_quad_rep_det]
  exact pow_pos hdet 3

/-- Left-multiplication basis `L_{T_a}` on `Sym(2)` in basis `(E₁₁, E₂₂, E₁₂ + E₂₁)`. -/
def sym2LeftBasis : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ
  | 0 => !![1, 0, 0; 0, 0, 0; 0, 0, 1 / 2]
  | 1 => !![0, 0, 0; 0, 1, 0; 0, 0, 1 / 2]
  | 2 => !![0, 0, 1; 0, 0, 1; 1 / 2, 1 / 2, 0]

/-- Jordan left-multiplication operator `L_β` on `Sym(2)` for `β = [[x, z], [z, y]]`. -/
def sym2LeftRep (x y z : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![x, 0, z; 0, y, z; z / 2, z / 2, (x + y) / 2]

theorem sym2_left_rep_eq_sum (x y z : ℝ) :
    sym2LeftRep x y z = x • sym2LeftBasis 0 + y • sym2LeftBasis 1 + z • sym2LeftBasis 2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sym2LeftRep, sym2LeftBasis] <;> ring

theorem sym2_left_rep_det (x y z : ℝ) :
    Matrix.det (sym2LeftRep x y z) = (1 / 2 : ℝ) * (x + y) * (x * y - z ^ 2) := by
  rw [sym2LeftRep, Matrix.det_fin_three]
  norm_num
  ring

/-- Fundamental Jordan quadratic identity `P_β = 2 L_β² - L_{β²}` on `Sym(2)`. -/
theorem sym2_quad_rep_jordan_identity (x y z : ℝ) :
    sym2QuadRep x y z =
      (2 : ℝ) • (sym2LeftRep x y z * sym2LeftRep x y z) -
        sym2LeftRep (x ^ 2 + z ^ 2) (y ^ 2 + z ^ 2) ((x + y) * z) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sym2QuadRep, sym2LeftRep] <;> ring

/-- Concrete interior point `β = (2, 2, 1)` in `Sym^+(2)` (`[[2, 1], [1, 2]]`, `det = 3 > 0`). -/
def sym2WitnessBeta : Fin 3 → ℝ := ![2, 2, 1]

def sym2WitnessMat : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]

theorem sym2_witness_mat_pos_def :
    sym2WitnessMat.PosDef ∧ Matrix.det sym2WitnessMat = 3 := by
  have hsymm : sym2WitnessMat.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sym2WitnessMat]
  refine ⟨Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun x hx => ?_, ?_⟩
  · have hquad :
        star x ⬝ᵥ (sym2WitnessMat *ᵥ x) =
          (x 0 + x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 := by
      simp [dotProduct, Matrix.mulVec, sym2WitnessMat, Fin.sum_univ_two]
      ring
    rw [hquad]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hx
      ext i
      fin_cases i
      · exact h.1
      · exact h.2
    rcases hne with h0 | h1
    · have hp0 : 0 < x 0 ^ 2 := sq_pos_of_ne_zero h0
      have hp1 : 0 ≤ (x 0 + x 1) ^ 2 := sq_nonneg _
      have hp2 : 0 ≤ x 1 ^ 2 := sq_nonneg _
      linarith
    · have hp1 : 0 < x 1 ^ 2 := sq_pos_of_ne_zero h1
      have hp0 : 0 ≤ (x 0 + x 1) ^ 2 := sq_nonneg _
      have hp2 : 0 ≤ x 0 ^ 2 := sq_nonneg _
      linarith
  · rw [sym2WitnessMat, Matrix.det_fin_two]
    norm_num

def sym2WitnessA : Matrix (Fin 3) (Fin 3) ℝ :=
  ∑ a : Fin 3, sym2WitnessBeta a • sym2LeftBasis a

def sym2WitnessAInv : Matrix (Fin 3) (Fin 3) ℝ :=
  !![7 / 12, 1 / 12, -1 / 3;
     1 / 12, 7 / 12, -1 / 3;
     -1 / 6, -1 / 6, 2 / 3]

def sym2WitnessVielbein (a : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  sym2WitnessAInv * sym2LeftBasis a

theorem sym2_witness_inv_mul :
    sym2WitnessAInv * sym2WitnessA = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [sym2WitnessAInv, sym2WitnessA, sym2WitnessBeta, sym2LeftBasis,
      Matrix.mul_apply, Fin.sum_univ_three]

theorem sym2_witness_vielbein_euler :
    ∑ a : Fin 3, sym2WitnessBeta a • sym2WitnessVielbein a = 1 :=
  pencil_vielbein_contraction sym2LeftBasis sym2WitnessBeta sym2WitnessA sym2WitnessAInv
    rfl sym2_witness_inv_mul

theorem sym2_witness_vielbein_metric_euler :
    (∀ b : Fin 3, ∑ a : Fin 3, sym2WitnessBeta a * vielbeinMetric sym2WitnessVielbein a b =
      (sym2WitnessVielbein b).trace) ∧
    ∑ a : Fin 3, ∑ b : Fin 3, sym2WitnessBeta a * sym2WitnessBeta b *
      vielbeinMetric sym2WitnessVielbein a b = 3 := by
  refine ⟨fun b => vielbein_metric_euler_contract sym2WitnessVielbein sym2WitnessBeta
      sym2_witness_vielbein_euler b, ?_⟩
  simpa using vielbein_metric_quad_contract sym2WitnessVielbein sym2WitnessBeta
    sym2_witness_vielbein_euler

theorem sym2_witness_amari_symm_and_euler :
    (∀ a b c : Fin 3,
      amariTensor sym2WitnessVielbein a b c = amariTensor sym2WitnessVielbein b a c ∧
      amariTensor sym2WitnessVielbein a b c = amariTensor sym2WitnessVielbein a c b) ∧
    (∀ a b : Fin 3,
      ∑ c : Fin 3, sym2WitnessBeta c * amariTensor sym2WitnessVielbein a b c =
        -2 * vielbeinMetric sym2WitnessVielbein a b) ∧
    amariTensor sym2WitnessVielbein 0 0 2 = 16 / 27 ∧
    amariTensor sym2WitnessVielbein 0 0 2 ≠ 0 := by
  refine ⟨fun a b c => ⟨amari_chentsov_symm_ab sym2WitnessVielbein a b c,
      amari_chentsov_symm_bc sym2WitnessVielbein a b c⟩,
    fun a b => amari_chentsov_euler_contract sym2WitnessVielbein sym2WitnessBeta
      sym2_witness_vielbein_euler a b,
    ?_, ?_⟩
  · norm_num [amariTensor, sym2WitnessVielbein, sym2WitnessAInv, sym2LeftBasis,
      Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three]
  · norm_num [amariTensor, sym2WitnessVielbein, sym2WitnessAInv, sym2LeftBasis,
      Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three]

theorem sym2_witness_curvature_noncomm :
    sym2WitnessVielbein 0 * sym2WitnessVielbein 2 ≠
      sym2WitnessVielbein 2 * sym2WitnessVielbein 0 := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 0) h
  norm_num [sym2WitnessVielbein, sym2WitnessAInv, sym2LeftBasis,
    Matrix.mul_apply, Fin.sum_univ_three] at h00

/-! ### 5. Trap T16 Non-Commutativity Witnesses & Axiom Verification -/

theorem mat2_real_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A :=
  StructureConstantVielbeinScaleBridge.mat2_real_noncomm

theorem mat3_real_noncomm_witness :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℝ, A * B ≠ B * A :=
  ReductiveHomogeneousNomizuSuperGrassmannian.mat3_real_noncomm

#print axioms ad_mat_mul_vec_self_eq_zero
#print axioms ad_mat_not_left_invertible
#print axioms su2_ad_mat_singular_witness
#print axioms sl2_ad_mat_singular_witness
#print axioms b2_lie_ad_mat_singular_witness
#print axioms solv_b2_pencil_det
#print axioms solv_b2_vielbein_euler
#print axioms solv_b2_vielbein_metric_euler
#print axioms solv_b2_amari_symm_and_euler
#print axioms solv_b2_amari_nonzero
#print axioms solv_b2_curvature_noncomm
#print axioms sl3_cartan_ad_eigenvalues
#print axioms sl3_cartan_not_in_nilradical
#print axioms sl3_nil_ad_det
#print axioms sl3_cartan_vielbein_metric_eq_koszul
#print axioms sl3_cartan_vielbein_quad_contract
#print axioms sym2_quad_rep_det
#print axioms sym2_left_rep_det
#print axioms sym2_quad_rep_jordan_identity
#print axioms sym2_witness_mat_pos_def
#print axioms sym2_witness_vielbein_euler
#print axioms sym2_witness_vielbein_metric_euler
#print axioms sym2_witness_amari_symm_and_euler
#print axioms sym2_witness_curvature_noncomm

end InfoGeometry.PureMath.SolvableJordanVielbeinCurvatureBridge

end
