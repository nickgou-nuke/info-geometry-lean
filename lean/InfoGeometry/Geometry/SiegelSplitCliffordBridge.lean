/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Geometry.RealSiegelSpace
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic

/-!
# Siegel Upper Half-Space, Maximally Isotropic Lagrangian Graphs, and Cl(1,1) Carriers

Bridges the pure real Siegel space `RealSiegelSpace n` (`Ω = X + iY`, `Xᵀ = X`, `Yᵀ = Y`,
`Y > 0`) to complex geometry via the symplectic graph subspace `L_Ω = {(v, Ω v)} ⊆ ℂⁿ × ℂⁿ`,
proving symmetry of `Ω`, symplectic isotropy on `L_Ω`, half-dimension `finrank L_Ω = n`,
strict positivity `Im(v* Ω v) > 0` for `v ≠ 0`, and the concrete `2×2` `Cl(1,1)` null
generators and chirality Peirce projectors.
-/

namespace InfoGeometry.Geometry.SiegelSplitCliffordBridge

open InfoGeometry.Geometry.Cartan
open scoped BigOperators
open scoped Matrix

set_option autoImplicit false

/-- Complex symmetric period matrix `Ω = X + i Y` associated to a real Siegel point. -/
noncomputable def siegelMat {n : ℕ} (Ω : RealSiegelSpace n) : Matrix (Fin n) (Fin n) ℂ :=
  Ω.X.map Complex.ofReal + Complex.I • Ω.Y.map Complex.ofReal

/-- Standard complex symplectic form `∑ (u₁ᵢ v₂ᵢ - u₂ᵢ v₁ᵢ)` on `ℂⁿ × ℂⁿ`. -/
def sympSplitForm {n : ℕ} (u v : (Fin n → ℂ) × (Fin n → ℂ)) : ℂ :=
  dotProduct u.1 v.2 - dotProduct u.2 v.1

/-- Linear embedding `v ↦ (v, Ω v)` carving out the Lagrangian graph `L_Ω`. -/
noncomputable def siegelGraphMap {n : ℕ} (Ω : RealSiegelSpace n) :
    (Fin n → ℂ) →ₗ[ℂ] ((Fin n → ℂ) × (Fin n → ℂ)) where
  toFun v := (v, (siegelMat Ω).mulVec v)
  map_add' u v := by
    ext i <;> simp [Matrix.mulVec_add]
  map_smul' c v := by
    ext i <;> simp [Matrix.mulVec_smul]

/-- Complex Lagrangian graph subspace `L_Ω = range(v ↦ (v, Ω v))`. -/
noncomputable def siegelGraph {n : ℕ} (Ω : RealSiegelSpace n) :
    Submodule ℂ ((Fin n → ℂ) × (Fin n → ℂ)) :=
  (siegelGraphMap Ω).range

theorem siegelMat_transpose {n : ℕ} (Ω : RealSiegelSpace n) :
    (siegelMat Ω)ᵀ = siegelMat Ω := by
  ext i j
  have hx := congrFun (congrFun Ω.X_symm.eq i) j
  have hy := congrFun (congrFun Ω.Y_symm.eq i) j
  simp only [siegelMat, Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.map_apply, smul_eq_mul] at hx hy ⊢
  rw [hx, hy]

theorem siegelGraph_isotropic {n : ℕ} (Ω : RealSiegelSpace n)
    {u v : (Fin n → ℂ) × (Fin n → ℂ)}
    (hu : u ∈ siegelGraph Ω) (hv : v ∈ siegelGraph Ω) :
    sympSplitForm u v = 0 := by
  rcases hu with ⟨a, rfl⟩
  rcases hv with ⟨b, rfl⟩
  simp only [siegelGraphMap, LinearMap.coe_mk, AddHom.coe_mk, sympSplitForm]
  rw [Matrix.dotProduct_mulVec a (siegelMat Ω) b, ← Matrix.mulVec_transpose,
    siegelMat_transpose, sub_self]

theorem siegelGraphMap_injective {n : ℕ} (Ω : RealSiegelSpace n) :
    Function.Injective (siegelGraphMap Ω) := by
  intro a b hab
  exact congrArg Prod.fst hab

theorem siegelGraph_finrank {n : ℕ} (Ω : RealSiegelSpace n) :
    Module.finrank ℂ (siegelGraph Ω) = n := by
  rw [siegelGraph, LinearMap.finrank_range_of_inj (siegelGraphMap_injective Ω),
    Module.finrank_fin_fun]

theorem siegelGraph_im_hermitian_pos {n : ℕ} (Ω : RealSiegelSpace n)
    {v : Fin n → ℂ} (hv : v ≠ 0) :
    0 < (dotProduct (star v) ((siegelMat Ω).mulVec v)).im := by
  let vr : Fin n → ℝ := fun i => (v i).re
  let vi : Fin n → ℝ := fun i => (v i).im
  have hv_nz : vr ≠ 0 ∨ vi ≠ 0 := by
    by_contra hboth
    push Not at hboth
    apply hv
    funext i
    apply Complex.ext
    · exact congrFun hboth.1 i
    · exact congrFun hboth.2 i
  have him :
      (dotProduct (star v) ((siegelMat Ω).mulVec v)).im =
        dotProduct vr (Ω.Y.mulVec vr) + dotProduct vi (Ω.Y.mulVec vi) := by
    have hterm : ∀ i j : Fin n,
        (star (v i) * ((↑(Ω.X i j) + Complex.I * ↑(Ω.Y i j)) * v j)).im =
          Ω.X i j * (vr i * vi j - vi i * vr j) + Ω.Y i j * (vr i * vr j + vi i * vi j) := by
      intro i j
      simp only [vr, vi, Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re,
        Complex.conj_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    have hX_zero :
        (∑ i : Fin n, ∑ j : Fin n, Ω.X i j * (vr i * vi j - vi i * vr j)) = 0 := by
      have hskew :
          (∑ i : Fin n, ∑ j : Fin n, Ω.X i j * (vr i * vi j)) =
            ∑ i : Fin n, ∑ j : Fin n, Ω.X i j * (vi i * vr j) := by
        calc
          (∑ i : Fin n, ∑ j : Fin n, Ω.X i j * (vr i * vi j))
            = ∑ j : Fin n, ∑ i : Fin n, Ω.X j i * (vr i * vi j) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
                have hx := congrFun (congrFun Ω.X_symm.eq j) i
                rw [Matrix.transpose_apply] at hx
                rw [hx]
          _ = ∑ j : Fin n, ∑ i : Fin n, Ω.X j i * (vi j * vr i) := by
                refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
          _ = ∑ i : Fin n, ∑ j : Fin n, Ω.X i j * (vi i * vr j) := rfl
      calc
        (∑ i : Fin n, ∑ j : Fin n, Ω.X i j * (vr i * vi j - vi i * vr j))
          = (∑ i : Fin n, ∑ j : Fin n, (Ω.X i j * (vr i * vi j) - Ω.X i j * (vi i * vr j))) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        _ = (∑ i : Fin n, ∑ j : Fin n, Ω.X i j * (vr i * vi j)) -
              (∑ i : Fin n, ∑ j : Fin n, Ω.X i j * (vi i * vr j)) := by
              simp only [Finset.sum_sub_distrib]
        _ = 0 := sub_eq_zero.mpr hskew
    have hY_eq :
        (∑ i : Fin n, ∑ j : Fin n, Ω.Y i j * (vr i * vr j + vi i * vi j)) =
          dotProduct vr (Ω.Y.mulVec vr) + dotProduct vi (Ω.Y.mulVec vi) := by
      simp only [dotProduct, Matrix.mulVec, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    calc
      (dotProduct (star v) ((siegelMat Ω).mulVec v)).im
        = ∑ i : Fin n, (star (v i) * ∑ j : Fin n,
            (↑(Ω.X i j) + Complex.I * ↑(Ω.Y i j)) * v j).im := by
            simp only [dotProduct, Matrix.mulVec, siegelMat, Matrix.add_apply, Matrix.smul_apply,
              Matrix.map_apply, Pi.star_apply, smul_eq_mul, Complex.im_sum]
      _ = ∑ i : Fin n, ∑ j : Fin n,
            (star (v i) * ((↑(Ω.X i j) + Complex.I * ↑(Ω.Y i j)) * v j)).im := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Complex.im_sum]
      _ = (∑ i : Fin n, ∑ j : Fin n, Ω.X i j * (vr i * vi j - vi i * vr j)) +
            ∑ i : Fin n, ∑ j : Fin n, Ω.Y i j * (vr i * vr j + vi i * vi j) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun j _ => hterm i j
      _ = dotProduct vr (Ω.Y.mulVec vr) + dotProduct vi (Ω.Y.mulVec vi) := by
            rw [hX_zero, zero_add, hY_eq]
  rw [him]
  have hnonneg : ∀ w : Fin n → ℝ, 0 ≤ dotProduct w (Ω.Y.mulVec w) := by
    intro w
    by_cases hw : w = 0
    · simp [hw]
    · exact le_of_lt (Ω.Y_posDef.dotProduct_mulVec_pos hw)
  rcases hv_nz with hvr | hvi
  · exact add_pos_of_pos_of_nonneg (Ω.Y_posDef.dotProduct_mulVec_pos hvr) (hnonneg vi)
  · exact add_pos_of_nonneg_of_pos (hnonneg vr) (Ω.Y_posDef.dotProduct_mulVec_pos hvi)

/-- Concrete `Cl(1,1)` null creator `e₊` on `Mat(2, ℝ)`. -/
def cl11NullPlus : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1; 0, 0]

/-- Concrete `Cl(1,1)` null annihilator `e₋` on `Mat(2, ℝ)`. -/
def cl11NullMinus : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 0; 2, 0]

/-- `Cl(1,1)` chirality grading involution `Γ = diag(1, -1)`. -/
def cl11Chirality : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 0; 0, -1]

/-- Plus chirality / Peirce idempotent `(1 + Γ)/2`. -/
noncomputable def cl11ProjPlus : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 2 : ℝ) • ((1 : Matrix (Fin 2) (Fin 2) ℝ) + cl11Chirality)

/-- Minus chirality / Peirce idempotent `(1 - Γ)/2`. -/
noncomputable def cl11ProjMinus : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 2 : ℝ) • ((1 : Matrix (Fin 2) (Fin 2) ℝ) - cl11Chirality)

theorem cl11NullPlus_sq : cl11NullPlus * cl11NullPlus = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cl11NullPlus]

theorem cl11NullMinus_sq : cl11NullMinus * cl11NullMinus = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cl11NullMinus]

theorem cl11_car_relation :
    cl11NullPlus * cl11NullMinus + cl11NullMinus * cl11NullPlus =
      (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cl11NullPlus, cl11NullMinus]

theorem cl11Chirality_sq : cl11Chirality * cl11Chirality = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cl11Chirality]

theorem cl11ProjPlus_sq : cl11ProjPlus * cl11ProjPlus = cl11ProjPlus := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [cl11ProjPlus, cl11Chirality, Matrix.mul_apply, Fin.sum_univ_two]; try norm_num)

theorem cl11ProjMinus_sq : cl11ProjMinus * cl11ProjMinus = cl11ProjMinus := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [cl11ProjMinus, cl11Chirality, Matrix.mul_apply, Fin.sum_univ_two]; try norm_num)

theorem cl11Proj_orthogonal : cl11ProjPlus * cl11ProjMinus = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cl11ProjPlus, cl11ProjMinus, cl11Chirality, Matrix.mul_apply, Fin.sum_univ_two]

theorem cl11Proj_complete : cl11ProjPlus + cl11ProjMinus = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cl11ProjPlus, cl11ProjMinus, cl11Chirality] <;> norm_num

private def mat2E01 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
private def mat2E10 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0]

theorem matrix2_real_noncomm_witness : mat2E01 * mat2E10 ≠ mat2E10 * mat2E01 := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp [mat2E01, mat2E10, Matrix.mul_apply, Fin.sum_univ_two] at h00

end InfoGeometry.Geometry.SiegelSplitCliffordBridge
