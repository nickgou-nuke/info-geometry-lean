/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Physics.KreinHodgeDiracDrazin
import InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Physics.KreinJordanCurvatureExample

open InfoGeometry.Canonical
open DrazinPeirceSpectralResolvent
open InfoGeometry.Physics.KreinFundamentalSymmetry
open InfoGeometry.Physics.KreinHodgeDiracDrazin
open InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample
open InfoGeometry.Physics.ChiralHodgeDrazinBerezinianLocalIndex
open Matrix

/-- The fundamental symmetry exchanging basis vectors `e₀ ↔ e₂`. -/
def J5 : M :=
  !![0, 0, 1, 0, 0;
     0, 1, 0, 0, 0;
     1, 0, 0, 0, 0;
     0, 0, 0, 1, 0;
     0, 0, 0, 0, 1]

theorem J5_symm : J5ᵀ = J5 := by
  ext i j
  rw [Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;> norm_num [J5]

theorem J5_sq : J5 * J5 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [J5, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ]

def kreinSymmetry5 : KreinSymmetry (Fin 5) where
  J := J5
  symm := J5_symm
  sq := J5_sq

theorem J5_d_adj_eq_δ : δ = kreinSymmetry5.kreinAdjoint d := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [kreinSymmetry5, KreinSymmetry.kreinAdjoint, J5, d, δ,
      Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ]; norm_num)

theorem J5_comm_Γ : J5 * Γ = Γ * J5 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [J5, Γ, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.vecMul_diagonal,
      Fin.sum_univ_succ]

def kreinTriple5 : KreinHodgeDrazinTriple (Fin 5) where
  K := kreinSymmetry5
  T := triple
  δ_eq := J5_d_adj_eq_δ
  J_comm_Γ := J5_comm_Γ

theorem J5_D_selfAdjoint : kreinSymmetry5.IsKreinSelfAdjoint triple.D :=
  kreinTriple5.D_kreinSelfAdjoint

def e0 : Fin 5 → ℝ := ![1, 0, 0, 0, 0]
def e1 : Fin 5 → ℝ := ![0, 1, 0, 0, 0]
def e2 : Fin 5 → ℝ := ![0, 0, 1, 0, 0]

theorem e0_isotropic : kreinSymmetry5.IsIsotropic e0 := by
  refine ⟨?_, ?_⟩
  · intro h
    have := congrFun h 0
    norm_num [e0] at this
  · norm_num [kreinSymmetry5, KreinSymmetry.kreinInner, J5, e0, dotProduct,
      Matrix.mulVec, Fin.sum_univ_succ]

theorem e2_isotropic : kreinSymmetry5.IsIsotropic e2 := by
  refine ⟨?_, ?_⟩
  · intro h
    have := congrFun h 2
    norm_num [e2] at this
  · norm_num [kreinSymmetry5, KreinSymmetry.kreinInner, J5, e2, dotProduct,
      Matrix.mulVec, Fin.sum_univ_succ]

theorem e0_e2_kreinInner_eq_one : kreinSymmetry5.kreinInner e0 e2 = 1 := by
  norm_num [kreinSymmetry5, KreinSymmetry.kreinInner, J5, e0, e2, dotProduct,
    Matrix.mulVec, Fin.sum_univ_succ]

theorem jordan_chain_e2_e1 : triple.D.mulVec e2 = e1 := by
  ext i
  fin_cases i <;>
    norm_num [triple, ChiralHodgeDiracDrazinBerezinianBridge.ChiralHodgeDrazinTriple.D,
      d, δ, e2, e1, Matrix.mulVec, dotProduct, Matrix.add_apply, Fin.sum_univ_succ]

theorem jordan_chain_e1_e0 : triple.D.mulVec e1 = e0 := by
  ext i
  fin_cases i <;>
    norm_num [triple, ChiralHodgeDiracDrazinBerezinianBridge.ChiralHodgeDrazinTriple.D,
      d, δ, e1, e0, Matrix.mulVec, dotProduct, Matrix.add_apply, Fin.sum_univ_succ]

theorem jordan_chain_e0_zero : triple.D.mulVec e0 = 0 := by
  ext i
  fin_cases i <;>
    norm_num [triple, ChiralHodgeDiracDrazinBerezinianBridge.ChiralHodgeDrazinTriple.D,
      d, δ, e0, Matrix.mulVec, dotProduct, Matrix.add_apply, Fin.sum_univ_succ]

theorem N5_ne_zero : triple.N ≠ 0 := by
  rw [triple_N]
  intro h
  have := congrFun (congrFun h 0) 1
  norm_num [N] at this

theorem kreinTriple5_third_order_pole (z : ℝ) :
    (kreinTriple5.T.Γ * kreinTriple5.T.peirceCurvature A B *
      radicalResolvent kreinTriple5.T.D kreinTriple5.T.D_D z).trace = z⁻¹ ^ 3 :=
  graded_triple_pole z

end InfoGeometry.Physics.KreinJordanCurvatureExample
