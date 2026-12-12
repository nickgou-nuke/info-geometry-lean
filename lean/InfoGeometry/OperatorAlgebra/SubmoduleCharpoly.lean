/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.OperatorAlgebra.SubmoduleCharpoly

open Polynomial

/-- Restriction of an endomorphism whose image lies in `U` to `U`. -/
def submoduleRestriction {V : Type*} [AddCommGroup V] [Module ℂ V]
    (U : Submodule ℂ V) (T : V →ₗ[ℂ] V)
    (hT : LinearMap.range T ≤ U) : U →ₗ[ℂ] U :=
  LinearMap.codRestrict U (T.comp U.subtype) (fun u => hT
    (LinearMap.mem_range.mpr ⟨(u : V), rfl⟩))

/-- If the image of an endomorphism lies in a finite-dimensional submodule,
its characteristic polynomial is the characteristic polynomial of the
restriction multiplied by the zero factor contributed by the codimension. -/
theorem charpoly_eq_X_pow_mul_submoduleRestriction {V : Type*}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (U : Submodule ℂ V) (T : V →ₗ[ℂ] V)
    (hT : LinearMap.range T ≤ U) :
    T.charpoly =
      (X : Polynomial ℂ) ^ (Module.finrank ℂ V - Module.finrank ℂ U) *
        (submoduleRestriction U T hT).charpoly := by
  classical
  let bV := Module.Free.chooseBasis ℂ V
  let bU := Module.Free.chooseBasis ℂ U
  let inc : U →ₗ[ℂ] V := U.subtype
  let fact : V →ₗ[ℂ] U :=
    LinearMap.codRestrict U T (fun v => hT
      (LinearMap.mem_range.mpr ⟨v, rfl⟩))
  have hTfac : T = inc.comp fact := by
    ext v
    rfl
  have hdim : Fintype.card (Module.Free.ChooseBasisIndex ℂ U) ≤
      Fintype.card (Module.Free.ChooseBasisIndex ℂ V) := by
    rw [← Module.finrank_eq_card_chooseBasisIndex,
      ← Module.finrank_eq_card_chooseBasisIndex]
    exact Submodule.finrank_le U
  have hmat := Matrix.charpoly_mul_comm_of_le
    (LinearMap.toMatrix bU bV inc) (LinearMap.toMatrix bV bU fact) hdim
  have hTmat : (LinearMap.toMatrix bV bV T).charpoly = T.charpoly :=
    LinearMap.charpoly_toMatrix T bV
  have hRmat :
      (LinearMap.toMatrix bU bU (submoduleRestriction U T hT)).charpoly =
        (submoduleRestriction U T hT).charpoly :=
    LinearMap.charpoly_toMatrix (submoduleRestriction U T hT) bU
  have hmulV : LinearMap.toMatrix bV bV T =
      LinearMap.toMatrix bU bV inc * LinearMap.toMatrix bV bU fact := by
    rw [← LinearMap.toMatrix_comp bV bU bV inc fact, hTfac]
  have hmulU :
      LinearMap.toMatrix bU bU (submoduleRestriction U T hT) =
        LinearMap.toMatrix bV bU fact * LinearMap.toMatrix bU bV inc := by
    change LinearMap.toMatrix bU bU (fact.comp inc) = _
    exact LinearMap.toMatrix_comp bU bV bU fact inc
  calc
    T.charpoly =
        (LinearMap.toMatrix bU bV inc * LinearMap.toMatrix bV bU fact).charpoly := by
      rw [← hTmat, hmulV]
    _ = (X : Polynomial ℂ) ^
        (Fintype.card (Module.Free.ChooseBasisIndex ℂ V) -
          Fintype.card (Module.Free.ChooseBasisIndex ℂ U)) *
        (LinearMap.toMatrix bV bU fact * LinearMap.toMatrix bU bV inc).charpoly := hmat
    _ = (X : Polynomial ℂ) ^
        (Module.finrank ℂ V - Module.finrank ℂ U) *
        (submoduleRestriction U T hT).charpoly := by
      rw [← hmulU, hRmat]
      simp [Module.finrank_eq_card_chooseBasisIndex]

end InfoGeometry.OperatorAlgebra.SubmoduleCharpoly
