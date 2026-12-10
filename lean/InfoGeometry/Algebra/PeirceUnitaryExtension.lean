/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Star.Unitary
import InfoGeometry.Algebra.IdempotentCornerCommutant

set_option autoImplicit false

/-!
# Unitary lift of the partial-matrix-unit permutation action

This module extends the existing algebraic permutation action in
`MatrixUnitCorner.PartialMatrixUnits`. It makes no analytic or von Neumann
closure claims.
-/

namespace InfoGeometry.Algebra.PeirceUnitaryExtension

open InfoGeometry.Algebra.IdempotentCornerCommutant.MatrixUnitCorner

variable {R : Type*} [Ring R] [StarRing R] {n : ℕ}
variable (M : PartialMatrixUnits R n)

/-- The unconditional diagonal/support equivalence proposed for partial
matrix units fails at the empty index type: the diagonal condition is
vacuously true while the support is zero. -/
theorem empty_index_nonzero_criterion_counterexample :
    ∃ M : PartialMatrixUnits ℂ 0,
      (∀ i : Fin 0, M.e i i ≠ 0) ∧ M.support = 0 := by
  refine ⟨default, ?_, ?_⟩
  · intro i
    exact Fin.elim0 i
  · simp [PartialMatrixUnits.support]

/-- At one index the permutation group is trivial, so its representation is
injective even for the zero matrix-unit system. This witnesses why a
nondegeneracy criterion for faithfulness needs at least two indices. -/
theorem singleton_faithfulness_counterexample :
    ∃ M : PartialMatrixUnits ℂ 1,
      Function.Injective M.permOp ∧ ∃ i : Fin 1, M.e i i = 0 := by
  refine ⟨default, ?_, ?_⟩
  · intro σ τ _
    apply Equiv.ext
    intro i
    exact Subsingleton.elim _ _
  · exact ⟨0, rfl⟩

/-- A diagonal matrix unit, regarded as an element of the supported corner. -/
def diagInSupport (i : Fin n) :
    (show IsIdempotentElem M.support from M.support_mul_self).Corner := by
  refine ⟨M.e i i, ?_⟩
  apply (Subsemigroup.mem_corner_iff M.support_mul_self).2
  exact ⟨M.support_mul_unit i i, M.unit_mul_support i i⟩

/-- Each represented permutation is a unitary in the supported corner ring. -/
theorem permOp_mem_unitary (σ : Equiv.Perm (Fin n)) :
    M.permOp σ ∈ unitary (show IsIdempotentElem M.support from M.support_mul_self).Corner := by
  rw [Unitary.mem_iff]
  have hstar : star (M.permOp σ) = M.permOp σ⁻¹ := by
    apply Subtype.ext
    exact M.star_permOp σ
  constructor
  · rw [hstar, ← M.permOp_mul, inv_mul_cancel, M.permOp_one]
  · rw [hstar, ← M.permOp_mul, mul_inv_cancel, M.permOp_one]

/-- The unitary permutation representation conjugates each diagonal matrix
unit to the diagonal unit indexed by the permuted coordinate. -/
theorem permOp_conj_diag (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    M.permOp σ * diagInSupport M i * star (M.permOp σ) =
      diagInSupport M (σ i) := by
  apply Subtype.ext
  change (∑ k : Fin n, M.e (σ k) k) * M.e i i *
      star (∑ k : Fin n, M.e (σ k) k) = M.e (σ i) (σ i)
  have hstar : star (∑ k : Fin n, M.e (σ k) k) =
      ∑ k : Fin n, M.e (σ⁻¹ k) k := M.star_permOp σ
  rw [hstar]
  have hleft : (∑ k : Fin n, M.e (σ k) k) * M.e i i = M.e (σ i) i := by
    rw [Finset.sum_mul]
    calc
      (∑ k : Fin n, M.e (σ k) k * M.e i i) =
          ∑ k : Fin n, if k = i then M.e (σ k) i else 0 := by
        apply Finset.sum_congr rfl
        intro k _
        rw [M.mul_rule]
      _ = M.e (σ i) i := by simp
  rw [hleft, Finset.mul_sum]
  calc
    (∑ k : Fin n, M.e (σ i) i * M.e (σ⁻¹ k) k) =
        ∑ k : Fin n, if k = σ i then M.e (σ i) k else 0 := by
      apply Finset.sum_congr rfl
      intro k _
      rw [M.mul_rule]
      by_cases hk : k = σ i
      · subst k
        simp
      · have hne : i ≠ σ.symm k := by
          intro h
          apply hk
          have hσ : σ i = k := by simpa using congrArg σ h
          exact hσ.symm
        have hiff : i = σ.symm k ↔ k = σ i := by
          constructor
          · intro h
            have := congrArg σ h
            simpa using this.symm
          · intro h
            calc
              i = σ.symm (σ i) := (σ.symm_apply_apply i).symm
              _ = σ.symm k := congrArg σ.symm h.symm
        change (if i = σ.symm k then M.e (σ i) k else 0) = _
        rw [if_congr hiff rfl rfl]
    _ = M.e (σ i) (σ i) := by simp

/-- The supported-corner permutation action is a monoid homomorphism into
the unitary group. -/
def permUnitaryHom :
    Equiv.Perm (Fin n) →*
      unitary (show IsIdempotentElem M.support from M.support_mul_self).Corner where
  toFun σ := ⟨M.permOp σ, permOp_mem_unitary M σ⟩
  map_one' := by
    apply Subtype.ext
    exact M.permOp_one
  map_mul' σ τ := by
    apply Subtype.ext
    exact M.permOp_mul σ τ

/-- Faithfulness of the unitary permutation representation is equivalent to
nonvanishing of every diagonal cut, provided the index type contains at least
two distinct coordinates. -/
theorem permUnitaryHom_injective_iff
    (htwo : ∃ i j : Fin n, i ≠ j) :
    Function.Injective (permUnitaryHom M) ↔ ∀ i : Fin n, M.e i i ≠ 0 := by
  have hfaith : Function.Injective (permUnitaryHom M) ↔ Function.Injective M.permOp := by
    constructor
    · intro h σ τ hστ
      exact h (Subtype.ext hστ)
    · intro h σ τ hστ
      exact h (congrArg (fun u : unitary
          (show IsIdempotentElem M.support from M.support_mul_self).Corner =>
        (u : (show IsIdempotentElem M.support from M.support_mul_self).Corner)) hστ)
  rw [hfaith, M.permOp_injective_iff htwo]

/-- **All-cardinality faithfulness criterion.** The exceptional cases are
exactly `n ≤ 1`, where the permutation group is trivial. For `n ≥ 2`,
faithfulness is equivalent to nonzero support (equivalently, every diagonal
matrix unit is nonzero). -/
theorem permUnitaryHom_injective_iff_small_or_support_nonzero :
    Function.Injective (permUnitaryHom M) ↔ n ≤ 1 ∨ M.support ≠ 0 := by
  constructor
  · intro hinj
    by_cases hsmall : n ≤ 1
    · exact Or.inl hsmall
    · right
      have htwoN : 2 ≤ n := by omega
      let i : Fin n := ⟨0, by omega⟩
      let j : Fin n := ⟨1, by omega⟩
      have htwo : ∃ i j : Fin n, i ≠ j := ⟨i, j, by
        intro h
        have := congrArg Fin.val h
        norm_num [i, j] at this⟩
      have hdiag : ∀ k : Fin n, M.e k k ≠ 0 :=
        (permUnitaryHom_injective_iff M htwo).mp hinj
      have hnonempty : Nonempty (Fin n) := ⟨i⟩
      exact (M.diagonal_nonzero_iff_support_nonzero hnonempty).mp hdiag
  · intro h
    by_cases hsmall : n ≤ 1
    · intro σ τ _
      apply Equiv.ext
      intro i
      apply Fin.ext
      have hσ := (σ i).isLt
      have hτ := (τ i).isLt
      have hi := i.isLt
      omega
    · have htwoN : 2 ≤ n := by omega
      let i : Fin n := ⟨0, by omega⟩
      let j : Fin n := ⟨1, by omega⟩
      have htwo : ∃ i j : Fin n, i ≠ j := ⟨i, j, by
        intro h
        have := congrArg Fin.val h
        norm_num [i, j] at this⟩
      have hnonempty : Nonempty (Fin n) := ⟨i⟩
      have hdiag : ∀ k : Fin n, M.e k k ≠ 0 :=
        (M.diagonal_nonzero_iff_support_nonzero hnonempty).mpr (h.resolve_left hsmall)
      exact (permUnitaryHom_injective_iff M htwo).mpr hdiag

end InfoGeometry.Algebra.PeirceUnitaryExtension
