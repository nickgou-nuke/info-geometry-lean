/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Algebraic.FiniteWeilRepresentation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Arbitrary `n`-Qubit Binary Pauli / Symplectic Weil Representation

Constructively generalizes `FiniteWeilRepresentation.pauli1QuadraticModule` to
arbitrary `n : ℕ` on the `n`-qubit binary Pauli phase space `Fin n → ZMod 2 × ZMod 2`:

1. **`pauliNQuadraticModule n`**: exact `QuadraticModule` with
   `q v = ∏ i, pauli1.q (v i)` and `B u v = ∏ i, pauli1.B (u i) (v i)`.
2. **`pauliN_gaussSum_eq`**: exact Gauss sum evaluation `G(q_n) = 2^n` via `Fintype.prod_sum`.
3. **`pauliN_weilS_sq_eq_id`**: exact involution `S² = 1` (since `-v = v` in characteristic 2).
4. **`pauliN_weil_ST_cube_strict`**: exact non-projective, unitary `SL(2, ℤ)` relation
   `(S T)³ = 1` for every `n : ℕ` at normalization `c = (1 / 2)^n`.
5. **`pauliN_weil_unitary`**: unitarity of both `S` and `T` w.r.t. `FiniteAbelianFourier.l2Inner`.
6. **`pauliN_weilS_weilT_ne`**: non-commutativity witness `S T ≠ T S` for every `n ≥ 1`.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Algebraic.PauliNWeilRepresentation

open scoped BigOperators
open InfoGeometry.Algebraic.FiniteAbelianFourier
open InfoGeometry.Algebraic.FiniteWeilRepresentation

/-- The `n`-qubit binary Pauli phase space `Fin n → ZMod 2 × ZMod 2`. -/
abbrev PauliN (n : ℕ) := Fin n → ZMod 2 × ZMod 2

private lemma zmod2_neg_self (x : ZMod 2) : -x = x := by
  have hlt : x.val < 2 := x.val_lt
  have hv : x.val = 0 ∨ x.val = 1 := by omega
  rcases hv with hv | hv
  · have hx : x = 0 := (ZMod.val_eq_zero x).mp hv
    rw [hx, neg_zero]
  · have hx : x = 1 := by
      have := ZMod.natCast_zmod_val x
      rw [hv] at this
      simpa using this.symm
    rw [hx]; decide

private lemma pauliN_neg_self {n : ℕ} (v : PauliN n) : -v = v := by
  funext i
  exact Prod.ext (zmod2_neg_self (v i).1) (zmod2_neg_self (v i).2)

/-- Exact `QuadraticModule` on the `n`-qubit binary Pauli space `Fin n → ZMod 2 × ZMod 2`. -/
def pauliNQuadraticModule (n : ℕ) : QuadraticModule (PauliN n) where
  q v := ∏ i : Fin n, pauli1QuadraticModule.q (v i)
  B u v := ∏ i : Fin n, pauli1QuadraticModule.B (u i) (v i)
  q_zero := by
    simp [pauli1QuadraticModule.q_zero]
  q_neg v := by
    refine Finset.prod_congr rfl fun i _ => pauli1QuadraticModule.q_neg (v i)
  q_unit v := by
    rw [star_prod, ← Finset.prod_mul_distrib]
    have h1 : ∀ i : Fin n, star (pauli1QuadraticModule.q (v i)) * pauli1QuadraticModule.q (v i) = 1 :=
      fun i => pauli1QuadraticModule.q_unit (v i)
    simp_rw [h1]
    simp
  B_symm u v := by
    refine Finset.prod_congr rfl fun i _ => pauli1QuadraticModule.B_symm (u i) (v i)
  B_add_left u v w := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => pauli1QuadraticModule.B_add_left (u i) (v i) (w i)
  B_star u v := by
    rw [star_prod]
    refine Finset.prod_congr rfl fun i _ => pauli1QuadraticModule.B_star (u i) (v i)
  polarize u v := by
    calc ∏ i : Fin n, pauli1QuadraticModule.q (u i + v i)
        = ∏ i : Fin n,
            (pauli1QuadraticModule.q (u i) * pauli1QuadraticModule.q (v i) *
              pauli1QuadraticModule.B (u i) (v i)) := by
            refine Finset.prod_congr rfl fun i _ => pauli1QuadraticModule.polarize (u i) (v i)
      _ = (∏ i : Fin n, pauli1QuadraticModule.q (u i)) *
          (∏ i : Fin n, pauli1QuadraticModule.q (v i)) *
          (∏ i : Fin n, pauli1QuadraticModule.B (u i) (v i)) := by
            simp only [Finset.prod_mul_distrib]
  B_nondeg u := by
    have hps : ∑ v : PauliN n, ∏ i : Fin n, pauli1QuadraticModule.B (u i) (v i) =
        ∏ i : Fin n, ∑ p : ZMod 2 × ZMod 2, pauli1QuadraticModule.B (u i) p :=
      (Fintype.prod_sum (fun i p => pauli1QuadraticModule.B (u i) p)).symm
    rw [hps]
    simp_rw [pauli1QuadraticModule.B_nondeg]
    by_cases hu : u = 0
    · subst hu
      simp [Fintype.card_pi, Fintype.card_prod]
    · have hex : ∃ i : Fin n, u i ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hu (funext hall)
      rcases hex with ⟨i, hi⟩
      rw [ite_eq_right hu]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Exact Gauss sum for the `n`-qubit Pauli quadratic module: `G(q_n) = 2^n`. -/
theorem pauliN_gaussSum_eq (n : ℕ) :
    (pauliNQuadraticModule n).gaussSum = (2 : ℂ) ^ n := by
  unfold QuadraticModule.gaussSum pauliNQuadraticModule
  have hps : ∑ v : PauliN n, ∏ i : Fin n, pauli1QuadraticModule.q (v i) =
      ∏ _i : Fin n, ∑ p : ZMod 2 × ZMod 2, pauli1QuadraticModule.q p :=
    (Fintype.prod_sum (fun (_ : Fin n) p => pauli1QuadraticModule.q p)).symm
  rw [hps]
  have h1 : ∑ p : ZMod 2 × ZMod 2, pauli1QuadraticModule.q p = 2 := by
    rw [Fintype.sum_prod_type]
    have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    rw [huniv]
    unfold pauli1QuadraticModule
    simp
    norm_num
  simp [h1]

/-- Exact normalization condition `((1/2)^n)² * |PauliN n| = 1`. -/
theorem pauliN_scale_sq (n : ℕ) :
    ((1 / 2 : ℂ) ^ n) ^ 2 * (Fintype.card (PauliN n) : ℂ) = 1 := by
  have hcard : Fintype.card (PauliN n) = 4 ^ n := by
    simp [PauliN, Fintype.card_pi, Fintype.card_prod]
  rw [hcard, Nat.cast_pow, Nat.cast_ofNat]
  calc ((1 / 2 : ℂ) ^ n) ^ 2 * (4 : ℂ) ^ n
      = ((1 / 2 : ℂ) ^ 2) ^ n * (4 : ℂ) ^ n := by rw [← pow_mul, mul_comm n 2, pow_mul]
    _ = ((1 / 2 : ℂ) ^ 2 * 4) ^ n := by rw [← mul_pow]
    _ = 1 := by norm_num

/-- Exact involution `S² = 1` on `PauliN n` (since `-v = v` in characteristic 2). -/
theorem pauliN_weilS_sq_eq_id (n : ℕ) (f : PauliN n → ℂ) :
    let M := pauliNQuadraticModule n
    M.weilS ((1 / 2 : ℂ) ^ n) (M.weilS ((1 / 2 : ℂ) ^ n) f) = f := by
  intro M
  rw [M.weilS_sq_eq_weilC ((1 / 2 : ℂ) ^ n) (pauliN_scale_sq n) f]
  funext v
  simp [QuadraticModule.weilC, pauliN_neg_self v]

/-- **Strict (Non-Projective) `SL(2, ℤ)` Relation `(S T)³ = 1` on Every `n`-Qubit Pauli Space.** -/
theorem pauliN_weil_ST_cube_strict (n : ℕ) (f : PauliN n → ℂ) :
    let M := pauliNQuadraticModule n
    let c : ℂ := (1 / 2 : ℂ) ^ n
    M.weilS c (M.weilT (M.weilS c (M.weilT (M.weilS c (M.weilT f))))) = f := by
  intro M c
  rw [M.weil_ST_cube c (pauliN_scale_sq n) f, pauliN_gaussSum_eq n]
  have hcg : c * (2 : ℂ) ^ n = 1 := by
    dsimp [c]
    rw [← mul_pow]
    norm_num
  funext v
  simp [hcg, QuadraticModule.weilC, pauliN_neg_self v]

/-- Exact unitarity of both `S` and `T` on `ℓ²(PauliN n)` w.r.t. `FiniteAbelianFourier.l2Inner`. -/
theorem pauliN_weil_unitary (n : ℕ) (f h : PauliN n → ℂ) :
    let M := pauliNQuadraticModule n
    let c : ℂ := (1 / 2 : ℂ) ^ n
    l2Inner (M.weilT f) (M.weilT h) = l2Inner f h ∧
    l2Inner (M.weilS c f) (M.weilS c h) = l2Inner f h := by
  intro M c
  have hsc : star c * c * (Fintype.card (PauliN n) : ℂ) = 1 := by
    have hs : star c = c := by
      dsimp [c]; simp [map_ofNat]
    rw [hs, show c * c = c ^ 2 by ring]
    exact pauliN_scale_sq n
  exact ⟨M.weilT_unitary f h, M.weilS_unitary c hsc f h⟩

/-- Non-commutativity witness for every `n ≥ 1`: `S T ≠ T S` on `PauliN n`. -/
theorem pauliN_weilS_weilT_ne {n : ℕ} (hn : 0 < n) :
    let M := pauliNQuadraticModule n
    let c : ℂ := (1 / 2 : ℂ) ^ n
    let δ0 : PauliN n → ℂ := fun v => if v = 0 then 1 else 0
    M.weilS c (M.weilT δ0) ≠ M.weilT (M.weilS c δ0) := by
  intro M c δ0 h
  let v1 : PauliN n := fun i => if i = ⟨0, hn⟩ then (1, 1) else (0, 0)
  have hval := congrArg (fun f => f v1) h
  dsimp [M, δ0, QuadraticModule.weilS, QuadraticModule.weilT] at hval
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hval
  have hq0 : (pauliNQuadraticModule n).q 0 = 1 := (pauliNQuadraticModule n).q_zero
  have hB0 : (pauliNQuadraticModule n).B v1 0 = 1 := (pauliNQuadraticModule n).B_zero_right v1
  have hqv1 : (pauliNQuadraticModule n).q v1 = -1 := by
    unfold pauliNQuadraticModule
    have hprod : ∏ i : Fin n, pauli1QuadraticModule.q (v1 i) =
        pauli1QuadraticModule.q (v1 ⟨0, hn⟩) := by
      refine Finset.prod_eq_single (⟨0, hn⟩ : Fin n)
        (fun i _ hi => ?_) (fun h => (h (Finset.mem_univ _)).elim)
      simp [v1, hi, pauli1QuadraticModule]
    dsimp [pauliNQuadraticModule]
    rw [hprod]
    simp [v1, pauli1QuadraticModule]
  rw [hq0, hB0, hqv1] at hval
  have hc0 : c ≠ 0 := by
    dsimp [c]
    exact pow_ne_zero n (by norm_num)
  have hcontra : c = -c := by simpa using hval
  have h2c : (2 : ℂ) * c = 0 := by
    calc (2 : ℂ) * c = c + c := by ring
      _ = c + (-c) := by conv_rhs => rw [← hcontra]
      _ = 0 := add_neg_cancel c
  rcases mul_eq_zero.mp h2c with h2 | hc'
  · norm_num at h2
  · exact hc0 hc'

-- ============================================================================
-- Section 2: Axiom Footprint Verification
-- ============================================================================

#print axioms pauliNQuadraticModule
#print axioms pauliN_gaussSum_eq
#print axioms pauliN_scale_sq
#print axioms pauliN_weilS_sq_eq_id
#print axioms pauliN_weil_ST_cube_strict
#print axioms pauliN_weil_unitary
#print axioms pauliN_weilS_weilT_ne

end InfoGeometry.Algebraic.PauliNWeilRepresentation
