/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Algebraic.PauliNWeilRepresentation
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic.NormNum

/-!
# Self-Dual Isotropic Stabilizer Code Invariance under the `PauliN` Weil `SL(2, ℤ)` Action

Constructively proves on top of `FiniteWeilRepresentation` and `PauliNWeilRepresentation`:

1. **`IsSelfDualIsotropic M C`**: an additive subgroup `C : AddSubgroup G` that is
   even (`∀ c ∈ C, q c = 1`) and self-dual under the symplectic bicharacter
   (`(∀ c ∈ C, B x c = 1) ↔ x ∈ C`).
2. **Finite Poisson Summation Lemma (`sum_star_bichar_subgroup`)**:
   `∑ y ∈ C, star (B x y) = if x ∈ C then |C| else 0`.
3. **Exact `SL(2, ℤ)` Invariance of `codeState C`**:
   - `weilT_fixes_codeState`: `T (1_C) = 1_C`
   - `weilS_fixes_codeState`: `S (1_C) = 1_C` (for `c * |C| = 1`)
   - `weilC_fixes_codeState`: `C_op (1_C) = 1_C`
   - `weil_ST_fixes_codeState`: `(S T) (1_C) = 1_C`
4. **Constructive `n`-Qubit `Z`-Stabilizer Witness (`zStabilizerN n`)**:
   For every `n : ℕ`, the `n`-qubit all-`Z` stabilizer subgroup
   `{v : PauliN n | ∀ i, (v i).1 = 0}` is self-dual isotropic of size `2^n`, and its
   code state is strictly invariant under `weilT` and `weilS ((1/2)^n)`.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Algebraic.PauliNStabilizerWeilInvariance

open scoped BigOperators
open InfoGeometry.Algebraic.FiniteWeilRepresentation
open InfoGeometry.Algebraic.PauliNWeilRepresentation

section GeneralStabilizer

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Self-dual isotropic (even Lagrangian) subgroup `C ≤ G` for a `QuadraticModule G`. -/
structure IsSelfDualIsotropic (M : QuadraticModule G) (C : AddSubgroup G) : Prop where
  q_eq_one : ∀ c ∈ C, M.q c = 1
  symp_self_dual : ∀ x : G, (∀ c ∈ C, M.B x c = 1) ↔ x ∈ C

/-- Code-state indicator function `1_C : G → ℂ`. -/
def codeState (C : AddSubgroup G) [DecidablePred (· ∈ C)] (x : G) : ℂ :=
  if x ∈ C then 1 else 0

/-- **Finite Poisson Summation / Character Orthogonality on a Self-Dual Subgroup:**
    `∑ y ∈ C, star (B x y) = |C|` if `x ∈ C`, and `0` otherwise. -/
theorem sum_star_bichar_subgroup
    (M : QuadraticModule G) (C : AddSubgroup G) [DecidablePred (· ∈ C)]
    (hC : IsSelfDualIsotropic M C) (x : G) :
    ∑ y : G, (if y ∈ C then star (M.B x y) else 0) =
      if x ∈ C then (Fintype.card C : ℂ) else 0 := by
  by_cases hx : x ∈ C
  · rw [ite_eq_left hx]
    have hterm : ∀ y : G, (if y ∈ C then star (M.B x y) else 0) = if y ∈ C then (1 : ℂ) else 0 := by
      intro y
      by_cases hy : y ∈ C
      · rw [ite_eq_left hy, ite_eq_left hy, (hC.symp_self_dual x).mpr hx y hy, star_one]
      · rw [ite_eq_right hy, ite_eq_right hy]
    simp_rw [hterm]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    exact (Fintype.card_subtype (· ∈ C)).symm
  · rw [ite_eq_right hx]
    have hnot : ¬ ∀ c ∈ C, M.B x c = 1 := fun hall => hx ((hC.symp_self_dual x).mp hall)
    push Not at hnot
    rcases hnot with ⟨c0, hc0, hBne⟩
    set S : ℂ := ∑ y : G, (if y ∈ C then star (M.B x y) else 0)
    have hshift : S = star (M.B x c0) * S := by
      calc S = ∑ y : G, (if (y + c0) ∈ C then star (M.B x (y + c0)) else 0) :=
            (Equiv.sum_comp (Equiv.addRight c0)
              (fun y => if y ∈ C then star (M.B x y) else 0)).symm
        _ = ∑ y : G, star (M.B x c0) * (if y ∈ C then star (M.B x y) else 0) := by
            refine Finset.sum_congr rfl fun y _ => ?_
            have hmem : (y + c0 ∈ C) ↔ (y ∈ C) :=
              ⟨fun h => by simpa using C.sub_mem h hc0, fun h => C.add_mem h hc0⟩
            by_cases hy : y ∈ C
            · rw [ite_eq_left (hmem.mpr hy), ite_eq_left hy, M.B_add_right x y c0, star_mul]
            · rw [ite_eq_right (fun h => hy (hmem.mp h)), ite_eq_right hy, mul_zero]
        _ = star (M.B x c0) * S := (Finset.mul_sum ..).symm
    have hzero : (1 - star (M.B x c0)) * S = 0 := by
      calc (1 - star (M.B x c0)) * S = S - star (M.B x c0) * S := by ring
        _ = 0 := sub_eq_zero.mpr hshift
    have hne : (1 : ℂ) - star (M.B x c0) ≠ 0 := by
      intro h0
      have hst : star (M.B x c0) = 1 := (sub_eq_zero.mp h0).symm
      have hB1 : M.B x c0 = 1 := by
        have := congrArg star hst
        simpa [star_star, star_one] using this
      exact hBne hB1
    rcases mul_eq_zero.mp hzero with h1 | hS
    · exact absurd h1 hne
    · exact hS

/-- Exact `T`-invariance: `M.weilT (codeState C) = codeState C`. -/
theorem weilT_fixes_codeState
    (M : QuadraticModule G) (C : AddSubgroup G) [DecidablePred (· ∈ C)]
    (hC : IsSelfDualIsotropic M C) :
    M.weilT (codeState C) = codeState C := by
  funext x
  unfold QuadraticModule.weilT codeState
  by_cases hx : x ∈ C
  · rw [ite_eq_left hx, hC.q_eq_one x hx, one_mul]
  · rw [ite_eq_right hx, mul_zero]

/-- Exact `S`-invariance (Poisson summation): `M.weilS c (codeState C) = codeState C`
    whenever `c * |C| = 1`. -/
theorem weilS_fixes_codeState
    (M : QuadraticModule G) (C : AddSubgroup G) [DecidablePred (· ∈ C)]
    (hC : IsSelfDualIsotropic M C) (c : ℂ) (hc : c * (Fintype.card C : ℂ) = 1) :
    M.weilS c (codeState C) = codeState C := by
  funext x
  unfold QuadraticModule.weilS codeState
  have hrew : ∑ y : G, star (M.B x y) * (if y ∈ C then (1 : ℂ) else 0) =
      ∑ y : G, (if y ∈ C then star (M.B x y) else 0) := by
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : y ∈ C <;> simp [hy]
  rw [hrew, sum_star_bichar_subgroup M C hC x]
  by_cases hx : x ∈ C
  · rw [ite_eq_left hx, ite_eq_left hx, hc]
  · rw [ite_eq_right hx, ite_eq_right hx, mul_zero]

omit [Fintype G] [DecidableEq G] in
/-- Exact `C`-invariance: `QuadraticModule.weilC (codeState C) = codeState C`. -/
theorem weilC_fixes_codeState
    (C : AddSubgroup G) [DecidablePred (· ∈ C)] :
    QuadraticModule.weilC (codeState C) = codeState C := by
  funext x
  unfold QuadraticModule.weilC codeState
  by_cases hx : x ∈ C
  · rw [ite_eq_left (C.neg_mem hx), ite_eq_left hx]
  · rw [ite_eq_right (fun h => hx (by simpa using C.neg_mem h)), ite_eq_right hx]

/-- Combined `SL(2, ℤ)` generator invariance: `(S T)(1_C) = 1_C`. -/
theorem weil_ST_fixes_codeState
    (M : QuadraticModule G) (C : AddSubgroup G) [DecidablePred (· ∈ C)]
    (hC : IsSelfDualIsotropic M C) (c : ℂ) (hc : c * (Fintype.card C : ℂ) = 1) :
    M.weilS c (M.weilT (codeState C)) = codeState C := by
  rw [weilT_fixes_codeState M C hC, weilS_fixes_codeState M C hC c hc]

end GeneralStabilizer

-- ============================================================================
-- Section 2: Constructive `n`-Qubit `Z`-Stabilizer Code (`|C| = 2^n`)
-- ============================================================================

section ZStabilizerN

private lemma zmod2_eq_zero_or_one' (x : ZMod 2) : x = 0 ∨ x = 1 := by
  have hlt : x.val < 2 := x.val_lt
  have hv : x.val = 0 ∨ x.val = 1 := by omega
  rcases hv with hv | hv
  · left; exact (ZMod.val_eq_zero x).mp hv
  · right
    have := ZMod.natCast_zmod_val x
    rw [hv] at this
    simpa using this.symm

/-- The `n`-qubit all-`Z` stabilizer subgroup `{v : PauliN n | ∀ i, (v i).1 = 0}`. -/
def zStabilizerN (n : ℕ) : AddSubgroup (PauliN n) where
  carrier := {v | ∀ i : Fin n, (v i).1 = 0}
  zero_mem' _ := rfl
  add_mem' := fun {a b} ha hb i => by
    change (a i).1 + (b i).1 = 0
    rw [ha i, hb i, add_zero]
  neg_mem' := fun {a} ha i => by
    change -(a i).1 = 0
    rw [ha i, neg_zero]

instance instDecidableMemZStabilizerN (n : ℕ) : DecidablePred (· ∈ zStabilizerN n) :=
  fun v => inferInstanceAs (Decidable (∀ i : Fin n, (v i).1 = 0))

/-- `zStabilizerN n` is self-dual isotropic for `pauliNQuadraticModule n` for every `n : ℕ`. -/
theorem zStabilizerN_isSelfDualIsotropic (n : ℕ) :
    IsSelfDualIsotropic (pauliNQuadraticModule n) (zStabilizerN n) where
  q_eq_one v hv := by
    unfold pauliNQuadraticModule pauli1QuadraticModule
    have h1 : ∀ i : Fin n, (if ((v i).1 * (v i).2).val = 0 then (1 : ℂ) else -1) = 1 := by
      intro i
      rw [hv i]
      simp
    simp_rw [h1]
    simp
  symp_self_dual u := by
    constructor
    · intro hall i
      let ei : PauliN n := fun j => if j = i then (0, 1) else (0, 0)
      have hei : ei ∈ zStabilizerN n := by
        intro j
        dsimp [ei]
        by_cases hj : j = i <;> simp [hj]
      have hB := hall ei hei
      unfold pauliNQuadraticModule at hB
      have hprod : ∏ j : Fin n, pauli1QuadraticModule.B (u j) (ei j) =
          pauli1QuadraticModule.B (u i) (ei i) := by
        refine Finset.prod_eq_single i (fun j _ hj => ?_) (fun h => (h (Finset.mem_univ _)).elim)
        simp [ei, hj, pauli1QuadraticModule]
      dsimp [pauliNQuadraticModule] at hB
      rw [hprod] at hB
      simp [ei, pauli1QuadraticModule] at hB
      rcases zmod2_eq_zero_or_one' (u i).1 with h0 | h1
      · exact h0
      · rw [h1] at hB
        simp at hB
        norm_num at hB
    · intro hu v hv
      unfold pauliNQuadraticModule pauli1QuadraticModule
      have h1 : ∀ i : Fin n,
          (if ((u i).1 * (v i).2 + (v i).1 * (u i).2).val = 0 then (1 : ℂ) else -1) = 1 := by
        intro i
        rw [hu i, hv i]
        simp
      simp_rw [h1]
      simp

/-- Cardinality of the `n`-qubit all-`Z` stabilizer subgroup is `2^n`. -/
theorem card_zStabilizerN (n : ℕ) : Fintype.card (zStabilizerN n) = 2 ^ n := by
  let e : zStabilizerN n ≃ (Fin n → ZMod 2) :=
    { toFun := fun v i => (v.1 i).2
      invFun := fun w => ⟨fun i => (0, w i), fun _ => rfl⟩
      left_inv := fun v => by
        apply Subtype.ext
        funext i
        exact Prod.ext (v.2 i).symm rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e]
  simp [Fintype.card_pi]

/-- **`n`-Qubit `Z`-Stabilizer `SL(2, ℤ)` Invariance:**
    For every `n : ℕ`, the code state of `zStabilizerN n` is strictly fixed by
    both `weilT` and `weilS ((1/2)^n)` (and hence by `S T`). -/
theorem zStabilizerN_SL2Z_invariant (n : ℕ) :
    let M := pauliNQuadraticModule n
    let c : ℂ := (1 / 2 : ℂ) ^ n
    let C := zStabilizerN n
    M.weilT (codeState C) = codeState C ∧
    M.weilS c (codeState C) = codeState C ∧
    M.weilS c (M.weilT (codeState C)) = codeState C := by
  intro M c C
  have hsd := zStabilizerN_isSelfDualIsotropic n
  have hc : c * (Fintype.card C : ℂ) = 1 := by
    dsimp [c, C]
    rw [card_zStabilizerN n, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]
    norm_num
  exact ⟨weilT_fixes_codeState M C hsd,
    weilS_fixes_codeState M C hsd c hc,
    weil_ST_fixes_codeState M C hsd c hc⟩

end ZStabilizerN

-- ============================================================================
-- Section 3: Axiom Footprint Verification
-- ============================================================================

#print axioms sum_star_bichar_subgroup
#print axioms weilT_fixes_codeState
#print axioms weilS_fixes_codeState
#print axioms weilC_fixes_codeState
#print axioms weil_ST_fixes_codeState
#print axioms zStabilizerN_isSelfDualIsotropic
#print axioms card_zStabilizerN
#print axioms zStabilizerN_SL2Z_invariant

end InfoGeometry.Algebraic.PauliNStabilizerWeilInvariance
