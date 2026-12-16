/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring

/-!
# Smith Normal Form and Modular Kernel Counts

Formalizes Priority 4 of the quotient-preserving structure programme:
1. Explicit unimodular Smith reduction `U * H D * V = diagonal ![1, D]` for
   `H D = !![1, 1; 1, 1 + D]` with `det U = 1` and `det V = 1`.
2. Over any commutative ring `R`, `ker (H D) ≃ {t : R // (D : R) * t = 0}`.
3. Exact modular kernel counts `|ker H_D (ℤ/mℤ)| = gcd(|D|, m)` for `m > 0`, and
   `|ker H_D (ℤ/p^kℤ)| = p ^ min (v_p(D)) k` for prime `p` and `D ≠ 0`.
4. Determinant-insufficiency witness over `ℤ/pℤ`: `diag(p, p)` and `diag(1, p^2)`
   both have determinant `p^2`, yet have modular kernel sizes `p^2` and `p`.
-/

namespace InfoGeometry.Algebraic.SmithKernelModCounts

open Matrix

/-- The 2×2 integer matrix family `H_D = !![1, 1; 1, 1 + D]`. -/
def H (D : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![1, 1; 1, 1 + D]

/-- Left unimodular row-operation factor `U`. -/
def U : Matrix (Fin 2) (Fin 2) ℤ :=
  !![1, 0; -1, 1]

/-- Right unimodular column-operation factor `V`. -/
def V : Matrix (Fin 2) (Fin 2) ℤ :=
  !![1, -1; 0, 1]

theorem det_U : U.det = 1 := by
  rw [U, Matrix.det_fin_two]
  norm_num

theorem det_V : V.det = 1 := by
  rw [V, Matrix.det_fin_two]
  norm_num

/-- Explicit integral Smith normal form `U * H D * V = diag(1, D)`. -/
theorem smith_normal_form (D : ℤ) : U * H D * V = Matrix.diagonal ![1, D] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [U, H, V, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal]

/-- Over any commutative ring `R`, the kernel of `H D` is canonically in bijection
with `{t : R // (D : R) * t = 0}` via `(t ↦ ![-t, t])`. -/
def kernelEquiv (R : Type*) [CommRing R] (D : ℤ) :
    {v : Fin 2 → R // (H D).map (Int.castRingHom R) *ᵥ v = 0} ≃
      {t : R // (D : R) * t = 0} where
  toFun v :=
    ⟨v.1 1, by
      have h0 := congrFun v.2 0
      have h1 := congrFun v.2 1
      simp only [H, Matrix.map_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        of_apply, cons_val_zero, cons_val_one, eq_intCast, Int.cast_one, Int.cast_add,
        Pi.zero_apply, one_mul] at h0 h1
      have hsub := congrArg₂ (· - ·) h1 h0
      simp only [sub_self] at hsub
      calc
        (D : R) * v.1 1 = (v.1 0 + (1 + (D : R)) * v.1 1) - (v.1 0 + v.1 1) := by ring
        _ = 0 := hsub⟩
  invFun t :=
    ⟨![-t.1, t.1], by
      ext i
      fin_cases i <;>
        simp [H, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      calc
        -(t.1) + (1 + (D : R)) * t.1 = (D : R) * t.1 := by ring
        _ = 0 := t.2⟩
  left_inv v := by
    ext i
    have h0 := congrFun v.2 0
    simp only [H, Matrix.map_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      of_apply, cons_val_zero, cons_val_one, eq_intCast, Int.cast_one, Pi.zero_apply,
      one_mul] at h0
    fin_cases i
    · dsimp only [cons_val_zero]
      exact (eq_neg_of_add_eq_zero_left h0).symm
    · rfl
  right_inv _ := rfl

section ModularCounts

private theorem zmod_cast_mul_eq_zero_iff (D : ℤ) {m : ℕ} [NeZero m] (t : ZMod m) :
    (D : ZMod m) * t = 0 ↔ (m / Nat.gcd D.natAbs m) ∣ t.val := by
  have hm : 0 < m := NeZero.pos m
  set g := Nat.gcd D.natAbs m
  set k := m / g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right D.natAbs hm
  have hgm : g * k = m := Nat.mul_div_cancel' (Nat.gcd_dvd_right D.natAbs m)
  have hgd : D.natAbs / g * g = D.natAbs := Nat.div_mul_cancel (Nat.gcd_dvd_left D.natAbs m)
  have hcop : Nat.Coprime (D.natAbs / g) k :=
    Nat.coprime_div_gcd_div_gcd hg_pos
  have ht_cast : t = ((t.val : ℕ) : ZMod m) := (ZMod.natCast_zmod_val t).symm
  conv_lhs => rw [ht_cast, ← Int.cast_natCast t.val, ← Int.cast_mul, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have h_abs : ((m : ℕ) : ℤ) ∣ D * (t.val : ℤ) ↔ g * k ∣ (D.natAbs / g * g) * t.val := by
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_natCast, hgm, hgd]
  rw [h_abs]
  have hmul : g * k ∣ D.natAbs / g * g * t.val ↔ g * k ∣ g * ((D.natAbs / g) * t.val) := by
    rw [show D.natAbs / g * g * t.val = g * ((D.natAbs / g) * t.val) by ring]
  rw [hmul, Nat.mul_dvd_mul_iff_left hg_pos]
  exact ⟨fun h => hcop.symm.dvd_of_dvd_mul_left h, fun h => dvd_mul_of_dvd_right h _⟩

/-- Exact cardinality of `{t : ZMod m // (D : ZMod m) * t = 0}` for any `m ≠ 0`. -/
theorem card_annihilator_zmod (D : ℤ) (m : ℕ) [NeZero m] :
    Fintype.card {t : ZMod m // (D : ZMod m) * t = 0} = Nat.gcd D.natAbs m := by
  have hm : 0 < m := NeZero.pos m
  set g := Nat.gcd D.natAbs m
  set k := m / g
  have hgm : g * k = m := Nat.mul_div_cancel' (Nat.gcd_dvd_right D.natAbs m)
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk' : k = 0 := Nat.eq_zero_of_not_pos hk0
    rw [hk', mul_zero] at hgm
    exact hm.ne' hgm.symm
  let e : {t : ZMod m // (D : ZMod m) * t = 0} ≃ Fin g :=
    { toFun := fun t =>
        ⟨t.1.val / k, by
          have ht : t.1.val < g * k := (ZMod.val_lt t.1).trans_eq hgm.symm
          exact (Nat.div_lt_iff_lt_mul hk_pos).2 ht⟩
      invFun := fun i =>
        ⟨((i.1 * k : ℕ) : ZMod m), by
          rw [zmod_cast_mul_eq_zero_iff D]
          have hlt : i.1 * k < m := (Nat.mul_lt_mul_of_pos_right i.2 hk_pos).trans_eq hgm
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
          exact dvd_mul_left k i.1⟩
      left_inv := fun t => by
        apply Subtype.ext
        dsimp only
        have hdvd : k ∣ t.1.val := (zmod_cast_mul_eq_zero_iff D t.1).mp t.2
        rw [Nat.div_mul_cancel hdvd, ZMod.natCast_zmod_val]
      right_inv := fun i => by
        ext
        dsimp only
        have hlt : i.1 * k < m := (Nat.mul_lt_mul_of_pos_right i.2 hk_pos).trans_eq hgm
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mul_div_cancel i.1 hk_pos] }
  rw [Fintype.card_congr e, Fintype.card_fin]

/-- Exact modular kernel size of `H_D` over `ℤ / mℤ` for `m ≠ 0`. -/
theorem card_kernel_H_zmod (D : ℤ) (m : ℕ) [NeZero m] :
    Fintype.card {v : Fin 2 → ZMod m // (H D).map (Int.castRingHom (ZMod m)) *ᵥ v = 0} =
      Nat.gcd D.natAbs m := by
  rw [Fintype.card_congr (kernelEquiv (ZMod m) D)]
  exact card_annihilator_zmod D m

private theorem gcd_prime_pow (n : ℕ) (hn : n ≠ 0) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    Nat.gcd n (p ^ k) = p ^ min (n.factorization p) k := by
  have hdvd_pow : p ^ min (n.factorization p) k ∣ Nat.gcd n (p ^ k) :=
    Nat.dvd_gcd
      ((hp.pow_dvd_iff_le_factorization hn).2 (min_le_left _ _))
      (Nat.pow_dvd_pow p (min_le_right _ _))
  obtain ⟨j, hj_le, hj_eq⟩ := (Nat.dvd_prime_pow hp).1 (Nat.gcd_dvd_right n (p ^ k))
  have hj_n : p ^ j ∣ n := hj_eq ▸ Nat.gcd_dvd_left n (p ^ k)
  have hj_fac : j ≤ n.factorization p := (hp.pow_dvd_iff_le_factorization hn).1 hj_n
  have hpow_dvd : Nat.gcd n (p ^ k) ∣ p ^ min (n.factorization p) k := by
    rw [hj_eq]
    exact Nat.pow_dvd_pow p (le_min hj_fac hj_le)
  exact Nat.dvd_antisymm hpow_dvd hdvd_pow

/-- Valuation-tower formula: for prime `p` and `D ≠ 0`,
`|ker H_D (ℤ / p^k ℤ)| = p ^ min (v_p(D)) k`. -/
theorem card_kernel_H_prime_pow {D : ℤ} (hD : D ≠ 0) {p : ℕ} (hp : p.Prime) [NeZero p]
    (k : ℕ) :
    Fintype.card
        {v : Fin 2 → ZMod (p ^ k) // (H D).map (Int.castRingHom (ZMod (p ^ k))) *ᵥ v = 0} =
      p ^ min (D.natAbs.factorization p) k := by
  rw [card_kernel_H_zmod D (p ^ k)]
  exact gcd_prime_pow D.natAbs (Int.natAbs_ne_zero.mpr hD) hp k

end ModularCounts

section DeterminantInsufficiency

/-- `diag(p, p)` over `ℤ`. -/
def diagPP (p : ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.diagonal ![(p : ℤ), (p : ℤ)]

/-- `diag(1, p^2)` over `ℤ`. -/
def diagOneP2 (p : ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.diagonal ![1, (p : ℤ) ^ 2]

theorem det_diagPP_eq_diagOneP2 (p : ℕ) : (diagPP p).det = (diagOneP2 p).det := by
  simp [diagPP, diagOneP2, Matrix.det_diagonal, sq]

theorem card_kernel_diagPP_mod_p {p : ℕ} (_hp : p.Prime) [NeZero p] :
    Fintype.card
        {v : Fin 2 → ZMod p // (diagPP p).map (Int.castRingHom (ZMod p)) *ᵥ v = 0} =
      p ^ 2 := by
  let e : {v : Fin 2 → ZMod p // (diagPP p).map (Int.castRingHom (ZMod p)) *ᵥ v = 0} ≃
      (Fin 2 → ZMod p) :=
    { toFun := fun v => v.1
      invFun := fun v =>
        ⟨v, by
          ext i
          fin_cases i <;>
            simp [diagPP, Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin, ZMod.card]

theorem card_kernel_diagOneP2_mod_p {p : ℕ} (_hp : p.Prime) [NeZero p] :
    Fintype.card
        {v : Fin 2 → ZMod p // (diagOneP2 p).map (Int.castRingHom (ZMod p)) *ᵥ v = 0} =
      p := by
  let e : {v : Fin 2 → ZMod p // (diagOneP2 p).map (Int.castRingHom (ZMod p)) *ᵥ v = 0} ≃
      ZMod p :=
    { toFun := fun v => v.1 1
      invFun := fun y =>
        ⟨![0, y], by
          ext i
          fin_cases i <;>
            simp [diagOneP2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩
      left_inv := fun v => by
        ext i
        have h0 := congrFun v.2 0
        simp [diagOneP2, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
        fin_cases i
        · exact h0.symm
        · rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, ZMod.card]

/-- `diag(p, p)` and `diag(1, p^2)` have equal determinant `p^2` over `ℤ`,
but distinct kernel cardinalities `p^2 ≠ p` over `ℤ / pℤ`. -/
theorem determinant_insufficiency_mod_p {p : ℕ} (hp : p.Prime) [NeZero p] :
    (diagPP p).det = (diagOneP2 p).det ∧
      Fintype.card
          {v : Fin 2 → ZMod p // (diagPP p).map (Int.castRingHom (ZMod p)) *ᵥ v = 0} ≠
        Fintype.card
          {v : Fin 2 → ZMod p // (diagOneP2 p).map (Int.castRingHom (ZMod p)) *ᵥ v = 0} := by
  refine ⟨det_diagPP_eq_diagOneP2 p, ?_⟩
  rw [card_kernel_diagPP_mod_p hp, card_kernel_diagOneP2_mod_p hp]
  have hp1 : 1 < p := hp.one_lt
  intro h
  have : p * p = p * 1 := by simpa only [sq, mul_one] using h
  have h1 : p = 1 := Nat.eq_of_mul_eq_mul_left hp.pos this
  omega

end DeterminantInsufficiency

end InfoGeometry.Algebraic.SmithKernelModCounts
