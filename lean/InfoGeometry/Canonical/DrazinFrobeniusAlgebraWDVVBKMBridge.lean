/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic

/-!
# Drazin-Frobenius Algebra, WDVV, Dubrovin Flatness, and BKM/Weil Obstruction Bridge

Formalizes the dual metric geometry of Erlangen 2.0:
1. **Frobenius Invariance & Coordinate-Free WDVV**:
   - `FrobeniusInvariant g`: `g (a * b) c = g a (b * c)` for `g : LinearMap.BilinForm 𝕜 A`
   - `frobenius_wdvv`: `g (a * b) (c * d) = g (a * c) (b * d)`
2. **Positive-Definite BKM vs. Frobenius Obstruction**:
   - `positive_frobenius_square_zero`: positive-definite invariant `g` forces `x * x = 0 → x = 0`
   - `positive_frobenius_nilpotent_eq_zero`: positive-definite invariant `g` excludes all
     nonzero nilpotent elements (`x ^ r = 0 → x = 0`)
3. **Anti-Diagonal Frobenius Metric on Truncated Jet Spaces `𝕜[t]/(t^r)`**:
   - `antiDiagBilin r`: `(η_r)(x, y) = ∑ i, x i * y (r - 1 - i)`
   - `antiDiagBilin_symm`, `antiDiagBilin_nondegenerate`
   - `truncMul`: Cauchy-truncated polynomial multiplication on `Fin r → 𝕜`
   - `truncMul_frobeniusInvariant`, `truncMul_wdvv`
   - `antiDiagBilin_indefinite_at_zero`: for `r ≥ 2`, `η_r(e_0, e_0) = 0` (Krein, non-BKM)
4. **Dubrovin Constant Multiplication Connection**:
   - `leftMulComm`: `[L_a, L_b] = 0` for commutative `A`, giving `F_{∇^(z)} = 0`
5. **Weil Purity Excludes Nilpotent Drazin Defects**:
   - `weilPurity_nilpotent_vec_eq_zero`: if `Fᴴ * H * F = c • H` with `H` positive-definite
     and `0 < c`, then `F ^ r *ᵥ v = 0 → v = 0`.
-/

set_option autoImplicit false

namespace InfoGeometry.Canonical.DrazinFrobeniusAlgebraWDVVBKMBridge

open Matrix Finset BigOperators

noncomputable section

/-! ## 1. Frobenius Invariance, WDVV, and Positive-Definite Obstruction -/

section AbstractFrobenius

variable {𝕜 A : Type*} [CommRing 𝕜] [CommRing A] [Algebra 𝕜 A]

/-- Frobenius invariance of a `𝕜`-bilinear form on a commutative `𝕜`-algebra `A`. -/
def FrobeniusInvariant (g : LinearMap.BilinForm 𝕜 A) : Prop :=
  ∀ a b c : A, g (a * b) c = g a (b * c)

/-- Coordinate-free algebraic WDVV identity:
    `g (a * b) (c * d) = g (a * c) (b * d)` for any Frobenius-invariant bilinear form `g`. -/
theorem frobenius_wdvv (g : LinearMap.BilinForm 𝕜 A) (hg : FrobeniusInvariant g)
    (a b c d : A) :
    g (a * b) (c * d) = g (a * c) (b * d) := by
  calc
    g (a * b) (c * d) = g a (b * (c * d)) := hg a b (c * d)
    _ = g a (c * (b * d)) := by
      congr 1
      exact mul_left_comm b c d
    _ = g (a * c) (b * d) := (hg a c (b * d)).symm

/-- Left multiplication operator `L_a(b) = a * b` commutes in a commutative algebra
    (algebraic core of Dubrovin flat connection `[L_a, L_b] = 0`). -/
theorem leftMul_comm (a b c : A) :
    (LinearMap.mul 𝕜 A a) ((LinearMap.mul 𝕜 A b) c) =
      (LinearMap.mul 𝕜 A b) ((LinearMap.mul 𝕜 A a) c) := by
  simp only [LinearMap.mul_apply']
  exact mul_left_comm a b c

end AbstractFrobenius

section PositiveObstruction

variable {A : Type*} [CommRing A] [Algebra ℝ A]

/-- A positive-definite Frobenius-invariant bilinear form excludes nonzero square-zero
    elements (`x * x = 0 → x = 0`). -/
theorem positive_frobenius_square_zero (g : LinearMap.BilinForm ℝ A)
    (hg : FrobeniusInvariant g) (hpos : ∀ x : A, x ≠ 0 → 0 < g x x)
    (x : A) (hx : x * x = 0) : x = 0 := by
  by_contra hn
  have he := hg x x 1
  rw [hx, mul_one] at he
  have hz : g x x = 0 := by simpa using he.symm
  exact (ne_of_gt (hpos x hn)) hz

/-- A positive-definite Frobenius-invariant bilinear form excludes all nonzero nilpotent
    elements (`x ^ k = 0 → x = 0` for `k ≥ 1`). -/
theorem positive_frobenius_nilpotent_eq_zero (g : LinearMap.BilinForm ℝ A)
    (hg : FrobeniusInvariant g) (hpos : ∀ x : A, x ≠ 0 → 0 < g x x) :
    ∀ (k : ℕ), 0 < k → ∀ (x : A), x ^ k = 0 → x = 0 := by
  intro k
  induction k with
  | zero =>
    intro _hk
    exact absurd _hk (Nat.lt_irrefl 0)
  | succ k ih =>
    intro _ x hx
    rcases eq_or_ne k 0 with rfl | hk0
    · simpa using hx
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
      have hsq : (x ^ k) * (x ^ k) = 0 := by
        have h2k : k + k = (k + 1) + (k - 1) := by omega
        rw [← pow_add, h2k, pow_add, hx, zero_mul]
      have hxk : x ^ k = 0 := positive_frobenius_square_zero g hg hpos (x ^ k) hsq
      exact ih hkpos x hxk

end PositiveObstruction

/-! ## 2. Anti-Diagonal Frobenius Metric on Truncated Jet Space `Fin r → 𝕜` -/

section TruncatedJetFrobenius

variable {𝕜 : Type*} [CommRing 𝕜]

/-- Reversed index `r - 1 - i` on `Fin r`. -/
def revIdx (r : ℕ) (i : Fin r) : Fin r :=
  ⟨r - 1 - i.1, by omega⟩

lemma revIdx_involutive (r : ℕ) (i : Fin r) : revIdx r (revIdx r i) = i := by
  ext
  simp [revIdx]
  omega

/-- Anti-diagonal bilinear pairing `η_r(x, y) = ∑ i : Fin r, x i * y (r - 1 - i)`. -/
def antiDiagPairing (r : ℕ) (x y : Fin r → 𝕜) : 𝕜 :=
  ∑ i : Fin r, x i * y (revIdx r i)

/-- Anti-diagonal bilinear form `η_r` as a `LinearMap.BilinForm 𝕜 (Fin r → 𝕜)`. -/
def antiDiagBilin (r : ℕ) : LinearMap.BilinForm 𝕜 (Fin r → 𝕜) :=
  { toFun := fun x =>
      { toFun := fun y => antiDiagPairing r x y
        map_add' := fun y₁ y₂ => by
          simp [antiDiagPairing, mul_add, Finset.sum_add_distrib]
        map_smul' := fun c y => by
          simp [antiDiagPairing, Finset.mul_sum, mul_left_comm] }
    map_add' := fun x₁ x₂ => by
      ext y
      simp [antiDiagPairing, add_mul, Finset.sum_add_distrib]
    map_smul' := fun c x => by
      ext y
      simp [antiDiagPairing, Finset.mul_sum, mul_assoc] }

/-- Symmetry of the anti-diagonal Frobenius metric: `η_r(x, y) = η_r(y, x)`. -/
theorem antiDiagBilin_symm (r : ℕ) (x y : Fin r → 𝕜) :
    antiDiagBilin r x y = antiDiagBilin r y x := by
  change antiDiagPairing r x y = antiDiagPairing r y x
  unfold antiDiagPairing
  refine Finset.sum_equiv
    { toFun := revIdx r
      invFun := revIdx r
      left_inv := revIdx_involutive r
      right_inv := revIdx_involutive r }
    (fun _ => by simp)
    (fun i _ => ?_)
  simp [revIdx_involutive, mul_comm]

/-- Nondegeneracy of the anti-diagonal Frobenius metric:
    if `∀ y, η_r(x, y) = 0`, then `x = 0`. -/
theorem antiDiagBilin_nondegenerate (r : ℕ) (x : Fin r → 𝕜)
    (h : ∀ y : Fin r → 𝕜, antiDiagBilin r x y = 0) : x = 0 := by
  ext i
  let e : Fin r → 𝕜 := fun j => if j = revIdx r i then 1 else 0
  have he := h e
  change antiDiagPairing r x e = 0 at he
  unfold antiDiagPairing at he
  have hsum : ∑ j : Fin r, x j * e (revIdx r j) = x i := by
    have hsingle : ∀ j : Fin r,
        x j * e (revIdx r j) = if j = i then x i else 0 := by
      intro j
      by_cases hj : j = i
      · subst hj
        simp [e]
      · have hrev : revIdx r j ≠ revIdx r i := by
          intro hEq
          apply hj
          simpa [revIdx_involutive] using congrArg (revIdx r) hEq
        simp [e, hj, hrev]
    simp_rw [hsingle]
    simp
  rw [hsum] at he
  exact he

/-- For `r ≥ 2`, the anti-diagonal metric vanishes on the identity direction `e_0`
    (`η_r(e_0, e_0) = 0`), witnessing Krein indefiniteness rather than BKM positivity. -/
theorem antiDiagBilin_indefinite_at_zero (r : ℕ) (hr : 2 ≤ r) :
    let e₀ : Fin r → 𝕜 := fun i => if i.1 = 0 then 1 else 0
    antiDiagBilin r e₀ e₀ = 0 := by
  intro e₀
  change antiDiagPairing r e₀ e₀ = 0
  unfold antiDiagPairing
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : i.1 = 0
  · have hrev : (revIdx r i).1 ≠ 0 := by
      simp [revIdx, hi]
      omega
    simp [e₀, hrev]
  · simp [e₀, hi]

/-- Truncated Cauchy polynomial multiplication on `Fin r → 𝕜` (modeling `𝕜[t]/(t^r)`):
    `(x * y)_k = ∑_{i+j=k} x_i y_j`. -/
def truncMul (r : ℕ) (x y : Fin r → 𝕜) : Fin r → 𝕜 :=
  fun k => ∑ i : Fin r, ∑ j : Fin r, if i.1 + j.1 = k.1 then x i * y j else 0

/-- Top-coefficient functional `τ_r(x) = x_{r-1}` (for `r ≥ 1`). -/
def topCoeff (r : ℕ) (hr : 0 < r) (x : Fin r → 𝕜) : 𝕜 :=
  x ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩

/-- `η_r(x, y) = τ_r(truncMul r x y)`: the anti-diagonal metric is induced by the
    top-coefficient Frobenius functional `τ_r` on `𝕜[t]/(t^r)`. -/
theorem antiDiagBilin_eq_topCoeff_truncMul (r : ℕ) (hr : 0 < r) (x y : Fin r → 𝕜) :
    antiDiagBilin r x y = topCoeff r hr (truncMul r x y) := by
  change antiDiagPairing r x y = topCoeff r hr (truncMul r x y)
  unfold antiDiagPairing topCoeff truncMul
  symm
  refine Finset.sum_congr rfl fun i _ => ?_
  have huniq : ∀ j : Fin r,
      (if i.1 + j.1 = r - 1 then x i * y j else 0) =
        if j = revIdx r i then x i * y (revIdx r i) else 0 := by
    intro j
    by_cases hj : j = revIdx r i
    · subst hj
      have hsum : i.1 + (revIdx r i).1 = r - 1 := by
        simp [revIdx]
        omega
      simp [hsum]
    · have hne : i.1 + j.1 ≠ r - 1 := by
        intro hsum
        apply hj
        ext
        simp [revIdx]
        omega
      simp [hj, hne]
  simp_rw [huniq]
  simp

/-- Frobenius invariance of `η_r` with respect to truncated multiplication `truncMul r`:
    `η_r(x * y, z) = η_r(x, y * z)`. -/
theorem truncMul_frobeniusInvariant (r : ℕ) (x y z : Fin r → 𝕜) :
    antiDiagBilin r (truncMul r x y) z = antiDiagBilin r x (truncMul r y z) := by
  rcases eq_or_ne r 0 with rfl | hr0
  · simp [antiDiagBilin, antiDiagPairing]
  · change antiDiagPairing r (truncMul r x y) z = antiDiagPairing r x (truncMul r y z)
    unfold antiDiagPairing truncMul
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hL :
        (∑ k : Fin r, (if i.1 + j.1 = k.1 then x i * y j else 0) * z (revIdx r k)) =
          if i.1 + j.1 < r then x i * y j * z ⟨r - 1 - (i.1 + j.1), by omega⟩ else 0 := by
      by_cases hij : i.1 + j.1 < r
      · simp only [hij, ↓reduceIte]
        have huniq : ∀ k : Fin r,
            (if i.1 + j.1 = k.1 then x i * y j else 0) * z (revIdx r k) =
              if k = ⟨i.1 + j.1, hij⟩ then x i * y j * z ⟨r - 1 - (i.1 + j.1), by omega⟩ else 0 := by
          intro k
          by_cases hk : k = ⟨i.1 + j.1, hij⟩
          · subst hk
            simp [revIdx]
          · have hne : i.1 + j.1 ≠ k.1 := by
              intro hEq
              apply hk
              ext
              exact hEq.symm
            simp [hk, hne]
        simp_rw [huniq]
        simp
      · simp only [hij, ↓reduceIte]
        refine Finset.sum_eq_zero fun k _ => ?_
        have hne : i.1 + j.1 ≠ k.1 := by omega
        simp [hne]
    have hR :
        (∑ k : Fin r, x i * (if j.1 + k.1 = (revIdx r i).1 then y j * z k else 0)) =
          if i.1 + j.1 < r then x i * y j * z ⟨r - 1 - (i.1 + j.1), by omega⟩ else 0 := by
      by_cases hij : i.1 + j.1 < r
      · simp only [hij, ↓reduceIte]
        have huniq : ∀ k : Fin r,
            x i * (if j.1 + k.1 = (revIdx r i).1 then y j * z k else 0) =
              if k = ⟨r - 1 - (i.1 + j.1), by omega⟩ then
                x i * y j * z ⟨r - 1 - (i.1 + j.1), by omega⟩ else 0 := by
          intro k
          by_cases hk : k = ⟨r - 1 - (i.1 + j.1), by omega⟩
          · subst hk
            have hsum : j.1 + (r - 1 - (i.1 + j.1)) = (revIdx r i).1 := by
              simp [revIdx]
              omega
            simp [hsum, mul_assoc]
          · have hne : j.1 + k.1 ≠ (revIdx r i).1 := by
              intro hsum
              apply hk
              ext
              dsimp only
              simp only [revIdx] at hsum
              omega
            simp [hk, hne]
        simp_rw [huniq]
        simp
      · simp only [hij, ↓reduceIte]
        refine Finset.sum_eq_zero fun k _ => ?_
        have hne : j.1 + k.1 ≠ (revIdx r i).1 := by
          simp only [revIdx]
          omega
        simp [hne]
    rw [hL, hR]

/-- Commutativity of truncated polynomial multiplication on `Fin r → 𝕜`. -/
theorem truncMul_comm (r : ℕ) (a b : Fin r → 𝕜) :
    truncMul r a b = truncMul r b a := by
  ext k
  unfold truncMul
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [add_comm i.1 j.1, mul_comm (a i) (b j)]

/-- Associativity of truncated polynomial multiplication on `Fin r → 𝕜`. -/
theorem truncMul_assoc (r : ℕ) (a b c : Fin r → 𝕜) :
    truncMul r (truncMul r a b) c = truncMul r a (truncMul r b c) := by
  ext m
  unfold truncMul
  simp_rw [Finset.sum_mul, Finset.mul_sum, ite_mul, zero_mul, mul_ite, mul_zero]
  -- Reorder sums to `(i, j, k)` on both sides
  have hL :
      (∑ u : Fin r, ∑ k : Fin r, ∑ i : Fin r, ∑ j : Fin r,
        if u.1 + k.1 = m.1 then (if i.1 + j.1 = u.1 then a i * b j * c k else 0) else 0) =
      ∑ i : Fin r, ∑ j : Fin r, ∑ k : Fin r,
        if i.1 + j.1 + k.1 = m.1 then a i * b j * c k else 0 := by
    rw [Finset.sum_comm]
    calc (∑ k : Fin r, ∑ u : Fin r, ∑ i : Fin r, ∑ j : Fin r,
            if u.1 + k.1 = m.1 then (if i.1 + j.1 = u.1 then a i * b j * c k else 0) else 0)
        = ∑ k : Fin r, ∑ i : Fin r, ∑ j : Fin r, ∑ u : Fin r,
            if u.1 + k.1 = m.1 then (if i.1 + j.1 = u.1 then a i * b j * c k else 0) else 0 := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ k : Fin r, ∑ i : Fin r, ∑ j : Fin r,
            if i.1 + j.1 + k.1 = m.1 then a i * b j * c k else 0 := by
            refine Finset.sum_congr rfl fun k _ =>
              Finset.sum_congr rfl fun i _ =>
                Finset.sum_congr rfl fun j _ => ?_
            by_cases hijk : i.1 + j.1 + k.1 = m.1
            · have hij : i.1 + j.1 < r := by omega
              have huniq : ∀ u : Fin r,
                  (if u.1 + k.1 = m.1 then (if i.1 + j.1 = u.1 then a i * b j * c k else 0) else 0) =
                    if u = ⟨i.1 + j.1, hij⟩ then a i * b j * c k else 0 := by
                intro u
                by_cases hu : u = ⟨i.1 + j.1, hij⟩
                · subst hu; simp [hijk]
                · have hne : i.1 + j.1 ≠ u.1 := by
                    intro hEq; apply hu; ext; exact hEq.symm
                  simp [hu, hne]
              simp_rw [huniq]
              simp [hijk]
            · simp only [hijk, ↓reduceIte]
              refine Finset.sum_eq_zero fun u _ => ?_
              by_cases huk : u.1 + k.1 = m.1
              · have hne : i.1 + j.1 ≠ u.1 := by omega
                simp [huk, hne]
              · simp [huk]
      _ = ∑ i : Fin r, ∑ j : Fin r, ∑ k : Fin r,
            if i.1 + j.1 + k.1 = m.1 then a i * b j * c k else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
  have hR :
      (∑ i : Fin r, ∑ v : Fin r, ∑ j : Fin r, ∑ k : Fin r,
        if i.1 + v.1 = m.1 then (if j.1 + k.1 = v.1 then a i * (b j * c k) else 0) else 0) =
      ∑ i : Fin r, ∑ j : Fin r, ∑ k : Fin r,
        if i.1 + j.1 + k.1 = m.1 then a i * b j * c k else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    calc (∑ j : Fin r, ∑ v : Fin r, ∑ k : Fin r,
            if i.1 + v.1 = m.1 then (if j.1 + k.1 = v.1 then a i * (b j * c k) else 0) else 0)
        = ∑ j : Fin r, ∑ k : Fin r, ∑ v : Fin r,
            if i.1 + v.1 = m.1 then (if j.1 + k.1 = v.1 then a i * (b j * c k) else 0) else 0 := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = ∑ j : Fin r, ∑ k : Fin r,
            if i.1 + j.1 + k.1 = m.1 then a i * b j * c k else 0 := by
            refine Finset.sum_congr rfl fun j _ =>
              Finset.sum_congr rfl fun k _ => ?_
            by_cases hijk : i.1 + j.1 + k.1 = m.1
            · have hjk : j.1 + k.1 < r := by omega
              have huniq : ∀ v : Fin r,
                  (if i.1 + v.1 = m.1 then (if j.1 + k.1 = v.1 then a i * (b j * c k) else 0) else 0) =
                    if v = ⟨j.1 + k.1, hjk⟩ then a i * (b j * c k) else 0 := by
                intro v
                by_cases hv : v = ⟨j.1 + k.1, hjk⟩
                · subst hv; simp [show i.1 + (j.1 + k.1) = m.1 by omega]
                · have hne : j.1 + k.1 ≠ v.1 := by
                    intro hEq; apply hv; ext; exact hEq.symm
                  simp [hv, hne]
              simp_rw [huniq]
              simp [hijk, mul_assoc]
            · simp only [hijk, ↓reduceIte]
              refine Finset.sum_eq_zero fun v _ => ?_
              by_cases hiv : i.1 + v.1 = m.1
              · have hne : j.1 + k.1 ≠ v.1 := by omega
                simp [hiv, hne]
              · simp [hiv]
  simpa [Finset.sum_mul, Finset.mul_sum, ite_mul, zero_mul, mul_ite, mul_zero] using
    hL.trans hR.symm

/-- WDVV identity for the truncated jet algebra `𝕜[t]/(t^r)` with anti-diagonal metric `η_r`. -/
theorem truncMul_wdvv (r : ℕ) (a b c d : Fin r → 𝕜) :
    antiDiagBilin r (truncMul r a b) (truncMul r c d) =
      antiDiagBilin r (truncMul r a c) (truncMul r b d) := by
  calc antiDiagBilin r (truncMul r a b) (truncMul r c d)
      = antiDiagBilin r a (truncMul r b (truncMul r c d)) :=
          truncMul_frobeniusInvariant r a b (truncMul r c d)
    _ = antiDiagBilin r a (truncMul r (truncMul r b c) d) := by
          rw [truncMul_assoc]
    _ = antiDiagBilin r a (truncMul r (truncMul r c b) d) := by
          rw [truncMul_comm r b c]
    _ = antiDiagBilin r a (truncMul r c (truncMul r b d)) := by
          rw [truncMul_assoc]
    _ = antiDiagBilin r (truncMul r a c) (truncMul r b d) :=
          (truncMul_frobeniusInvariant r a c (truncMul r b d)).symm

end TruncatedJetFrobenius

/-! ## 3. Weil Purity Excludes Nilpotent Drazin Defects -/

section WeilPurity

/-- If `F : Matrix n n ℂ` satisfies the Weil purity relation `Fᴴ * H * F = c • H`
    with `H` positive-definite and `c > 0`, then `F` has no nonzero nilpotent vector
    (`F ^ k *ᵥ v = 0 → v = 0` for all `k`). -/
theorem weilPurity_nilpotent_vec_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    (F H : Matrix n n ℂ) (c : ℝ) (hc : 0 < c)
    (hH : ∀ w : n → ℂ, w ≠ 0 → 0 < (star w ⬝ᵥ H *ᵥ w).re)
    (hpure : Fᴴ * H * F = (c : ℂ) • H) :
    ∀ (k : ℕ) (v : n → ℂ), (F ^ k) *ᵥ v = 0 → v = 0 := by
  intro k
  induction k with
  | zero =>
    intro v hv
    simpa using hv
  | succ k ih =>
    intro v hv
    have hstep : F *ᵥ ((F ^ k) *ᵥ v) = 0 := by
      rw [mulVec_mulVec, ← pow_succ', hv]
    -- Show `(F ^ k) *ᵥ v = 0` from `Fᴴ * H * F = c • H` and `hH`
    have hvec0 : (F ^ k) *ᵥ v = 0 := by
      by_contra hne
      have hquad : star ((F ^ k) *ᵥ v) ⬝ᵥ (Fᴴ * H * F) *ᵥ ((F ^ k) *ᵥ v) = 0 := by
        rw [← Matrix.mulVec_mulVec ((F ^ k) *ᵥ v) (Fᴴ * H) F, hstep, Matrix.mulVec_zero,
          dotProduct_zero]
      have hquad' : (c : ℂ) * (star ((F ^ k) *ᵥ v) ⬝ᵥ H *ᵥ ((F ^ k) *ᵥ v)) = 0 := by
        rw [hpure, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at hquad
        exact hquad
      have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hc)
      have hHw : star ((F ^ k) *ᵥ v) ⬝ᵥ H *ᵥ ((F ^ k) *ᵥ v) = 0 :=
        (mul_eq_zero.mp hquad').resolve_left hc0
      have hpos := hH ((F ^ k) *ᵥ v) hne
      rw [hHw, Complex.zero_re] at hpos
      exact lt_irrefl 0 hpos
    exact ih v hvec0

end WeilPurity

end

end InfoGeometry.Canonical.DrazinFrobeniusAlgebraWDVVBKMBridge
