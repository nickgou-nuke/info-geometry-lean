/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Canonical.MajoranaSpinCoherentVietaBridge
import InfoGeometry.Synthesis.KZGaudinRichardsonMajoranaBridge
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Multiset.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Homogeneous Binary Forms on `ℂP¹` and Kempf–Ness `SU(2)` Moment Maps

Formalizes the geometry of projectivized homogeneous binary forms `ℙ(Symⁿ ℂ²)` and their
unordered root constellations on `ℂP¹`:

1. **Projective Line `ℂP¹` and `SL(2, ℂ)` / `SU(2)` Actions**:
   - `CP1` as the quotient of `ℂ² \ {0}` by `ℂˣ`, with north/south points and affine chart
     `cp1Affine : ℂ → CP1`.
   - `SU2` as `{ g ∈ M₂(ℂ) // gᴴ g = 1 ∧ det g = 1 }` with group structure, `SU2 →* SL(2, ℂ)`,
     and `MulAction (SL(2, ℂ)) CP1`.

2. **Homogeneous Binary Forms and Unordered `Multiset CP1` Factorization**:
   - `BinaryForm n := Fin (n + 1) → ℂ` with evaluation `evalBinaryForm`, injectivity on `ℂ²`,
     and projectivization `ProjBinaryForm n`.
   - `projFormOfRootMultiset : RootMultiset n → ProjBinaryForm n` sending an unordered
     `Multiset CP1` of cardinality `n` to the projective class of its factored homogeneous form,
     proved permutation-invariant, representative-independent, `SL(2, ℂ)`-equivariant, and
     compatible with affine Vieta reconstruction.

3. **Product vs. Fubini–Study `SU(2)` Moment Maps and Bidirectional Separation**:
   - Hopf sphere map `hopfSphere : CP1 → ℝ × ℝ × ℝ` and product moment map `prodMomentMap`.
   - Irreducible `su(2)` representation moment map `fubiniStudyMomentMap` descending to
     `projFubiniStudyMomentMap` on `ProjBinaryForm n`.
   - Bidirectional separation in degree `n = 5`:
     * `moment_map_sep_prod_zero_fs_nonzero`: `prodMomentMap R = 0` while
       `projFubiniStudyMomentMap 5 P ≠ 0`.
     * `moment_map_sep_fs_zero_prod_nonzero`: `projFubiniStudyMomentMap 5 P = 0` while
       `prodMomentMap R ≠ 0`.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.PureMath.BinaryFormsMomentMaps

open scoped BigOperators Matrix

/-! ## 0. Non-Commutativity Ground Witnesses (T16) -/

/-- Closed non-commutativity witness for `2 × 2` complex matrices. -/
theorem mat2_complex_not_commute :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A := by
  refine ⟨!![(0 : ℂ), 1; 0, 0], !![(0 : ℂ), 0; 1, 0], ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
  norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h00

/-! ## 1. Complex Projective Line `CP1` and `SL(2, ℂ)` / `SU(2)` Actions -/

/-- Nonzero vectors in `ℂ²`. -/
abbrev NonzeroPair : Type := { w : ℂ × ℂ // w ≠ 0 }

instance : Inhabited NonzeroPair := ⟨⟨(1, 0), by simp⟩⟩

/-- Projective proportionality on `ℂ² \ {0}`. -/
def projPairRel (w₁ w₂ : NonzeroPair) : Prop :=
  ∃ c : ℂˣ, w₁.1 = (c.1 * w₂.1.1, c.1 * w₂.1.2)

theorem proj_pair_rel_equivalence : Equivalence projPairRel where
  refl w := ⟨1, by ext <;> simp⟩
  symm := by
    rintro w₁ w₂ ⟨c, hc⟩
    refine ⟨c⁻¹, ?_⟩
    have h1 : w₁.1.1 = c.1 * w₂.1.1 := congrArg Prod.fst hc
    have h2 : w₁.1.2 = c.1 * w₂.1.2 := congrArg Prod.snd hc
    ext <;> simp [h1, h2]
  trans := by
    rintro w₁ w₂ w₃ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩
    refine ⟨c₁ * c₂, ?_⟩
    have h11 : w₁.1.1 = c₁.1 * w₂.1.1 := congrArg Prod.fst h₁
    have h12 : w₁.1.2 = c₁.1 * w₂.1.2 := congrArg Prod.snd h₁
    have h21 : w₂.1.1 = c₂.1 * w₃.1.1 := congrArg Prod.fst h₂
    have h22 : w₂.1.2 = c₂.1 * w₃.1.2 := congrArg Prod.snd h₂
    ext
    · change w₁.1.1 = (c₁.1 * c₂.1) * w₃.1.1; rw [h11, h21]; ring
    · change w₁.1.2 = (c₁.1 * c₂.1) * w₃.1.2; rw [h12, h22]; ring

/-- Setoid for `CP1 = (ℂ² \ {0}) / ℂˣ`. -/
def projPairSetoid : Setoid NonzeroPair :=
  ⟨projPairRel, proj_pair_rel_equivalence⟩

/-- Complex projective line `ℂP¹`. -/
abbrev CP1 : Type := Quotient projPairSetoid

/-- North pole `[1 : 0] ∈ ℂP¹`. -/
def cp1North : CP1 := Quotient.mk projPairSetoid ⟨(1, 0), by simp⟩

/-- South pole `[0 : 1] ∈ ℂP¹`. -/
def cp1South : CP1 := Quotient.mk projPairSetoid ⟨(0, 1), by simp⟩

/-- Affine embedding `z ↦ [1 : z]` into `ℂP¹`. -/
def cp1Affine (z : ℂ) : CP1 := Quotient.mk projPairSetoid ⟨(1, z), by simp⟩

instance : Inhabited CP1 := ⟨cp1North⟩

theorem cp1_affine_inj : Function.Injective cp1Affine := by
  intro z₁ z₂ h
  have hrel : projPairRel ⟨(1, z₁), by simp⟩ ⟨(1, z₂), by simp⟩ :=
    Quotient.exact h
  rcases hrel with ⟨c, hc⟩
  have hc1 : (1 : ℂ) = c.1 * 1 := congrArg Prod.fst hc
  have hcz : z₁ = c.1 * z₂ := congrArg Prod.snd hc
  have hc_one : c.1 = 1 := by simpa using hc1.symm
  rw [hc_one, one_mul] at hcz
  exact hcz

theorem cp1_affine_ne_cp1_south (z : ℂ) : cp1Affine z ≠ cp1South := by
  intro h
  have hrel : projPairRel ⟨(1, z), by simp⟩ ⟨(0, 1), by simp⟩ :=
    Quotient.exact h
  rcases hrel with ⟨c, hc⟩
  have hc1 : (1 : ℂ) = c.1 * 0 := congrArg Prod.fst hc
  norm_num at hc1

theorem cp1_cases (p : CP1) : (∃ z : ℂ, p = cp1Affine z) ∨ p = cp1South := by
  induction p using Quotient.inductionOn with
  | h w =>
    by_cases hα : w.1.1 = 0
    · right
      have hβ : w.1.2 ≠ 0 := by
        intro hb
        apply w.2
        ext <;> assumption
      apply Quotient.sound
      refine ⟨Units.mk0 w.1.2 hβ, ?_⟩
      ext
      · change w.1.1 = w.1.2 * 0; rw [hα, mul_zero]
      · change w.1.2 = w.1.2 * 1; rw [mul_one]
    · left
      refine ⟨w.1.2 / w.1.1, ?_⟩
      apply Quotient.sound
      refine ⟨Units.mk0 w.1.1 hα, ?_⟩
      ext
      · change w.1.1 = w.1.1 * 1; rw [mul_one]
      · change w.1.2 = w.1.1 * (w.1.2 / w.1.1)
        exact (mul_div_cancel₀ w.1.2 hα).symm

/-- Special unitary group `SU(2)`. -/
def SU2 : Type :=
  { g : Matrix (Fin 2) (Fin 2) ℂ // g.conjTranspose * g = 1 ∧ g.det = 1 }

instance : Inhabited SU2 := ⟨⟨1, by simp, by simp⟩⟩

instance : One SU2 := ⟨⟨1, by simp, by simp⟩⟩

private theorem su2_mul_conjTranspose {g : Matrix (Fin 2) (Fin 2) ℂ}
    (hg : g.conjTranspose * g = 1) (hdet : g.det = 1) :
    g * g.conjTranspose = 1 := by
  have hunit : IsUnit g.det := by rw [hdet]; exact isUnit_one
  have hinv : g * g⁻¹ = 1 := Matrix.mul_nonsing_inv g hunit
  have hconj : g.conjTranspose = g⁻¹ := by
    calc
      g.conjTranspose = g.conjTranspose * (g * g⁻¹) := by rw [hinv, Matrix.mul_one]
      _ = (g.conjTranspose * g) * g⁻¹ := (Matrix.mul_assoc _ _ _).symm
      _ = 1 * g⁻¹ := by rw [hg]
      _ = g⁻¹ := Matrix.one_mul _
  rw [hconj]
  exact hinv

instance : Mul SU2 where
  mul g₁ g₂ := ⟨g₁.1 * g₂.1, by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc g₁.1.conjTranspose g₁.1 g₂.1,
      g₁.2.1, Matrix.one_mul, g₂.2.1],
    by rw [Matrix.det_mul, g₁.2.2, g₂.2.2, mul_one]⟩

instance : Inv SU2 where
  inv g := ⟨g.1.conjTranspose, by
    rw [Matrix.conjTranspose_conjTranspose]
    exact su2_mul_conjTranspose g.2.1 g.2.2,
    by rw [Matrix.det_conjTranspose, g.2.2, star_one]⟩

instance : Group SU2 where
  mul_assoc a b c := Subtype.ext (Matrix.mul_assoc a.1 b.1 c.1)
  one_mul a := Subtype.ext (Matrix.one_mul a.1)
  mul_one a := Subtype.ext (Matrix.mul_one a.1)
  inv_mul_cancel a := Subtype.ext a.2.1

/-- Canonical inclusion `SU(2) →* SL(2, ℂ)`. -/
def su2ToSL2 : SU2 →* Matrix.SpecialLinearGroup (Fin 2) ℂ where
  toFun g := ⟨g.1, g.2.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Standard `2 × 2` linear action of `SL(2, ℂ)` on `ℂ²`. -/
def sl2ActVec (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) (w : ℂ × ℂ) : ℂ × ℂ :=
  (g.1 0 0 * w.1 + g.1 0 1 * w.2, g.1 1 0 * w.1 + g.1 1 1 * w.2)

theorem sl2_act_vec_one (w : ℂ × ℂ) : sl2ActVec 1 w = w := by
  ext <;> simp [sl2ActVec]

theorem sl2_act_vec_mul (g₁ g₂ : Matrix.SpecialLinearGroup (Fin 2) ℂ) (w : ℂ × ℂ) :
    sl2ActVec (g₁ * g₂) w = sl2ActVec g₁ (sl2ActVec g₂ w) := by
  ext
  · change ((g₁.1 * g₂.1) 0 0) * w.1 + ((g₁.1 * g₂.1) 0 1) * w.2 = _
    simp only [Matrix.mul_apply, Fin.sum_univ_two, sl2ActVec]
    ring
  · change ((g₁.1 * g₂.1) 1 0) * w.1 + ((g₁.1 * g₂.1) 1 1) * w.2 = _
    simp only [Matrix.mul_apply, Fin.sum_univ_two, sl2ActVec]
    ring

theorem sl2_act_vec_smul (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) (c : ℂ) (w : ℂ × ℂ) :
    sl2ActVec g (c * w.1, c * w.2) = (c * (sl2ActVec g w).1, c * (sl2ActVec g w).2) := by
  ext <;> dsimp [sl2ActVec] <;> ring

theorem sl2_act_vec_ne_zero (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) {w : ℂ × ℂ} (hw : w ≠ 0) :
    sl2ActVec g w ≠ 0 := by
  intro h
  apply hw
  calc
    w = sl2ActVec 1 w := (sl2_act_vec_one w).symm
    _ = sl2ActVec (g⁻¹ * g) w := by rw [inv_mul_cancel]
    _ = sl2ActVec g⁻¹ (sl2ActVec g w) := sl2_act_vec_mul g⁻¹ g w
    _ = sl2ActVec g⁻¹ (0 : ℂ × ℂ) := by rw [h]
    _ = 0 := by ext <;> simp [sl2ActVec]

/-- Induced `SL(2, ℂ)` action on `NonzeroPair`. -/
def sl2ActNonzero (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) (w : NonzeroPair) : NonzeroPair :=
  ⟨sl2ActVec g w.1, sl2_act_vec_ne_zero g w.2⟩

/-- Induced `SL(2, ℂ)` action on `CP1`. -/
def sl2ActCP1 (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) : CP1 → CP1 :=
  Quotient.map (sl2ActNonzero g) (by
    rintro w₁ w₂ ⟨c, hc⟩
    refine ⟨c, ?_⟩
    change sl2ActVec g w₁.1 = (c.1 * (sl2ActVec g w₂.1).1, c.1 * (sl2ActVec g w₂.1).2)
    rw [hc, sl2_act_vec_smul])

instance : MulAction (Matrix.SpecialLinearGroup (Fin 2) ℂ) CP1 where
  smul := sl2ActCP1
  one_smul p := by
    induction p using Quotient.inductionOn with
    | h w =>
      apply Quotient.sound
      exact ⟨1, by simp [sl2ActNonzero, sl2_act_vec_one]⟩
  mul_smul g₁ g₂ p := by
    induction p using Quotient.inductionOn with
    | h w =>
      apply Quotient.sound
      exact ⟨1, by simp [sl2ActNonzero, sl2_act_vec_mul]⟩

instance : MulAction SU2 CP1 where
  smul g p := su2ToSL2 g • p
  one_smul p := by
    change su2ToSL2 1 • p = p
    rw [map_one, one_smul]
  mul_smul g₁ g₂ p := by
    change su2ToSL2 (g₁ * g₂) • p = su2ToSL2 g₁ • (su2ToSL2 g₂ • p)
    rw [map_mul, mul_smul]

theorem su2_entries_form (g : SU2) :
    g.1 1 0 = -star (g.1 0 1) ∧ g.1 1 1 = star (g.1 0 0) ∧
      Complex.normSq (g.1 0 0) + Complex.normSq (g.1 0 1) = 1 := by
  have hmul : g.1 * g.1.conjTranspose = 1 := su2_mul_conjTranspose g.2.1 g.2.2
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) hmul
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) hmul
  have hdet := g.2.2
  rw [Matrix.det_fin_two] at hdet
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
    Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)] at h00 h01
  have hnorm : Complex.normSq (g.1 0 0) + Complex.normSq (g.1 0 1) = 1 := by
    have h00' : (g.1 0 0 * star (g.1 0 0) + g.1 0 1 * star (g.1 0 1)).re = (1 : ℂ).re :=
      congrArg Complex.re h00
    simpa [Complex.star_def, Complex.mul_conj] using h00'
  have hg11 : g.1 1 1 = star (g.1 0 0) := by
    calc
      g.1 1 1 = g.1 1 1 * (g.1 0 0 * star (g.1 0 0) + g.1 0 1 * star (g.1 0 1)) := by
        rw [h00, mul_one]
      _ = star (g.1 0 0) * (g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0) +
            g.1 0 1 * (g.1 1 0 * star (g.1 0 0) + g.1 1 1 * star (g.1 0 1)) := by ring
      _ = star (g.1 0 0) * 1 + g.1 0 1 * 0 := by
        rw [hdet, show g.1 1 0 * star (g.1 0 0) + g.1 1 1 * star (g.1 0 1) =
          star (g.1 0 0 * star (g.1 1 0) + g.1 0 1 * star (g.1 1 1)) by
            simp [star_add, star_mul], h01, star_zero]
      _ = star (g.1 0 0) := by ring
  have hg10 : g.1 1 0 = -star (g.1 0 1) := by
    calc
      g.1 1 0 = g.1 1 0 * (g.1 0 0 * star (g.1 0 0) + g.1 0 1 * star (g.1 0 1)) := by
        rw [h00, mul_one]
      _ = -star (g.1 0 1) * (g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0) +
            g.1 0 0 * (g.1 1 0 * star (g.1 0 0) + g.1 1 1 * star (g.1 0 1)) := by ring
      _ = -star (g.1 0 1) * 1 + g.1 0 0 * 0 := by
        rw [hdet, show g.1 1 0 * star (g.1 0 0) + g.1 1 1 * star (g.1 0 1) =
          star (g.1 0 0 * star (g.1 1 0) + g.1 0 1 * star (g.1 1 1)) by
            simp [star_add, star_mul], h01, star_zero]
      _ = -star (g.1 0 1) := by ring
  exact ⟨hg10, hg11, hnorm⟩

/-! ## 2. Projectivized Binary Forms and Unordered `Multiset CP1` Factorization -/

/-- Homogeneous binary form of degree `n` represented by coefficients in the basis
`u^{n - k} v^k` (written on pairs `(v, u)` so `(1, z)` evaluates at `z`). -/
abbrev BinaryForm (n : ℕ) : Type := Fin (n + 1) → ℂ

/-- Evaluation of a binary form of degree `n` at `(v, u) ∈ ℂ²`:
`∑ k, f k * u^(n - k) * v^k`. On the affine chart `(1, z)` this gives `∑ k, f k * z^(n - k)`. -/
def evalBinaryForm (n : ℕ) (f : BinaryForm n) (p : ℂ × ℂ) : ℂ :=
  ∑ k : Fin (n + 1), f k * p.2 ^ (n - k.val) * p.1 ^ k.val

theorem eval_binary_form_homog (n : ℕ) (f : BinaryForm n) (c : ℂ) (p : ℂ × ℂ) :
    evalBinaryForm n f (c * p.1, c * p.2) = c ^ n * evalBinaryForm n f p := by
  unfold evalBinaryForm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_pow, mul_pow]
  have hpow : c ^ (n - k.val) * c ^ k.val = c ^ n := by
    rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ k.isLt)]
  calc
    f k * (c ^ (n - k.val) * p.2 ^ (n - k.val)) * (c ^ k.val * p.1 ^ k.val) =
        (c ^ (n - k.val) * c ^ k.val) * (f k * p.2 ^ (n - k.val) * p.1 ^ k.val) := by ring
    _ = c ^ n * (f k * p.2 ^ (n - k.val) * p.1 ^ k.val) := by rw [hpow]

theorem eval_binary_form_inj (n : ℕ) {f g : BinaryForm n}
    (h : ∀ p : ℂ × ℂ, evalBinaryForm n f p = evalBinaryForm n g p) : f = g := by
  let polyOf : BinaryForm n → Polynomial ℂ := fun c =>
    ∑ k : Fin (n + 1), Polynomial.C (c k) * Polynomial.X ^ (n - k.val)
  have heval_sum : ∀ (s : Finset (Fin (n + 1))) (F : Fin (n + 1) → Polynomial ℂ) (z : ℂ),
      (∑ k ∈ s, F k).eval z = ∑ k ∈ s, (F k).eval z := by
    intro s F z
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.eval_add, ih]
  have heval : ∀ z : ℂ, (polyOf f).eval z = (polyOf g).eval z := by
    intro z
    have hp := h (1, z)
    dsimp only [polyOf]
    rw [heval_sum, heval_sum]
    simpa [evalBinaryForm, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X] using hp
  have hpoly : polyOf f = polyOf g := Polynomial.funext heval
  ext k
  have hcoeff := congrArg (fun P : Polynomial ℂ => P.coeff (n - k.val)) hpoly
  have hcoeff_sum : ∀ (s : Finset (Fin (n + 1))) (F : Fin (n + 1) → Polynomial ℂ) (m : ℕ),
      (∑ j ∈ s, F j).coeff m = ∑ j ∈ s, (F j).coeff m := by
    intro s F m
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]
  have hget : ∀ c : BinaryForm n, (polyOf c).coeff (n - k.val) = c k := by
    intro c
    dsimp only [polyOf]
    rw [hcoeff_sum, Finset.sum_eq_single k]
    · simp
    · intro j _ hjk
      have hne : n - k.val ≠ n - j.val := by
        intro heq
        apply hjk
        apply Fin.ext
        have hj := Nat.le_of_lt_succ j.isLt
        have hk := Nat.le_of_lt_succ k.isLt
        omega
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right]
      exact fun h => (hne h).elim
    · intro hkmem
      exact (hkmem (Finset.mem_univ k)).elim
  rw [hget f, hget g] at hcoeff
  exact hcoeff

/-- Nonzero binary forms of degree `n`. -/
abbrev NonzeroBinaryForm (n : ℕ) : Type := { f : BinaryForm n // f ≠ 0 }

instance (n : ℕ) : Inhabited (NonzeroBinaryForm n) :=
  ⟨⟨fun k => if k.val = 0 then 1 else 0, by
    intro h
    have h0 := congrFun h 0
    simp at h0⟩⟩

/-- Projective equivalence on nonzero binary forms of degree `n`. -/
def projFormRel (n : ℕ) (f g : NonzeroBinaryForm n) : Prop :=
  ∃ c : ℂˣ, f.1 = c.1 • g.1

theorem proj_form_rel_equivalence (n : ℕ) : Equivalence (projFormRel n) where
  refl f := ⟨1, by simp⟩
  symm := by
    rintro f g ⟨c, hc⟩
    refine ⟨c⁻¹, ?_⟩
    rw [hc, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
  trans := by
    rintro f g h ⟨c₁, h₁⟩ ⟨c₂, h₂⟩
    refine ⟨c₁ * c₂, ?_⟩
    rw [h₁, h₂, smul_smul, Units.val_mul]

/-- Setoid for `ℙ(Symⁿ ℂ²)`. -/
def projFormSetoid (n : ℕ) : Setoid (NonzeroBinaryForm n) :=
  ⟨projFormRel n, proj_form_rel_equivalence n⟩

/-- Projectivized space of degree-`n` binary forms `ℙ(Symⁿ ℂ²)`. -/
abbrev ProjBinaryForm (n : ℕ) : Type := Quotient (projFormSetoid n)

instance (n : ℕ) : Inhabited (ProjBinaryForm n) :=
  ⟨Quotient.mk (projFormSetoid n) default⟩

/-- Symplectic pairing `(w, p) ↦ w.1 * p.2 - w.2 * p.1` on `ℂ²`, which specializes to `z - r`
when `w = (1, r)` and `p = (1, z)`. -/
def sympPair (w p : ℂ × ℂ) : ℂ :=
  w.1 * p.2 - w.2 * p.1

theorem symp_pair_smul_left (c : ℂ) (w p : ℂ × ℂ) :
    sympPair (c * w.1, c * w.2) p = c * sympPair w p := by
  dsimp [sympPair]
  ring

/-- Multiply a degree-`n` binary form by the linear form `sympPair w`. -/
def mulLinearFactor (w : ℂ × ℂ) {n : ℕ} (f : BinaryForm n) : BinaryForm (n + 1) :=
  fun k =>
    (if hk : k.val ≤ n then w.1 * f ⟨k.val, Nat.lt_succ_of_le hk⟩ else 0) -
      (if hk0 : 0 < k.val then w.2 * f ⟨k.val - 1, by omega⟩ else 0)

theorem eval_binary_form_mul_linear_factor (w p : ℂ × ℂ) {n : ℕ} (f : BinaryForm n) :
    evalBinaryForm (n + 1) (mulLinearFactor w f) p =
      sympPair w p * evalBinaryForm n f p := by
  unfold evalBinaryForm mulLinearFactor sympPair
  have hsub : ∀ k : Fin (n + 2),
      ((if hk : k.val ≤ n then w.1 * f ⟨k.val, Nat.lt_succ_of_le hk⟩ else 0) -
        (if hk0 : 0 < k.val then w.2 * f ⟨k.val - 1, by omega⟩ else 0)) *
          p.2 ^ (n + 1 - k.val) * p.1 ^ k.val =
        (if hk : k.val ≤ n then
          (w.1 * p.2) * (f ⟨k.val, Nat.lt_succ_of_le hk⟩ * p.2 ^ (n - k.val) * p.1 ^ k.val)
        else 0) -
        (if hk0 : 0 < k.val then
          (w.2 * p.1) *
            (f ⟨k.val - 1, by omega⟩ * p.2 ^ (n - (k.val - 1)) * p.1 ^ (k.val - 1))
        else 0) := by
    intro k
    by_cases hk : k.val ≤ n <;> by_cases hk0 : 0 < k.val
    · have h1 : n + 1 - k.val = (n - k.val) + 1 := by omega
      have h2 : n + 1 - k.val = n - (k.val - 1) := by omega
      have h3 : k.val = (k.val - 1) + 1 := by omega
      simp only [hk, ↓reduceDIte, hk0]
      conv_lhs =>
        rw [sub_mul, sub_mul]
        lhs; rw [h1, pow_succ']
      conv_lhs =>
        rhs; rw [h2]; rhs; rw [h3, pow_succ']
      ring
    · have h1 : n + 1 - k.val = (n - k.val) + 1 := by omega
      simp only [hk, ↓reduceDIte, hk0, sub_zero]
      rw [h1, pow_succ']
      ring
    · have h2 : n + 1 - k.val = n - (k.val - 1) := by omega
      have h3 : k.val = (k.val - 1) + 1 := by omega
      simp only [hk, ↓reduceDIte, hk0, zero_sub]
      rw [h2]; conv_lhs => rhs; rw [h3, pow_succ']
      ring
    · exfalso; omega
  simp_rw [hsub, Finset.sum_sub_distrib]
  have hfirst : (∑ k : Fin (n + 2),
      if hk : k.val ≤ n then
        (w.1 * p.2) * (f ⟨k.val, Nat.lt_succ_of_le hk⟩ * p.2 ^ (n - k.val) * p.1 ^ k.val)
      else 0) = w.1 * p.2 * ∑ k : Fin (n + 1), f k * p.2 ^ (n - k.val) * p.1 ^ k.val := by
    rw [Fin.sum_univ_castSucc, Finset.mul_sum]
    have hlast : (if hk : (Fin.last (n + 1)).val ≤ n then
        (w.1 * p.2) * (f ⟨(Fin.last (n + 1)).val, Nat.lt_succ_of_le hk⟩ *
          p.2 ^ (n - (Fin.last (n + 1)).val) * p.1 ^ (Fin.last (n + 1)).val)
      else 0) = 0 := by
      split_ifs with hk
      · exfalso; simp at hk
      · rfl
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : (Fin.castSucc k).val ≤ n := Nat.le_of_lt_succ k.isLt
    simp only [hk, ↓reduceDIte]
    rfl
  have hsecond : (∑ k : Fin (n + 2),
      if hk0 : 0 < k.val then
        (w.2 * p.1) *
          (f ⟨k.val - 1, by omega⟩ * p.2 ^ (n - (k.val - 1)) * p.1 ^ (k.val - 1))
      else 0) = w.2 * p.1 * ∑ k : Fin (n + 1), f k * p.2 ^ (n - k.val) * p.1 ^ k.val := by
    rw [Fin.sum_univ_succ, Finset.mul_sum]
    have hzero : (if hk0 : 0 < (0 : Fin (n + 2)).val then
        (w.2 * p.1) *
          (f ⟨(0 : Fin (n + 2)).val - 1, by omega⟩ * p.2 ^ (n - ((0 : Fin (n + 2)).val - 1)) *
            p.1 ^ ((0 : Fin (n + 2)).val - 1))
      else 0) = 0 := by
      simp
    rw [hzero, zero_add]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp
  rw [hfirst, hsecond]
  ring

/-- Binary form constructed from an explicit list of vectors in `ℂ²`. -/
def binaryFormFromList : (L : List (ℂ × ℂ)) → BinaryForm L.length
  | [] => fun _ => 1
  | w :: L => mulLinearFactor w (binaryFormFromList L)

theorem eval_binary_form_from_list (L : List (ℂ × ℂ)) (p : ℂ × ℂ) :
    evalBinaryForm L.length (binaryFormFromList L) p =
      (L.map (fun w => sympPair w p)).prod := by
  induction L with
  | nil => simp [binaryFormFromList, evalBinaryForm]
  | cons w L ih =>
    simp only [binaryFormFromList, List.length_cons, List.map_cons, List.prod_cons]
    rw [eval_binary_form_mul_linear_factor, ih]

theorem binary_form_from_list_ne_zero (L : List (ℂ × ℂ)) (hL : ∀ w ∈ L, w ≠ 0) :
    binaryFormFromList L ≠ 0 := by
  have hex : ∃ z : ℂ, ∀ w ∈ L, sympPair w (1, z) ≠ 0 := by
    let badFin : Finset ℂ := (L.toFinset.image fun w => w.2 / w.1)
    obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset badFin
    refine ⟨z, fun w hw hzero => ?_⟩
    have hw0 := hL w hw
    by_cases hw1 : w.1 = 0
    · have hw2 : w.2 ≠ 0 := fun h => hw0 (Prod.ext hw1 h)
      simp [sympPair, hw1] at hzero
      exact hw2 hzero
    · apply hz
      refine Finset.mem_image.mpr ⟨w, List.mem_toFinset.mpr hw, ?_⟩
      have hdiv : w.1 * z - w.2 = 0 := by simpa [sympPair] using hzero
      have hdiv' : w.1 * z = w.2 := sub_eq_zero.mp hdiv
      exact (eq_div_of_mul_eq hw1 (by rw [mul_comm]; exact hdiv')).symm
  obtain ⟨z, hz⟩ := hex
  intro hzero
  have hev := congrArg (fun f => evalBinaryForm L.length f (1, z)) hzero
  rw [eval_binary_form_from_list] at hev
  have hzero_eval : evalBinaryForm L.length (0 : BinaryForm L.length) (1, z) = 0 := by
    simp [evalBinaryForm]
  rw [hzero_eval] at hev
  rw [List.prod_eq_zero_iff] at hev
  rw [List.mem_map] at hev
  obtain ⟨w, hw, hcw⟩ := hev
  exact hz w hw hcw

private theorem cast_binaryForm_eval {m n : ℕ} (h : m = n) (f : BinaryForm m) (p : ℂ × ℂ) :
    evalBinaryForm n (cast (congrArg BinaryForm h) f) p = evalBinaryForm m f p := by
  subst h
  rfl

private theorem cast_nonzeroForm_eval {m n : ℕ} (h : m = n) (f : NonzeroBinaryForm m) (p : ℂ × ℂ) :
    evalBinaryForm n (cast (congrArg NonzeroBinaryForm h) f).1 p = evalBinaryForm m f.1 p := by
  subst h
  rfl

/-- `NonzeroBinaryForm` obtained from a list of nonzero vectors in `ℂ²`. -/
def nonzeroFormFromList (L : List NonzeroPair) : NonzeroBinaryForm L.length :=
  ⟨cast (congrArg BinaryForm (List.length_map Subtype.val)) (binaryFormFromList (L.map Subtype.val)),
    by
      intro h0
      have heq : binaryFormFromList (L.map Subtype.val) = 0 := by
        apply eval_binary_form_inj
        intro p
        rw [← cast_binaryForm_eval (List.length_map Subtype.val) _ p, h0]
        simp [evalBinaryForm]
      exact binary_form_from_list_ne_zero (L.map Subtype.val) (by
        intro w hw
        rw [List.mem_map] at hw
        rcases hw with ⟨u, _, rfl⟩
        exact u.2) heq⟩

private theorem eval_nonzeroFormFromList (L : List NonzeroPair) (p : ℂ × ℂ) :
    evalBinaryForm L.length (nonzeroFormFromList L).1 p =
      ((L.map Subtype.val).map (fun w => sympPair w p)).prod := by
  dsimp only [nonzeroFormFromList]
  rw [cast_binaryForm_eval (List.length_map Subtype.val) _ p]
  exact eval_binary_form_from_list (L.map Subtype.val) p

/-- Unordered root constellations of degree `n` on `ℂP¹`. -/
abbrev RootMultiset (n : ℕ) : Type := { R : Multiset CP1 // Multiset.card R = n }

instance (n : ℕ) : Inhabited (RootMultiset n) :=
  ⟨⟨Multiset.replicate n cp1North, Multiset.card_replicate n cp1North⟩⟩

private theorem list_map_mk_out (L : List CP1) :
    (L.map Quotient.out).map (Quotient.mk projPairSetoid) = L := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    simp only [List.map_cons, Quotient.out_eq, ih]

private theorem projForm_perm_equiv (L₁ L₂ : List NonzeroPair)
    (hperm : (L₁.map (Quotient.mk projPairSetoid)).Perm (L₂.map (Quotient.mk projPairSetoid))) :
    projFormRel L₁.length (nonzeroFormFromList L₁)
      (cast (congrArg NonzeroBinaryForm
          (by simpa using hperm.length_eq.symm : L₂.length = L₁.length))
        (nonzeroFormFromList L₂)) := by
  induction L₁ generalizing L₂ with
  | nil =>
    cases L₂ with
    | nil => exact ⟨1, by simp⟩
    | cons _ _ => simp at hperm
  | cons a L₁ ih =>
    have ha_mem : Quotient.mk projPairSetoid a ∈ L₂.map (Quotient.mk projPairSetoid) :=
      hperm.mem_iff.mp (List.mem_cons_self ..)
    rw [List.mem_map] at ha_mem
    obtain ⟨b, hb_mem, hba⟩ := ha_mem
    obtain ⟨c_ab, hcab⟩ : projPairRel a b := Quotient.exact hba.symm
    obtain ⟨L₂', hperm_L₂⟩ : ∃ L₂', L₂.Perm (b :: L₂') := ⟨L₂.erase b, List.perm_cons_erase hb_mem⟩
    have hperm_map : (L₁.map (Quotient.mk projPairSetoid)).Perm
        (L₂'.map (Quotient.mk projPairSetoid)) := by
      have hperm' := hperm.trans (hperm_L₂.map _)
      rw [List.map_cons, List.map_cons, hba] at hperm'
      exact hperm'.cons_inv
    have hlen' : L₂'.length = L₁.length := by simpa using hperm_map.length_eq.symm
    obtain ⟨c_tail, hc_tail⟩ := ih L₂' hperm_map
    refine ⟨c_ab * c_tail, ?_⟩
    have hlen_full : L₂.length = (a :: L₁).length := by simpa using hperm.length_eq.symm
    apply eval_binary_form_inj
    intro p
    have hlhs : evalBinaryForm (a :: L₁).length (nonzeroFormFromList (a :: L₁)).1 p =
        sympPair a.1 p * evalBinaryForm L₁.length (nonzeroFormFromList L₁).1 p := by
      rw [eval_nonzeroFormFromList, List.map_cons, List.map_cons, List.prod_cons,
        eval_nonzeroFormFromList]
    have htail_eval : evalBinaryForm L₁.length (nonzeroFormFromList L₁).1 p =
        c_tail.1 * evalBinaryForm L₂'.length (nonzeroFormFromList L₂').1 p := by
      have hc := congrArg (fun f : BinaryForm L₁.length => evalBinaryForm L₁.length f p) hc_tail
      have hsmul : ∀ (f : BinaryForm L₁.length),
          evalBinaryForm L₁.length (c_tail.1 • f) p = c_tail.1 * evalBinaryForm L₁.length f p := by
        intro f
        simp [evalBinaryForm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hc, hsmul, cast_nonzeroForm_eval hlen']
    have hperm_eval : evalBinaryForm L₂.length (nonzeroFormFromList L₂).1 p =
        evalBinaryForm (b :: L₂').length (nonzeroFormFromList (b :: L₂')).1 p := by
      rw [eval_nonzeroFormFromList, eval_nonzeroFormFromList]
      exact ((hperm_L₂.map Subtype.val).map (fun w => sympPair w p)).prod_eq
    have hcast_rhs : evalBinaryForm (a :: L₁).length
        ((c_ab * c_tail).1 •
          (cast (congrArg NonzeroBinaryForm hlen_full) (nonzeroFormFromList L₂)).1) p =
        (c_ab.1 * c_tail.1) * evalBinaryForm L₂.length (nonzeroFormFromList L₂).1 p := by
      have hsmul : ∀ (f : BinaryForm (a :: L₁).length),
          evalBinaryForm (a :: L₁).length ((c_ab.1 * c_tail.1) • f) p =
            (c_ab.1 * c_tail.1) * evalBinaryForm (a :: L₁).length f p := by
        intro f
        simp [evalBinaryForm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [Units.val_mul, hsmul, cast_nonzeroForm_eval hlen_full]
    rw [hlhs, htail_eval, hcast_rhs, hperm_eval]
    have hb_eval : evalBinaryForm (b :: L₂').length (nonzeroFormFromList (b :: L₂')).1 p =
        sympPair b.1 p * evalBinaryForm L₂'.length (nonzeroFormFromList L₂').1 p := by
      rw [eval_nonzeroFormFromList, List.map_cons, List.map_cons, List.prod_cons,
        eval_nonzeroFormFromList]
    rw [hb_eval, hcab, symp_pair_smul_left]
    ring

/-- Projective binary form associated to an unordered multiset of `n` points on `ℂP¹`. -/
def projFormOfRootMultiset {n : ℕ} (R : RootMultiset n) : ProjBinaryForm n :=
  Quotient.liftOn R.1
    (fun L =>
      if hL : (L.map Quotient.out).length = n then
        Quotient.mk (projFormSetoid n)
          (cast (congrArg NonzeroBinaryForm hL) (nonzeroFormFromList (L.map Quotient.out)))
      else default)
    (by
      intro L₁ L₂ hperm
      have hperm_raw : L₁.Perm L₂ := hperm
      have hlen_eq : (L₁.map Quotient.out).length = (L₂.map Quotient.out).length := by
        simpa using hperm_raw.length_eq
      by_cases hL1 : (L₁.map Quotient.out).length = n
      · have hL2 : (L₂.map Quotient.out).length = n := hlen_eq.symm.trans hL1
        simp only [hL1, hL2, ↓reduceDIte]
        have hmap : ((L₁.map Quotient.out).map (Quotient.mk projPairSetoid)).Perm
            ((L₂.map Quotient.out).map (Quotient.mk projPairSetoid)) := by
          rw [list_map_mk_out L₁, list_map_mk_out L₂]
          exact hperm_raw
        have hrel := projForm_perm_equiv (L₁.map Quotient.out) (L₂.map Quotient.out) hmap
        apply Quotient.sound
        rcases hrel with ⟨c, hc⟩
        refine ⟨c, ?_⟩
        apply eval_binary_form_inj
        intro p
        rw [cast_nonzeroForm_eval hL1]
        have hsmul : ∀ (m : ℕ) (a : ℂ) (f : BinaryForm m),
            evalBinaryForm m (a • f) p = a * evalBinaryForm m f p := by
          intro m a f
          simp [evalBinaryForm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [hsmul n c.1 _, cast_nonzeroForm_eval hL2]
        have hc_eval := congrArg (fun f : BinaryForm (L₁.map Quotient.out).length =>
          evalBinaryForm (L₁.map Quotient.out).length f p) hc
        rw [hsmul _ c.1 _, cast_nonzeroForm_eval (by simpa using hmap.length_eq.symm)] at hc_eval
        exact hc_eval
      · have hL2 : ¬ (L₂.map Quotient.out).length = n := by
          rw [← hlen_eq]; exact hL1
        simp only [hL1, hL2, ↓reduceDIte])

theorem proj_form_of_root_multiset_of_list {n : ℕ} (L : List NonzeroPair) (hlen : L.length = n) :
    projFormOfRootMultiset
        ⟨Multiset.ofList (L.map (Quotient.mk projPairSetoid)), by simpa using hlen⟩ =
      Quotient.mk (projFormSetoid n) (cast (congrArg NonzeroBinaryForm hlen) (nonzeroFormFromList L)) := by
  let L' := (L.map (Quotient.mk projPairSetoid)).map Quotient.out
  have hlen' : L'.length = n := by simpa [L'] using hlen
  change (if hL : L'.length = n then _ else default) = _
  simp only [hlen', ↓reduceDIte]
  apply Quotient.sound
  have hmap : (L'.map (Quotient.mk projPairSetoid)).Perm (L.map (Quotient.mk projPairSetoid)) := by
    have h1 : L'.map (Quotient.mk projPairSetoid) = L.map (Quotient.mk projPairSetoid) := by
      dsimp only [L']
      exact list_map_mk_out (L.map (Quotient.mk projPairSetoid))
    rw [h1]
  have hrel := projForm_perm_equiv L' L hmap
  rcases hrel with ⟨c, hc⟩
  refine ⟨c, ?_⟩
  apply eval_binary_form_inj
  intro p
  rw [cast_nonzeroForm_eval hlen']
  have hsmul : ∀ (m : ℕ) (a : ℂ) (f : BinaryForm m),
      evalBinaryForm m (a • f) p = a * evalBinaryForm m f p := by
    intro m a f
    simp [evalBinaryForm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hsmul n c.1 _, cast_nonzeroForm_eval hlen]
  have hc_eval := congrArg (fun f : BinaryForm L'.length => evalBinaryForm L'.length f p) hc
  rw [hsmul _ c.1 _, cast_nonzeroForm_eval (hlen.trans hlen'.symm)] at hc_eval
  exact hc_eval

/-- `SL(2, ℂ)` action on `BinaryForm n`: `(g • F)(p) = F(g⁻¹ p)`. -/
def sl2ActForm (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) {n : ℕ} (f : BinaryForm n) :
    BinaryForm n :=
  ∑ k : Fin (n + 1),
    f k •
      cast (congrArg BinaryForm (by
          have hk := Nat.le_of_lt_succ k.isLt
          simp only [List.length_append, List.length_replicate]
          omega))
        (binaryFormFromList (List.replicate (n - k.val) (g.1 0 0, g.1 1 0) ++
          List.replicate k.val (-g.1 0 1, -g.1 1 1)))

private theorem evalBinaryForm_smul (n : ℕ) (c : ℂ) (f : BinaryForm n) (p : ℂ × ℂ) :
    evalBinaryForm n (c • f) p = c * evalBinaryForm n f p := by
  simp only [evalBinaryForm, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem sympPair_sl2_alg (a b c d w1 w2 p1 p2 : ℂ) :
    w1 * (-c * p1 + a * p2) - w2 * (d * p1 - b * p2) =
      (a * w1 + b * w2) * p2 - (c * w1 + d * w2) * p1 := by
  ring

theorem eval_binary_form_sl2_act_form (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) {n : ℕ}
    (f : BinaryForm n) (p : ℂ × ℂ) :
    evalBinaryForm n (sl2ActForm g f) p = evalBinaryForm n f (sl2ActVec g⁻¹ p) := by
  have hinv_mat : (g⁻¹).1 0 0 = g.1 1 1 ∧ (g⁻¹).1 0 1 = -g.1 0 1 ∧
      (g⁻¹).1 1 0 = -g.1 1 0 ∧ (g⁻¹).1 1 1 = g.1 0 0 := by
    have hmul : g.1 * (g⁻¹).1 = 1 := by
      have hm : g.1 * (g⁻¹).1 = (g * g⁻¹).1 := rfl
      rw [hm, mul_inv_cancel]
      rfl
    have hdet : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
      rw [← Matrix.det_fin_two]
      exact g.2
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) hmul
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) hmul
    have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 0) hmul
    have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 1) hmul
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)] at h00 h01 h10 h11
    refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination g.1 1 1 * h00 - g.1 0 1 * h10 - (g⁻¹).1 0 0 * hdet
    · linear_combination g.1 1 1 * h01 - g.1 0 1 * h11 - (g⁻¹).1 0 1 * hdet
    · linear_combination -g.1 1 0 * h00 + g.1 0 0 * h10 - (g⁻¹).1 1 0 * hdet
    · linear_combination -g.1 1 0 * h01 + g.1 0 0 * h11 - (g⁻¹).1 1 1 * hdet
  have hp1 : sympPair (-g.1 0 1, -g.1 1 1) p = (sl2ActVec g⁻¹ p).1 := by
    simp [sympPair, sl2ActVec, hinv_mat.1, hinv_mat.2.1]
    ring
  have hp2 : sympPair (g.1 0 0, g.1 1 0) p = (sl2ActVec g⁻¹ p).2 := by
    simp [sympPair, sl2ActVec, hinv_mat.2.2.1, hinv_mat.2.2.2]
    ring
  unfold sl2ActForm
  have hlin : ∀ (s : Finset (Fin (n + 1))) (F : Fin (n + 1) → BinaryForm n),
      evalBinaryForm n (∑ k ∈ s, F k) p = ∑ k ∈ s, evalBinaryForm n (F k) p := by
    intro s F
    induction s using Finset.induction_on with
    | empty => simp [evalBinaryForm]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have hadd : ∀ f₁ f₂ : BinaryForm n,
          evalBinaryForm n (f₁ + f₂) p = evalBinaryForm n f₁ p + evalBinaryForm n f₂ p := by
        intro f₁ f₂
        simp [evalBinaryForm, add_mul, Finset.sum_add_distrib]
      rw [hadd, ih]
  rw [hlin]
  unfold evalBinaryForm
  refine Finset.sum_congr rfl fun k _ => ?_
  change evalBinaryForm n (f k • _) p =
    f k * (sl2ActVec g⁻¹ p).2 ^ (n - k.val) * (sl2ActVec g⁻¹ p).1 ^ k.val
  rw [evalBinaryForm_smul]
  have hlen : (List.replicate (n - k.val) (g.1 0 0, g.1 1 0) ++
      List.replicate k.val (-g.1 0 1, -g.1 1 1)).length = n := by
    have hk := Nat.le_of_lt_succ k.isLt
    simp; omega
  rw [cast_binaryForm_eval hlen, eval_binary_form_from_list, List.map_append, List.prod_append,
    List.map_replicate, List.map_replicate, List.prod_replicate, List.prod_replicate, hp2, hp1,
    mul_assoc]

theorem sl2_act_form_one {n : ℕ} (f : BinaryForm n) : sl2ActForm 1 f = f := by
  apply eval_binary_form_inj
  intro p
  rw [eval_binary_form_sl2_act_form, inv_one, sl2_act_vec_one]

theorem sl2_act_form_mul (g₁ g₂ : Matrix.SpecialLinearGroup (Fin 2) ℂ) {n : ℕ} (f : BinaryForm n) :
    sl2ActForm (g₁ * g₂) f = sl2ActForm g₁ (sl2ActForm g₂ f) := by
  apply eval_binary_form_inj
  intro p
  rw [eval_binary_form_sl2_act_form, eval_binary_form_sl2_act_form, eval_binary_form_sl2_act_form,
    mul_inv_rev, sl2_act_vec_mul]

theorem sl2_act_form_smul (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) {n : ℕ} (c : ℂ)
    (f : BinaryForm n) :
    sl2ActForm g (c • f) = c • sl2ActForm g f := by
  apply eval_binary_form_inj
  intro p
  rw [eval_binary_form_sl2_act_form, evalBinaryForm_smul, evalBinaryForm_smul,
    eval_binary_form_sl2_act_form]

theorem sl2_act_form_ne_zero (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) {n : ℕ}
    {f : BinaryForm n} (hf : f ≠ 0) : sl2ActForm g f ≠ 0 := by
  intro h
  apply hf
  calc
    f = sl2ActForm 1 f := (sl2_act_form_one f).symm
    _ = sl2ActForm (g⁻¹ * g) f := by rw [inv_mul_cancel]
    _ = sl2ActForm g⁻¹ (sl2ActForm g f) := sl2_act_form_mul g⁻¹ g f
    _ = sl2ActForm g⁻¹ 0 := by rw [h]
    _ = 0 := by
      apply eval_binary_form_inj
      intro p
      rw [eval_binary_form_sl2_act_form]
      simp [evalBinaryForm]

/-- Induced `SL(2, ℂ)` action on `ProjBinaryForm n`. -/
def sl2ActProjForm (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) {n : ℕ} :
    ProjBinaryForm n → ProjBinaryForm n :=
  Quotient.map (fun f => ⟨sl2ActForm g f.1, sl2_act_form_ne_zero g f.2⟩) (by
    rintro f₁ f₂ ⟨c, hc⟩
    refine ⟨c, ?_⟩
    change sl2ActForm g f₁.1 = c.1 • sl2ActForm g f₂.1
    rw [hc, sl2_act_form_smul])

instance (n : ℕ) : MulAction (Matrix.SpecialLinearGroup (Fin 2) ℂ) (ProjBinaryForm n) where
  smul := fun g P => sl2ActProjForm g P
  one_smul P := by
    induction P using Quotient.inductionOn with
    | h f =>
      apply Quotient.sound
      exact ⟨1, by simp [sl2_act_form_one]⟩
  mul_smul g₁ g₂ P := by
    induction P using Quotient.inductionOn with
    | h f =>
      apply Quotient.sound
      exact ⟨1, by simp [sl2_act_form_mul]⟩

theorem symp_pair_sl2_act_vec_inv (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) (w p : ℂ × ℂ) :
    sympPair w (sl2ActVec g⁻¹ p) = sympPair (sl2ActVec g w) p := by
  have hmul : g.1 * (g⁻¹).1 = 1 := by
    have hm : g.1 * (g⁻¹).1 = (g * g⁻¹).1 := rfl
    rw [hm, mul_inv_cancel]
    rfl
  have hdet : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
    rw [← Matrix.det_fin_two]
    exact g.2
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) hmul
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) hmul
  have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 0) hmul
  have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 1) hmul
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq,
    Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)] at h00 h01 h10 h11
  have hg00 : (g⁻¹).1 0 0 = g.1 1 1 := by
    linear_combination g.1 1 1 * h00 - g.1 0 1 * h10 - (g⁻¹).1 0 0 * hdet
  have hg01 : (g⁻¹).1 0 1 = -g.1 0 1 := by
    linear_combination g.1 1 1 * h01 - g.1 0 1 * h11 - (g⁻¹).1 0 1 * hdet
  have hg10 : (g⁻¹).1 1 0 = -g.1 1 0 := by
    linear_combination -g.1 1 0 * h00 + g.1 0 0 * h10 - (g⁻¹).1 1 0 * hdet
  have hg11 : (g⁻¹).1 1 1 = g.1 0 0 := by
    linear_combination -g.1 1 0 * h01 + g.1 0 0 * h11 - (g⁻¹).1 1 1 * hdet
  simp only [sympPair, sl2ActVec, hg00, hg01, hg10, hg11]
  simpa [sub_eq_add_neg] using
    sympPair_sl2_alg (g.1 0 0) (g.1 0 1) (g.1 1 0) (g.1 1 1) w.1 w.2 p.1 p.2

/-- `SL(2, ℂ)`-equivariance of unordered `ℂP¹` root factorization into `ℙ(Symⁿ ℂ²)`. -/
theorem sl2_equivariant_root_factorization (g : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    {n : ℕ} (R : RootMultiset n) :
    g • projFormOfRootMultiset R =
      projFormOfRootMultiset ⟨R.1.map (fun x => g • x), by simpa using R.2⟩ := by
  rcases R with ⟨R, hR⟩
  induction R using Quotient.inductionOn with
  | h L =>
    let L' := L.map Quotient.out
    have hlen' : L'.length = n := by simpa [L'] using hR
    have hR_eq : (⟨Quotient.mk (List.isSetoid CP1) L, hR⟩ : RootMultiset n) =
        ⟨Multiset.ofList (L'.map (Quotient.mk projPairSetoid)), by simpa using hlen'⟩ := by
      apply Subtype.ext
      change Multiset.ofList L = Multiset.ofList (L'.map (Quotient.mk projPairSetoid))
      congr 1
      exact (list_map_mk_out L).symm
    have hmap_eq : (⟨Multiset.map (fun x => g • x) (Quotient.mk (List.isSetoid CP1) L),
        by simpa using hR⟩ : RootMultiset n) =
        ⟨Multiset.ofList ((L'.map (sl2ActNonzero g)).map (Quotient.mk projPairSetoid)),
          by simpa using hlen'⟩ := by
      apply Subtype.ext
      change Multiset.ofList (L.map (fun x => g • x)) =
        Multiset.ofList ((L'.map (sl2ActNonzero g)).map (Quotient.mk projPairSetoid))
      congr 1
      simp only [L', List.map_map, Function.comp_def]
      symm
      refine List.map_congr_left fun x _ => ?_
      change Quotient.mk projPairSetoid (sl2ActNonzero g x.out) = g • x
      have hsub : g • x = sl2ActCP1 g (Quotient.mk projPairSetoid x.out) := by
        rw [Quotient.out_eq]
        rfl
      rw [hsub]
      rfl
    nth_rw 1 [hR_eq]
    rw [hmap_eq, proj_form_of_root_multiset_of_list L' hlen',
      proj_form_of_root_multiset_of_list (L'.map (sl2ActNonzero g)) (by simpa using hlen')]
    apply Quotient.sound
    refine ⟨1, ?_⟩
    rw [Units.val_one, one_smul]
    change sl2ActForm g (cast (congrArg NonzeroBinaryForm hlen') (nonzeroFormFromList L')).1 =
      (cast (congrArg NonzeroBinaryForm (by simpa using hlen'))
        (nonzeroFormFromList (L'.map (sl2ActNonzero g)))).1
    apply eval_binary_form_inj
    intro p
    rw [eval_binary_form_sl2_act_form, cast_nonzeroForm_eval hlen',
      cast_nonzeroForm_eval (by simpa using hlen'),
      eval_nonzeroFormFromList, eval_nonzeroFormFromList]
    congr 1
    simp only [List.map_map, Function.comp_def]
    refine List.map_congr_left fun x _ => ?_
    exact symp_pair_sl2_act_vec_inv g x.1 p

/-- Linear isomorphism converting orthonormal symmetric-tensor coordinates `Fin (n + 1) → ℂ`
to monomial `BinaryForm n` coefficients via `(-1)^k √C(n, k)`. -/
def symTensorToBinaryForm (n : ℕ) : (Fin (n + 1) → ℂ) ≃ₗ[ℂ] BinaryForm n where
  toFun ψ k := (-1 : ℂ) ^ k.val * (Real.sqrt (Nat.choose n k.val) : ℂ) * ψ k
  invFun f k := f k / ((-1 : ℂ) ^ k.val * (Real.sqrt (Nat.choose n k.val) : ℂ))
  map_add' ψ₁ ψ₂ := by ext k; simp [mul_add]
  map_smul' c ψ := by ext k; simp; ring
  left_inv ψ := by
    ext k
    have hpos : 0 < Nat.choose n k.val := Nat.choose_pos (Nat.le_of_lt_succ k.isLt)
    have hsq : (Real.sqrt (Nat.choose n k.val) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hpos)).ne'
    have hden : (-1 : ℂ) ^ k.val * (Real.sqrt (Nat.choose n k.val) : ℂ) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by norm_num)) hsq
    exact mul_div_cancel_left₀ _ hden
  right_inv f := by
    ext k
    have hpos : 0 < Nat.choose n k.val := Nat.choose_pos (Nat.le_of_lt_succ k.isLt)
    have hsq : (Real.sqrt (Nat.choose n k.val) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hpos)).ne'
    have hden : (-1 : ℂ) ^ k.val * (Real.sqrt (Nat.choose n k.val) : ℂ) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by norm_num)) hsq
    exact mul_div_cancel₀ _ hden

theorem eval_binary_form_sym_tensor_affine (n : ℕ) (ψ : Fin (n + 1) → ℂ) (z : ℂ) :
    evalBinaryForm n (symTensorToBinaryForm n ψ) (1, z) =
      InfoGeometry.Canonical.MajoranaSpinCoherentVietaBridge.majoranaPoly n ψ z := by
  unfold evalBinaryForm symTensorToBinaryForm
    InfoGeometry.Canonical.MajoranaSpinCoherentVietaBridge.majoranaPoly
  refine Finset.sum_congr rfl fun k _ => ?_
  simp

/-- Projective class of a nonzero vector `ψ : Fin (n + 1) → ℂ` in `ℙ(Symⁿ ℂ²)`. -/
def projFormOfSymTensor {n : ℕ} (ψ : Fin (n + 1) → ℂ) (hψ : ψ ≠ 0) : ProjBinaryForm n :=
  Quotient.mk (projFormSetoid n)
    ⟨symTensorToBinaryForm n ψ, fun h => hψ ((symTensorToBinaryForm n).map_eq_zero_iff.mp h)⟩

/-- Bridge from affine Vieta root tuples to homogeneous `CP1` multiset factorization,
reusing `majoranaPoly_vietaKet`. -/
theorem proj_form_of_root_multiset_affine_vieta (n : ℕ) (r : Fin n → ℂ) :
    projFormOfRootMultiset
        ⟨Multiset.ofList (List.ofFn (fun i => cp1Affine (r i))), by simp⟩ =
      projFormOfSymTensor
        (InfoGeometry.Canonical.MajoranaSpinCoherentVietaBridge.vietaKet n r)
        (by
          intro h0
          have hk0 := congrFun h0 0
          simp [InfoGeometry.Canonical.MajoranaSpinCoherentVietaBridge.vietaKet] at hk0) := by
  let L : List NonzeroPair := List.ofFn fun i => ⟨(1, r i), by simp⟩
  have hlen : L.length = n := by simp [L]
  have hms : Multiset.ofList (List.ofFn (fun i => cp1Affine (r i))) =
      Multiset.ofList (L.map (Quotient.mk projPairSetoid)) := by
    congr 1
    simp [L, List.map_ofFn, Function.comp_def, cp1Affine]
  have hsub : (⟨Multiset.ofList (List.ofFn (fun i => cp1Affine (r i))), by simp⟩ : RootMultiset n) =
      ⟨Multiset.ofList (L.map (Quotient.mk projPairSetoid)), by simpa using hlen⟩ :=
    Subtype.ext hms
  rw [hsub, proj_form_of_root_multiset_of_list L hlen]
  apply Quotient.sound
  refine ⟨1, ?_⟩
  rw [Units.val_one, one_smul]
  apply eval_binary_form_inj
  intro p
  rw [cast_nonzeroForm_eval hlen]
  have hev_L : evalBinaryForm L.length (nonzeroFormFromList L).1 p =
      ∏ i : Fin n, (p.2 - r i * p.1) := by
    rw [eval_nonzeroFormFromList, List.map_map]
    simp only [L, List.map_ofFn, Function.comp_def, sympPair, one_mul]
    rw [List.prod_ofFn]
  have hev_V : evalBinaryForm n
      (symTensorToBinaryForm n (InfoGeometry.Canonical.MajoranaSpinCoherentVietaBridge.vietaKet n r)) p =
      ∏ i : Fin n, (p.2 - r i * p.1) := by
    by_cases hp1 : p.1 = 0
    · change ∑ k : Fin (n + 1),
          (-1 : ℂ) ^ k.val * (Real.sqrt (Nat.choose n k.val) : ℂ) *
            InfoGeometry.Canonical.MajoranaSpinCoherentVietaBridge.vietaKet n r k *
            p.2 ^ (n - k.val) * p.1 ^ k.val = _
      simp only [hp1, zero_pow_eq, mul_zero]
      have h0 : (∑ k : Fin (n + 1),
          (if k.val = 0 then (-1 : ℂ) ^ k.val * (Real.sqrt (Nat.choose n k.val) : ℂ) *
              InfoGeometry.Canonical.MajoranaSpinCoherentVietaBridge.vietaKet n r k *
              p.2 ^ (n - k.val) else 0)) =
          p.2 ^ n := by
        rw [Finset.sum_eq_single 0]
        · have helem0 : InfoGeometry.Canonical.MajoranaSpinCoherentVietaBridge.elemSym n 0 r = 1 :=
            InfoGeometry.Canonical.MajoranaSpinCoherentVietaBridge.elemSym_zero n r
          simp [InfoGeometry.Canonical.MajoranaSpinCoherentVietaBridge.vietaKet, helem0]
        · intro k _ hk0
          have hkval : k.val ≠ 0 := fun h => hk0 (Fin.ext h)
          simp [hkval]
        · intro hk0; exact (hk0 (Finset.mem_univ 0)).elim
      have hsum_eq : (∑ k : Fin (n + 1),
          (-1 : ℂ) ^ k.val * (Real.sqrt (Nat.choose n k.val) : ℂ) *
            InfoGeometry.Canonical.MajoranaSpinCoherentVietaBridge.vietaKet n r k *
            p.2 ^ (n - k.val) * (if k.val = 0 then (1 : ℂ) else 0)) =
          ∑ k : Fin (n + 1),
            (if k.val = 0 then (-1 : ℂ) ^ k.val * (Real.sqrt (Nat.choose n k.val) : ℂ) *
              InfoGeometry.Canonical.MajoranaSpinCoherentVietaBridge.vietaKet n r k *
              p.2 ^ (n - k.val) else 0) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        split_ifs <;> ring
      rw [hsum_eq, h0]
      simp [Finset.prod_const]
    · let q : ℂ × ℂ := (1, p.2 / p.1)
      have hp_scaled : p = (p.1 * q.1, p.1 * q.2) := by
        ext
        · simp [q]
        · exact (mul_div_cancel₀ p.2 hp1).symm
      nth_rw 1 [hp_scaled]
      rw [eval_binary_form_homog]
      change p.1 ^ n * evalBinaryForm n
          (symTensorToBinaryForm n (InfoGeometry.Canonical.MajoranaSpinCoherentVietaBridge.vietaKet n r))
          (1, p.2 / p.1) = _
      rw [eval_binary_form_sym_tensor_affine,
        InfoGeometry.Canonical.MajoranaSpinCoherentVietaBridge.majoranaPoly_vietaKet]
      calc
        p.1 ^ n * ∏ i : Fin n, (p.2 / p.1 - r i) =
            (∏ _i : Fin n, p.1) * ∏ i : Fin n, (p.2 / p.1 - r i) := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ = ∏ i : Fin n, (p.1 * (p.2 / p.1 - r i)) := by rw [Finset.prod_mul_distrib]
        _ = ∏ i : Fin n, (p.2 - r i * p.1) := by
              refine Finset.prod_congr rfl fun i _ => ?_
              rw [mul_sub, mul_div_cancel₀ p.2 hp1]
              ring
  rw [hev_L, hev_V]

/-! ## 3. Product vs. Fubini–Study `SU(2)` Moment Maps and Bidirectional Separation -/

/-- Unnormalized Hopf map `ℂ² → ℝ³` given by `(2 Re(ᾱ β), 2 Im(ᾱ β), |α|² - |β|²)`. -/
def hopfVec (w : ℂ × ℂ) : ℝ × ℝ × ℝ :=
  (2 * (star w.1 * w.2).re, 2 * (star w.1 * w.2).im,
    Complex.normSq w.1 - Complex.normSq w.2)

theorem hopf_vec_eq_owner (w : ℂ × ℂ) :
    hopfVec w = InfoGeometry.Canonical.MajoranaSpinCoherentVietaBridge.blochVec w.1 w.2 :=
  rfl

theorem hopf_vec_scale (c : ℂ) (w : ℂ × ℂ) :
    hopfVec (c * w.1, c * w.2) =
      (Complex.normSq c * (hopfVec w).1, Complex.normSq c * (hopfVec w).2.1,
        Complex.normSq c * (hopfVec w).2.2) := by
  have hmul : star (c * w.1) * (c * w.2) =
      ((Complex.normSq c : ℝ) : ℂ) * (star w.1 * w.2) := by
    calc
      star (c * w.1) * (c * w.2) = (star w.1 * star c) * (c * w.2) := by rw [star_mul]
      _ = (c * star c) * (star w.1 * w.2) := by ring
      _ = ((Complex.normSq c : ℝ) : ℂ) * (star w.1 * w.2) := by
        rw [Complex.star_def, Complex.mul_conj]
  unfold hopfVec
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · dsimp only
    rw [hmul, Complex.re_ofReal_mul]
    ring
  · dsimp only
    rw [hmul, Complex.im_ofReal_mul]
    ring
  · dsimp only
    rw [Complex.normSq_mul, Complex.normSq_mul]
    ring

private theorem nonzeroPair_normSq_pos (w : NonzeroPair) :
    0 < Complex.normSq w.1.1 + Complex.normSq w.1.2 := by
  have h1 := Complex.normSq_nonneg w.1.1
  have h2 := Complex.normSq_nonneg w.1.2
  by_contra hle
  have hle' : Complex.normSq w.1.1 + Complex.normSq w.1.2 ≤ 0 := not_lt.mp hle
  have hz1 : Complex.normSq w.1.1 = 0 := by linarith
  have hz2 : Complex.normSq w.1.2 = 0 := by linarith
  exact w.2 (Prod.ext (Complex.normSq_eq_zero.mp hz1) (Complex.normSq_eq_zero.mp hz2))

/-- Normalized Hopf projection `ℂP¹ → S² ⊂ ℝ³`. -/
def hopfSphere : CP1 → ℝ × ℝ × ℝ :=
  Quotient.lift
    (fun w =>
      let denom := Complex.normSq w.1.1 + Complex.normSq w.1.2
      let v := hopfVec w.1
      (v.1 / denom, v.2.1 / denom, v.2.2 / denom))
    (by
      rintro w₁ w₂ ⟨c, hc⟩
      have hc0 : Complex.normSq c.1 ≠ 0 := (Complex.normSq_pos.mpr c.ne_zero).ne'
      have hd2 : Complex.normSq w₂.1.1 + Complex.normSq w₂.1.2 ≠ 0 :=
        (nonzeroPair_normSq_pos w₂).ne'
      have hv := hopf_vec_scale c.1 w₂.1
      rw [← hc] at hv
      have hv1 : (hopfVec w₁.1).1 = Complex.normSq c.1 * (hopfVec w₂.1).1 := congrArg Prod.fst hv
      have hv21 : (hopfVec w₁.1).2.1 = Complex.normSq c.1 * (hopfVec w₂.1).2.1 :=
        congrArg (fun q => q.2.1) hv
      have hv22 : (hopfVec w₁.1).2.2 = Complex.normSq c.1 * (hopfVec w₂.1).2.2 :=
        congrArg (fun q => q.2.2) hv
      have hden : Complex.normSq w₁.1.1 + Complex.normSq w₁.1.2 =
          Complex.normSq c.1 * (Complex.normSq w₂.1.1 + Complex.normSq w₂.1.2) := by
        have hfst : w₁.1.1 = c.1 * w₂.1.1 := congrArg Prod.fst hc
        have hsnd : w₁.1.2 = c.1 * w₂.1.2 := congrArg Prod.snd hc
        rw [hfst, hsnd, Complex.normSq_mul, Complex.normSq_mul]
        ring
      dsimp only
      rw [hden, hv1, hv21, hv22]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
        field_simp [hc0, hd2])

theorem hopf_sphere_unit (p : CP1) :
    (hopfSphere p).1 ^ 2 + (hopfSphere p).2.1 ^ 2 + (hopfSphere p).2.2 ^ 2 = 1 := by
  induction p using Quotient.inductionOn with
  | h w =>
    have hd_pos : 0 < Complex.normSq w.1.1 + Complex.normSq w.1.2 :=
      nonzeroPair_normSq_pos w
    let r : ℝ := Real.sqrt (Complex.normSq w.1.1 + Complex.normSq w.1.2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hd_pos
    have hr_ne : r ≠ 0 := hr_pos.ne'
    have hnorm : Complex.normSq (w.1.1 / (r : ℂ)) + Complex.normSq (w.1.2 / (r : ℂ)) = 1 := by
      rw [Complex.normSq_div, Complex.normSq_div, Complex.normSq_ofReal]
      have hsq : r * r = Complex.normSq w.1.1 + Complex.normSq w.1.2 :=
        Real.mul_self_sqrt hd_pos.le
      field_simp [hr_ne]
      linarith
    have hunit := InfoGeometry.Canonical.MajoranaSpinCoherentVietaBridge.blochVec_unit hnorm
    have hbloch : hopfSphere (Quotient.mk projPairSetoid w) =
        InfoGeometry.Canonical.MajoranaSpinCoherentVietaBridge.blochVec
          (w.1.1 / (r : ℂ)) (w.1.2 / (r : ℂ)) := by
      have hsq : r * r = Complex.normSq w.1.1 + Complex.normSq w.1.2 :=
        Real.mul_self_sqrt hd_pos.le
      have hstar_r : star (r : ℂ) = (r : ℂ) := by
        rw [Complex.star_def, Complex.conj_ofReal]
      have hcross : star (w.1.1 / (r : ℂ)) * (w.1.2 / (r : ℂ)) =
          (star w.1.1 * w.1.2) / ((Complex.normSq w.1.1 + Complex.normSq w.1.2 : ℝ) : ℂ) := by
        rw [star_div₀, hstar_r]
        have hrr : ((r : ℂ) * (r : ℂ)) = ((Complex.normSq w.1.1 + Complex.normSq w.1.2 : ℝ) : ℂ) := by
          exact_mod_cast hsq
        calc
          (star w.1.1 / (r : ℂ)) * (w.1.2 / (r : ℂ)) =
              (star w.1.1 * w.1.2) / ((r : ℂ) * (r : ℂ)) := by ring
          _ = _ := by rw [hrr]
      have hre : (star (w.1.1 / (r : ℂ)) * (w.1.2 / (r : ℂ))).re =
          (star w.1.1 * w.1.2).re / (Complex.normSq w.1.1 + Complex.normSq w.1.2) := by
        rw [hcross, div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.re_ofReal_mul]
        ring
      have him : (star (w.1.1 / (r : ℂ)) * (w.1.2 / (r : ℂ))).im =
          (star w.1.1 * w.1.2).im / (Complex.normSq w.1.1 + Complex.normSq w.1.2) := by
        rw [hcross, div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.im_ofReal_mul]
        ring
      change ((hopfVec w.1).1 / (Complex.normSq w.1.1 + Complex.normSq w.1.2),
        (hopfVec w.1).2.1 / (Complex.normSq w.1.1 + Complex.normSq w.1.2),
        (hopfVec w.1).2.2 / (Complex.normSq w.1.1 + Complex.normSq w.1.2)) = _
      simp only [hopfVec, InfoGeometry.Canonical.MajoranaSpinCoherentVietaBridge.blochVec]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · dsimp only; rw [hre]; ring
      · dsimp only; rw [him]; ring
      · dsimp only
        rw [Complex.normSq_div, Complex.normSq_div, Complex.normSq_ofReal, hsq]
        ring
    rw [hbloch]
    exact hunit

theorem hopf_sphere_cp1_affine_eq_stereo_s2 (z : ℂ) :
    hopfSphere (cp1Affine z) =
      InfoGeometry.Canonical.MajoranaSpinCoherentVietaBridge.stereoS2 z := by
  change ((hopfVec (1, z)).1 / (Complex.normSq 1 + Complex.normSq z),
    (hopfVec (1, z)).2.1 / (Complex.normSq 1 + Complex.normSq z),
    (hopfVec (1, z)).2.2 / (Complex.normSq 1 + Complex.normSq z)) = _
  simp [hopfVec, InfoGeometry.Canonical.MajoranaSpinCoherentVietaBridge.stereoS2]

theorem hopf_sphere_cp1_south : hopfSphere cp1South = (0, 0, -1) := by
  change ((hopfVec (0, 1)).1 / (Complex.normSq 0 + Complex.normSq 1),
    (hopfVec (0, 1)).2.1 / (Complex.normSq 0 + Complex.normSq 1),
    (hopfVec (0, 1)).2.2 / (Complex.normSq 0 + Complex.normSq 1)) = _
  simp [hopfVec]

/-- Product `SU(2)` moment map on unordered `Multiset CP1` constellations:
`μ_prod(R) = ∑_{p ∈ R} hopfSphere(p) ∈ ℝ³`. -/
def prodMomentMap {n : ℕ} (R : RootMultiset n) : ℝ × ℝ × ℝ :=
  (R.1.map hopfSphere).sum

theorem prod_moment_map_of_tuple {n : ℕ} (w : Fin n → CP1) :
    prodMomentMap (⟨Multiset.ofList (List.ofFn w), by simp⟩ : RootMultiset n) =
      ∑ i : Fin n, hopfSphere (w i) := by
  unfold prodMomentMap
  change (Multiset.map hopfSphere (Multiset.ofList (List.ofFn w))).sum = _
  rw [Multiset.map_coe, Multiset.sum_coe, List.map_ofFn, List.sum_ofFn]
  rfl

/-- Diagonal `su(2)` generator `Z` on `Fin (n + 1) → ℂ` with eigenvalues `n/2 - k`. -/
def su2OpZ (n : ℕ) (ψ : Fin (n + 1) → ℂ) (k : Fin (n + 1)) : ℂ :=
  (((n : ℝ) / 2 - (k.val : ℝ) : ℝ) : ℂ) * ψ k

/-- Raising `su(2)` generator on `Fin (n + 1) → ℂ`. -/
def su2OpPlus (n : ℕ) (ψ : Fin (n + 1) → ℂ) (k : Fin (n + 1)) : ℂ :=
  if hk : k.val + 1 < n + 1 then
    (Real.sqrt (((k.val + 1) * (n - k.val) : ℕ) : ℝ) : ℂ) * ψ ⟨k.val + 1, hk⟩
  else 0

/-- Lowering `su(2)` generator on `Fin (n + 1) → ℂ`. -/
def su2OpMinus (n : ℕ) (ψ : Fin (n + 1) → ℂ) (k : Fin (n + 1)) : ℂ :=
  if hk : 0 < k.val then
    (Real.sqrt ((k.val * (n + 1 - k.val) : ℕ) : ℝ) : ℂ) * ψ ⟨k.val - 1, by omega⟩
  else 0

/-- Hermitian `X` generator `(J₊ + J₋) / 2` on `Fin (n + 1) → ℂ`. -/
def su2OpX (n : ℕ) (ψ : Fin (n + 1) → ℂ) (k : Fin (n + 1)) : ℂ :=
  (1 / 2 : ℂ) * (su2OpPlus n ψ k + su2OpMinus n ψ k)

/-- Hermitian `Y` generator `(J₊ - J₋) / (2i)` on `Fin (n + 1) → ℂ`. -/
def su2OpY (n : ℕ) (ψ : Fin (n + 1) → ℂ) (k : Fin (n + 1)) : ℂ :=
  (1 / (2 * Complex.I)) * (su2OpPlus n ψ k - su2OpMinus n ψ k)

/-- Standard Hermitian inner product `∑ k, star (φ k) * ψ k` on `Fin (n + 1) → ℂ`. -/
def vecInner (n : ℕ) (φ ψ : Fin (n + 1) → ℂ) : ℂ :=
  ∑ k : Fin (n + 1), star (φ k) * ψ k

/-- Squared Euclidean norm `∑ k, |ψ k|²` on `Fin (n + 1) → ℂ`. -/
def vecNormSq (n : ℕ) (ψ : Fin (n + 1) → ℂ) : ℝ :=
  ∑ k : Fin (n + 1), Complex.normSq (ψ k)

theorem vec_norm_sq_pos {n : ℕ} {ψ : Fin (n + 1) → ℂ} (hψ : ψ ≠ 0) : 0 < vecNormSq n ψ := by
  by_contra hle
  have hle' : vecNormSq n ψ ≤ 0 := not_lt.mp hle
  have hzero : vecNormSq n ψ = 0 :=
    le_antisymm hle' (Finset.sum_nonneg fun k _ => Complex.normSq_nonneg (ψ k))
  rw [vecNormSq, Finset.sum_eq_zero_iff_of_nonneg (fun k _ => Complex.normSq_nonneg (ψ k))] at hzero
  apply hψ
  ext k
  exact Complex.normSq_eq_zero.mp (hzero k (Finset.mem_univ k))

/-- Fubini–Study Kempf–Ness `SU(2)` moment map on nonzero vectors in `Symⁿ ℂ²`. -/
def fubiniStudyMomentMap (n : ℕ) (ψ : Fin (n + 1) → ℂ) : ℝ × ℝ × ℝ :=
  let nrm := vecNormSq n ψ
  ((vecInner n ψ (su2OpX n ψ)).re / nrm,
   (vecInner n ψ (su2OpY n ψ)).re / nrm,
   (vecInner n ψ (su2OpZ n ψ)).re / nrm)

private theorem su2OpZ_smul (n : ℕ) (c : ℂ) (ψ : Fin (n + 1) → ℂ) :
    su2OpZ n (c • ψ) = c • su2OpZ n ψ := by
  ext k; simp [su2OpZ]; ring

private theorem su2OpPlus_smul (n : ℕ) (c : ℂ) (ψ : Fin (n + 1) → ℂ) :
    su2OpPlus n (c • ψ) = c • su2OpPlus n ψ := by
  ext k
  dsimp only [su2OpPlus, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · ring
  · ring

private theorem su2OpMinus_smul (n : ℕ) (c : ℂ) (ψ : Fin (n + 1) → ℂ) :
    su2OpMinus n (c • ψ) = c • su2OpMinus n ψ := by
  ext k
  dsimp only [su2OpMinus, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · ring
  · ring

private theorem su2OpX_smul (n : ℕ) (c : ℂ) (ψ : Fin (n + 1) → ℂ) :
    su2OpX n (c • ψ) = c • su2OpX n ψ := by
  ext k; simp [su2OpX, su2OpPlus_smul, su2OpMinus_smul]; ring

private theorem su2OpY_smul (n : ℕ) (c : ℂ) (ψ : Fin (n + 1) → ℂ) :
    su2OpY n (c • ψ) = c • su2OpY n ψ := by
  ext k; simp [su2OpY, su2OpPlus_smul, su2OpMinus_smul]; ring

private theorem vecInner_smul_both (n : ℕ) (c : ℂ) (φ ψ : Fin (n + 1) → ℂ) :
    vecInner n (c • φ) (c • ψ) = ((Complex.normSq c : ℝ) : ℂ) * vecInner n φ ψ := by
  unfold vecInner
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, star_mul]
  calc
    (star (φ k) * star c) * (c * ψ k) = (c * star c) * (star (φ k) * ψ k) := by ring
    _ = ((Complex.normSq c : ℝ) : ℂ) * (star (φ k) * ψ k) := by
      rw [Complex.star_def, Complex.mul_conj]

private theorem vecNormSq_smul (n : ℕ) (c : ℂ) (ψ : Fin (n + 1) → ℂ) :
    vecNormSq n (c • ψ) = Complex.normSq c * vecNormSq n ψ := by
  unfold vecNormSq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [Complex.normSq_mul]

theorem fubini_study_moment_map_scale_invariant (n : ℕ) {c : ℂ} (hc : c ≠ 0)
    (ψ : Fin (n + 1) → ℂ) :
    fubiniStudyMomentMap n (c • ψ) = fubiniStudyMomentMap n ψ := by
  by_cases hψ : ψ = 0
  · subst hψ; simp [fubiniStudyMomentMap, vecNormSq]
  have hc_pos : Complex.normSq c ≠ 0 := (Complex.normSq_pos.mpr hc).ne'
  have hn_pos : vecNormSq n ψ ≠ 0 := (vec_norm_sq_pos hψ).ne'
  unfold fubiniStudyMomentMap
  rw [su2OpX_smul, su2OpY_smul, su2OpZ_smul,
    vecInner_smul_both, vecInner_smul_both, vecInner_smul_both, vecNormSq_smul]
  dsimp only
  rw [Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> field_simp [hc_pos, hn_pos]

/-- Fubini–Study moment map descended to `ProjBinaryForm n`. -/
def projFubiniStudyMomentMap (n : ℕ) : ProjBinaryForm n → ℝ × ℝ × ℝ :=
  Quotient.lift
    (fun f => fubiniStudyMomentMap n ((symTensorToBinaryForm n).symm f.1))
    (by
      rintro f₁ f₂ ⟨c, hc⟩
      have hsymm : (symTensorToBinaryForm n).symm f₁.1 =
          c.1 • (symTensorToBinaryForm n).symm f₂.1 := by
        rw [hc, map_smul]
      rw [hsymm]
      exact fubini_study_moment_map_scale_invariant n c.ne_zero _)

theorem proj_fubini_study_moment_map_sym_tensor {n : ℕ} (ψ : Fin (n + 1) → ℂ) (hψ : ψ ≠ 0) :
    projFubiniStudyMomentMap n (projFormOfSymTensor ψ hψ) = fubiniStudyMomentMap n ψ := by
  simp [projFubiniStudyMomentMap, projFormOfSymTensor]

private theorem fubiniStudyMomentMap_z_eq_owner (ψ : Fin 6 → ℂ) :
    (fubiniStudyMomentMap 5 ψ).2.2 =
      InfoGeometry.Synthesis.KZGaudinRichardsonMajoranaBridge.j52JzMoment ψ := by
  unfold fubiniStudyMomentMap vecInner su2OpZ vecNormSq
    InfoGeometry.Synthesis.KZGaudinRichardsonMajoranaBridge.j52JzMoment
    InfoGeometry.Synthesis.KZGaudinRichardsonMajoranaBridge.j52DickeWeight
  dsimp only
  congr 1
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hcast : ((5 : ℕ) : ℝ) / 2 - (k.val : ℝ) = (5 : ℝ) / 2 - (k.val : ℝ) := by norm_num
  have hmul : star (ψ k) * ((((5 : ℝ) / 2 - (k.val : ℝ) : ℝ) : ℂ) * ψ k) =
      (((5 : ℝ) / 2 - (k.val : ℝ) : ℝ) : ℂ) * (ψ k * star (ψ k)) := by ring
  rw [hcast, hmul, Complex.star_def, Complex.mul_conj, Complex.re_ofReal_mul]
  simp

/-- **Bidirectional Separation Witness 1 (`μ_prod = 0` while `μ_FS ≠ 0`)**:
In degree `5`, there exist a projective binary form `P` and its unordered root multiset `R` on
`ℂP¹` such that `prodMomentMap R = (0, 0, 0)` while `projFubiniStudyMomentMap 5 P ≠ (0, 0, 0)`. -/
theorem moment_map_sep_prod_zero_fs_nonzero :
    ∃ (P : ProjBinaryForm 5) (R : RootMultiset 5),
      projFormOfRootMultiset R = P ∧
        prodMomentMap R = (0, 0, 0) ∧
        projFubiniStudyMomentMap 5 P ≠ (0, 0, 0) := by
  let ψ := InfoGeometry.Synthesis.KZGaudinRichardsonMajoranaBridge.j52DickeKet
  have hnorm : vecNormSq 5 ψ = 27 / 2 :=
    InfoGeometry.Synthesis.KZGaudinRichardsonMajoranaBridge.j52DickeKet_normSq
  have hψ : ψ ≠ 0 := by
    intro h0
    have hz : vecNormSq 5 ψ = 0 := by simp [vecNormSq, h0]
    linarith [hnorm, hz]
  let P := projFormOfSymTensor ψ hψ
  let r := InfoGeometry.Synthesis.KZGaudinRichardsonMajoranaBridge.j52Stars
  let R : RootMultiset 5 := ⟨Multiset.ofList (List.ofFn (fun i => cp1Affine (r i))), by simp⟩
  refine ⟨P, R, ?_, ?_, ?_⟩
  · let L : List NonzeroPair := List.ofFn fun i => ⟨(1, r i), by simp⟩
    have hlen : L.length = 5 := by simp [L]
    have hR : R = ⟨Multiset.ofList (L.map (Quotient.mk projPairSetoid)), by simpa using hlen⟩ := by
      apply Subtype.ext
      change Multiset.ofList (List.ofFn fun i => cp1Affine (r i)) =
        Multiset.ofList (L.map (Quotient.mk projPairSetoid))
      congr 1
    rw [hR, proj_form_of_root_multiset_of_list L hlen]
    apply Quotient.sound
    refine ⟨1, ?_⟩
    rw [Units.val_one, one_smul]
    apply eval_binary_form_inj
    intro p
    rw [cast_nonzeroForm_eval hlen]
    have hev_L : evalBinaryForm L.length (nonzeroFormFromList L).1 p =
        ∏ i : Fin 5, (p.2 - r i * p.1) := by
      rw [eval_nonzeroFormFromList, List.map_map]
      simp only [L, List.map_ofFn, Function.comp_def, sympPair, one_mul]
      rw [List.prod_ofFn]
    have hev_P : evalBinaryForm 5 (symTensorToBinaryForm 5 ψ) p =
        ∏ i : Fin 5, (p.2 - r i * p.1) := by
      by_cases hp1 : p.1 = 0
      · change ∑ k : Fin 6,
            (-1 : ℂ) ^ k.val * (Real.sqrt (Nat.choose 5 k.val) : ℂ) * ψ k *
              p.2 ^ (5 - k.val) * p.1 ^ k.val = _
        simp only [hp1, zero_pow_eq, mul_zero]
        have h0 : (∑ k : Fin 6,
            (if k.val = 0 then (-1 : ℂ) ^ k.val * (Real.sqrt (Nat.choose 5 k.val) : ℂ) *
                ψ k * p.2 ^ (5 - k.val) else 0)) = p.2 ^ 5 := by
          rw [Finset.sum_eq_single 0]
          · simp [ψ, InfoGeometry.Synthesis.KZGaudinRichardsonMajoranaBridge.j52DickeKet]
          · intro k _ hk0
            have hkval : k.val ≠ 0 := fun h => hk0 (Fin.ext h)
            simp [hkval]
          · intro hk0; exact (hk0 (Finset.mem_univ 0)).elim
        have hsum_eq : (∑ k : Fin 6,
            (-1 : ℂ) ^ k.val * (Real.sqrt (Nat.choose 5 k.val) : ℂ) * ψ k *
              p.2 ^ (5 - k.val) * (if k.val = 0 then (1 : ℂ) else 0)) =
            ∑ k : Fin 6,
              (if k.val = 0 then (-1 : ℂ) ^ k.val * (Real.sqrt (Nat.choose 5 k.val) : ℂ) *
                ψ k * p.2 ^ (5 - k.val) else 0) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          split_ifs <;> ring
        rw [hsum_eq, h0]
        simp [Finset.prod_const]
      · let q : ℂ × ℂ := (1, p.2 / p.1)
        have hp_scaled : p = (p.1 * q.1, p.1 * q.2) := by
          ext
          · simp [q]
          · exact (mul_div_cancel₀ p.2 hp1).symm
        nth_rw 1 [hp_scaled]
        rw [eval_binary_form_homog]
        change p.1 ^ 5 * evalBinaryForm 5 (symTensorToBinaryForm 5 ψ) (1, p.2 / p.1) = _
        rw [eval_binary_form_sym_tensor_affine,
          InfoGeometry.Synthesis.KZGaudinRichardsonMajoranaBridge.j52MajoranaPolynomial_factorization]
        calc
          p.1 ^ 5 * ∏ i : Fin 5, (p.2 / p.1 - r i) =
              (∏ _i : Fin 5, p.1) * ∏ i : Fin 5, (p.2 / p.1 - r i) := by
                rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          _ = ∏ i : Fin 5, (p.1 * (p.2 / p.1 - r i)) := by rw [Finset.prod_mul_distrib]
          _ = ∏ i : Fin 5, (p.2 - r i * p.1) := by
                refine Finset.prod_congr rfl fun i _ => ?_
                rw [mul_sub, mul_div_cancel₀ p.2 hp1]
                ring
    rw [hev_L, hev_P]
  · rw [prod_moment_map_of_tuple]
    simp_rw [hopf_sphere_cp1_affine_eq_stereo_s2]
    have howner := InfoGeometry.Synthesis.KZGaudinRichardsonMajoranaBridge.j52_star_average_does_not_determine_jz_moment.1
    unfold InfoGeometry.Synthesis.KZGaudinRichardsonMajoranaBridge.j52EuclideanStarBarycenter at howner
    have hx : (∑ i : Fin 5, (InfoGeometry.Canonical.MajoranaSpinCoherentVietaBridge.stereoS2 (r i)).1) / 5 = 0 :=
      congrArg Prod.fst howner
    have hy : (∑ i : Fin 5, (InfoGeometry.Canonical.MajoranaSpinCoherentVietaBridge.stereoS2 (r i)).2.1) / 5 = 0 :=
      congrArg (fun q => q.2.1) howner
    have hz : (∑ i : Fin 5, (InfoGeometry.Canonical.MajoranaSpinCoherentVietaBridge.stereoS2 (r i)).2.2) / 5 = 0 :=
      congrArg (fun q => q.2.2) howner
    have hsum_x : ∑ i : Fin 5, (InfoGeometry.Canonical.MajoranaSpinCoherentVietaBridge.stereoS2 (r i)).1 = 0 := by
      linarith
    have hsum_y : ∑ i : Fin 5, (InfoGeometry.Canonical.MajoranaSpinCoherentVietaBridge.stereoS2 (r i)).2.1 = 0 := by
      linarith
    have hsum_z : ∑ i : Fin 5, (InfoGeometry.Canonical.MajoranaSpinCoherentVietaBridge.stereoS2 (r i)).2.2 = 0 := by
      linarith
    have hsum_prod : ∑ i : Fin 5, InfoGeometry.Canonical.MajoranaSpinCoherentVietaBridge.stereoS2 (r i) =
        (∑ i : Fin 5, (InfoGeometry.Canonical.MajoranaSpinCoherentVietaBridge.stereoS2 (r i)).1,
         ∑ i : Fin 5, (InfoGeometry.Canonical.MajoranaSpinCoherentVietaBridge.stereoS2 (r i)).2.1,
         ∑ i : Fin 5, (InfoGeometry.Canonical.MajoranaSpinCoherentVietaBridge.stereoS2 (r i)).2.2) := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
        simp [Prod.fst_sum, Prod.snd_sum]
    rw [hsum_prod, hsum_x, hsum_y, hsum_z]
  · intro h0
    have hz : (projFubiniStudyMomentMap 5 P).2.2 = 0 := congrArg (fun q => q.2.2) h0
    rw [proj_fubini_study_moment_map_sym_tensor, fubiniStudyMomentMap_z_eq_owner] at hz
    exact InfoGeometry.Synthesis.KZGaudinRichardsonMajoranaBridge.j52_star_average_does_not_determine_jz_moment.2 hz

/-- Second separation vector in `Sym⁵ ℂ²`: `(1, 0, 2/√10, 0, 3/√5, 0)`. -/
def sepWitnessTwo : Fin 6 → ℂ
  | 0 => 1
  | 1 => 0
  | 2 => (2 : ℂ) / (Real.sqrt 10 : ℂ)
  | 3 => 0
  | 4 => (3 : ℂ) / (Real.sqrt 5 : ℂ)
  | 5 => 0

private lemma sqrt3_gt_one : 1 < Real.sqrt 3 := by
  have h1 : (1 : ℝ) = Real.sqrt 1 := by simp
  rw [h1]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma sepWitnessTwo_alpha : 0 ≤ (Real.sqrt 3 - 1) / 2 := by
  linarith [sqrt3_gt_one]

private lemma sepWitnessTwo_beta : 0 ≤ (Real.sqrt 3 + 1) / 2 := by
  linarith [Real.sqrt_nonneg 3]

/-- Real part `α = √((√3 - 1) / 2)` of the four quartic roots of `z⁴ + 2z² + 3`. -/
private def sepAlpha : ℝ := Real.sqrt ((Real.sqrt 3 - 1) / 2)

/-- Imaginary part `β = √((√3 + 1) / 2)` of the four quartic roots of `z⁴ + 2z² + 3`. -/
private def sepBeta : ℝ := Real.sqrt ((Real.sqrt 3 + 1) / 2)

private lemma sepAlpha_sq : sepAlpha ^ 2 = (Real.sqrt 3 - 1) / 2 :=
  Real.sq_sqrt sepWitnessTwo_alpha

private lemma sepBeta_sq : sepBeta ^ 2 = (Real.sqrt 3 + 1) / 2 :=
  Real.sq_sqrt sepWitnessTwo_beta

private lemma sepAlpha_mul_sepBeta : sepAlpha * sepBeta = Real.sqrt 2 / 2 := by
  unfold sepAlpha sepBeta
  rw [← Real.sqrt_mul sepWitnessTwo_alpha]
  have hprod : (Real.sqrt 3 - 1) / 2 * ((Real.sqrt 3 + 1) / 2) = 2 / 4 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  rw [hprod, Real.sqrt_div (by norm_num)]
  norm_num

private def sepRootTwo (i : Fin 5) : ℂ :=
  match i with
  | 0 => 0
  | 1 => ⟨sepAlpha, sepBeta⟩
  | 2 => -⟨sepAlpha, sepBeta⟩
  | 3 => ⟨sepAlpha, -sepBeta⟩
  | 4 => -⟨sepAlpha, -sepBeta⟩

private lemma sepRootTwo_normSq (i : Fin 5) (hi : i ≠ 0) :
    Complex.normSq (sepRootTwo i) = Real.sqrt 3 := by
  fin_cases i
  · exact (hi rfl).elim
  · simp [sepRootTwo, Complex.normSq_apply]
    linarith [sepAlpha_sq, sepBeta_sq]
  · simp [sepRootTwo, Complex.normSq_apply]
    linarith [sepAlpha_sq, sepBeta_sq]
  · simp [sepRootTwo, Complex.normSq_apply]
    linarith [sepAlpha_sq, sepBeta_sq]
  · simp [sepRootTwo, Complex.normSq_apply]
    linarith [sepAlpha_sq, sepBeta_sq]

private lemma sepRootTwo_sq_plus :
    (⟨sepAlpha, sepBeta⟩ : ℂ) ^ 2 = ⟨-1, Real.sqrt 2⟩ := by
  apply Complex.ext
  · simp [sq, Complex.mul_re]
    linarith [sepAlpha_sq, sepBeta_sq]
  · simp [sq, Complex.mul_im]
    linarith [sepAlpha_mul_sepBeta]

private lemma sepRootTwo_sq_minus :
    (⟨sepAlpha, -sepBeta⟩ : ℂ) ^ 2 = ⟨-1, -Real.sqrt 2⟩ := by
  apply Complex.ext
  · simp [sq, Complex.mul_re]
    linarith [sepAlpha_sq, sepBeta_sq]
  · simp [sq, Complex.mul_im]
    linarith [sepAlpha_mul_sepBeta]

theorem sep_witness_two_ne_zero : sepWitnessTwo ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  simp [sepWitnessTwo] at h0

theorem sep_witness_two_fs_zero :
    fubiniStudyMomentMap 5 sepWitnessTwo = (0, 0, 0) := by
  have hsqrt5 : (Real.sqrt 5 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsqrt10 : (Real.sqrt 10 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have heven : ∀ k : Fin 6, k.val % 2 = 1 → sepWitnessTwo k = 0 := by
    intro k hk
    fin_cases k <;> simp [sepWitnessTwo] at hk ⊢
  have hplus : ∀ k : Fin 6, star (sepWitnessTwo k) * su2OpPlus 5 sepWitnessTwo k = 0 := by
    intro k
    unfold su2OpPlus
    split_ifs with hk
    · by_cases hpar : k.val % 2 = 0
      · have hodd : (⟨k.val + 1, hk⟩ : Fin 6).val % 2 = 1 := by simp; omega
        rw [heven _ hodd, mul_zero, mul_zero]
      · have hodd : k.val % 2 = 1 := by omega
        rw [heven k hodd, star_zero, zero_mul]
    · simp
  have hminus : ∀ k : Fin 6, star (sepWitnessTwo k) * su2OpMinus 5 sepWitnessTwo k = 0 := by
    intro k
    unfold su2OpMinus
    split_ifs with hk
    · by_cases hpar : k.val % 2 = 0
      · have hodd : (⟨k.val - 1, by omega⟩ : Fin 6).val % 2 = 1 := by simp; omega
        rw [heven _ hodd, mul_zero, mul_zero]
      · have hodd : k.val % 2 = 1 := by omega
        rw [heven k hodd, star_zero, zero_mul]
    · simp
  have hx : vecInner 5 sepWitnessTwo (su2OpX 5 sepWitnessTwo) = 0 := by
    unfold vecInner su2OpX
    refine Finset.sum_eq_zero fun k _ => ?_
    calc
      star (sepWitnessTwo k) * ((1 / 2 : ℂ) * (su2OpPlus 5 sepWitnessTwo k + su2OpMinus 5 sepWitnessTwo k)) =
          (1 / 2 : ℂ) * (star (sepWitnessTwo k) * su2OpPlus 5 sepWitnessTwo k +
            star (sepWitnessTwo k) * su2OpMinus 5 sepWitnessTwo k) := by ring
      _ = 0 := by rw [hplus k, hminus k, add_zero, mul_zero]
  have hy : vecInner 5 sepWitnessTwo (su2OpY 5 sepWitnessTwo) = 0 := by
    unfold vecInner su2OpY
    refine Finset.sum_eq_zero fun k _ => ?_
    calc
      star (sepWitnessTwo k) *
            ((1 / (2 * Complex.I)) * (su2OpPlus 5 sepWitnessTwo k - su2OpMinus 5 sepWitnessTwo k)) =
          (1 / (2 * Complex.I)) * (star (sepWitnessTwo k) * su2OpPlus 5 sepWitnessTwo k -
            star (sepWitnessTwo k) * su2OpMinus 5 sepWitnessTwo k) := by ring
      _ = 0 := by rw [hplus k, hminus k, sub_zero, mul_zero]
  have hz_num : (vecInner 5 sepWitnessTwo (su2OpZ 5 sepWitnessTwo)).re = 0 := by
    unfold vecInner su2OpZ
    rw [Complex.re_sum, Fin.sum_univ_six]
    simp only [sepWitnessTwo, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 6).val = 3 from rfl, show (4 : Fin 6).val = 4 from rfl,
      show (5 : Fin 6).val = 5 from rfl]
    simp only [star_one, star_zero, mul_zero, Complex.zero_re, add_zero]
    have hc2 : star ((2 : ℂ) / (Real.sqrt 10 : ℂ)) = (2 : ℂ) / (Real.sqrt 10 : ℂ) := by
      simp [Complex.conj_ofReal]
    have hc4 : star ((3 : ℂ) / (Real.sqrt 5 : ℂ)) = (3 : ℂ) / (Real.sqrt 5 : ℂ) := by
      simp [Complex.conj_ofReal]
    have ht0 : ((1 : ℂ) * ((((5 : ℕ) : ℝ) / 2 - ((0 : ℕ) : ℝ) : ℝ) : ℂ)).re = 5 / 2 := by
      norm_num
    have ht2 : ((2 : ℂ) / (Real.sqrt 10 : ℂ) *
        ((((5 : ℕ) : ℝ) / 2 - ((2 : ℕ) : ℝ) : ℝ) : ℂ) * ((2 : ℂ) / (Real.sqrt 10 : ℂ))).re =
        1 / 5 := by
      have hm : (2 : ℂ) / (Real.sqrt 10 : ℂ) *
          ((((5 : ℕ) : ℝ) / 2 - ((2 : ℕ) : ℝ) : ℝ) : ℂ) * ((2 : ℂ) / (Real.sqrt 10 : ℂ)) =
          ((((5 / 2 - 2 : ℝ) * (2 / Real.sqrt 10) * (2 / Real.sqrt 10) : ℝ) : ℂ)) := by
        push_cast; ring
      rw [hm, Complex.ofReal_re]
      field_simp [hsqrt10]
      rw [Real.sq_sqrt (by norm_num)]
      norm_num
    have ht4 : ((3 : ℂ) / (Real.sqrt 5 : ℂ) *
        ((((5 : ℕ) : ℝ) / 2 - ((4 : ℕ) : ℝ) : ℝ) : ℂ) * ((3 : ℂ) / (Real.sqrt 5 : ℂ))).re =
        -27 / 10 := by
      have hm : (3 : ℂ) / (Real.sqrt 5 : ℂ) *
          ((((5 : ℕ) : ℝ) / 2 - ((4 : ℕ) : ℝ) : ℝ) : ℂ) * ((3 : ℂ) / (Real.sqrt 5 : ℂ)) =
          ((((5 / 2 - 4 : ℝ) * (3 / Real.sqrt 5) * (3 / Real.sqrt 5) : ℝ) : ℂ)) := by
        push_cast; ring
      rw [hm, Complex.ofReal_re]
      field_simp [hsqrt5]
      rw [Real.sq_sqrt (by norm_num)]
      norm_num
    rw [hc2, hc4]
    have ht0' : ((1 : ℂ) * (((((5 : ℕ) : ℝ) / 2 - ((0 : ℕ) : ℝ) : ℝ) : ℂ) * 1)).re = 5 / 2 := by
      norm_num
    have ht2' : ((2 : ℂ) / (Real.sqrt 10 : ℂ) *
        (((((5 : ℕ) : ℝ) / 2 - ((2 : ℕ) : ℝ) : ℝ) : ℂ) * ((2 : ℂ) / (Real.sqrt 10 : ℂ)))).re =
        1 / 5 := by
      simpa [mul_assoc] using ht2
    have ht4' : ((3 : ℂ) / (Real.sqrt 5 : ℂ) *
        (((((5 : ℕ) : ℝ) / 2 - ((4 : ℕ) : ℝ) : ℝ) : ℂ) * ((3 : ℂ) / (Real.sqrt 5 : ℂ)))).re =
        -27 / 10 := by
      simpa [mul_assoc] using ht4
    rw [ht0', ht2', ht4']
    norm_num
  unfold fubiniStudyMomentMap
  rw [hx, hy, hz_num]
  simp

/-- **Bidirectional Separation Witness 2 (`μ_FS = 0` while `μ_prod ≠ 0`)**:
In degree `5`, there exist a projective binary form `P` and its unordered root multiset `R` on
`ℂP¹` such that `projFubiniStudyMomentMap 5 P = (0, 0, 0)` while `prodMomentMap R ≠ (0, 0, 0)`. -/
theorem moment_map_sep_fs_zero_prod_nonzero :
    ∃ (P : ProjBinaryForm 5) (R : RootMultiset 5),
      projFormOfRootMultiset R = P ∧
        projFubiniStudyMomentMap 5 P = (0, 0, 0) ∧
        prodMomentMap R ≠ (0, 0, 0) := by
  let P := projFormOfSymTensor sepWitnessTwo sep_witness_two_ne_zero
  let R : RootMultiset 5 := ⟨Multiset.ofList (List.ofFn (fun i => cp1Affine (sepRootTwo i))), by simp⟩
  refine ⟨P, R, ?_, ?_, ?_⟩
  · let L : List NonzeroPair := List.ofFn fun i => ⟨(1, sepRootTwo i), by simp⟩
    have hlen : L.length = 5 := by simp [L]
    have hR : R = ⟨Multiset.ofList (L.map (Quotient.mk projPairSetoid)), by simpa using hlen⟩ := by
      apply Subtype.ext
      change Multiset.ofList (List.ofFn fun i => cp1Affine (sepRootTwo i)) =
        Multiset.ofList (L.map (Quotient.mk projPairSetoid))
      congr 1
    rw [hR, proj_form_of_root_multiset_of_list L hlen]
    apply Quotient.sound
    refine ⟨1, ?_⟩
    rw [Units.val_one, one_smul]
    apply eval_binary_form_inj
    intro p
    rw [cast_nonzeroForm_eval hlen]
    have hev_L : evalBinaryForm L.length (nonzeroFormFromList L).1 p =
        ∏ i : Fin 5, (p.2 - sepRootTwo i * p.1) := by
      rw [eval_nonzeroFormFromList, List.map_map]
      simp only [L, List.map_ofFn, Function.comp_def, sympPair, one_mul, List.prod_ofFn]
    have hpoly_eq : ∀ z : ℂ,
        InfoGeometry.Canonical.MajoranaSpinCoherentVietaBridge.majoranaPoly 5 sepWitnessTwo z =
          ∏ i : Fin 5, (z - sepRootTwo i) := by
      intro z
      have hsqrt5 : (Real.sqrt 5 : ℂ) ≠ 0 :=
        by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)).ne'
      have hsqrt10 : (Real.sqrt 10 : ℂ) ≠ 0 :=
        by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 10)).ne'
      have hlhs : InfoGeometry.Canonical.MajoranaSpinCoherentVietaBridge.majoranaPoly 5 sepWitnessTwo z =
          z * (z ^ 4 + 2 * z ^ 2 + 3) := by
        unfold InfoGeometry.Canonical.MajoranaSpinCoherentVietaBridge.majoranaPoly
        rw [Fin.sum_univ_six]
        simp only [sepWitnessTwo, Fin.val_zero, Fin.val_one, Fin.val_two,
          show (3 : Fin 6).val = 3 from rfl, show (4 : Fin 6).val = 4 from rfl,
          show (5 : Fin 6).val = 5 from rfl]
        norm_num [Nat.choose]
        field_simp [hsqrt5, hsqrt10]
      have hrhs : (∏ i : Fin 5, (z - sepRootTwo i)) = z * (z ^ 4 + 2 * z ^ 2 + 3) := by
        rw [Fin.prod_univ_five]
        have h12 : (z - sepRootTwo 1) * (z - sepRootTwo 2) = z ^ 2 - ⟨-1, Real.sqrt 2⟩ := by
          simp only [sepRootTwo]
          rw [← sepRootTwo_sq_plus]
          ring
        have h34 : (z - sepRootTwo 3) * (z - sepRootTwo 4) = z ^ 2 - ⟨-1, -Real.sqrt 2⟩ := by
          simp only [sepRootTwo]
          rw [← sepRootTwo_sq_minus]
          ring
        have hpair : (z ^ 2 - ⟨-1, Real.sqrt 2⟩) * (z ^ 2 - ⟨-1, -Real.sqrt 2⟩) =
            z ^ 4 + 2 * z ^ 2 + 3 := by
          have hsum : (⟨-1, Real.sqrt 2⟩ : ℂ) + ⟨-1, -Real.sqrt 2⟩ = -2 := by
            apply Complex.ext
            · norm_num
            · simp
          have hmul : (⟨-1, Real.sqrt 2⟩ : ℂ) * ⟨-1, -Real.sqrt 2⟩ = 3 := by
            apply Complex.ext
            · simp [Complex.mul_re, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
              norm_num
            · simp [Complex.mul_im]
          calc
            (z ^ 2 - ⟨-1, Real.sqrt 2⟩) * (z ^ 2 - ⟨-1, -Real.sqrt 2⟩) =
                z ^ 4 - (⟨-1, Real.sqrt 2⟩ + ⟨-1, -Real.sqrt 2⟩) * z ^ 2 +
                  ⟨-1, Real.sqrt 2⟩ * ⟨-1, -Real.sqrt 2⟩ := by ring
            _ = z ^ 4 + 2 * z ^ 2 + 3 := by rw [hsum, hmul]; ring
        have h0 : z - sepRootTwo 0 = z := by simp [sepRootTwo]
        calc
          (z - sepRootTwo 0) * (z - sepRootTwo 1) * (z - sepRootTwo 2) *
                (z - sepRootTwo 3) * (z - sepRootTwo 4) =
              (z - sepRootTwo 0) * (((z - sepRootTwo 1) * (z - sepRootTwo 2)) *
                ((z - sepRootTwo 3) * (z - sepRootTwo 4))) := by ring
          _ = z * (z ^ 4 + 2 * z ^ 2 + 3) := by rw [h0, h12, h34, hpair]
      rw [hlhs, hrhs]
    have hev_P : evalBinaryForm 5 (symTensorToBinaryForm 5 sepWitnessTwo) p =
        ∏ i : Fin 5, (p.2 - sepRootTwo i * p.1) := by
      by_cases hp1 : p.1 = 0
      · change ∑ k : Fin 6,
            (-1 : ℂ) ^ k.val * (Real.sqrt (Nat.choose 5 k.val) : ℂ) * sepWitnessTwo k *
              p.2 ^ (5 - k.val) * p.1 ^ k.val = _
        simp only [hp1, zero_pow_eq, mul_zero]
        have h0 : (∑ k : Fin 6,
            (if k.val = 0 then (-1 : ℂ) ^ k.val * (Real.sqrt (Nat.choose 5 k.val) : ℂ) *
                sepWitnessTwo k * p.2 ^ (5 - k.val) else 0)) = p.2 ^ 5 := by
          rw [Finset.sum_eq_single 0]
          · simp [sepWitnessTwo]
          · intro k _ hk0
            have hkval : k.val ≠ 0 := fun h => hk0 (Fin.ext h)
            simp [hkval]
          · intro hk0; exact (hk0 (Finset.mem_univ 0)).elim
        have hsum_eq : (∑ k : Fin 6,
            (-1 : ℂ) ^ k.val * (Real.sqrt (Nat.choose 5 k.val) : ℂ) * sepWitnessTwo k *
              p.2 ^ (5 - k.val) * (if k.val = 0 then (1 : ℂ) else 0)) =
            ∑ k : Fin 6,
              (if k.val = 0 then (-1 : ℂ) ^ k.val * (Real.sqrt (Nat.choose 5 k.val) : ℂ) *
                sepWitnessTwo k * p.2 ^ (5 - k.val) else 0) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          split_ifs <;> ring
        rw [hsum_eq, h0]
        simp [Finset.prod_const]
      · let q : ℂ × ℂ := (1, p.2 / p.1)
        have hp_scaled : p = (p.1 * q.1, p.1 * q.2) := by
          ext
          · simp [q]
          · exact (mul_div_cancel₀ p.2 hp1).symm
        nth_rw 1 [hp_scaled]
        rw [eval_binary_form_homog]
        change p.1 ^ 5 * evalBinaryForm 5 (symTensorToBinaryForm 5 sepWitnessTwo) (1, p.2 / p.1) = _
        rw [eval_binary_form_sym_tensor_affine, hpoly_eq]
        calc
          p.1 ^ 5 * ∏ i : Fin 5, (p.2 / p.1 - sepRootTwo i) =
              (∏ _i : Fin 5, p.1) * ∏ i : Fin 5, (p.2 / p.1 - sepRootTwo i) := by
                rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          _ = ∏ i : Fin 5, (p.1 * (p.2 / p.1 - sepRootTwo i)) := by rw [Finset.prod_mul_distrib]
          _ = ∏ i : Fin 5, (p.2 - sepRootTwo i * p.1) := by
                refine Finset.prod_congr rfl fun i _ => ?_
                rw [mul_sub, mul_div_cancel₀ p.2 hp1]
                ring
    rw [hev_L, hev_P]
  · rw [proj_fubini_study_moment_map_sym_tensor]
    exact sep_witness_two_fs_zero
  · intro h0
    have hz : (prodMomentMap R).2.2 = 0 := congrArg (fun q => q.2.2) h0
    rw [prod_moment_map_of_tuple] at hz
    simp_rw [hopf_sphere_cp1_affine_eq_stereo_s2] at hz
    have hsum_z : (∑ i : Fin 5,
        (InfoGeometry.Canonical.MajoranaSpinCoherentVietaBridge.stereoS2 (sepRootTwo i)).2.2) = 0 := by
      simpa [Prod.snd_sum] using hz
    rw [Fin.sum_univ_five] at hsum_z
    have hz0 : (InfoGeometry.Canonical.MajoranaSpinCoherentVietaBridge.stereoS2 (sepRootTwo 0)).2.2 = 1 := by
      simp [sepRootTwo, InfoGeometry.Canonical.MajoranaSpinCoherentVietaBridge.stereoS2]
    have hzi : ∀ i : Fin 5, i ≠ 0 →
        (InfoGeometry.Canonical.MajoranaSpinCoherentVietaBridge.stereoS2 (sepRootTwo i)).2.2 =
          (1 - Real.sqrt 3) / (1 + Real.sqrt 3) := by
      intro i hi
      simp [InfoGeometry.Canonical.MajoranaSpinCoherentVietaBridge.stereoS2,
        sepRootTwo_normSq i hi]
    rw [hz0, hzi 1 (by decide), hzi 2 (by decide), hzi 3 (by decide), hzi 4 (by decide)] at hsum_z
    have hden_pos : 0 < 1 + Real.sqrt 3 := by linarith [Real.sqrt_nonneg 3]
    have hden_ne : 1 + Real.sqrt 3 ≠ 0 := hden_pos.ne'
    have hnum : 5 - 3 * Real.sqrt 3 = 0 := by
      field_simp [hden_ne] at hsum_z
      linarith
    have h3s : 3 * Real.sqrt 3 = 5 := by linarith
    have hsq := congrArg (fun x : ℝ => x ^ 2) h3s
    have h27 : (3 * Real.sqrt 3) ^ 2 = 27 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    linarith [hsq, h27]

end InfoGeometry.PureMath.BinaryFormsMomentMaps
