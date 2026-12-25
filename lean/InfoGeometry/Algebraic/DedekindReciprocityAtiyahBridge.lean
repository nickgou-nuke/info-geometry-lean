/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Algebraic.DedekindReciprocityFourier
import InfoGeometry.Algebraic.AtiyahDedekindSignatureCocycle
import InfoGeometry.Canonical.AtiyahDedekindFourierCocycle

set_option autoImplicit false

/-!
# Bridge: Dedekind Reciprocity, Rademacher Cotangent Identity, and Atiyah's 2-Cocycle

Adapts the pure `module` `DedekindReciprocityFourier` to the legacy non-`module` files
`AtiyahDedekindSignatureCocycle` (`InfoGeometry.Algebraic.AtiyahDedekind`) and
`AtiyahDedekindFourierCocycle` (`InfoGeometry.Canonical.AtiyahDedekindFourierCocycle`):

1. **Cross-module equivalence of Dedekind sums and Rademacher identities:**
   - `dedekindSum_eq_atiyah`, `dedekindSum_eq_fourier`, `atiyah_dedekindSum_eq_fourier`,
     `rademacher_cotangent_atiyah_signed`, `rademacher_cotangent_fourier_eq`.
   - `atiyah_dedekind_reciprocity_nat`, `atiyah_dedekind_reciprocity_int`,
     `atiyah_dedekind_reciprocity_signed`.
2. **Meyer's invariant `meyerPhi`, `rademacherPsi`, and the integer 2-cocycle `meyerCocycle`:**
   - `meyerPhi_inv`, `meyerCocycle_cocycle`, `meyerCocycle_T_left`, `meyerCocycle_T_zpow_left`.
   - **`meyerCocycle_S_left`:** proved via Dedekind reciprocity (`dedekind_reciprocity_signed`),
     cancelling all fractional `a/c`, `c/a`, `1/(ac)` terms to yield
     `meyerCocycle S A = realSign (a * c) + realSign (a * (b - c)) - realSign (c * (a + d))`
     for all `A : SL2Z`.
   - Concrete generator values (`meyerCocycle_S_S`, `meyerCocycle_T_S`, `meyerCocycle_S_T`,
     `meyerCocycle_ST_ST`, `meyerCocycle_ST_E3`).
   - Full `SL(2, ℤ)` integrality theorems `meyerCocycle_mem_int` and `rademacherPsi_mem_int`.
3. **Bridge to `AtiyahDedekind.u1Cocycle` and `AtiyahDedekindFourierCocycle.atiyahU1Cocycle`:**
   - `u1Cocycle_meyerPhi`, `exp_two_pi_I_meyerPhi_mul`, and the `SL(2, ℤ) → SU(1, 1)` Cayley
     homomorphism `cayleySU11` with `atiyahU1Cocycle` generator evaluations.
-/

namespace InfoGeometry.Algebraic.DedekindReciprocityAtiyahBridge

open scoped BigOperators
open InfoGeometry.Algebraic.BraidRademacherObstruction
open InfoGeometry.Algebraic.AtiyahDedekind
open InfoGeometry.Canonical
open InfoGeometry.Canonical.AtiyahDedekindFourierCocycle
open InfoGeometry.Algebraic

section CrossModuleDedekindBridge

theorem sawtooth_eq_atiyah (x : ℝ) :
    DedekindReciprocityFourier.sawtooth x = AtiyahDedekind.sawtooth x := rfl

theorem realSign_eq_atiyah (x : ℤ) :
    DedekindReciprocityFourier.realSign x = AtiyahDedekind.realSign x := rfl

theorem dedekindSum_eq_atiyah (a : ℤ) (c : ℕ) :
    DedekindReciprocityFourier.dedekindSum a c = AtiyahDedekind.dedekindSum a c := rfl

theorem dedekindSum_eq_fourier (a : ℤ) (c : ℕ) [NeZero c] :
    DedekindReciprocityFourier.dedekindSum a c =
      AtiyahDedekindFourierCocycle.dedekindSum a c := by
  have hc : 0 < c := Nat.pos_of_ne_zero (NeZero.ne c)
  have hcR : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have hcast_eq : ∀ z : ℤ,
      DedekindReciprocityFourier.sawtooth ((z : ℝ) / c) =
        AtiyahDedekindFourierCocycle.sawtooth c (z : ZMod c) := by
    intro z
    by_cases hz : (z : ZMod c) = 0
    · have hdvd : (c : ℤ) ∣ z := (ZMod.intCast_zmod_eq_zero_iff_dvd z c).mp hz
      rcases hdvd with ⟨q, hq⟩
      have hdiv : (z : ℝ) / c = (q : ℝ) := by
        have hqR : (z : ℝ) = (c : ℝ) * (q : ℝ) := by exact_mod_cast hq
        rw [hqR]
        field_simp [hcR]
      rw [hdiv, DedekindReciprocityFourier.sawtooth_intCast, hz]
      simp [AtiyahDedekindFourierCocycle.sawtooth]
    · have hval_pos : 0 < (z : ZMod c).val :=
        Nat.pos_of_ne_zero (fun h => hz (by rw [← ZMod.natCast_zmod_val (z : ZMod c), h]; simp))
      have hdvd : (c : ℤ) ∣ (((z : ZMod c).val : ℤ) - z) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast,
          ZMod.natCast_zmod_val, sub_self]
      rcases hdvd with ⟨q, hq⟩
      have hdiv : (z : ℝ) / c = ((z : ZMod c).val : ℝ) / c + ((-q : ℤ) : ℝ) := by
        have hqR : ((z : ZMod c).val : ℝ) = (z : ℝ) + (c : ℝ) * (q : ℝ) := by
          have := congrArg (Int.cast : ℤ → ℝ) hq
          push_cast at this
          linarith
        push_cast
        rw [div_eq_iff hcR, add_mul, div_mul_cancel₀ _ hcR]
        linarith
      rw [hdiv, DedekindReciprocityFourier.sawtooth_add_intCast,
        DedekindReciprocityFourier.sawtooth_div_nat hval_pos (ZMod.val_lt _)]
      simp [AtiyahDedekindFourierCocycle.sawtooth, hz]
  unfold DedekindReciprocityFourier.dedekindSum AtiyahDedekindFourierCocycle.dedekindSum
  refine Finset.sum_nbij' (fun k : ℕ => (k : ZMod c)) (fun x : ZMod c => x.val)
    (fun _ _ => Finset.mem_univ _) (fun x _ => Finset.mem_range.mpr (ZMod.val_lt x)) ?_ ?_ ?_
  · intro k hk
    exact ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)
  · intro x _
    exact ZMod.natCast_zmod_val x
  · intro k _
    have h1 : (((k : ℕ) : ℝ) / c) = (((k : ℤ) : ℝ) / c) := by norm_cast
    have h2 : (((a * (k : ℤ) : ℤ) : ZMod c)) = (a : ZMod c) * (k : ZMod c) := by
      push_cast; rfl
    rw [h1, hcast_eq (k : ℤ), hcast_eq (a * (k : ℤ)), h2]
    simp

theorem atiyah_dedekindSum_eq_fourier (a : ℤ) (c : ℕ) [NeZero c] :
    AtiyahDedekind.dedekindSum a c = AtiyahDedekindFourierCocycle.dedekindSum a c := by
  rw [← dedekindSum_eq_atiyah, dedekindSum_eq_fourier]

theorem rademacher_cotangent_atiyah_signed (a c : ℤ) (hc : c ≠ 0) (hcop : IsCoprime a c) :
    4 * |(c : ℝ)| * AtiyahDedekind.dedekindSum a c.natAbs =
      ∑ k ∈ Finset.Ico 1 c.natAbs,
        Real.cot (Real.pi * (k : ℝ) / (c : ℝ)) *
          Real.cot (Real.pi * ((a : ℝ) * (k : ℝ)) / (c : ℝ)) := by
  rw [← dedekindSum_eq_atiyah]
  exact DedekindReciprocityFourier.rademacher_cotangent_signed a c hc hcop

theorem rademacher_cotangent_fourier_eq (a : ℤ) {c : ℕ} (hc : 0 < c)
    (hcop : Nat.Coprime a.natAbs c) :
    4 * (c : ℝ) * @AtiyahDedekindFourierCocycle.dedekindSum a c ⟨hc.ne'⟩ =
      ∑ k ∈ Finset.Ico 1 c,
        Real.cot (Real.pi * (k : ℝ) / (c : ℝ)) *
          Real.cot (Real.pi * ((a : ℝ) * (k : ℝ)) / (c : ℝ)) := by
  have : NeZero c := ⟨hc.ne'⟩
  rw [← dedekindSum_eq_fourier]
  exact DedekindReciprocityFourier.rademacher_cotangent_nat a hc hcop

theorem atiyah_dedekind_reciprocity_nat {a c : ℕ} (ha : 0 < a) (hc : 0 < c)
    (hcop : Nat.Coprime a c) :
    12 * AtiyahDedekind.dedekindSum (a : ℤ) c + 12 * AtiyahDedekind.dedekindSum (c : ℤ) a =
      (a : ℝ) / c + (c : ℝ) / a + 1 / ((a : ℝ) * c) - 3 := by
  simp only [← dedekindSum_eq_atiyah]
  exact DedekindReciprocityFourier.dedekind_reciprocity_nat ha hc hcop

theorem atiyah_dedekind_reciprocity_int {a c : ℤ} (ha : 0 < a) (hc : 0 < c)
    (hcop : IsCoprime a c) :
    12 * AtiyahDedekind.dedekindSum a c.natAbs +
        12 * AtiyahDedekind.dedekindSum c a.natAbs =
      (a : ℝ) / c + (c : ℝ) / a + 1 / ((a : ℝ) * c) - 3 := by
  simp only [← dedekindSum_eq_atiyah]
  exact DedekindReciprocityFourier.dedekind_reciprocity_int ha hc hcop

theorem atiyah_dedekind_reciprocity_signed {a c : ℤ} (ha : a ≠ 0) (hc : c ≠ 0)
    (hcop : IsCoprime a c) :
    12 * AtiyahDedekind.realSign c * AtiyahDedekind.dedekindSum a c.natAbs +
        12 * AtiyahDedekind.realSign a * AtiyahDedekind.dedekindSum c a.natAbs =
      (a : ℝ) / c + (c : ℝ) / a + 1 / ((a : ℝ) * c) - 3 * AtiyahDedekind.realSign (a * c) := by
  simp only [← dedekindSum_eq_atiyah, ← realSign_eq_atiyah]
  exact DedekindReciprocityFourier.dedekind_reciprocity_signed ha hc hcop

end CrossModuleDedekindBridge

section MeyerCocycleAndReciprocity

private theorem sl2z_det (A : SL2Z) : A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 = 1 := by
  have h := A.2
  rw [Matrix.det_fin_two] at h
  exact h

private theorem sl2z_isCoprime_a_c (A : SL2Z) : IsCoprime (A.1 0 0) (A.1 1 0) :=
  ⟨A.1 1 1, -A.1 0 1, by linarith [sl2z_det A]⟩

private noncomputable def sl2zInvMatrix (A : SL2Z) : SL2Z :=
  Matrix.SpecialLinearGroup.mk !![A.1 1 1, -A.1 0 1; -A.1 1 0, A.1 0 0] (by
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith [sl2z_det A])

private theorem sl2z_inv_eq (A : SL2Z) : A⁻¹ = sl2zInvMatrix A := by
  symm
  apply eq_inv_of_mul_eq_one_left
  have hdet := sl2z_det A
  ext i j
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one,
    Matrix.SpecialLinearGroup.coe_mk, sl2zInvMatrix]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · rw [mul_comm (A.1 1 1)]; exact hdet
  · ring
  · ring
  · rw [mul_comm (A.1 1 0), add_comm, ← sub_eq_add_neg]; exact hdet

/-- Integer shear power `T ^ n = !![1, n; 0, 1]`. -/
noncomputable def shearZPow (n : ℤ) : SL2Z :=
  Matrix.SpecialLinearGroup.mk !![1, n; 0, 1] (by rw [Matrix.det_fin_two]; norm_num)

theorem T_zpow_eq (n : ℤ) : T ^ n = shearZPow n := by
  have hmul : ∀ m k : ℤ, shearZPow m * shearZPow k = shearZPow (m + k) := by
    intro m k
    ext i j
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mk, shearZPow]
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have h0 : (1 : SL2Z) = shearZPow 0 := by
    ext i j
    simp only [Matrix.SpecialLinearGroup.coe_one, Matrix.SpecialLinearGroup.coe_mk, shearZPow]
    fin_cases i <;> fin_cases j <;> simp
  have h1 : T = shearZPow 1 := by
    ext i j
    simp only [Matrix.SpecialLinearGroup.coe_mk, T, shearZPow]
  have hTinv : T⁻¹ = shearZPow (-1) := by
    symm
    apply eq_inv_of_mul_eq_one_left
    rw [h1, hmul]
    simp [← h0]
  induction n using Int.induction_on with
  | zero =>
    rw [zpow_zero, h0]
  | succ k ih =>
    rw [zpow_add, ih, zpow_one, h1, hmul]
  | pred k ih =>
    rw [zpow_sub, ih, zpow_one, hTinv, hmul]
    congr 1

private theorem T_inv_eq : T⁻¹ = shearZPow (-1) := by
  rw [← zpow_neg_one, T_zpow_eq]

private theorem S_inv_eq : S⁻¹ = (-1 : SL2Z) * S := by
  symm
  apply eq_inv_of_mul_eq_one_left
  ext i j
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one,
    Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_mk, S]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem meyerPhi_inv (A : SL2Z) : meyerPhi A⁻¹ = -meyerPhi A := by
  rw [sl2z_inv_eq]
  dsimp only [meyerPhi]
  have ha : (sl2zInvMatrix A).1 0 0 = A.1 1 1 := rfl
  have hb : (sl2zInvMatrix A).1 0 1 = -A.1 0 1 := rfl
  have hc : (sl2zInvMatrix A).1 1 0 = -A.1 1 0 := rfl
  have hd : (sl2zInvMatrix A).1 1 1 = A.1 0 0 := rfl
  rw [ha, hb, hc, hd]
  by_cases h0 : A.1 1 0 = 0
  · simp only [h0, neg_zero, ↓reduceIte]
    have had : A.1 0 0 * A.1 1 1 = 1 := by
      have := sl2z_det A; rw [h0, mul_zero, sub_zero] at this; exact this
    have had' : A.1 1 1 * (-A.1 0 1) = -(A.1 0 0 * A.1 0 1) := by
      have hd_eq : A.1 1 1 = A.1 0 0 := by
        rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp had with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          simp [h1, h2]
      rw [hd_eq]; ring
    rw [had']
    push_cast
    ring
  · have hn0 : -A.1 1 0 ≠ 0 := neg_ne_zero.mpr h0
    simp only [h0, hn0, ↓reduceIte, Int.natAbs_neg]
    have hc_pos : 0 < (A.1 1 0).natAbs := Int.natAbs_pos.mpr h0
    have : NeZero (A.1 1 0).natAbs := ⟨hc_pos.ne'⟩
    have had_mod : (A.1 0 0 : ZMod (A.1 1 0).natAbs) * (A.1 1 1 : ZMod (A.1 1 0).natAbs) = 1 := by
      have hdet : A.1 0 0 * A.1 1 1 - 1 = A.1 0 1 * A.1 1 0 := by linarith [sl2z_det A]
      have hdvd : ((A.1 1 0).natAbs : ℤ) ∣ (A.1 0 0 * A.1 1 1 - 1) := by
        rw [hdet]
        exact dvd_mul_of_dvd_right (Int.natAbs_dvd.mpr dvd_rfl) _
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
      push_cast at hz ⊢
      exact sub_eq_zero.mp hz
    have hs_eq : AtiyahDedekind.dedekindSum (A.1 1 1) (A.1 1 0).natAbs =
        AtiyahDedekind.dedekindSum (A.1 0 0) (A.1 1 0).natAbs := by
      simpa only [dedekindSum_eq_atiyah] using
        DedekindReciprocityFourier.dedekindSum_inv_mod hc_pos had_mod
    have hsgn1 : AtiyahDedekind.realSign (-A.1 1 0) = -AtiyahDedekind.realSign (A.1 1 0) :=
      AtiyahDedekind.realSign_neg _
    have hsgn2 : AtiyahDedekind.realSign (-A.1 1 0 * (A.1 1 1 + A.1 0 0)) =
        -AtiyahDedekind.realSign (A.1 1 0 * (A.1 0 0 + A.1 1 1)) := by
      rw [show -A.1 1 0 * (A.1 1 1 + A.1 0 0) = -(A.1 1 0 * (A.1 0 0 + A.1 1 1)) by ring]
      exact AtiyahDedekind.realSign_neg _
    rw [hs_eq, hsgn1, hsgn2]
    have hcR : (A.1 1 0 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr h0
    push_cast
    field_simp [hcR]
    ring

theorem rademacherPsi_inv (A : SL2Z) : rademacherPsi A⁻¹ = -rademacherPsi A := by
  simp only [rademacherPsi, meyerPhi_inv, mul_neg]

theorem meyerPhi_neg_one : meyerPhi (-1 : SL2Z) = 0 := by
  rw [meyerPhi_neg, meyerPhi_one]

theorem meyerPhi_T_zpow (n : ℤ) : meyerPhi (T ^ n) = -(n : ℝ) / 3 := by
  rw [T_zpow_eq]
  simp only [meyerPhi, shearZPow, Matrix.SpecialLinearGroup.coe_mk, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, one_mul]

/-- **Atiyah–Meyer integer 2-cocycle** on `SL(2, ℤ)`:
`c(A, B) = φ(A * B) - φ(A) - φ(B)`. -/
noncomputable def meyerCocycle (A B : SL2Z) : ℝ :=
  meyerPhi (A * B) - meyerPhi A - meyerPhi B

theorem meyerCocycle_cocycle (A B C : SL2Z) :
    meyerCocycle A B + meyerCocycle (A * B) C =
      meyerCocycle A (B * C) + meyerCocycle B C := by
  dsimp only [meyerCocycle]
  rw [mul_assoc]
  ring

theorem meyerCocycle_one_left (A : SL2Z) : meyerCocycle 1 A = 0 := by
  simp [meyerCocycle, meyerPhi_one]

theorem meyerCocycle_one_right (A : SL2Z) : meyerCocycle A 1 = 0 := by
  dsimp only [meyerCocycle]
  rw [mul_one, meyerPhi_one]
  ring

theorem meyerCocycle_neg_one_left (A : SL2Z) : meyerCocycle (-1 : SL2Z) A = 0 := by
  dsimp only [meyerCocycle]
  rw [neg_mul, one_mul, meyerPhi_neg, meyerPhi_neg_one]
  ring

theorem meyerCocycle_inv_self (A : SL2Z) : meyerCocycle A A⁻¹ = 0 := by
  simp [meyerCocycle, meyerPhi_inv, meyerPhi_one]

theorem meyerPhi_zpow_T_mul (n : ℤ) (A : SL2Z) :
    meyerPhi (T ^ n * A) - meyerPhi (T ^ n) - meyerPhi A =
      if A.1 1 0 = 0 then 0
      else AtiyahDedekind.realSign (A.1 1 0 * (A.1 0 0 + n * A.1 1 0 + A.1 1 1)) -
        AtiyahDedekind.realSign (A.1 1 0 * (A.1 0 0 + A.1 1 1)) := by
  rw [meyerPhi_T_zpow, T_zpow_eq]
  have ha : (shearZPow n * A).1 0 0 = A.1 0 0 + n * A.1 1 0 := by
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mk, shearZPow,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, one_mul]
  have hb : (shearZPow n * A).1 0 1 = A.1 0 1 + n * A.1 1 1 := by
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mk, shearZPow,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, one_mul]
  have hc : (shearZPow n * A).1 1 0 = A.1 1 0 := by
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mk, shearZPow,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, zero_mul, one_mul, zero_add]
  have hd : (shearZPow n * A).1 1 1 = A.1 1 1 := by
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mk, shearZPow,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, zero_mul, one_mul, zero_add]
  dsimp only [meyerPhi]
  rw [ha, hb, hc, hd]
  by_cases h0 : A.1 1 0 = 0
  · simp only [h0, mul_zero, add_zero, ↓reduceIte]
    have had : A.1 0 0 * A.1 1 1 = 1 := by
      have := sl2z_det A; rw [h0, mul_zero, sub_zero] at this; exact this
    have hprod : A.1 0 0 * (A.1 0 1 + n * A.1 1 1) = A.1 0 0 * A.1 0 1 + n := by
      calc A.1 0 0 * (A.1 0 1 + n * A.1 1 1)
          = A.1 0 0 * A.1 0 1 + n * (A.1 0 0 * A.1 1 1) := by ring
        _ = A.1 0 0 * A.1 0 1 + n := by rw [had, mul_one]
    rw [hprod]
    push_cast
    ring
  · simp only [h0, ↓reduceIte]
    have hs_eq : AtiyahDedekind.dedekindSum (A.1 0 0 + n * A.1 1 0) (A.1 1 0).natAbs =
        AtiyahDedekind.dedekindSum (A.1 0 0) (A.1 1 0).natAbs :=
      DedekindReciprocityFourier.dedekindSumZ_add_mul (A.1 0 0) n (A.1 1 0)
    rw [hs_eq]
    have hcR : (A.1 1 0 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr h0
    push_cast
    field_simp [hcR]
    ring

theorem meyerCocycle_T_zpow_left (n : ℤ) (A : SL2Z) :
    meyerCocycle (T ^ n) A =
      if A.1 1 0 = 0 then 0
      else AtiyahDedekind.realSign (A.1 1 0 * (A.1 0 0 + n * A.1 1 0 + A.1 1 1)) -
        AtiyahDedekind.realSign (A.1 1 0 * (A.1 0 0 + A.1 1 1)) :=
  meyerPhi_zpow_T_mul n A

theorem meyerCocycle_T_left (A : SL2Z) :
    meyerCocycle T A =
      if A.1 1 0 = 0 then 0
      else AtiyahDedekind.realSign (A.1 1 0 * (A.1 0 0 + A.1 1 0 + A.1 1 1)) -
        AtiyahDedekind.realSign (A.1 1 0 * (A.1 0 0 + A.1 1 1)) := by
  simpa using meyerCocycle_T_zpow_left 1 A

theorem meyerPhi_T_mul (A : SL2Z) :
    meyerPhi (T * A) - meyerPhi T - meyerPhi A = meyerCocycle T A := rfl

theorem rademacherPsi_T_mul (A : SL2Z) :
    rademacherPsi (T * A) - rademacherPsi T - rademacherPsi A = -3 * meyerCocycle T A := by
  simp only [rademacherPsi, meyerCocycle]
  ring

theorem rademacherPsi_zpow_T_mul (n : ℤ) (A : SL2Z) :
    rademacherPsi (T ^ n * A) - rademacherPsi (T ^ n) - rademacherPsi A =
      -3 * meyerCocycle (T ^ n) A := by
  simp only [rademacherPsi, meyerCocycle]
  ring

/-- **Meyer 2-Cocycle `S`-Formula (via Dedekind Reciprocity):**
for every `A = !![a, b; c, d] ∈ SL(2, ℤ)`,
`meyerCocycle S A = realSign (a * c) + realSign (a * (b - c)) - realSign (c * (a + d))`. -/
theorem meyerCocycle_S_left (A : SL2Z) :
    meyerCocycle S A =
      AtiyahDedekind.realSign (A.1 0 0 * A.1 1 0) +
        AtiyahDedekind.realSign (A.1 0 0 * (A.1 0 1 - A.1 1 0)) -
        AtiyahDedekind.realSign (A.1 1 0 * (A.1 0 0 + A.1 1 1)) := by
  have ha : (S * A).1 0 0 = -A.1 1 0 := by
    simp [Matrix.SpecialLinearGroup.coe_mul, S, Matrix.mul_apply, Fin.sum_univ_two]
  have hb : (S * A).1 0 1 = -A.1 1 1 := by
    simp [Matrix.SpecialLinearGroup.coe_mul, S, Matrix.mul_apply, Fin.sum_univ_two]
  have hc : (S * A).1 1 0 = A.1 0 0 := by
    simp [Matrix.SpecialLinearGroup.coe_mul, S, Matrix.mul_apply, Fin.sum_univ_two]
  have hd : (S * A).1 1 1 = A.1 0 1 := by
    simp [Matrix.SpecialLinearGroup.coe_mul, S, Matrix.mul_apply, Fin.sum_univ_two]
  dsimp only [meyerCocycle]
  rw [meyerPhi_S, sub_zero]
  dsimp only [meyerPhi]
  rw [ha, hb, hc, hd]
  have hdet := sl2z_det A
  by_cases ha0 : A.1 0 0 = 0
  · have hbc : A.1 0 1 * A.1 1 0 = -1 := by
      have := hdet; rw [ha0, zero_mul, zero_sub] at this; linarith
    have hc_ne : A.1 1 0 ≠ 0 := by intro h; rw [h, mul_zero] at hbc; omega
    have hc_abs : (A.1 1 0).natAbs = 1 := by
      have hnat : (A.1 0 1).natAbs * (A.1 1 0).natAbs = 1 := by
        rw [← Int.natAbs_mul, hbc]; rfl
      exact Nat.eq_one_of_mul_eq_one_left hnat
    have hc_sq : A.1 1 0 * A.1 1 0 = 1 := by
      rcases Int.natAbs_eq (A.1 1 0) with h | h <;> rw [hc_abs, Nat.cast_one] at h <;>
        rw [h] <;> ring
    simp only [ha0, hc_ne, ↓reduceIte, zero_mul, AtiyahDedekind.realSign,
      lt_irrefl, zero_add, hc_abs, AtiyahDedekind.dedekindSum_one, mul_zero, add_zero]
    have hcR : (A.1 1 0 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc_ne
    have hfrac : -((0 + A.1 1 1 : ℤ) : ℝ) / (3 * (A.1 1 0 : ℝ)) =
        -((-A.1 1 0 * -A.1 1 1 : ℤ) : ℝ) / 3 := by
      have h1 : A.1 1 1 = A.1 1 0 * A.1 1 0 * A.1 1 1 := by
        calc A.1 1 1 = 1 * A.1 1 1 := (one_mul _).symm
          _ = (A.1 1 0 * A.1 1 0) * A.1 1 1 := by rw [hc_sq]
      push_cast
      conv_lhs =>
        rw [show (A.1 1 1 : ℝ) = (A.1 1 0 : ℝ) * (A.1 1 0 : ℝ) * (A.1 1 1 : ℝ) by
          exact_mod_cast h1]
      field_simp [hcR]
      ring
    simp only [zero_add, neg_mul_neg] at hfrac ⊢
    linarith [hfrac]
  · by_cases hc0 : A.1 1 0 = 0
    · have had : A.1 0 0 * A.1 1 1 = 1 := by
        have := hdet; rw [hc0, mul_zero, sub_zero] at this; exact this
      have ha_abs : (A.1 0 0).natAbs = 1 := by
        have hnat : (A.1 0 0).natAbs * (A.1 1 1).natAbs = 1 := by
          rw [← Int.natAbs_mul, had]; rfl
        exact Nat.eq_one_of_mul_eq_one_right hnat
      have ha_sq : A.1 0 0 * A.1 0 0 = 1 := by
        rcases Int.natAbs_eq (A.1 0 0) with h | h <;> rw [ha_abs, Nat.cast_one] at h <;>
          rw [h] <;> ring
      simp only [ha0, hc0, ↓reduceIte, neg_zero, zero_add, sub_zero, mul_zero, zero_mul,
        ha_abs, AtiyahDedekind.dedekindSum_one, add_zero]
      have hzero_sgn : AtiyahDedekind.realSign 0 = 0 := by simp [AtiyahDedekind.realSign]
      rw [hzero_sgn, zero_add, sub_zero]
      have haR : (A.1 0 0 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr ha0
      have hfrac : -((A.1 0 1 : ℤ) : ℝ) / (3 * (A.1 0 0 : ℝ)) =
          -((A.1 0 0 * A.1 0 1 : ℤ) : ℝ) / 3 := by
        have h1 : A.1 0 1 = A.1 0 0 * A.1 0 0 * A.1 0 1 := by
          calc A.1 0 1 = 1 * A.1 0 1 := (one_mul _).symm
            _ = (A.1 0 0 * A.1 0 0) * A.1 0 1 := by rw [ha_sq]
        push_cast
        conv_lhs =>
          rw [show (A.1 0 1 : ℝ) = (A.1 0 0 : ℝ) * (A.1 0 0 : ℝ) * (A.1 0 1 : ℝ) by
            exact_mod_cast h1]
        field_simp [haR]
      rw [hfrac]
      ring
    · simp only [ha0, hc0, ↓reduceIte]
      have hrec := DedekindReciprocityFourier.dedekind_reciprocity_signed ha0 hc0
        (sl2z_isCoprime_a_c A)
      have hs1 : AtiyahDedekind.dedekindSum (-A.1 1 0) (A.1 0 0).natAbs =
          -DedekindReciprocityFourier.dedekindSumZ (A.1 1 0) (A.1 0 0) :=
        DedekindReciprocityFourier.dedekindSum_neg (A.1 1 0) (A.1 0 0).natAbs
      have hs2 : AtiyahDedekind.dedekindSum (A.1 0 0) (A.1 1 0).natAbs =
          DedekindReciprocityFourier.dedekindSumZ (A.1 0 0) (A.1 1 0) := rfl
      rw [hs1, hs2]
      simp only [← realSign_eq_atiyah]
      have hrec3 : 4 * (DedekindReciprocityFourier.realSign (A.1 1 0) *
            DedekindReciprocityFourier.dedekindSumZ (A.1 0 0) (A.1 1 0) +
          DedekindReciprocityFourier.realSign (A.1 0 0) *
            DedekindReciprocityFourier.dedekindSumZ (A.1 1 0) (A.1 0 0)) =
          (A.1 0 0 : ℝ) / (3 * (A.1 1 0 : ℝ)) + (A.1 1 0 : ℝ) / (3 * (A.1 0 0 : ℝ)) +
            1 / (3 * (A.1 0 0 : ℝ) * (A.1 1 0 : ℝ)) -
            DedekindReciprocityFourier.realSign (A.1 0 0 * A.1 1 0) := by
        rw [show (A.1 0 0 : ℝ) / (3 * (A.1 1 0 : ℝ)) =
              ((A.1 0 0 : ℝ) / (A.1 1 0 : ℝ)) / 3 by ring,
          show (A.1 1 0 : ℝ) / (3 * (A.1 0 0 : ℝ)) =
              ((A.1 1 0 : ℝ) / (A.1 0 0 : ℝ)) / 3 by ring,
          show (1 : ℝ) / (3 * (A.1 0 0 : ℝ) * (A.1 1 0 : ℝ)) =
              (1 / ((A.1 0 0 : ℝ) * (A.1 1 0 : ℝ))) / 3 by ring]
        linarith [hrec]
      have haR : (A.1 0 0 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr ha0
      have hcR : (A.1 1 0 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc0
      have hdetR : (A.1 0 0 : ℝ) * (A.1 1 1 : ℝ) - (A.1 0 1 : ℝ) * (A.1 1 0 : ℝ) = 1 := by
        exact_mod_cast hdet
      have hfrac_cancel :
          -(((-A.1 1 0 + A.1 0 1 : ℤ) : ℝ)) / (3 * (A.1 0 0 : ℝ)) -
              (-((A.1 0 0 + A.1 1 1 : ℤ) : ℝ) / (3 * (A.1 1 0 : ℝ))) -
              ((A.1 0 0 : ℝ) / (3 * (A.1 1 0 : ℝ)) + (A.1 1 0 : ℝ) / (3 * (A.1 0 0 : ℝ)) +
                1 / (3 * (A.1 0 0 : ℝ) * (A.1 1 0 : ℝ))) = 0 := by
        push_cast
        field_simp [haR, hcR]
        linarith [hdetR]
      rw [show A.1 0 0 * (-A.1 1 0 + A.1 0 1) = A.1 0 0 * (A.1 0 1 - A.1 1 0) by ring]
      linarith [hrec3, hfrac_cancel]

theorem meyerPhi_S_mul_nonzero (A : SL2Z) :
    meyerPhi (S * A) - meyerPhi A =
      AtiyahDedekind.realSign (A.1 0 0 * A.1 1 0) +
        AtiyahDedekind.realSign (A.1 0 0 * (A.1 0 1 - A.1 1 0)) -
        AtiyahDedekind.realSign (A.1 1 0 * (A.1 0 0 + A.1 1 1)) := by
  have h := meyerCocycle_S_left A
  dsimp only [meyerCocycle] at h
  rw [meyerPhi_S, sub_zero] at h
  exact h

theorem meyerCocycle_S_S : meyerCocycle S S = 0 := by
  rw [meyerCocycle_S_left]
  have ha : S.1 0 0 = 0 := rfl
  have hb : S.1 0 1 = -1 := rfl
  have hc : S.1 1 0 = 1 := rfl
  have hd : S.1 1 1 = 0 := rfl
  rw [ha, hb, hc, hd]
  norm_num [AtiyahDedekind.realSign]

theorem meyerCocycle_T_S : meyerCocycle T S = 1 := by
  rw [meyerCocycle_T_left]
  have ha : S.1 0 0 = 0 := rfl
  have hc : S.1 1 0 = 1 := rfl
  have hd : S.1 1 1 = 0 := rfl
  rw [ha, hc, hd]
  norm_num [AtiyahDedekind.realSign]

theorem meyerCocycle_S_T : meyerCocycle S T = 1 := by
  rw [meyerCocycle_S_left]
  have ha : T.1 0 0 = 1 := rfl
  have hb : T.1 0 1 = 1 := rfl
  have hc : T.1 1 0 = 0 := rfl
  have hd : T.1 1 1 = 1 := rfl
  rw [ha, hb, hc, hd]
  norm_num [AtiyahDedekind.realSign]

theorem ST_sq_eq_E3 : (S * T) * (S * T) = E3 := by
  ext i j
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mk, S, T, E3]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem meyerPhi_ST : meyerPhi (S * T) = 2 / 3 := by
  have h := meyerCocycle_S_T
  dsimp only [meyerCocycle] at h
  rw [meyerPhi_S, meyerPhi_T] at h
  linarith

theorem meyerCocycle_ST_ST : meyerCocycle (S * T) (S * T) = -2 := by
  dsimp only [meyerCocycle]
  rw [ST_sq_eq_E3, meyerPhi_E3, meyerPhi_ST]
  norm_num

theorem meyerCocycle_ST_E3 : meyerCocycle (S * T) E3 = 0 := by
  dsimp only [meyerCocycle]
  have hprod : (S * T) * E3 = (-1 : SL2Z) := by
    ext i j
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_neg,
      Matrix.SpecialLinearGroup.coe_one, Matrix.SpecialLinearGroup.coe_mk, S, T, E3]
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [hprod, meyerPhi_neg_one, meyerPhi_ST, meyerPhi_E3]
  norm_num

private theorem realSign_mem_int (x : ℤ) : ∃ z : ℤ, AtiyahDedekind.realSign x = (z : ℝ) := by
  dsimp only [AtiyahDedekind.realSign]
  split_ifs
  · exact ⟨1, by norm_num⟩
  · exact ⟨-1, by norm_num⟩
  · exact ⟨0, by norm_num⟩

private theorem meyerCocycle_T_zpow_mem_int (n : ℤ) (B : SL2Z) :
    ∃ z : ℤ, meyerCocycle (T ^ n) B = (z : ℝ) := by
  rw [meyerCocycle_T_zpow_left]
  split_ifs
  · exact ⟨0, by norm_num⟩
  · obtain ⟨z1, hz1⟩ := realSign_mem_int (B.1 1 0 * (B.1 0 0 + n * B.1 1 0 + B.1 1 1))
    obtain ⟨z2, hz2⟩ := realSign_mem_int (B.1 1 0 * (B.1 0 0 + B.1 1 1))
    refine ⟨z1 - z2, ?_⟩
    rw [hz1, hz2]
    push_cast
    ring

private theorem meyerCocycle_S_mem_int (B : SL2Z) :
    ∃ z : ℤ, meyerCocycle S B = (z : ℝ) := by
  rw [meyerCocycle_S_left]
  obtain ⟨z1, hz1⟩ := realSign_mem_int (B.1 0 0 * B.1 1 0)
  obtain ⟨z2, hz2⟩ := realSign_mem_int (B.1 0 0 * (B.1 0 1 - B.1 1 0))
  obtain ⟨z3, hz3⟩ := realSign_mem_int (B.1 1 0 * (B.1 0 0 + B.1 1 1))
  refine ⟨z1 + z2 - z3, ?_⟩
  rw [hz1, hz2, hz3]
  push_cast
  ring

private theorem meyerCocycle_mul_left_mem_int {g₁ g₂ : SL2Z}
    (hg₁ : ∀ B : SL2Z, ∃ z : ℤ, meyerCocycle g₁ B = (z : ℝ))
    (hg₂ : ∀ B : SL2Z, ∃ z : ℤ, meyerCocycle g₂ B = (z : ℝ)) :
    ∀ B : SL2Z, ∃ z : ℤ, meyerCocycle (g₁ * g₂) B = (z : ℝ) := by
  intro B
  have hc := meyerCocycle_cocycle g₁ g₂ B
  obtain ⟨z1, hz1⟩ := hg₁ (g₂ * B)
  obtain ⟨z2, hz2⟩ := hg₂ B
  obtain ⟨z3, hz3⟩ := hg₁ g₂
  refine ⟨z1 + z2 - z3, ?_⟩
  have hsub : meyerCocycle (g₁ * g₂) B =
      meyerCocycle g₁ (g₂ * B) + meyerCocycle g₂ B - meyerCocycle g₁ g₂ := by
    linarith [hc]
  rw [hsub, hz1, hz2, hz3]
  push_cast
  ring

/-- **Full `SL(2, ℤ)` integrality of Meyer's 2-cocycle:**
for ALL `A, B ∈ SL(2, ℤ)`, `meyerCocycle A B ∈ ℤ`. -/
theorem meyerCocycle_mem_int (A B : SL2Z) : ∃ z : ℤ, meyerCocycle A B = (z : ℝ) := by
  suffices h : ∀ n : ℕ, ∀ A : SL2Z, (A.1 1 0).natAbs ≤ n →
      ∀ B : SL2Z, ∃ z : ℤ, meyerCocycle A B = (z : ℝ) by
    exact h (A.1 1 0).natAbs A le_rfl B
  intro n
  induction n with
  | zero =>
    intro A hle B
    have hc0 : A.1 1 0 = 0 := Int.natAbs_eq_zero.mp (Nat.le_zero.mp hle)
    have had : A.1 0 0 * A.1 1 1 = 1 := by
      have := sl2z_det A; rw [hc0, mul_zero, sub_zero] at this; exact this
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp had with ⟨ha1, hd1⟩ | ⟨ha1, hd1⟩
    · have hA : A = T ^ (A.1 0 1) := by
        rw [T_zpow_eq]
        ext i j
        simp only [Matrix.SpecialLinearGroup.coe_mk, shearZPow]
        fin_cases i <;> fin_cases j <;> simp [ha1, hd1, hc0]
      rw [hA]
      exact meyerCocycle_T_zpow_mem_int (A.1 0 1) B
    · have hA : A = (-1 : SL2Z) * T ^ (-A.1 0 1) := by
        rw [T_zpow_eq]
        ext i j
        simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_neg,
          Matrix.SpecialLinearGroup.coe_one, Matrix.SpecialLinearGroup.coe_mk, shearZPow]
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, ha1, hd1, hc0]
      rw [hA]
      refine meyerCocycle_mul_left_mem_int
        (fun X => ⟨0, by rw [meyerCocycle_neg_one_left, Int.cast_zero]⟩)
        (fun X => meyerCocycle_T_zpow_mem_int (-A.1 0 1) X) B
  | succ n ih =>
    intro A hle B
    by_cases hle_n : (A.1 1 0).natAbs ≤ n
    · exact ih A hle_n B
    have hne : A.1 1 0 ≠ 0 := by omega
    let q : ℤ := A.1 0 0 / A.1 1 0
    let r : ℤ := A.1 0 0 % A.1 1 0
    have hr_nonneg : 0 ≤ r := Int.emod_nonneg _ hne
    have hr_lt : r < |(A.1 1 0)| := Int.emod_lt_abs _ hne
    have hr_abs_lt : r.natAbs < (A.1 1 0).natAbs := by
      have h1 : (r.natAbs : ℤ) < ((A.1 1 0).natAbs : ℤ) := by
        rw [Int.natAbs_of_nonneg hr_nonneg, ← Int.abs_eq_natAbs]
        exact hr_lt
      exact Int.ofNat_lt.mp h1
    have hr_le_n : r.natAbs ≤ n := by omega
    let A' : SL2Z := S * (T ^ (-q) * A)
    have hA'_c : A'.1 1 0 = r := by
      dsimp only [A']
      rw [T_zpow_eq]
      simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mk, S, shearZPow,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, one_mul, zero_mul, zero_add]
      have hdiv : A.1 0 0 = A.1 1 0 * q + r := (Int.mul_ediv_add_emod (A.1 0 0) (A.1 1 0)).symm
      dsimp only [q, r] at hdiv ⊢
      linarith [hdiv]
    have hA'_le : (A'.1 1 0).natAbs ≤ n := by rw [hA'_c]; exact hr_le_n
    have hA_eq : A = T ^ q * ((-1 : SL2Z) * (S * A')) := by
      dsimp only [A']
      calc A = T ^ q * (T ^ (-q) * A) := by
                rw [← mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, one_mul]
        _ = T ^ q * (S⁻¹ * (S * (T ^ (-q) * A))) := by
              rw [← mul_assoc S⁻¹ S, inv_mul_cancel, one_mul]
        _ = T ^ q * ((-1 : SL2Z) * (S * (S * (T ^ (-q) * A)))) := by
              rw [S_inv_eq, mul_assoc (-1 : SL2Z) S]
    rw [hA_eq]
    refine meyerCocycle_mul_left_mem_int
      (fun X => meyerCocycle_T_zpow_mem_int q X)
      (meyerCocycle_mul_left_mem_int
        (fun X => ⟨0, by rw [meyerCocycle_neg_one_left, Int.cast_zero]⟩)
        (meyerCocycle_mul_left_mem_int meyerCocycle_S_mem_int (ih A' hA'_le))) B

/-- **Rademacher's class function `ψ(A) = -3 φ(A)` is integer-valued on all of `SL(2, ℤ)`**
(proved unconditionally from Dedekind reciprocity and `meyerCocycle_mem_int`). -/
theorem rademacherPsi_mem_int (A : SL2Z) : ∃ z : ℤ, rademacherPsi A = (z : ℝ) := by
  suffices h : ∀ n : ℕ, ∀ A : SL2Z, (A.1 1 0).natAbs ≤ n →
      ∃ z : ℤ, rademacherPsi A = (z : ℝ) by
    exact h (A.1 1 0).natAbs A le_rfl
  have hmul : ∀ X Y : SL2Z,
      (∃ x : ℤ, rademacherPsi X = (x : ℝ)) →
      (∃ y : ℤ, rademacherPsi Y = (y : ℝ)) →
      ∃ z : ℤ, rademacherPsi (X * Y) = (z : ℝ) := by
    intro X Y ⟨x, hx⟩ ⟨y, hy⟩
    obtain ⟨c, hc⟩ := meyerCocycle_mem_int X Y
    refine ⟨x + y - 3 * c, ?_⟩
    have hpsi : rademacherPsi (X * Y) =
        rademacherPsi X + rademacherPsi Y - 3 * meyerCocycle X Y := by
      simp only [rademacherPsi, meyerCocycle]
      ring
    rw [hpsi, hx, hy, hc]
    push_cast
    ring
  have hT_zpow : ∀ n : ℤ, ∃ z : ℤ, rademacherPsi (T ^ n) = (z : ℝ) := fun n => by
    refine ⟨n, ?_⟩
    rw [rademacherPsi, meyerPhi_T_zpow]
    ring
  intro n
  induction n with
  | zero =>
    intro A hle
    have hc0 : A.1 1 0 = 0 := Int.natAbs_eq_zero.mp (Nat.le_zero.mp hle)
    have had : A.1 0 0 * A.1 1 1 = 1 := by
      have := sl2z_det A; rw [hc0, mul_zero, sub_zero] at this; exact this
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp had with ⟨ha1, hd1⟩ | ⟨ha1, hd1⟩
    · have hA : A = T ^ (A.1 0 1) := by
        rw [T_zpow_eq]
        ext i j
        simp only [Matrix.SpecialLinearGroup.coe_mk, shearZPow]
        fin_cases i <;> fin_cases j <;> simp [ha1, hd1, hc0]
      rw [hA]
      exact hT_zpow (A.1 0 1)
    · have hA : A = (-1 : SL2Z) * T ^ (-A.1 0 1) := by
        rw [T_zpow_eq]
        ext i j
        simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_neg,
          Matrix.SpecialLinearGroup.coe_one, Matrix.SpecialLinearGroup.coe_mk, shearZPow]
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, ha1, hd1, hc0]
      rw [hA, neg_mul, one_mul, rademacherPsi_neg]
      exact hT_zpow (-A.1 0 1)
  | succ n ih =>
    intro A hle
    by_cases hle_n : (A.1 1 0).natAbs ≤ n
    · exact ih A hle_n
    have hne : A.1 1 0 ≠ 0 := by omega
    let q : ℤ := A.1 0 0 / A.1 1 0
    let r : ℤ := A.1 0 0 % A.1 1 0
    have hr_nonneg : 0 ≤ r := Int.emod_nonneg _ hne
    have hr_lt : r < |(A.1 1 0)| := Int.emod_lt_abs _ hne
    have hr_abs_lt : r.natAbs < (A.1 1 0).natAbs := by
      have h1 : (r.natAbs : ℤ) < ((A.1 1 0).natAbs : ℤ) := by
        rw [Int.natAbs_of_nonneg hr_nonneg, ← Int.abs_eq_natAbs]
        exact hr_lt
      exact Int.ofNat_lt.mp h1
    have hr_le_n : r.natAbs ≤ n := by omega
    let A' : SL2Z := S * (T ^ (-q) * A)
    have hA'_c : A'.1 1 0 = r := by
      dsimp only [A']
      rw [T_zpow_eq]
      simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mk, S, shearZPow,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, one_mul, zero_mul, zero_add]
      have hdiv : A.1 0 0 = A.1 1 0 * q + r := (Int.mul_ediv_add_emod (A.1 0 0) (A.1 1 0)).symm
      dsimp only [q, r] at hdiv ⊢
      linarith [hdiv]
    have hA_eq : A = T ^ q * ((-1 : SL2Z) * (S * A')) := by
      dsimp only [A']
      calc A = T ^ q * (T ^ (-q) * A) := by
                rw [← mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, one_mul]
        _ = T ^ q * (S⁻¹ * (S * (T ^ (-q) * A))) := by
              rw [← mul_assoc S⁻¹ S, inv_mul_cancel, one_mul]
        _ = T ^ q * ((-1 : SL2Z) * (S * (S * (T ^ (-q) * A)))) := by
              rw [S_inv_eq, mul_assoc (-1 : SL2Z) S]
    rw [hA_eq]
    refine hmul _ _ (hT_zpow q) ?_
    rw [neg_mul, one_mul, rademacherPsi_neg]
    exact hmul _ _ ⟨0, by rw [rademacherPsi_S, Int.cast_zero]⟩
      (ih A' (by rw [hA'_c]; exact hr_le_n))

theorem rademacherPsi_mul_sub (A B : SL2Z) :
    rademacherPsi (A * B) - rademacherPsi A - rademacherPsi B = -3 * meyerCocycle A B := by
  simp only [rademacherPsi, meyerCocycle]
  ring

end MeyerCocycleAndReciprocity

section U1AndSU11CocycleBridge

theorem u1Cocycle_meyerPhi (A B : SL2Z) :
    u1Cocycle (meyerPhi A) (meyerPhi B) =
      2 * (AtiyahDedekind.sawtooth (meyerPhi (A * B)) -
        AtiyahDedekind.sawtooth (meyerPhi A) -
        AtiyahDedekind.sawtooth (meyerPhi B)) := by
  obtain ⟨z, hz⟩ := meyerCocycle_mem_int A B
  have hsum : meyerPhi (A * B) = meyerPhi A + meyerPhi B + (z : ℝ) := by
    have hmc : meyerPhi (A * B) - meyerPhi A - meyerPhi B = (z : ℝ) := hz
    linarith
  rw [hsum, AtiyahDedekind.sawtooth_add_intCast]
  rfl

theorem exp_two_pi_I_meyerPhi_mul (A B : SL2Z) :
    Complex.exp (2 * Real.pi * Complex.I * (meyerPhi (A * B) : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (meyerPhi A : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (meyerPhi B : ℂ)) := by
  obtain ⟨z, hz⟩ := meyerCocycle_mem_int A B
  have hsum : (meyerPhi (A * B) : ℂ) = (meyerPhi A : ℂ) + (meyerPhi B : ℂ) + (z : ℂ) := by
    have hR : meyerPhi (A * B) = meyerPhi A + meyerPhi B + (z : ℝ) := by
      have hmc : meyerPhi (A * B) - meyerPhi A - meyerPhi B = (z : ℝ) := hz
      linarith
    exact_mod_cast hR
  rw [hsum]
  have harg : 2 * (Real.pi : ℂ) * Complex.I * ((meyerPhi A : ℂ) + (meyerPhi B : ℂ) + (z : ℂ)) =
      (2 * (Real.pi : ℂ) * Complex.I * (meyerPhi A : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I * (meyerPhi B : ℂ)) +
      (z : ℂ) * (2 * Real.pi * Complex.I) := by
    ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, ← Complex.exp_add]

/-- Canonical Cayley embedding `SL(2, ℤ) → SU(1, 1)` into `AtiyahDedekindFourierCocycle.SU11`. -/
noncomputable def cayleySU11 (A : SL2Z) : SU11 where
  a := (((A.1 0 0 + A.1 1 1 : ℤ) : ℝ) + Complex.I * ((A.1 0 1 - A.1 1 0 : ℤ) : ℝ)) / 2
  b := (((A.1 0 0 - A.1 1 1 : ℤ) : ℝ) - Complex.I * ((A.1 0 1 + A.1 1 0 : ℤ) : ℝ)) / 2
  det_eq_one := by
    have hdet : ((A.1 0 0 : ℝ) * (A.1 1 1 : ℝ) - (A.1 0 1 : ℝ) * (A.1 1 0 : ℝ)) = 1 := by
      exact_mod_cast sl2z_det A
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_div, Complex.normSq_ofNat]
    have ha_sq :
        Complex.normSq ((((A.1 0 0 + A.1 1 1 : ℤ) : ℝ) : ℂ) +
            Complex.I * (((A.1 0 1 - A.1 1 0 : ℤ) : ℝ) : ℂ)) =
          ((A.1 0 0 : ℝ) + (A.1 1 1 : ℝ)) ^ 2 + ((A.1 0 1 : ℝ) - (A.1 1 0 : ℝ)) ^ 2 := by
      rw [Complex.normSq_apply]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, Complex.add_im, Complex.mul_im]
      push_cast
      ring
    have hb_sq :
        Complex.normSq ((((A.1 0 0 - A.1 1 1 : ℤ) : ℝ) : ℂ) -
            Complex.I * (((A.1 0 1 + A.1 1 0 : ℤ) : ℝ) : ℂ)) =
          ((A.1 0 0 : ℝ) - (A.1 1 1 : ℝ)) ^ 2 + ((A.1 0 1 : ℝ) + (A.1 1 0 : ℝ)) ^ 2 := by
      rw [Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, Complex.sub_im, Complex.mul_im]
      push_cast
      ring
    rw [ha_sq, hb_sq]
    linarith [hdet]

theorem cayleySU11_one : cayleySU11 (1 : SL2Z) = (1 : SU11) := by
  ext <;> simp [cayleySU11]

theorem cayleySU11_mul (A B : SL2Z) : cayleySU11 (A * B) = cayleySU11 A * cayleySU11 B := by
  have ha : (A * B).1 0 0 = A.1 0 0 * B.1 0 0 + A.1 0 1 * B.1 1 0 := by
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  have hb : (A * B).1 0 1 = A.1 0 0 * B.1 0 1 + A.1 0 1 * B.1 1 1 := by
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  have hc : (A * B).1 1 0 = A.1 1 0 * B.1 0 0 + A.1 1 1 * B.1 1 0 := by
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  have hd : (A * B).1 1 1 = A.1 1 0 * B.1 0 1 + A.1 1 1 * B.1 1 1 := by
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  ext <;>
    simp only [cayleySU11, SU11.mul_a, SU11.mul_b, ha, hb, hc, hd, map_div₀, map_sub, map_add,
      map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat] <;>
    push_cast <;>
    have hII : Complex.I ^ 2 = -1 := Complex.I_sq <;>
    ring_nf <;>
    simp [hII] <;>
    ring

theorem phaseU1_cayley_S : phaseU1 (cayleySU11 S) = -Complex.I := by
  have ha : S.1 0 0 = 0 := rfl
  have hb : S.1 0 1 = -1 := rfl
  have hc : S.1 1 0 = 1 := rfl
  have hd : S.1 1 1 = 0 := rfl
  simp only [phaseU1, cayleySU11, ha, hb, hc, hd]
  norm_num [norm_neg, Complex.norm_I]
  ring

theorem atiyahU1Cocycle_cayley_S_S :
    atiyahU1Cocycle (cayleySU11 S) (cayleySU11 S) = 1 := by
  rw [atiyahU1Cocycle, ← cayleySU11_mul]
  have hS2 : cayleySU11 (S * S) = ⟨-1, 0, by norm_num⟩ := by
    have hss : S * S = (-1 : SL2Z) := by
      ext i j
      simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_neg,
        Matrix.SpecialLinearGroup.coe_one, Matrix.SpecialLinearGroup.coe_mk, S]
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [hss]
    ext <;> simp [cayleySU11]
  rw [hS2, phaseU1_cayley_S]
  have hpm1 : phaseU1 ⟨-1, 0, by norm_num⟩ = -1 := by
    simp [phaseU1]
  rw [hpm1]
  have hI2 : (-Complex.I) * (-Complex.I) = -1 := by rw [neg_mul_neg, Complex.I_mul_I]
  rw [hI2]
  norm_num

theorem atiyahU1Cocycle_cayley_S_T :
    atiyahU1Cocycle (cayleySU11 S) (cayleySU11 T) = 1 := by
  rw [atiyahU1Cocycle, ← cayleySU11_mul, phaseU1_cayley_S]
  have hT_a : (cayleySU11 T).a = 1 + Complex.I / 2 := by
    have ha : T.1 0 0 = 1 := rfl
    have hb : T.1 0 1 = 1 := rfl
    have hc : T.1 1 0 = 0 := rfl
    have hd : T.1 1 1 = 1 := rfl
    simp [cayleySU11, ha, hb, hc, hd]
    ring
  have hST_a : (cayleySU11 (S * T)).a = -Complex.I * (1 + Complex.I / 2) := by
    have ha : (S * T).1 0 0 = 0 := by
      simp [Matrix.SpecialLinearGroup.coe_mul, S, T, Matrix.mul_apply, Fin.sum_univ_two]
    have hb : (S * T).1 0 1 = -1 := by
      simp [Matrix.SpecialLinearGroup.coe_mul, S, T, Matrix.mul_apply, Fin.sum_univ_two]
    have hc : (S * T).1 1 0 = 1 := by
      simp [Matrix.SpecialLinearGroup.coe_mul, S, T, Matrix.mul_apply, Fin.sum_univ_two]
    have hd : (S * T).1 1 1 = 1 := by
      simp [Matrix.SpecialLinearGroup.coe_mul, S, T, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [cayleySU11, ha, hb, hc, hd]
    push_cast
    linear_combination (1 / 2 : ℂ) * Complex.I_sq
  have hnorm : ‖(cayleySU11 (S * T)).a‖ = ‖(cayleySU11 T).a‖ := by
    rw [hST_a, hT_a, norm_mul, norm_neg, Complex.norm_I, one_mul]
  have hne : (cayleySU11 T).a ≠ 0 := SU11.a_ne_zero _
  have hnorm_ne : (‖(cayleySU11 T).a‖ : ℂ) ≠ 0 := by
    exact_mod_cast (norm_ne_zero_iff.mpr hne)
  have hT_ne : (1 + Complex.I / 2 : ℂ) ≠ 0 := by rw [← hT_a]; exact hne
  dsimp only [phaseU1]
  rw [hnorm, hST_a, hT_a]
  have hmul : -Complex.I * (1 + Complex.I / 2) / (‖1 + Complex.I / 2‖ : ℂ) =
      -Complex.I * ((1 + Complex.I / 2) / (‖1 + Complex.I / 2‖ : ℂ)) := by ring
  rw [hT_a] at hnorm_ne
  rw [hmul]
  exact div_self (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (div_ne_zero hT_ne hnorm_ne))

theorem atiyahU1Cocycle_cayley_ST_E3 :
    atiyahU1Cocycle (cayleySU11 (S * T)) (cayleySU11 E3) = 1 := by
  rw [atiyahU1Cocycle, ← cayleySU11_mul]
  have hprod : (S * T) * E3 = (-1 : SL2Z) := by
    ext i j
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_neg,
      Matrix.SpecialLinearGroup.coe_one, Matrix.SpecialLinearGroup.coe_mk, S, T, E3]
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hc_m1 : cayleySU11 (-1 : SL2Z) = ⟨-1, 0, by norm_num⟩ := by
    ext <;> simp [cayleySU11]
  have hp_m1 : phaseU1 (cayleySU11 ((S * T) * E3)) = -1 := by
    rw [hprod, hc_m1]
    simp [phaseU1]
  have hST_a : (cayleySU11 (S * T)).a = 1 / 2 - Complex.I := by
    have ha : (S * T).1 0 0 = 0 := by
      simp [Matrix.SpecialLinearGroup.coe_mul, S, T, Matrix.mul_apply, Fin.sum_univ_two]
    have hb : (S * T).1 0 1 = -1 := by
      simp [Matrix.SpecialLinearGroup.coe_mul, S, T, Matrix.mul_apply, Fin.sum_univ_two]
    have hc : (S * T).1 1 0 = 1 := by
      simp [Matrix.SpecialLinearGroup.coe_mul, S, T, Matrix.mul_apply, Fin.sum_univ_two]
    have hd : (S * T).1 1 1 = 1 := by
      simp [Matrix.SpecialLinearGroup.coe_mul, S, T, Matrix.mul_apply, Fin.sum_univ_two]
    simp [cayleySU11, ha, hb, hc, hd]
    ring
  have hE3_a : (cayleySU11 E3).a = -1 / 2 - Complex.I := by
    have ha : E3.1 0 0 = -1 := rfl
    have hb : E3.1 0 1 = -1 := rfl
    have hc : E3.1 1 0 = 1 := rfl
    have hd : E3.1 1 1 = 0 := rfl
    simp [cayleySU11, ha, hb, hc, hd]
    ring
  have hnormST : ‖(cayleySU11 (S * T)).a‖ ^ 2 = 5 / 4 := by
    rw [hST_a, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp
    norm_num
  have hnormE3 : ‖(cayleySU11 E3).a‖ ^ 2 = 5 / 4 := by
    rw [hE3_a, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp
    norm_num
  have hnorm_eq : ‖(cayleySU11 (S * T)).a‖ = ‖(cayleySU11 E3).a‖ := by
    nlinarith [norm_nonneg (cayleySU11 (S * T)).a, norm_nonneg (cayleySU11 E3).a]
  have hmul_a : (cayleySU11 (S * T)).a * (cayleySU11 E3).a =
      -(‖(cayleySU11 (S * T)).a‖ : ℂ) ^ 2 := by
    have hns : (‖(cayleySU11 (S * T)).a‖ : ℂ) ^ 2 = 5 / 4 := by
      have h := congrArg (fun r : ℝ => (r : ℂ)) hnormST
      push_cast at h
      exact h
    rw [hns]
    conv_lhs => rw [hST_a, hE3_a]
    linear_combination Complex.I_sq
  have hnorm_ne : (‖(cayleySU11 (S * T)).a‖ : ℂ) ≠ 0 := by
    exact_mod_cast (norm_ne_zero_iff.mpr (SU11.a_ne_zero _))
  rw [hp_m1]
  dsimp only [phaseU1]
  rw [← hnorm_eq, div_mul_div_comm, hmul_a, ← sq]
  field_simp [hnorm_ne]

theorem atiyahU1Cocycle_cayley_S_S_eq_exp_meyer :
    atiyahU1Cocycle (cayleySU11 S) (cayleySU11 S) =
      Complex.exp (2 * Real.pi * Complex.I * (meyerCocycle S S : ℂ)) := by
  rw [atiyahU1Cocycle_cayley_S_S, meyerCocycle_S_S]
  simp

theorem atiyahU1Cocycle_cayley_S_T_eq_exp_meyer :
    atiyahU1Cocycle (cayleySU11 S) (cayleySU11 T) =
      Complex.exp (2 * Real.pi * Complex.I * (meyerCocycle S T : ℂ)) := by
  rw [atiyahU1Cocycle_cayley_S_T, meyerCocycle_S_T]
  simp

end U1AndSU11CocycleBridge

end InfoGeometry.Algebraic.DedekindReciprocityAtiyahBridge
