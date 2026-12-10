/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Exceptional.FreudenthalSymplecticContactLieAlgebra
import InfoGeometry.Algebra.FiniteSpinAlgebra

noncomputable section

namespace InfoGeometry.Exceptional.Freudenthal

variable {J : Type*} [AddCommGroup J] [Module ℝ J]
variable (D : CubicJordanDatum J)

def symplecticContactEuler : FiveGradedCarrier D := genHscale D 1

theorem symplecticContactEuler_bracket (u : FiveGradedCarrier D) :
    ⁅symplecticContactEuler D, u⁆ =
      { minus2 := -2 * u.minus2, minus1 := -u.minus1,
        zero_symp := 0, zero_scale := 0,
        plus1 := u.plus1, plus2 := 2 * u.plus2 } := by
  apply FiveGradedCarrier.ext <;>
    simp [symplecticContactEuler, symplecticContact_lieBracket_eq,
      symplecticContactBracket, genHscale]

def SymplecticContactHasGrade (k : ℤ) (u : FiveGradedCarrier D) : Prop :=
  ⁅symplecticContactEuler D, u⁆ = (k : ℝ) • u

def symplecticContactGradeSpace (k : ℤ) :
    Submodule ℝ (FiveGradedCarrier D) where
  carrier := {u | SymplecticContactHasGrade D k u}
  zero_mem' := by
    change ⁅symplecticContactEuler D, (0 : FiveGradedCarrier D)⁆ =
      (k : ℝ) • (0 : FiveGradedCarrier D)
    simp
  add_mem' := by
    intro u v hu hv
    change SymplecticContactHasGrade D k (u + v)
    unfold SymplecticContactHasGrade at hu hv ⊢
    rw [lie_add, hu, hv, smul_add]
  smul_mem' := by
    intro c u hu
    change SymplecticContactHasGrade D k (c • u)
    unfold SymplecticContactHasGrade at hu ⊢
    rw [lie_smul, hu, smul_smul]
    module

@[simp] theorem mem_symplecticContactGradeSpace
    (k : ℤ) (u : FiveGradedCarrier D) :
    u ∈ symplecticContactGradeSpace D k ↔
      SymplecticContactHasGrade D k u := Iff.rfl

theorem symplecticContact_lie_mem_grade_add
    {k l : ℤ} {u v : FiveGradedCarrier D}
    (hu : u ∈ symplecticContactGradeSpace D k)
    (hv : v ∈ symplecticContactGradeSpace D l) :
    ⁅u, v⁆ ∈ symplecticContactGradeSpace D (k + l) := by
  change SymplecticContactHasGrade D k u at hu
  change SymplecticContactHasGrade D l v at hv
  change SymplecticContactHasGrade D (k + l) ⁅u, v⁆
  unfold SymplecticContactHasGrade at hu hv ⊢
  rw [leibniz_lie, hu, hv, smul_lie, lie_smul, ← add_smul]
  simp only [Int.cast_add]

/-- The contact carrier has Euler weights only in `{-2,-1,0,1,2}`. This theorem
proves the full support obstruction directly from the six coordinates of the
existing carrier. It identifies the exact boundary for any proposed higher
grade: a nonzero new eigenspace cannot be obtained inside this carrier. -/
theorem symplecticContactGradeSpace_eq_bot_of_degree_outside_support
    (k : ℤ) (hk : k < -2 ∨ 2 < k) :
    symplecticContactGradeSpace D k = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro u hu
  change SymplecticContactHasGrade D k u at hu
  unfold SymplecticContactHasGrade at hu
  rw [symplecticContactEuler_bracket] at hu
  have hm2 := congrArg (fun q : FiveGradedCarrier D => q.minus2) hu
  have hm1 := congrArg (fun q : FiveGradedCarrier D => q.minus1) hu
  have hzeroSymp := congrArg (fun q : FiveGradedCarrier D => q.zero_symp) hu
  have hzeroScale := congrArg (fun q : FiveGradedCarrier D => q.zero_scale) hu
  have hp1 := congrArg (fun q : FiveGradedCarrier D => q.plus1) hu
  have hp2 := congrArg (fun q : FiveGradedCarrier D => q.plus2) hu
  simp only [FiveGradedCarrier.smul_minus2, FiveGradedCarrier.smul_minus1,
    FiveGradedCarrier.smul_zero_symp, FiveGradedCarrier.smul_zero_scale,
    FiveGradedCarrier.smul_plus1, FiveGradedCarrier.smul_plus2]
    at hm2 hm1 hzeroSymp hzeroScale hp1 hp2
  have hne : ∀ m : ℤ, -2 ≤ m → m ≤ 2 → k ≠ m := fun m hm1 hm2 heq =>
    hk.elim (fun h => by linarith only [h, hm1, heq]) (fun h => by linarith only [h, hm2, heq])
  have hk2 : k ≠ -2 := hne (-2) (by norm_num) (by norm_num)
  have hk1 : k ≠ -1 := hne (-1) (by norm_num) (by norm_num)
  have hk0 : k ≠ 0 := hne 0 (by norm_num) (by norm_num)
  have hkP1 : k ≠ 1 := hne 1 (by norm_num) (by norm_num)
  have hkP2 : k ≠ 2 := hne 2 (by norm_num) (by norm_num)
  have hkr2 : (k : ℝ) ≠ -2 := by exact_mod_cast hk2
  have hkr1 : (k : ℝ) ≠ -1 := by exact_mod_cast hk1
  have hkr0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk0
  have hkrP1 : (k : ℝ) ≠ 1 := by exact_mod_cast hkP1
  have hkrP2 : (k : ℝ) ≠ 2 := by exact_mod_cast hkP2
  have hm2zero : u.minus2 = 0 := by
    have hmul : ((k : ℝ) - (-2 : ℝ)) * u.minus2 = 0 := by nlinarith [hm2]
    rcases mul_eq_zero.mp hmul with hc | hu0
    · exact False.elim ((sub_ne_zero.mpr hkr2) hc)
    · exact hu0
  have hm1' : (-1 : ℝ) • u.minus1 = (k : ℝ) • u.minus1 := by
    simpa using hm1
  have hm1zero : u.minus1 = 0 := by
    have hmul : ((k : ℝ) - (-1 : ℝ)) • u.minus1 = 0 := by
      calc
        ((k : ℝ) - (-1 : ℝ)) • u.minus1 = (k : ℝ) • u.minus1 - (-1 : ℝ) • u.minus1 := by module
        _ = 0 := by rw [← hm1']; exact sub_self _
    exact (smul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hkr1)
  have hzeroSymp' : (k : ℝ) • u.zero_symp = 0 := by
    simpa using hzeroSymp.symm
  have hzeroSymp0 : u.zero_symp = 0 :=
    (smul_eq_zero.mp hzeroSymp').resolve_left hkr0
  have hzeroScale0 : u.zero_scale = 0 := by
    have hmul : ((k : ℝ) - 0) * u.zero_scale = 0 := by nlinarith [hzeroScale]
    rcases mul_eq_zero.mp hmul with hc | hu0
    · exact False.elim ((sub_ne_zero.mpr hkr0) hc)
    · exact hu0
  have hp1' : (1 : ℝ) • u.plus1 = (k : ℝ) • u.plus1 := by
    simpa using hp1
  have hp1zero : u.plus1 = 0 := by
    have hmul : ((k : ℝ) - 1) • u.plus1 = 0 := by
      calc
        ((k : ℝ) - 1) • u.plus1 = (k : ℝ) • u.plus1 - (1 : ℝ) • u.plus1 := by module
        _ = 0 := by rw [← hp1']; exact sub_self _
    exact (smul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hkrP1)
  have hp2zero : u.plus2 = 0 := by
    have hmul : ((k : ℝ) - 2) * u.plus2 = 0 := by nlinarith [hp2]
    rcases mul_eq_zero.mp hmul with hc | hu0
    · exact False.elim ((sub_ne_zero.mpr hkrP2) hc)
    · exact hu0
  apply FiveGradedCarrier.ext
  · exact hm2zero
  · exact hm1zero
  · exact hzeroSymp0
  · exact hzeroScale0
  · exact hp1zero
  · exact hp2zero

/-- Homogeneous brackets whose degree sum is outside the represented weights
vanish in this five-grade carrier. The proof combines the actual Lie bracket's
degree-addition law with the coordinate-derived support theorem, so it records
the precise boundary where a higher-grade carrier extension becomes
necessary. -/
theorem symplecticContact_lie_eq_zero_of_sum_outside_support
    {k l : ℤ} {u v : FiveGradedCarrier D}
    (hu : u ∈ symplecticContactGradeSpace D k)
    (hv : v ∈ symplecticContactGradeSpace D l)
    (hkl : k + l < -2 ∨ 2 < k + l) :
    ⁅u, v⁆ = 0 := by
  have hsum := symplecticContact_lie_mem_grade_add D hu hv
  have hbot := symplecticContactGradeSpace_eq_bot_of_degree_outside_support
    D (k + l) hkl
  rw [hbot] at hsum
  exact hsum

theorem genEminus_contact_grade (a : ℝ) :
    genEminus D a ∈ symplecticContactGradeSpace D (-2) := by
  change SymplecticContactHasGrade D (-2) (genEminus D a)
  unfold SymplecticContactHasGrade
  rw [symplecticContactEuler_bracket]
  apply FiveGradedCarrier.ext <;> simp [genEminus]

theorem injChargeMinus_contact_grade (x : FreudenthalCharge J) :
    injChargeMinus D x ∈ symplecticContactGradeSpace D (-1) := by
  change SymplecticContactHasGrade D (-1) (injChargeMinus D x)
  unfold SymplecticContactHasGrade
  rw [symplecticContactEuler_bracket]
  apply FiveGradedCarrier.ext <;> simp [injChargeMinus]

theorem injSympZero_contact_grade (T : SymplecticTKKZero D) :
    injSympZero D T ∈ symplecticContactGradeSpace D 0 := by
  change SymplecticContactHasGrade D 0 (injSympZero D T)
  unfold SymplecticContactHasGrade
  rw [symplecticContactEuler_bracket]
  apply FiveGradedCarrier.ext <;> simp [injSympZero]

theorem genHscale_contact_grade (h : ℝ) :
    genHscale D h ∈ symplecticContactGradeSpace D 0 := by
  change SymplecticContactHasGrade D 0 (genHscale D h)
  unfold SymplecticContactHasGrade
  rw [symplecticContactEuler_bracket]
  apply FiveGradedCarrier.ext <;> simp [genHscale]

theorem injChargePlus_contact_grade (x : FreudenthalCharge J) :
    injChargePlus D x ∈ symplecticContactGradeSpace D 1 := by
  change SymplecticContactHasGrade D 1 (injChargePlus D x)
  unfold SymplecticContactHasGrade
  rw [symplecticContactEuler_bracket]
  apply FiveGradedCarrier.ext <;> simp [injChargePlus]

theorem genEplus_contact_grade (a : ℝ) :
    genEplus D a ∈ symplecticContactGradeSpace D 2 := by
  change SymplecticContactHasGrade D 2 (genEplus D a)
  unfold SymplecticContactHasGrade
  rw [symplecticContactEuler_bracket]
  apply FiveGradedCarrier.ext <;> simp [genEplus]

theorem symplecticContact_extreme_bracket :
    ⁅genEplus D 1, genEminus D 1⁆ = symplecticContactEuler D := by
  apply FiveGradedCarrier.ext <;>
    simp [symplecticContactEuler, symplecticContact_lieBracket_eq,
      symplecticContactBracket, genEplus, genEminus, genHscale]

theorem symplecticContact_minus1_minus1 (x y : FreudenthalCharge J) :
    ⁅injChargeMinus D x, injChargeMinus D y⁆ =
      genEminus D (-2 * FreudenthalCharge.symplecticForm D x y) :=
  corrected_minus1_minus1_bracket D x y

theorem symplecticContact_plus1_plus1 (x y : FreudenthalCharge J) :
    ⁅injChargePlus D x, injChargePlus D y⁆ =
      genEplus D (2 * FreudenthalCharge.symplecticForm D x y) := by
  apply FiveGradedCarrier.ext <;>
    simp [symplecticContact_lieBracket_eq, symplecticContactBracket,
      injChargePlus, genEplus]

theorem symplectic_contact_five_grade_packet :
    genEminus D 1 ∈ symplecticContactGradeSpace D (-2) ∧
      (∀ x, injChargeMinus D x ∈ symplecticContactGradeSpace D (-1)) ∧
      (∀ T, injSympZero D T ∈ symplecticContactGradeSpace D 0) ∧
      (∀ x, injChargePlus D x ∈ symplecticContactGradeSpace D 1) ∧
      genEplus D 1 ∈ symplecticContactGradeSpace D 2 ∧
      ⁅genEplus D 1, genEminus D 1⁆ = symplecticContactEuler D := by
  exact ⟨genEminus_contact_grade D 1,
    injChargeMinus_contact_grade D,
    injSympZero_contact_grade D,
    injChargePlus_contact_grade D,
    genEplus_contact_grade D 1,
    symplecticContact_extreme_bracket D⟩

end InfoGeometry.Exceptional.Freudenthal
