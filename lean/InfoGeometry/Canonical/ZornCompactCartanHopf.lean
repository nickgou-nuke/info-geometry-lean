/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.ZornCompactCartanCohomology
import InfoGeometry.Lie.CompactZornForms

/-!
# Exact infinitesimal contact and Chern–Simons normalization

Reconstructed on 2026-12-15. The one-form is the third coordinate coframe;
its differential is the existing native scalar CE differential. The wedge
uses the three explicit shuffles. Chern–Simons is the owner's displayed
Maurer–Cartan polynomial, not a global action functional.
-/

noncomputable section

namespace InfoGeometry.Canonical.ZornCompact

open InfoGeometry.Lie.CompactZorn

theorem normalizedCartan_eq_half_contact :
    normalizedCartan = (1 / 2 : ℝ) • contactForm := by
  rw [normalizedCartan_eq_volume, contactForm_eq_two_volume, smul_smul]
  norm_num

/-- The normalization includes all three shuffle terms explicitly. -/
theorem normalizedCartan_contact_formula (x y z : Compact) :
    normalizedCartan ![x, y, z] =
      (coframe 2 x * differential1 (coframe 2) y z -
       coframe 2 y * differential1 (coframe 2) x z +
       coframe 2 z * differential1 (coframe 2) x y) / 2 := by
  rw [normalizedCartan_eq_half_contact]
  change (1 / 2 : ℝ) *
    (coframe 2 x * differential1 (coframe 2) y z -
     coframe 2 y * differential1 (coframe 2) x z +
     coframe 2 z * differential1 (coframe 2) x y) = _
  ring

theorem chernSimonsValue_eq_four_normalized (x y z : Compact) :
    chernSimonsValue x y z = 4 * normalizedCartan ![x, y, z] := by
  rw [chernSimonsValue_eq_neg_cartan, normalizedCartan_apply]
  ring

/-- The exact identity for the actual Maurer–Cartan shuffle polynomial. -/
theorem normalizedCartan_chernSimons_formula (x y z : Compact) :
    normalizedCartan ![x, y, z] =
      (pairedShuffle maurerCartanDifferential x y z +
        (1 / 3 : ℝ) * pairedShuffle maurerCartanBracket x y z) / 4 := by
  change normalizedCartan ![x, y, z] = chernSimonsValue x y z / 4
  rw [chernSimonsValue_eq_four_normalized]
  ring

theorem chernSimonsValue_eq_two_contact (x y z : Compact) :
    chernSimonsValue x y z = 2 * contactForm ![x, y, z] := by
  rw [chernSimonsValue_eq_four_normalized, normalizedCartan_eq_half_contact]
  simp only [AlternatingMap.smul_apply, smul_eq_mul]
  ring

theorem contactForm_ne_zero : contactForm ≠ 0 := by
  intro h
  have h' := congrArg (fun f : ThreeCochain => f basis) h
  norm_num [contactForm_eq_two_volume] at h'

@[simp] theorem coframe_vertical_value : coframe 2 (basis 2) = 1 := by
  norm_num

/-- Curvature vanishes in the vertical infinitesimal direction. -/
theorem curvature_vertical_zero (x : Compact) :
    differential1 (coframe 2) (basis 2) x = 0 := by
  rw [differential1_coframe_two]
  norm_num

end InfoGeometry.Canonical.ZornCompact
