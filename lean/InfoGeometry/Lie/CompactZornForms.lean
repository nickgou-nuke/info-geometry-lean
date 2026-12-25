/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Lie.CompactZornCohomology
import InfoGeometry.Lie.CompactZornGeometry

/-!
# Coframe, contact, and Chern--Simons coefficients

All forms in this file are infinitesimal forms on the actual compact Lie
algebra. The scalar differential is the trivial-coefficient CE differential.
The wedge of a one-form and a two-form is constructed with the three shuffles,
so all coefficients can be checked without an implicit factorial convention.

The Chern--Simons result evaluates its displayed polynomial on the
Maurer--Cartan data. It does not assert global transgression, a principal Hopf
bundle, or integrality of a period.
-/

noncomputable section

namespace InfoGeometry.Lie.CompactZorn

open InfoGeometry.Algebra
open LieModule.Cohomology

/-- Coordinate covectors in the compact frame. -/
def coframe (i : Fin 3) : OneCochain where
  toFun x := x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem coframe_apply (i : Fin 3) (x : Compact) : coframe i x = x i := rfl

/-- All three Maurer--Cartan coframe equations with the selected sign. -/
theorem differential1_coframe (i : Fin 3) (x y : Compact) :
    differential1 (coframe i) x y = 2 * ZornVec3.cross x y i := by
  simp

theorem differential1_coframe_two (x y : Compact) :
    differential1 (coframe 2) x y = 2 * (x 0 * y 1 - x 1 * y 0) := by
  rw [differential1_coframe]
  rfl

/-- The unnormalized shuffle wedge `f ∧ q`, constructed as an alternating map. -/
def wedge12 (f : OneCochain) (q : TwoCochain) : ThreeCochain where
  toMultilinearMap := MultilinearMap.mk'
    (fun v => f (v 0) * q (v 1) (v 2) - f (v 1) * q (v 0) (v 2) +
      f (v 2) * q (v 0) (v 1))
    (by
      intro v i x y
      fin_cases i <;> simp [Function.update] <;> ring)
    (by
      intro v i r x
      fin_cases i <;> simp [Function.update, smul_eq_mul] <;> ring)
  map_eq_zero_of_eq' := by
    intro v i j hij hne
    change f (v 0) * q (v 1) (v 2) - f (v 1) * q (v 0) (v 2) +
      f (v 2) * q (v 0) (v 1) = 0
    have hself : ∀ x : Compact, q x x = 0 := fun x => by
      linarith [twoCochain_skew q x x]
    fin_cases i <;> fin_cases j
    · exact absurd rfl hne
    · have h01 : v 0 = v 1 := hij
      rw [h01, hself]
      ring
    · have h02 : v 0 = v 2 := hij
      rw [h02, hself, ← twoCochain_skew q (v 1) (v 2)]
      ring
    · have h10 : v 1 = v 0 := hij
      rw [h10, hself]
      ring
    · exact absurd rfl hne
    · have h12 : v 1 = v 2 := hij
      rw [h12, hself]
      ring
    · have h20 : v 2 = v 0 := hij
      have hskew : q (v 1) (v 0) = -q (v 0) (v 1) := by
        linarith [twoCochain_skew q (v 0) (v 1)]
      rw [h20, hself, hskew]
      ring
    · have h21 : v 2 = v 1 := hij
      rw [h21, hself]
      ring
    · exact absurd rfl hne

@[simp] theorem wedge12_apply (f : OneCochain) (q : TwoCochain)
    (v : Fin 3 → Compact) :
    wedge12 f q v = f (v 0) * q (v 1) (v 2) - f (v 1) * q (v 0) (v 2) +
      f (v 2) * q (v 0) (v 1) := rfl

/-- The infinitesimal contact volume `α ∧ dα`, for `α = θ₃`. -/
def contactForm : ThreeCochain := wedge12 (coframe 2) (differential1 (coframe 2))

theorem contactForm_eq_two_volume : contactForm = (2 : ℝ) • volumeForm := by
  ext v
  simp [contactForm, volumeForm_apply,
    ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three, smul_eq_mul]
  ring

/-- Exact coefficient relating the Cartan form to the infinitesimal contact
volume. No integral or principal-bundle conclusion is included. -/
theorem cartanForm_eq_neg_two_contact : cartanForm = (-2 : ℝ) • contactForm := by
  rw [cartanForm, contactForm_eq_two_volume, smul_smul, show (-2 : ℝ) * 2 = -4 by norm_num]

/-- The invariant pairing used in the attachment's Chern--Simons convention. -/
def gaugePairing : LinearMap.BilinForm ℝ Compact := (2 : ℝ) • metric

/-- The trivial-coefficient exterior differential of the identity coframe,
evaluated on invariant vectors. This is not its adjoint-module CE differential. -/
def maurerCartanDifferential (x y : Compact) : Compact := -⁅x, y⁆

/-- Coordinate evaluation identifies the vector exterior differential with
the native scalar CE differential used by the coframe. -/
theorem coframe_maurerCartanDifferential (i : Fin 3) (x y : Compact) :
    coframe i (maurerCartanDifferential x y) = differential1 (coframe i) x y := by
  rw [differential1_apply]
  exact map_neg (coframe i) ⁅x, y⁆

/-- The bracket of the identity one-form with itself has two shuffle terms. -/
def maurerCartanBracket (x y : Compact) : Compact := ⁅x, y⁆ - ⁅y, x⁆

theorem maurerCartan_flat (x y : Compact) :
    maurerCartanDifferential x y + (1 / 2 : ℝ) • maurerCartanBracket x y = 0 := by
  funext i
  fin_cases i <;>
    simp [maurerCartanDifferential, maurerCartanBracket,
      bracket_apply, ZornVec3.cross] <;> ring

/-- The three-shuffle pairing of the identity one-form with a two-form. -/
def pairedShuffle (F : Compact → Compact → Compact) (x y z : Compact) : ℝ :=
  gaugePairing x (F y z) - gaugePairing y (F x z) + gaugePairing z (F x y)

theorem pairedShuffle_maurerCartanDifferential (x y z : Compact) :
    pairedShuffle maurerCartanDifferential x y z = -3 * cartan x y z := by
  simp [pairedShuffle, maurerCartanDifferential, gaugePairing, metric, cartan,
    ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three, bracket_apply, smul_eq_mul]
  ring

theorem pairedShuffle_maurerCartanBracket (x y z : Compact) :
    pairedShuffle maurerCartanBracket x y z = 6 * cartan x y z := by
  simp [pairedShuffle, maurerCartanBracket, gaugePairing, metric, cartan,
    ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three, bracket_apply, smul_eq_mul]
  ring

/-- The Chern--Simons polynomial evaluated on the identity coframe and its
actual Maurer--Cartan differential, with the displayed one-third coefficient. -/
def chernSimonsValue (x y z : Compact) : ℝ :=
  pairedShuffle maurerCartanDifferential x y z +
    (1 / 3 : ℝ) * pairedShuffle maurerCartanBracket x y z

theorem chernSimonsValue_eq_neg_cartan (x y z : Compact) :
    chernSimonsValue x y z = -cartan x y z := by
  rw [chernSimonsValue, pairedShuffle_maurerCartanDifferential,
    pairedShuffle_maurerCartanBracket]
  ring

/-- The six-term scalar CE coherence identity of the ternary Cartan operation.
This is the algebraic condition used by the skeletal higher extension. -/
theorem cartan_ce_coherence (w x y z : Compact) :
    -cartan ⁅w, x⁆ y z + cartan ⁅w, y⁆ x z - cartan ⁅w, z⁆ x y -
      cartan ⁅x, y⁆ w z + cartan ⁅x, z⁆ w y - cartan ⁅y, z⁆ w x = 0 := by
  have h := differential3_eq_ce cartanForm w x y z
  simpa only [differential3, LinearMap.zero_apply, AlternatingMap.zero_apply,
    cartanForm_apply] using h.symm


/-! ## Skeletal central extensions with fixed binary bracket

We use the reduced two-term description. Degree zero is the existing Lie
algebra, degree one is its trivial real module, and the chain differential
and mixed brackets are zero. With these operations fixed, the only datum
left to choose is the alternating ternary bracket. Its four-input identity
is imposed in expanded form. An equivalence here fixes both vector spaces
pointwise in its linear part and has a scalar two-cochain as quadratic part.
-/

/-- The Cartan class is a basis vector, with a unique real coefficient. -/
theorem cartanClass_basis (c : ThirdCohomology) :
    ∃! r : ℝ, c = r • cartanClass := by
  refine ⟨-thirdCohomologyEquiv c / 4, ?_, ?_⟩
  · apply thirdCohomologyEquiv.injective
    rw [map_smul, thirdCohomologyEquiv_cartanClass, smul_eq_mul]
    ring
  · intro s hs
    rw [hs, map_smul, thirdCohomologyEquiv_cartanClass, smul_eq_mul]
    ring

/-- Skeletal central extension data with the underlying complex held fixed. -/
structure SkeletalCentralExtension where
  ternary : ThreeCochain
  coherence : ∀ w x y z : Compact,
    -ternary ![⁅w, x⁆, y, z] + ternary ![⁅w, y⁆, x, z] - ternary ![⁅w, z⁆, x, y] -
      ternary ![⁅x, y⁆, w, z] + ternary ![⁅x, z⁆, w, y] - ternary ![⁅y, z⁆, w, x] = 0

/-- Cartan's ternary bracket satisfies the full scalar coherence equation. -/
def cartanExtension : SkeletalCentralExtension where
  ternary := cartanForm
  coherence w x y z := by
    simp only [cartanForm_apply]
    exact cartan_ce_coherence w x y z

def splitExtension : SkeletalCentralExtension where
  ternary := 0
  coherence _ _ _ _ := by simp

/-- A change of splitting has the native scalar CE coboundary as defect. -/
def SkeletalCentralExtension.equivalent (E F : SkeletalCentralExtension) : Prop :=
  ∃ q : TwoCochain, differential2 q = E.ternary - F.ternary

theorem SkeletalCentralExtension.equivalent_iff_class (E F : SkeletalCentralExtension) :
    E.equivalent F ↔
      (LinearMap.range differential2).mkQ E.ternary =
        (LinearMap.range differential2).mkQ F.ternary :=
  (Submodule.Quotient.eq (LinearMap.range differential2)).symm

theorem cartanExtension_not_equivalent_split :
    ¬cartanExtension.equivalent splitExtension := by
  rw [SkeletalCentralExtension.equivalent_iff_class]
  change ¬cartanClass = (LinearMap.range differential2).mkQ 0
  rw [map_zero]
  exact cartanClass_ne_zero

end InfoGeometry.Lie.CompactZorn
