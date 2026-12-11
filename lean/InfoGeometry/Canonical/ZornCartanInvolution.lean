/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Algebra.ZornAlternativeLaws
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The real Zorn grading involution and its definite eigenspaces

The involution is the existing `zornModularSwap`, bundled as a real linear
equivalence. Its multiplicativity uses the actual alternative Zorn product.
The normalized norm polarization and its positive twist are native bilinear
forms on that same carrier.

The final coordinate witnesses distinguish a definite four-dimensional
orthogonal complement from an associative quaternion subalgebra. No Lie-group,
manifold, cohomology, or classification assertion is made here.
-/

noncomputable section

namespace InfoGeometry.Canonical.ZornCartanInvolution

open InfoGeometry.Algebra
open InfoGeometry.Algebra.ZornVectorMatrix

/-- The owner-defined signed exchange, as an involutive real linear equivalence. -/
def sigma : ZornVectorMatrix ℝ ≃ₗ[ℝ] ZornVectorMatrix ℝ where
  toFun := zornModularSwap
  invFun := zornModularSwap
  left_inv X := (zornModularSwap_and_tomitaConj_laws X X).1
  right_inv X := (zornModularSwap_and_tomitaConj_laws X X).1
  map_add' X Y := by
    ext i <;>
      simp [zornModularSwap, InfoGeometry.Algebra.zvm_add_def,
        ZornVectorMatrix.add] <;> ring
  map_smul' r X := by
    ext i <;>
      simp [zornModularSwap, InfoGeometry.Algebra.zvm_smul_def,
        ZornVectorMatrix.smul]

@[simp] theorem sigma_apply (X : ZornVectorMatrix ℝ) :
    sigma X = ⟨X.b, -X.w, -X.v, X.a⟩ := rfl

@[simp] theorem sigma_involutive (X : ZornVectorMatrix ℝ) :
    sigma (sigma X) = X :=
  (zornModularSwap_and_tomitaConj_laws X X).1

/-- Preservation of the owner multiplication, with no associative-ring instance. -/
theorem sigma_mul (X Y : ZornVectorMatrix ℝ) :
    sigma (X * Y) = sigma X * sigma Y :=
  (zornModularSwap_and_tomitaConj_laws X Y).2.1

theorem sigma_explicit_mul (X Y : ZornVectorMatrix ℝ) :
    sigma (ZornVectorMatrix.mul X Y) =
      ZornVectorMatrix.mul (sigma X) (sigma Y) :=
  sigma_mul X Y

@[simp] theorem sigma_norm (X : ZornVectorMatrix ℝ) :
    norm (sigma X) = norm X := by
  simp [sigma_apply, ZornVectorMatrix.norm, ZornVec3.dot, Fin.sum_univ_three]
  ring

@[simp] theorem sigma_trace (X : ZornVectorMatrix ℝ) :
    trace (sigma X) = trace X := by
  simp [sigma_apply, trace, _root_.add_comm]

/-- The fixed carrier is the positive quaternion coordinate slice. -/
theorem sigma_fixed_iff (X : ZornVectorMatrix ℝ) :
    sigma X = X ↔ X.a = X.b ∧ X.w = -X.v := by
  constructor
  · intro h
    have ha := congrArg (fun Y : ZornVectorMatrix ℝ => Y.a) h
    have hw := congrArg (fun Y : ZornVectorMatrix ℝ => Y.w) h
    change X.b = X.a at ha
    change -X.v = X.w at hw
    exact ⟨ha.symm, hw.symm⟩
  · rintro ⟨ha, hw⟩
    ext i <;> simp [sigma_apply, ha, hw]

/-- The anti-fixed carrier has negative definite reduced norm. -/
theorem sigma_anti_fixed_iff (X : ZornVectorMatrix ℝ) :
    sigma X = -X ↔ X.b = -X.a ∧ X.w = X.v := by
  constructor
  · intro h
    have ha := congrArg (fun Y : ZornVectorMatrix ℝ => Y.a) h
    have hv := congrArg (fun Y : ZornVectorMatrix ℝ => Y.v) h
    change X.b = -X.a at ha
    change -X.w = -X.v at hv
    exact ⟨ha, neg_inj.mp hv⟩
  · rintro ⟨ha, hw⟩
    ext i <;>
      simp [sigma_apply, InfoGeometry.Algebra.zvm_neg_def,
        ZornVectorMatrix.neg, ha, hw]

theorem norm_of_sigma_fixed (X : ZornVectorMatrix ℝ) (h : sigma X = X) :
    norm X = X.a ^ 2 + ZornVec3.dot X.v X.v := by
  rcases (sigma_fixed_iff X).mp h with ⟨ha, hw⟩
  change X.a * X.b - ZornVec3.dot X.v X.w = _
  rw [← ha, hw]
  simp [ZornVec3.dot, Fin.sum_univ_three]
  ring

theorem norm_of_sigma_anti_fixed (X : ZornVectorMatrix ℝ)
    (h : sigma X = -X) :
    norm X = -(X.a ^ 2 + ZornVec3.dot X.v X.v) := by
  rcases (sigma_anti_fixed_iff X).mp h with ⟨ha, hw⟩
  change X.a * X.b - ZornVec3.dot X.v X.w = _
  rw [ha, hw]
  ring

theorem norm_nonneg_of_sigma_fixed (X : ZornVectorMatrix ℝ)
    (h : sigma X = X) : 0 ≤ norm X := by
  rw [norm_of_sigma_fixed X h]
  simp only [ZornVec3.dot, Fin.sum_univ_three, ← pow_two]
  positivity

theorem norm_nonpos_of_sigma_anti_fixed (X : ZornVectorMatrix ℝ)
    (h : sigma X = -X) : norm X ≤ 0 := by
  rw [norm_of_sigma_anti_fixed X h]
  have hq : 0 ≤ X.a ^ 2 + ZornVec3.dot X.v X.v := by
    simp only [ZornVec3.dot, Fin.sum_univ_three, ← pow_two]
    positivity
  exact neg_nonpos.mpr hq

/-- The normalized real polarization of the native reduced norm. -/
def polarPair (X Y : ZornVectorMatrix ℝ) : ℝ :=
  (X.a * Y.b + X.b * Y.a -
    ZornVec3.dot X.v Y.w - ZornVec3.dot X.w Y.v) / 2

/-- The coordinate polarization is bundled on the existing real Zorn module. -/
def polarForm : LinearMap.BilinForm ℝ (ZornVectorMatrix ℝ) :=
  LinearMap.mk₂ ℝ polarPair
    (by
      intro X Y Z
      have h : (polarPair (X + Y) Z : ℝ) = polarPair X Z + polarPair Y Z := by
        simp [polarPair, InfoGeometry.Algebra.zvm_add_def,
          ZornVectorMatrix.add, ZornVec3.dot, Fin.sum_univ_three]
        ring
      exact h)
    (by
      intro r X Y
      have h : (polarPair (r • X) Y : ℝ) = r * polarPair X Y := by
        simp [polarPair, InfoGeometry.Algebra.zvm_smul_def,
          ZornVectorMatrix.smul, ZornVec3.dot, Fin.sum_univ_three]
        ring
      simpa only [smul_eq_mul] using h)
    (by
      intro X Y Z
      have h : (polarPair X (Y + Z) : ℝ) = polarPair X Y + polarPair X Z := by
        simp [polarPair, InfoGeometry.Algebra.zvm_add_def,
          ZornVectorMatrix.add, ZornVec3.dot, Fin.sum_univ_three]
        ring
      exact h)
    (by
      intro r X Y
      have h : (polarPair X (r • Y) : ℝ) = r * polarPair X Y := by
        simp [polarPair, InfoGeometry.Algebra.zvm_smul_def,
          ZornVectorMatrix.smul, ZornVec3.dot, Fin.sum_univ_three]
        ring
      simpa only [smul_eq_mul] using h)

@[simp] theorem polarForm_apply (X Y : ZornVectorMatrix ℝ) :
    polarForm X Y = polarPair X Y := rfl

theorem polarForm_self (X : ZornVectorMatrix ℝ) :
    polarForm X X = norm X := by
  simp [polarPair, ZornVectorMatrix.norm, ZornVec3.dot, Fin.sum_univ_three]
  ring

theorem polarForm_polarization (X Y : ZornVectorMatrix ℝ) :
    2 * polarForm X Y = norm (X + Y) - norm X - norm Y := by
  simp [polarPair, ZornVectorMatrix.norm, InfoGeometry.Algebra.zvm_add_def,
    ZornVectorMatrix.add, ZornVec3.dot, Fin.sum_univ_three]
  ring

theorem sigma_preserves_polarForm (X Y : ZornVectorMatrix ℝ) :
    polarForm (sigma X) (sigma Y) = polarForm X Y := by
  simp [polarPair, sigma_apply, ZornVec3.dot, Fin.sum_univ_three]
  ring

/-- Twisting one slot by the grading involution gives a positive bilinear form. -/
def cartanForm : LinearMap.BilinForm ℝ (ZornVectorMatrix ℝ) :=
  polarForm.compl₁₂ LinearMap.id sigma.toLinearMap

@[simp] theorem cartanForm_apply (X Y : ZornVectorMatrix ℝ) :
    cartanForm X Y = polarForm X (sigma Y) := rfl

theorem cartanForm_coordinates (X Y : ZornVectorMatrix ℝ) :
    cartanForm X Y =
      (X.a * Y.a + X.b * Y.b +
        ZornVec3.dot X.v Y.v + ZornVec3.dot X.w Y.w) / 2 := by
  simp [cartanForm_apply, polarPair, sigma_apply, ZornVec3.dot,
    Fin.sum_univ_three]
  ring

theorem cartanForm_isSymm : cartanForm.IsSymm := by
  constructor
  intro X Y
  rw [cartanForm_coordinates, cartanForm_coordinates]
  rw [ZornVec3.dot_comm X.v Y.v, ZornVec3.dot_comm X.w Y.w]
  ring

theorem cartanForm_nonneg (X : ZornVectorMatrix ℝ) :
    0 ≤ cartanForm X X := by
  rw [cartanForm_coordinates]
  simp only [ZornVec3.dot, Fin.sum_univ_three, ← pow_two]
  positivity

/-- A rationally tilted negative-norm four-plane in the imaginary carrier. -/
def tiltedPositive (s : ℝ) (x : ZornVec3 ℝ) : ZornVectorMatrix ℝ :=
  zornTracelessFlowGen (5 * s / 4)
    ![x 0 + 3 * s / 4, x 1, x 2]
    ![x 0 - 3 * s / 4, x 1, x 2]

/-- Its four-dimensional norm-positive orthogonal coordinate complement. -/
def tiltedComplement (t r u v : ℝ) : ZornVectorMatrix ℝ :=
  ⟨t + 3 * r / 4, ![5 * r / 4, u, v],
    ![-(5 * r / 4), -u, -v], t - 3 * r / 4⟩

theorem tiltedPositive_norm (s : ℝ) (x : ZornVec3 ℝ) :
    norm (tiltedPositive s x) = -(s ^ 2 + ZornVec3.dot x x) := by
  simp [tiltedPositive, zornTracelessFlowGen, ZornVectorMatrix.norm, ZornVec3.dot,
    Fin.sum_univ_three]
  ring

theorem tiltedComplement_norm (t r u v : ℝ) :
    norm (tiltedComplement t r u v) = t ^ 2 + r ^ 2 + u ^ 2 + v ^ 2 := by
  simp [tiltedComplement, ZornVectorMatrix.norm, ZornVec3.dot, Fin.sum_univ_three]
  ring

theorem tiltedPositive_trace (s : ℝ) (x : ZornVec3 ℝ) :
    trace (tiltedPositive s x) = 0 := by
  simp [tiltedPositive, zornTracelessFlowGen, trace]

theorem tilted_planes_orthogonal (s : ℝ) (x : ZornVec3 ℝ)
    (t r u v : ℝ) :
    polarForm (tiltedPositive s x) (tiltedComplement t r u v) = 0 := by
  simp [polarPair, tiltedPositive, tiltedComplement, zornTracelessFlowGen,
    ZornVec3.dot, Fin.sum_univ_three]
  ring

/-- Two elements of the definite complement have a product outside it. -/
theorem tiltedComplement_not_mul_closed :
    ¬ ∃ t r u v : ℝ,
      ZornVectorMatrix.mul
          (tiltedComplement 0 0 1 0) (tiltedComplement 0 0 0 1) =
        tiltedComplement t r u v := by
  rintro ⟨t, r, u, v, h⟩
  have ha := congrArg (fun X : ZornVectorMatrix ℝ => X.a) h
  have hb := congrArg (fun X : ZornVectorMatrix ℝ => X.b) h
  have hv := congrArg (fun X : ZornVectorMatrix ℝ => X.v 0) h
  norm_num [tiltedComplement, ZornVectorMatrix.mul, ZornVec3.dot,
    ZornVec3.cross, Fin.sum_univ_three] at ha hb hv
  linarith

/-- Vanishing of the positive twisted form forces every native coordinate to vanish. -/
theorem cartanForm_self_eq_zero_iff (X : ZornVectorMatrix ℝ) :
    cartanForm X X = 0 ↔ X = 0 := by
  constructor
  · intro h
    rw [cartanForm_coordinates] at h
    simp only [ZornVec3.dot, Fin.sum_univ_three, ← pow_two] at h
    have ha_nonneg := sq_nonneg X.a
    have hb_nonneg := sq_nonneg X.b
    have hv0_nonneg := sq_nonneg (X.v 0)
    have hv1_nonneg := sq_nonneg (X.v 1)
    have hv2_nonneg := sq_nonneg (X.v 2)
    have hw0_nonneg := sq_nonneg (X.w 0)
    have hw1_nonneg := sq_nonneg (X.w 1)
    have hw2_nonneg := sq_nonneg (X.w 2)
    have ha : X.a = 0 := sq_eq_zero_iff.mp (by linarith)
    have hb : X.b = 0 := sq_eq_zero_iff.mp (by linarith)
    have hv0 : X.v 0 = 0 := sq_eq_zero_iff.mp (by linarith)
    have hv1 : X.v 1 = 0 := sq_eq_zero_iff.mp (by linarith)
    have hv2 : X.v 2 = 0 := sq_eq_zero_iff.mp (by linarith)
    have hw0 : X.w 0 = 0 := sq_eq_zero_iff.mp (by linarith)
    have hw1 : X.w 1 = 0 := sq_eq_zero_iff.mp (by linarith)
    have hw2 : X.w 2 = 0 := sq_eq_zero_iff.mp (by linarith)
    apply ZornVectorMatrix.ext
    · exact ha
    · funext i
      fin_cases i
      · exact hv0
      · exact hv1
      · exact hv2
    · funext i
      fin_cases i
      · exact hw0
      · exact hw1
      · exact hw2
    · exact hb
  · rintro rfl
    exact map_zero (cartanForm 0)

/-- Strict positivity holds on every nonzero vector of the actual Zorn carrier. -/
theorem cartanForm_strictPos (X : ZornVectorMatrix ℝ) (hX : X ≠ 0) :
    0 < cartanForm X X := by
  by_contra h
  apply hX
  apply (cartanForm_self_eq_zero_iff X).mp
  have hn := cartanForm_nonneg X
  linarith

theorem norm_pos_of_sigma_fixed (X : ZornVectorMatrix ℝ)
    (hσ : sigma X = X) (hX : X ≠ 0) : 0 < norm X := by
  have hp := cartanForm_strictPos X hX
  simpa only [cartanForm_apply, hσ, polarForm_self] using hp

theorem norm_neg_of_sigma_anti_fixed (X : ZornVectorMatrix ℝ)
    (hσ : sigma X = -X) (hX : X ≠ 0) : norm X < 0 := by
  have hp := cartanForm_strictPos X hX
  have hn : 0 < -norm X := by
    simpa only [cartanForm_apply, hσ, map_neg, polarForm_self] using hp
  linarith

/-- Three vector probes and the remaining scalar probe characterize the entire
orthogonal locus of the tilted family. -/
theorem orthogonal_iff_tiltedComplement (X : ZornVectorMatrix ℝ) :
    (∀ (s : ℝ) (x : ZornVec3 ℝ), polarForm (tiltedPositive s x) X = 0) ↔
      ∃ t r u v : ℝ, X = tiltedComplement t r u v := by
  constructor
  · intro h
    have hw (i : Fin 3) : X.w i = -X.v i := by
      have hi := h 0 (ZornVec3.basis i)
      fin_cases i <;>
        norm_num [polarForm_apply, polarPair, tiltedPositive,
          zornTracelessFlowGen, ZornVec3.basis, ZornVec3.dot,
          Fin.sum_univ_three] at hi ⊢ <;>
        linarith
    have hwv : X.w = -X.v := by
      funext i
      exact hw i
    have hrel : 5 * (X.b - X.a) + 6 * X.v 0 = 0 := by
      have hk := h 1 (0 : ZornVec3 ℝ)
      norm_num [polarForm_apply, polarPair, tiltedPositive,
        zornTracelessFlowGen, ZornVec3.dot, Fin.sum_univ_three, hwv] at hk
      linarith
    refine ⟨(X.a + X.b) / 2, (2 / 3 : ℝ) * (X.a - X.b),
      X.v 1, X.v 2, ?_⟩
    ext i
    · simp [tiltedComplement] <;> ring
    · fin_cases i
      · norm_num [tiltedComplement]
        linarith [hrel]
      · simp [tiltedComplement]
      · simp [tiltedComplement]
    · fin_cases i
      · norm_num [tiltedComplement, hwv]
        linarith [hrel]
      · simp [tiltedComplement, hwv]
      · simp [tiltedComplement, hwv]
    · simp [tiltedComplement] <;> ring
  · rintro ⟨t, r, u, v, hX⟩ s x
    rw [hX]
    exact tilted_planes_orthogonal s x t r u v

/-- A fixed member of the tilted family detects the product of two orthogonal
vectors, so the product is outside the actual orthogonal locus. -/
theorem tiltedComplement_product_pairing :
    polarForm (tiltedPositive 1 (0 : ZornVec3 ℝ))
        (ZornVectorMatrix.mul
          (tiltedComplement 0 0 1 0) (tiltedComplement 0 0 0 1)) =
      (-3 / 4 : ℝ) := by
  norm_num [polarForm_apply, polarPair, tiltedPositive, tiltedComplement,
    zornTracelessFlowGen, ZornVectorMatrix.mul, ZornVec3.dot,
    ZornVec3.cross, Fin.sum_univ_three]

/-- The full orthogonal locus, rather than only the displayed parameter range,
fails closure under the owner-defined Zorn multiplication. -/
theorem tilted_orthogonal_locus_not_mul_closed :
    ¬ (∀ X Y : ZornVectorMatrix ℝ,
      (∀ (s : ℝ) (x : ZornVec3 ℝ), polarForm (tiltedPositive s x) X = 0) →
      (∀ (s : ℝ) (x : ZornVec3 ℝ), polarForm (tiltedPositive s x) Y = 0) →
      ∀ (s : ℝ) (x : ZornVec3 ℝ),
        polarForm (tiltedPositive s x) (ZornVectorMatrix.mul X Y) = 0) := by
  intro h
  have hz := h (tiltedComplement 0 0 1 0) (tiltedComplement 0 0 0 1)
    (fun s x => tilted_planes_orthogonal s x 0 0 1 0)
    (fun s x => tilted_planes_orthogonal s x 0 0 0 1)
    1 (0 : ZornVec3 ℝ)
  rw [tiltedComplement_product_pairing] at hz
  norm_num at hz

end InfoGeometry.Canonical.ZornCartanInvolution
