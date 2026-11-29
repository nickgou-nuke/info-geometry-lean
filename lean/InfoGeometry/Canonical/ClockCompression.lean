/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Core.PeirceCompressionDefect
import InfoGeometry.Canonical.FiniteDimensionalCCRNoGo
import Mathlib.Tactic.Abel

/-!
# Clock compression and the finite-dimensional CCR obstruction

An idempotent compression retains products only after including the ordered
excursions through the complementary range. This file derives the corresponding
commutator correction from the Peirce multiplication-defect theorem and realizes
the compressed operators as actual endomorphisms of `LinearMap.range P`.

If the ambient commutator is a nonzero scalar, a nonzero finite-dimensional
compressed range cannot have equal forward and reverse excursion terms. In
particular, those terms cannot both vanish. The ambient space is not assumed
finite-dimensional. No boundedness, spectral projection, or clock dynamics is
asserted: an analytic clock application must supply its idempotent and the
domains on which these algebraic operator identities are defined.
-/

noncomputable section

namespace InfoGeometry.Canonical.ClockCompression

open InfoGeometry.Core.PeirceCompressionDefect

section Ring

variable {A : Type*} [Ring A]

/-- The commutator after compression contains the difference of the two
ordered excursions through the complementary corner. -/
theorem compressed_commutator (p x y : A) (hp : p * p = p) :
    (p * x * p) * (p * y * p) - (p * y * p) * (p * x * p) =
      p * (x * y - y * x) * p -
        p * x * (1 - p) * y * p + p * y * (1 - p) * x * p := by
  have hxy : (p * x * p) * (p * y * p) =
      p * (x * y) * p - p * x * (1 - p) * y * p := by
    rw [← compression_mul_defect p x y hp]
    abel
  have hyx : (p * y * p) * (p * x * p) =
      p * (y * x) * p - p * y * (1 - p) * x * p := by
    rw [← compression_mul_defect p y x hp]
    abel
  rw [hxy, hyx]
  noncomm_ring

/-- Equality of the two ordered excursions is sufficient for compression
to preserve the ambient commutator. -/
theorem compressed_commutator_of_balanced_excursions
    (p x y : A) (hp : p * p = p)
    (hbalanced : p * x * (1 - p) * y * p = p * y * (1 - p) * x * p) :
    (p * x * p) * (p * y * p) - (p * y * p) * (p * x * p) =
      p * (x * y - y * x) * p := by
  rw [compressed_commutator p x y hp, hbalanced]
  abel

end Ring

section Range

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]

/-- A compressed operator acts on the actual range of the projection,
with codomain restriction supplied by the final application of `P`. -/
def compressionOnRange (P X : Module.End K E) : Module.End K (LinearMap.range P) :=
  P.rangeRestrict.comp (X.comp P.range.subtype)

@[simp] theorem coe_compressionOnRange_apply
    (P X : Module.End K E) (v : LinearMap.range P) :
    ((compressionOnRange P X v : LinearMap.range P) : E) = P (X v) := rfl

theorem projector_apply_apply (P : Module.End K E) (hP : P * P = P) (v : E) :
    P (P v) = P v := by
  simpa only [Module.End.mul_apply] using
    congrArg (fun T : Module.End K E => T v) hP

theorem projector_apply_range
    (P : Module.End K E) (hP : P * P = P) (v : LinearMap.range P) :
    P (v : E) = (v : E) := by
  obtain ⟨v, w, rfl⟩ := v
  exact projector_apply_apply P hP w

/-- The corner scalar relation is an actual scalar CCR on the range carrier. -/
theorem range_commutator_of_corner_commutator
    (P X Y : Module.End K E) (hP : P * P = P) (c : K)
    (hcorner : (P * X * P) * (P * Y * P) - (P * Y * P) * (P * X * P) =
      c • P) :
    compressionOnRange P X * compressionOnRange P Y -
        compressionOnRange P Y * compressionOnRange P X =
      c • (1 : Module.End K (LinearMap.range P)) := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  have h := congrArg (fun T : Module.End K E => T (v : E)) hcorner
  change P (X (P (Y (v : E)))) - P (Y (P (X (v : E)))) = c • (v : E)
  simpa only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    projector_apply_apply P hP, projector_apply_range P hP] using h

/-- Balanced excursions transport an ambient scalar CCR to the actual
compressed range. No invariance hypothesis for `X` or `Y` is required. -/
theorem range_commutator_of_balanced_excursions
    (P X Y : Module.End K E) (hP : P * P = P) (c : K)
    (hCCR : X * Y - Y * X = c • (1 : Module.End K E))
    (hbalanced : P * X * (1 - P) * Y * P = P * Y * (1 - P) * X * P) :
    compressionOnRange P X * compressionOnRange P Y -
        compressionOnRange P Y * compressionOnRange P X =
      c • (1 : Module.End K (LinearMap.range P)) := by
  apply range_commutator_of_corner_commutator P X Y hP c
  rw [compressed_commutator_of_balanced_excursions P X Y hP hbalanced, hCCR]
  simp only [mul_smul_comm, mul_one, smul_mul_assoc, hP]

/-- Vanishing ordered excursions are a sufficient special case. -/
theorem range_commutator_of_zero_excursions
    (P X Y : Module.End K E) (hP : P * P = P) (c : K)
    (hCCR : X * Y - Y * X = c • (1 : Module.End K E))
    (hXY : P * X * (1 - P) * Y * P = 0)
    (hYX : P * Y * (1 - P) * X * P = 0) :
    compressionOnRange P X * compressionOnRange P Y -
        compressionOnRange P Y * compressionOnRange P X =
      c • (1 : Module.End K (LinearMap.range P)) :=
  range_commutator_of_balanced_excursions P X Y hP c hCCR (hXY.trans hYX.symm)

/-- A nonzero projection has a nontrivial actual range. -/
theorem nontrivial_range_of_ne_zero (P : Module.End K E) (hP : P ≠ 0) :
    Nontrivial (LinearMap.range P) := by
  have hex : ∃ v : E, P v ≠ 0 := by
    by_contra! h
    apply hP
    ext v
    exact h v
  obtain ⟨v, hv⟩ := hex
  refine ⟨⟨⟨P v, ⟨v, rfl⟩⟩, 0, ?_⟩⟩
  intro h
  exact hv (congrArg Subtype.val h)

variable [CharZero K]

/-- An ambient nonzero scalar CCR forces unequal ordered excursions for
every nonzero finite-rank idempotent. The trace obstruction is applied to
endomorphisms of `range P`, even when the ambient space is infinite-dimensional. -/
theorem excursions_ne_of_finiteDimensional_range
    (P X Y : Module.End K E) [FiniteDimensional K (LinearMap.range P)]
    (hP : P * P = P) (hPne : P ≠ 0) (c : K) (hc : c ≠ 0)
    (hCCR : X * Y - Y * X = c • (1 : Module.End K E)) :
    P * X * (1 - P) * Y * P ≠ P * Y * (1 - P) * X * P := by
  let : Nontrivial (LinearMap.range P) := nontrivial_range_of_ne_zero P hPne
  intro hbalanced
  exact FiniteDimensionalCCRNoGo.commutator_ne_scalar_smul_one
    (compressionOnRange P X) (compressionOnRange P Y) c hc
    (range_commutator_of_balanced_excursions P X Y hP c hCCR hbalanced)

/-- In particular, a finite clock compression cannot erase both excursion
terms while retaining a nonzero ambient scalar CCR. -/
theorem not_both_excursions_zero_of_finiteDimensional_range
    (P X Y : Module.End K E) [FiniteDimensional K (LinearMap.range P)]
    (hP : P * P = P) (hPne : P ≠ 0) (c : K) (hc : c ≠ 0)
    (hCCR : X * Y - Y * X = c • (1 : Module.End K E)) :
    ¬ (P * X * (1 - P) * Y * P = 0 ∧ P * Y * (1 - P) * X * P = 0) := by
  rintro ⟨hXY, hYX⟩
  exact excursions_ne_of_finiteDimensional_range P X Y hP hPne c hc hCCR
    (hXY.trans hYX.symm)

end Range

end InfoGeometry.Canonical.ClockCompression
