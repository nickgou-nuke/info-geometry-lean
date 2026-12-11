/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib
import InfoGeometry.Physics.NuclearFeshbachReduction
import InfoGeometry.Physics.NuclearFeshbachStarRing
import InfoGeometry.Canonical.KaplanskyKatoGrassmannianBridge

set_option autoImplicit false

/-!
# Feshbach oblique reconstruction and the Kaplansky Grassmannian projection

For a unital C*-algebra carrier, the algebraic Feshbach reconstruction is an
idempotent. Kaplansky's canonical retraction therefore supplies a star
projection with the same principal right ideal. This is a genuine range-level
Grassmannian lift; it does not assert the Okubo polar formula or a unitary
normalization.
-/

noncomputable section

namespace InfoGeometry.Physics.NuclearFeshbachKaplanskyBridge

open InfoGeometry.Physics.NuclearFeshbachStarRing
open InfoGeometry.Canonical.KaplanskyKatoGrassmannianBridge

variable {A : Type*} [CStarAlgebra A]

/-- The orthogonal range projection assigned by Kaplansky's retraction to the
Feshbach reconstruction `P + R * H * P`. -/
def feshbachRangeProjection (P H R : A) : A :=
  cstarKaplanskyProj (waveOperator P H R)

/-- The Kaplansky lift of a supported Feshbach reconstruction is a star
projection. The only Feshbach hypotheses are idempotency of `P` and support of
the resolvent on the complementary left corner. -/
theorem feshbachRangeProjection_isStarProjection (P H R : A)
    (hP : P * P = P) (hQR : (1 - P) * R = R) :
    IsStarProjection (feshbachRangeProjection P H R) := by
  exact cstarKaplanskyProj_isStarProjection
    (feshbach_waveOperator_idempotent P H R hP hQR)

/-- The orthogonal range projection and oblique Feshbach idempotent absorb each
other on opposite sides, as required for equality of their principal right
ideals. -/
theorem feshbachRangeProjection_absorption (P H R : A)
    (hP : P * P = P) (hQR : (1 - P) * R = R) :
    feshbachRangeProjection P H R * waveOperator P H R = waveOperator P H R ∧
      waveOperator P H R * feshbachRangeProjection P H R =
        feshbachRangeProjection P H R := by
  have he : waveOperator P H R * waveOperator P H R = waveOperator P H R :=
    feshbach_waveOperator_idempotent P H R hP hQR
  exact ⟨cstarKaplanskyProj_mul_self he,
    self_mul_cstarKaplanskyProj he⟩

/-- The Kaplansky star projection has exactly the same principal right ideal
as the Feshbach reconstruction. -/
theorem feshbachRangeProjection_principalRange_eq (P H R : A)
    (hP : P * P = P) (hQR : (1 - P) * R = R) :
    Set.range (fun x : A => feshbachRangeProjection P H R * x) =
      Set.range (fun x : A => waveOperator P H R * x) := by
  obtain ⟨hqE, heQ⟩ := feshbachRangeProjection_absorption P H R hP hQR
  apply Set.ext
  intro x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨feshbachRangeProjection P H R * y, by
      simp only [← mul_assoc, heQ]⟩
  · rintro ⟨y, rfl⟩
    exact ⟨waveOperator P H R * y, by
      simp only [← mul_assoc, hqE]⟩

/-- If the Kaplansky range projection of a Feshbach reconstruction is within
norm distance one of the initial star projection, Kato's theorem gives a
unitary conjugating the range projection back to the initial projection. This
is a conditional unitary-orbit result; it is not the Okubo polar formula for
the wave operator. -/
theorem exists_kato_unitary_feshbachRange (P H R : A)
    (hP : IsStarProjection P) (hQR : (1 - P) * R = R)
    (hdist : ‖P - feshbachRangeProjection P H R‖ < 1) :
    ∃ U ∈ unitary A,
      U * feshbachRangeProjection P H R * star U = P := by
  exact exists_kato_unitary_intertwiner hP
    (feshbachRangeProjection_isStarProjection P H R
      hP.isIdempotentElem.eq hQR) hdist

end InfoGeometry.Physics.NuclearFeshbachKaplanskyBridge
