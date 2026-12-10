/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.AlbertCayleyDickson
import Mathlib.Tactic
set_option autoImplicit false

/-!
# Krein congruence transport for the Albert pair product

The operator-metric product on `AlbertStep` is transported by left
multiplication on the lateral coordinate. The exact compatibility condition
is the usual star-congruence of the two metrics. The converse is witnessed
already by the square of the unit lateral vector, so this condition is
necessary as well as sufficient for this transport map to preserve products.

This module concerns the existing two-coordinate `AlbertStep` carrier and its
`mulKrein` operation. It does not assert an associative matrix embedding or a
full chiral symmetry classification.
-/

namespace InfoGeometry.Canonical.AlbertCayleyDickson.AlbertStep

variable {F A : Type*} [CommRing F] [Ring A] [Algebra F A] [StarRing A]

/-- Act on the lateral coordinate by an invertible base-algebra element. -/
def kreinLift (u : Aˣ) {γ : F} (x : AlbertStep F A γ) : AlbertStep F A γ :=
  ⟨x.p, (u : A) * x.q⟩

/-- Composition of lateral gauge actions follows multiplication of the
implementing units, in the same order as composition of functions. -/
theorem kreinLift_comp (v u : Aˣ) {γ : F} (x : AlbertStep F A γ) :
    kreinLift v (kreinLift u x) = kreinLift (v * u) x := by
  ext <;> simp [kreinLift, mul_assoc]

/-- A star-congruence of metrics makes the lateral gauge action intertwine the
corresponding operator-metric Cayley--Dickson products. -/
theorem kreinLift_mulKrein
    {γ : F} (u : Aˣ) (ΩA ΩB : A)
    (hΩ : star (u : A) * ΩB * (u : A) = ΩA)
    (x y : AlbertStep F A γ) :
    kreinLift u (mulKrein ΩA x y) =
      mulKrein ΩB (kreinLift u x) (kreinLift u y) := by
  ext
  · simp only [kreinLift, mulKrein]
    calc
      x.p * y.p + star y.q * ΩA * x.q =
          x.p * y.p + star y.q * (star (u : A) * ΩB * (u : A)) * x.q := by rw [← hΩ]
      _ = x.p * y.p + star ((u : A) * y.q) * ΩB * ((u : A) * x.q) := by
            simp only [star_mul]
            noncomm_ring
  · simp only [kreinLift, mulKrein]
    noncomm_ring

/-- The congruence equation is forced if the lateral gauge action preserves
the product of the unit lateral vector with itself. This gives a sharp
necessary-and-sufficient test on that generator. -/
theorem kreinLift_lateralUnit_square_iff
    {γ : F} (u : Aˣ) (ΩA ΩB : A) :
    kreinLift u (mulKrein ΩA (⟨0, 1⟩ : AlbertStep F A γ)
        (⟨0, 1⟩ : AlbertStep F A γ)) =
      mulKrein ΩB
        (kreinLift u (⟨0, 1⟩ : AlbertStep F A γ))
        (kreinLift u (⟨0, 1⟩ : AlbertStep F A γ)) ↔
      star (u : A) * ΩB * (u : A) = ΩA := by
  constructor
  · intro h
    have hp := congrArg AlbertStep.p h
    simpa [kreinLift, mulKrein] using hp.symm
  · intro h
    ext <;> simp [kreinLift, mulKrein, h]

/-- A nonzero conjugation commutator gives an associator witness for the
operator-metric product. The witness is independent of the chosen metric. -/
theorem mulKrein_nonassociative_of_conj_commutator
    {γ : F} (Ω p : A)
    (hp : star p * p ≠ p * star p) :
    ∃ x y z : AlbertStep F A γ,
      mulKrein Ω (mulKrein Ω x y) z ≠
        mulKrein Ω x (mulKrein Ω y z) := by
  let x : AlbertStep F A γ := ⟨star p, 0⟩
  let y : AlbertStep F A γ := ⟨p, 0⟩
  let z : AlbertStep F A γ := ⟨0, 1⟩
  refine ⟨x, y, z, ?_⟩
  intro h
  have hq := congrArg AlbertStep.q h
  have hdefect :
      (mulKrein Ω (mulKrein Ω x y) z).q -
          (mulKrein Ω x (mulKrein Ω y z)).q =
        star p * p - p * star p := by
    simpa [x, y, z] using
      (mulKrein_assoc_conj_embed_q (γ := γ) Ω p (⟨0, 1⟩ : AlbertStep F A γ))
  have hzero :
      (mulKrein Ω (mulKrein Ω x y) z).q -
          (mulKrein Ω x (mulKrein Ω y z)).q = 0 :=
    sub_eq_zero.mpr hq
  rw [hdefect] at hzero
  exact hp (sub_eq_zero.mp hzero)

/-- A nonzero associator in `mulKrein` rules out an injective multiplicative
map to any associative semigroup. This is conditional on the displayed
conjugation commutator being nonzero; noncommutativity of the base ring alone
is not assumed to imply that condition. -/
theorem no_injective_mulKrein_map_to_associative
    {B : Type*} [Semigroup B] {γ : F} (Ω p : A)
    (hp : star p * p ≠ p * star p) :
    ¬ ∃ φ : AlbertStep F A γ → B,
        Function.Injective φ ∧
          (∀ x y : AlbertStep F A γ,
            φ (mulKrein Ω x y) = φ x * φ y) := by
  rintro ⟨φ, hinj, hmul⟩
  obtain ⟨x, y, z, hxyz⟩ := mulKrein_nonassociative_of_conj_commutator (γ := γ) Ω p hp
  apply hxyz
  apply hinj
  calc
    φ (mulKrein Ω (mulKrein Ω x y) z) =
        φ (mulKrein Ω x y) * φ z := hmul _ _
    _ = (φ x * φ y) * φ z := by rw [hmul x y]
    _ = φ x * (φ y * φ z) := mul_assoc _ _ _
    _ = φ x * φ (mulKrein Ω y z) := by rw [← hmul y z]
    _ = φ (mulKrein Ω x (mulKrein Ω y z)) := by
      rw [← hmul x (mulKrein Ω y z)]

end InfoGeometry.Canonical.AlbertCayleyDickson.AlbertStep
