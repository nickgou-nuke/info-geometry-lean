/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.AlbertCayleyDickson

/-!
# Scalar Cayley–Dickson equivariance and coordinate transport

This module uses both existing products with their actual conventions.
`AlbertStep.mul` has lateral coordinate `s * p + q * star r`, whereas
`SplitQuaternion.cdMul` has lateral coordinate `star p * s + r * q`.
Conjugating the lateral coordinate transports the first product to the second
at the scalar operator twist `algebraMap F A γ`.

A coefficientwise algebra equivalence preserves the explicit Albert product
when it also preserves the base involution. No associative ring instance is
asserted for either doubled carrier. The raw coordinate transport does not
assert that the doubled involution is antimultiplicative for arbitrary scalar
parameters.
-/

namespace InfoGeometry.Canonical.AlbertCayleyDickson.AlbertStepEquivariance

open SplitQuaternion

variable {F A B C : Type*} [CommRing F]
  [Ring A] [Algebra F A] [StarRing A]
  [Ring B] [Algebra F B] [StarRing B]
  [Ring C] [Algebra F C] [StarRing C]

/-- Coefficientwise transport of the doubled carrier by a base algebra equivalence. -/
def mapEquiv {γ : F} (e : A ≃ₐ[F] B) : AlbertStep F A γ ≃ AlbertStep F B γ where
  toFun x := ⟨e x.p, e x.q⟩
  invFun y := ⟨e.symm y.p, e.symm y.q⟩
  left_inv x := by ext <;> simp
  right_inv y := by ext <;> simp

@[simp] theorem mapEquiv_p {γ : F} (e : A ≃ₐ[F] B) (x : AlbertStep F A γ) :
    (mapEquiv e x).p = e x.p := rfl

@[simp] theorem mapEquiv_q {γ : F} (e : A ≃ₐ[F] B) (x : AlbertStep F A γ) :
    (mapEquiv e x).q = e x.q := rfl

@[simp] theorem mapEquiv_zero {γ : F} (e : A ≃ₐ[F] B) :
    mapEquiv e (0 : AlbertStep F A γ) = 0 := by
  ext <;> simp [mapEquiv]

@[simp] theorem mapEquiv_one {γ : F} (e : A ≃ₐ[F] B) :
    mapEquiv e (1 : AlbertStep F A γ) = 1 := by
  ext <;> simp [mapEquiv]

@[simp] theorem mapEquiv_add {γ : F} (e : A ≃ₐ[F] B) (x y : AlbertStep F A γ) :
    mapEquiv e (x + y) = mapEquiv e x + mapEquiv e y := by
  ext <;> simp [mapEquiv]

@[simp] theorem mapEquiv_sub {γ : F} (e : A ≃ₐ[F] B) (x y : AlbertStep F A γ) :
    mapEquiv e (x - y) = mapEquiv e x - mapEquiv e y := by
  ext <;> simp [mapEquiv]

/-- Preservation of the actual explicit product; star compatibility is a stated hypothesis. -/
theorem mapEquiv_mul {γ : F} (e : A ≃ₐ[F] B)
    (hstar : ∀ a : A, e (star a) = star (e a)) (x y : AlbertStep F A γ) :
    mapEquiv e (AlbertStep.mul x y) =
      AlbertStep.mul (mapEquiv e x) (mapEquiv e y) := by
  ext <;> simp [mapEquiv, AlbertStep.mul, Algebra.smul_def, hstar]

/-- Coefficientwise star preservation transports the Albert involution. -/
theorem mapEquiv_conj {γ : F} (e : A ≃ₐ[F] B)
    (hstar : ∀ a : A, e (star a) = star (e a)) (x : AlbertStep F A γ) :
    mapEquiv e (AlbertStep.conj x) = AlbertStep.conj (mapEquiv e x) := by
  ext <;> simp [mapEquiv, AlbertStep.conj, hstar]

@[simp] theorem mapEquiv_doublingGamma {γ : F} (e : A ≃ₐ[F] B)
    (x : AlbertStep F A γ) :
    mapEquiv e (AlbertStep.doublingGamma x) =
      AlbertStep.doublingGamma (mapEquiv e x) := by
  ext <;> simp [mapEquiv, AlbertStep.doublingGamma]

@[simp] theorem mapEquiv_basePart {γ : F} (e : A ≃ₐ[F] B) (x : AlbertStep F A γ) :
    mapEquiv e (AlbertStep.basePart x) = AlbertStep.basePart (mapEquiv e x) := by
  ext <;> simp [mapEquiv, AlbertStep.basePart]

@[simp] theorem mapEquiv_lateralPart {γ : F} (e : A ≃ₐ[F] B) (x : AlbertStep F A γ) :
    mapEquiv e (AlbertStep.lateralPart x) = AlbertStep.lateralPart (mapEquiv e x) := by
  ext <;> simp [mapEquiv, AlbertStep.lateralPart]

@[simp] theorem mapEquiv_refl {γ : F} (x : AlbertStep F A γ) :
    mapEquiv (AlgEquiv.refl : A ≃ₐ[F] A) x = x := by
  ext <;> rfl

/-- Composition follows the ordinary `AlgEquiv.trans` order. -/
@[simp] theorem mapEquiv_trans {γ : F} (e : A ≃ₐ[F] B) (f : B ≃ₐ[F] C)
    (x : AlbertStep F A γ) :
    mapEquiv (e.trans f) x = mapEquiv f (mapEquiv e x) := by
  ext <;> rfl

@[simp] theorem mapEquiv_symm_apply {γ : F} (e : A ≃ₐ[F] B)
    (x : AlbertStep F A γ) :
    mapEquiv e.symm (mapEquiv e x) = x := by
  ext <;> simp [mapEquiv]

/-- The two established Cayley–Dickson carriers differ by conjugating the lateral coordinate. -/
def scalarCoordinateEquiv {γ : F} : AlbertStep F A γ ≃ OpCayleyDickson A where
  toFun x := ⟨x.p, star x.q⟩
  invFun z := ⟨z.x, star z.y⟩
  left_inv x := by ext <;> simp
  right_inv z := by ext <;> simp

@[simp] theorem scalarCoordinateEquiv_x {γ : F} (x : AlbertStep F A γ) :
    (scalarCoordinateEquiv x).x = x.p := rfl

@[simp] theorem scalarCoordinateEquiv_y {γ : F} (x : AlbertStep F A γ) :
    (scalarCoordinateEquiv x).y = star x.q := rfl

@[simp] theorem scalarCoordinateEquiv_zero {γ : F} :
    scalarCoordinateEquiv (0 : AlbertStep F A γ) = 0 := by
  ext <;> simp [scalarCoordinateEquiv]

@[simp] theorem scalarCoordinateEquiv_one {γ : F} :
    scalarCoordinateEquiv (1 : AlbertStep F A γ) = 1 := by
  ext <;> simp [scalarCoordinateEquiv]

@[simp] theorem scalarCoordinateEquiv_add {γ : F} (x y : AlbertStep F A γ) :
    scalarCoordinateEquiv (x + y) = scalarCoordinateEquiv x + scalarCoordinateEquiv y := by
  ext <;> simp [scalarCoordinateEquiv, star_add]

/-- Exact product transport to the existing operator-twisted product at a scalar twist. -/
theorem scalarCoordinateEquiv_mul {γ : F} (x y : AlbertStep F A γ) :
    scalarCoordinateEquiv (AlbertStep.mul x y) =
      cdMul (algebraMap F A γ) (scalarCoordinateEquiv x) (scalarCoordinateEquiv y) := by
  ext <;>
    simp [scalarCoordinateEquiv, AlbertStep.mul, cdMul, Algebra.smul_def,
      star_add, star_mul]

/-- The coordinate equivalence intertwines the two explicit involutions. -/
theorem scalarCoordinateEquiv_conj {γ : F} (x : AlbertStep F A γ) :
    scalarCoordinateEquiv (AlbertStep.conj x) = cdConj (scalarCoordinateEquiv x) := by
  ext <;> simp [scalarCoordinateEquiv, AlbertStep.conj, cdConj]

/-- The scalar doubling grading is the existing operator Galois sign flip in these coordinates. -/
theorem scalarCoordinateEquiv_grading {γ : F} (x : AlbertStep F A γ) :
    scalarCoordinateEquiv (AlbertStep.doublingGamma x) =
      cdGaloisZ2 (scalarCoordinateEquiv x) := by
  ext <;> simp [scalarCoordinateEquiv, AlbertStep.doublingGamma, cdGaloisZ2]

/-- Naturality of the convention bridge with respect to a star-compatible base equivalence. -/
theorem scalarCoordinateEquiv_mapEquiv {γ : F} (e : A ≃ₐ[F] B)
    (hstar : ∀ a : A, e (star a) = star (e a)) (x : AlbertStep F A γ) :
    scalarCoordinateEquiv (mapEquiv e x) =
      (⟨e (scalarCoordinateEquiv x).x, e (scalarCoordinateEquiv x).y⟩ :
        OpCayleyDickson B) := by
  ext <;> simp [scalarCoordinateEquiv, mapEquiv, hstar]

end InfoGeometry.Canonical.AlbertCayleyDickson.AlbertStepEquivariance
