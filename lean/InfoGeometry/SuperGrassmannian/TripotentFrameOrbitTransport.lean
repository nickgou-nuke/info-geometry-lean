/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Category.Pointed
import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.Data.Matrix.Basic
import InfoGeometry.SuperGrassmannian.TripotentFrameHomogeneousOrbit

/-!
# Frame-Orbit Transport Theorem for Unital Ring Equivalences

Given a unital ring equivalence `e : A ≃+* B` carrying a `TripotentFrame A` `F₁`
to `F₂ : TripotentFrame B` (`e F₁.Pp = F₂.Pp` and `e F₁.Pm = F₂.Pm`):
1. `unitEquivOfRingEquiv e : Aˣ ≃* Bˣ` maps unit groups isomorphically;
2. `stabilizer_iff_map_stabilizer` proves the isotropy subgroups correspond;
3. `orbitQuotientEquiv` induces an equivalence of the left-coset sets
   `(Aˣ ⧸ MulAction.stabilizer Aˣ F₁) ≃ (Bˣ ⧸ MulAction.stabilizer Bˣ F₂)`;
   it does not claim an isomorphism of quotient groups, since these stabilizers need not be normal;
4. `map_gradeP2`, `map_gradeP1`, `map_grade0`, `map_gradeM1`, `map_gradeM2` prove
   exact preservation of all five Peirce grades.
5. `tripotentFrameOrbitFunctor` sends the category of framed unital rings and frame-preserving
   ring equivalences to pointed unit-conjugacy orbits.
-/

set_option autoImplicit false

namespace InfoGeometry.SuperGrassmannian.TripotentFrameOrbitTransport

open InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare
open InfoGeometry.SuperGrassmannian.TripotentFrameHomogeneousOrbit

section FrameTransport

variable {A B : Type*} [Ring A] [Ring B]

/-- Predicate that a unital ring equivalence `e : A ≃+* B` maps `F₁` to `F₂`. -/
def MapsFrame (e : A ≃+* B) (F₁ : TripotentFrame A) (F₂ : TripotentFrame B) : Prop :=
  e F₁.Pp = F₂.Pp ∧ e F₁.Pm = F₂.Pm

/-- Unital ring equivalence `e : A ≃+* B` induces a group isomorphism `Aˣ ≃* Bˣ`. -/
def unitEquivOfRingEquiv (e : A ≃+* B) : Aˣ ≃* Bˣ :=
  Units.mapEquiv e.toMulEquiv

@[simp]
theorem coe_unitEquivOfRingEquiv (e : A ≃+* B) (g : Aˣ) :
    ((unitEquivOfRingEquiv e g : Bˣ) : B) = e (g : A) := rfl

@[simp]
theorem unitEquivOfRingEquiv_map_inv (e : A ≃+* B) (g : Aˣ) :
    unitEquivOfRingEquiv e (g⁻¹) = (unitEquivOfRingEquiv e g)⁻¹ :=
  (unitEquivOfRingEquiv e).map_inv g

@[simp]
theorem coe_unitEquivOfRingEquiv_inv (e : A ≃+* B) (g : Aˣ) :
    (((unitEquivOfRingEquiv e g)⁻¹ : Bˣ) : B) = e ((g⁻¹ : Aˣ) : A) := by
  rw [← unitEquivOfRingEquiv_map_inv]
  exact coe_unitEquivOfRingEquiv e (g⁻¹)

/-- Transport the two idempotents of a frame along a unital ring equivalence. -/
def mapTripotentFrame (e : A ≃+* B) (F : TripotentFrame A) : TripotentFrame B where
  Pp := e F.Pp
  Pm := e F.Pm
  hpp := by
    calc
      e F.Pp * e F.Pp = e (F.Pp * F.Pp) := (map_mul e _ _).symm
      _ = e F.Pp := by rw [F.hpp]
  hmm := by
    calc
      e F.Pm * e F.Pm = e (F.Pm * F.Pm) := (map_mul e _ _).symm
      _ = e F.Pm := by rw [F.hmm]
  hpm := by
    calc
      e F.Pp * e F.Pm = e (F.Pp * F.Pm) := (map_mul e _ _).symm
      _ = 0 := by rw [F.hpm, map_zero]
  hmp := by
    calc
      e F.Pm * e F.Pp = e (F.Pm * F.Pp) := (map_mul e _ _).symm
      _ = 0 := by rw [F.hmp, map_zero]

private theorem frame_ext {C : Type*} [Ring C] {F G : TripotentFrame C}
    (hPp : F.Pp = G.Pp) (hPm : F.Pm = G.Pm) : F = G := by
  cases F with
  | mk Fp Fm hpp hmm hpm hmp =>
    cases G with
    | mk Gp Gm hpp' hmm' hpm' hmp' =>
      cases hPp
      cases hPm
      rfl

/-- A frame-preserving ring equivalence identifies the transported frames. -/
theorem mapTripotentFrame_eq_of_mapsFrame (e : A ≃+* B)
    (F₁ : TripotentFrame A) (F₂ : TripotentFrame B)
    (he : MapsFrame e F₁ F₂) : mapTripotentFrame e F₁ = F₂ := by
  apply frame_ext
  · exact he.1
  · exact he.2

/-- Frame transport is compatible with composition of unital ring equivalences. -/
theorem mapTripotentFrame_trans {C : Type*} [Ring C]
    (e₁ : A ≃+* B) (e₂ : B ≃+* C) (F : TripotentFrame A) :
    mapTripotentFrame (e₁.trans e₂) F = mapTripotentFrame e₂ (mapTripotentFrame e₁ F) := by
  apply frame_ext <;> rfl

/-- The frame-preservation condition composes along ring equivalences. -/
theorem mapsFrame_trans {C : Type*} [Ring C]
    (e₁ : A ≃+* B) (e₂ : B ≃+* C)
    (F₁ : TripotentFrame A) (F₂ : TripotentFrame B) (F₃ : TripotentFrame C)
    (he₁ : MapsFrame e₁ F₁ F₂) (he₂ : MapsFrame e₂ F₂ F₃) :
    MapsFrame (e₁.trans e₂) F₁ F₃ := by
  constructor
  · change e₂ (e₁ F₁.Pp) = F₃.Pp
    rw [he₁.1, he₂.1]
  · change e₂ (e₁ F₁.Pm) = F₃.Pm
    rw [he₁.2, he₂.2]

@[simp] theorem mapTripotentFrame_gradeP2 (e : A ≃+* B)
    (F : TripotentFrame A) (X : A) :
    (mapTripotentFrame e F).gradeP2 (e X) = e (F.gradeP2 X) := by
  simp [TripotentFrame.gradeP2, mapTripotentFrame]

@[simp] theorem mapTripotentFrame_gradeP1 (e : A ≃+* B)
    (F : TripotentFrame A) (X : A) :
    (mapTripotentFrame e F).gradeP1 (e X) = e (F.gradeP1 X) := by
  simp [TripotentFrame.gradeP1, TripotentFrame.P0, mapTripotentFrame]

@[simp] theorem mapTripotentFrame_grade0 (e : A ≃+* B)
    (F : TripotentFrame A) (X : A) :
    (mapTripotentFrame e F).grade0 (e X) = e (F.grade0 X) := by
  simp [TripotentFrame.grade0, TripotentFrame.P0, mapTripotentFrame]

@[simp] theorem mapTripotentFrame_gradeM1 (e : A ≃+* B)
    (F : TripotentFrame A) (X : A) :
    (mapTripotentFrame e F).gradeM1 (e X) = e (F.gradeM1 X) := by
  simp [TripotentFrame.gradeM1, TripotentFrame.P0, mapTripotentFrame]

@[simp] theorem mapTripotentFrame_gradeM2 (e : A ≃+* B)
    (F : TripotentFrame A) (X : A) :
    (mapTripotentFrame e F).gradeM2 (e X) = e (F.gradeM2 X) := by
  simp [TripotentFrame.gradeM2, mapTripotentFrame]

/-- Transporting a conjugated frame is the same as conjugating the transported frame. -/
theorem mapTripotentFrame_conjugateFrame (e : A ≃+* B) (g : Aˣ)
    (F : TripotentFrame A) :
    mapTripotentFrame e (conjugateFrame g F) =
      conjugateFrame (unitEquivOfRingEquiv e g) (mapTripotentFrame e F) := by
  apply frame_ext
  · simp [mapTripotentFrame, conjugateFrame]
  · simp [mapTripotentFrame, conjugateFrame]

section GradePreservation

variable (e : A ≃+* B) (F₁ : TripotentFrame A) (F₂ : TripotentFrame B)

theorem map_P0 (he : MapsFrame e F₁ F₂) : e F₁.P0 = F₂.P0 := by
  unfold TripotentFrame.P0
  rw [map_sub, map_sub, map_one, he.1, he.2]

theorem map_gradeP2 (he : MapsFrame e F₁ F₂) (X : A) :
    e (F₁.gradeP2 X) = F₂.gradeP2 (e X) := by
  unfold TripotentFrame.gradeP2
  rw [map_mul, map_mul, he.1, he.2]

theorem map_gradeP1 (he : MapsFrame e F₁ F₂) (X : A) :
    e (F₁.gradeP1 X) = F₂.gradeP1 (e X) := by
  unfold TripotentFrame.gradeP1
  rw [map_add, map_mul, map_mul, map_mul, map_mul, he.1, he.2, map_P0 e F₁ F₂ he]

theorem map_grade0 (he : MapsFrame e F₁ F₂) (X : A) :
    e (F₁.grade0 X) = F₂.grade0 (e X) := by
  unfold TripotentFrame.grade0
  rw [map_add, map_add, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul,
    he.1, he.2, map_P0 e F₁ F₂ he]

theorem map_gradeM1 (he : MapsFrame e F₁ F₂) (X : A) :
    e (F₁.gradeM1 X) = F₂.gradeM1 (e X) := by
  unfold TripotentFrame.gradeM1
  rw [map_add, map_mul, map_mul, map_mul, map_mul, he.1, he.2, map_P0 e F₁ F₂ he]

theorem map_gradeM2 (he : MapsFrame e F₁ F₂) (X : A) :
    e (F₁.gradeM2 X) = F₂.gradeM2 (e X) := by
  unfold TripotentFrame.gradeM2
  rw [map_mul, map_mul, he.1, he.2]

end GradePreservation

section OrbitAndStabilizerTransport

attribute [local instance] conjugationAction

/-- The frame transport intertwines the conjugation actions of the two unit groups. -/
theorem mapTripotentFrame_smul (e : A ≃+* B) (g : Aˣ) (F : TripotentFrame A) :
    mapTripotentFrame e (g • F) = unitEquivOfRingEquiv e g • mapTripotentFrame e F := by
  change mapTripotentFrame e (conjugateFrame g F) =
    conjugateFrame (unitEquivOfRingEquiv e g) (mapTripotentFrame e F)
  exact mapTripotentFrame_conjugateFrame e g F

/-- The basepoint of a frame orbit, represented by the original frame. -/
def orbitBasepoint (F : TripotentFrame A) : MulAction.orbit Aˣ F :=
  ⟨F, MulAction.mem_orbit_iff.mpr ⟨1, by simp⟩⟩

/-- Transport a point of a frame orbit by applying the ring equivalence to its frame. -/
noncomputable def orbitMap (e : A ≃+* B) (F₁ : TripotentFrame A)
    (F₂ : TripotentFrame B) (he : MapsFrame e F₁ F₂) :
    MulAction.orbit Aˣ F₁ → MulAction.orbit Bˣ F₂ := fun x => by
  classical
  refine ⟨mapTripotentFrame e x.1, ?_⟩
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp x.2
  rw [← hg, mapTripotentFrame_smul, mapTripotentFrame_eq_of_mapsFrame e F₁ F₂ he]
  exact MulAction.mem_orbit_iff.mpr ⟨unitEquivOfRingEquiv e g, rfl⟩

@[simp] theorem orbitMap_val (e : A ≃+* B) (F₁ : TripotentFrame A)
    (F₂ : TripotentFrame B) (he : MapsFrame e F₁ F₂)
    (x : MulAction.orbit Aˣ F₁) :
    (orbitMap e F₁ F₂ he x).1 = mapTripotentFrame e x.1 := rfl

/-- The orbit transport sends the distinguished frame to the distinguished frame. -/
theorem orbitMap_basepoint (e : A ≃+* B) (F₁ : TripotentFrame A)
    (F₂ : TripotentFrame B) (he : MapsFrame e F₁ F₂) :
    orbitMap e F₁ F₂ he (orbitBasepoint F₁) = orbitBasepoint F₂ := by
  apply Subtype.ext
  exact mapTripotentFrame_eq_of_mapsFrame e F₁ F₂ he

/-- The frame-orbit map for the identity ring equivalence is the identity. -/
theorem orbitMap_refl (F : TripotentFrame A) (x : MulAction.orbit Aˣ F) :
    orbitMap (RingEquiv.refl A) F F ⟨rfl, rfl⟩ x = x := by
  apply Subtype.ext
  apply frame_ext <;> rfl

/-- Frame-orbit transport is compatible with composition. -/
theorem orbitMap_trans {C : Type*} [Ring C]
    (e₁ : A ≃+* B) (e₂ : B ≃+* C)
    (F₁ : TripotentFrame A) (F₂ : TripotentFrame B) (F₃ : TripotentFrame C)
    (he₁ : MapsFrame e₁ F₁ F₂) (he₂ : MapsFrame e₂ F₂ F₃)
    (x : MulAction.orbit Aˣ F₁) :
    orbitMap (e₁.trans e₂) F₁ F₃ (mapsFrame_trans e₁ e₂ F₁ F₂ F₃ he₁ he₂) x =
      orbitMap e₂ F₂ F₃ he₂ (orbitMap e₁ F₁ F₂ he₁ x) := by
  apply Subtype.ext
  exact mapTripotentFrame_trans e₁ e₂ x.1

/-- A frame-preserving ring equivalence induces a pointed equivalence of its frame orbits. -/
noncomputable def orbitMapEquiv (e : A ≃+* B) (F₁ : TripotentFrame A)
    (F₂ : TripotentFrame B) (he : MapsFrame e F₁ F₂) :
    MulAction.orbit Aˣ F₁ ≃ MulAction.orbit Bˣ F₂ where
  toFun := orbitMap e F₁ F₂ he
  invFun := orbitMap e.symm F₂ F₁ (by
    constructor
    · calc
        e.symm F₂.Pp = e.symm (e F₁.Pp) := congrArg e.symm he.1.symm
        _ = F₁.Pp := by simp
    · calc
        e.symm F₂.Pm = e.symm (e F₁.Pm) := congrArg e.symm he.2.symm
        _ = F₁.Pm := by simp)
  left_inv x := by
    apply Subtype.ext
    change mapTripotentFrame e.symm (mapTripotentFrame e x.1) = x.1
    apply frame_ext <;> simp [mapTripotentFrame]
  right_inv x := by
    apply Subtype.ext
    change mapTripotentFrame e (mapTripotentFrame e.symm x.1) = x.1
    apply frame_ext <;> simp [mapTripotentFrame]

/-- **Stabilizer Correspondence:**
Under `e : A ≃+* B` mapping `F₁` to `F₂`, `g ∈ Stab(F₁)` iff `e(g) ∈ Stab(F₂)`. -/
theorem stabilizer_iff_map_stabilizer
    (e : A ≃+* B) (F₁ : TripotentFrame A) (F₂ : TripotentFrame B)
    (he : MapsFrame e F₁ F₂) (g : Aˣ) :
    g ∈ MulAction.stabilizer Aˣ F₁ ↔
      unitEquivOfRingEquiv e g ∈ MulAction.stabilizer Bˣ F₂ := by
  rw [stabilizer_iff_commutes_with_projectors F₁ g,
    stabilizer_iff_commutes_with_projectors F₂ (unitEquivOfRingEquiv e g)]
  simp only [coe_unitEquivOfRingEquiv, ← he.1, ← he.2, ← map_mul]
  exact ⟨fun ⟨hp, hm⟩ => ⟨congrArg e hp, congrArg e hm⟩,
    fun ⟨hp, hm⟩ => ⟨e.injective hp, e.injective hm⟩⟩

/-- The image of the source isotropy subgroup is exactly the target isotropy subgroup. -/
theorem stabilizer_map_eq
    (e : A ≃+* B) (F₁ : TripotentFrame A) (F₂ : TripotentFrame B)
    (he : MapsFrame e F₁ F₂) :
    (MulAction.stabilizer Aˣ F₁).map (unitEquivOfRingEquiv e).toMonoidHom =
      MulAction.stabilizer Bˣ F₂ := by
  ext h
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact (stabilizer_iff_map_stabilizer e F₁ F₂ he g).mp hg
  · intro hh
    refine ⟨(unitEquivOfRingEquiv e).symm h, ?_,
      (unitEquivOfRingEquiv e).apply_symm_apply h⟩
    exact (stabilizer_iff_map_stabilizer e F₁ F₂ he
      ((unitEquivOfRingEquiv e).symm h)).mpr (by simpa using hh)

/-- **Homogeneous Orbit-Quotient Equivalence:**
Canonical equivalence `(Aˣ ⧸ Stab(F₁)) ≃ (Bˣ ⧸ Stab(F₂))` induced by `unitEquivOfRingEquiv e`,
equivariant with respect to the unit-group isomorphism. -/
noncomputable def orbitQuotientEquiv
    (e : A ≃+* B) (F₁ : TripotentFrame A) (F₂ : TripotentFrame B)
    (he : MapsFrame e F₁ F₂) :
    (Aˣ ⧸ MulAction.stabilizer Aˣ F₁) ≃ (Bˣ ⧸ MulAction.stabilizer Bˣ F₂) := by
  let φ := unitEquivOfRingEquiv e
  refine
    { toFun := Quotient.map' φ ?_
      invFun := Quotient.map' φ.symm ?_
      left_inv := ?_
      right_inv := ?_ }
  · intro a b hab
    rw [QuotientGroup.leftRel_apply] at hab ⊢
    have hmem :=
      (stabilizer_iff_map_stabilizer e F₁ F₂ he (a⁻¹ * b)).mp hab
    simpa only [map_inv, map_mul] using hmem
  · intro a b hab
    rw [QuotientGroup.leftRel_apply] at hab ⊢
    have hmem : φ (φ.symm (a⁻¹ * b)) ∈ MulAction.stabilizer Bˣ F₂ := by
      simpa only [φ.apply_symm_apply] using hab
    have hsrc :=
      (stabilizer_iff_map_stabilizer e F₁ F₂ he (φ.symm (a⁻¹ * b))).mpr hmem
    simpa only [map_inv, map_mul] using hsrc
  · intro x
    induction x using Quotient.inductionOn' with
    | h g =>
      change (φ.symm (φ g) : Aˣ ⧸ MulAction.stabilizer Aˣ F₁) = _
      exact congrArg (fun h : Aˣ => (h : Aˣ ⧸ MulAction.stabilizer Aˣ F₁))
        (φ.symm_apply_apply g)
  · intro x
    induction x using Quotient.inductionOn' with
    | h g =>
      change (φ (φ.symm g) : Bˣ ⧸ MulAction.stabilizer Bˣ F₂) = _
      exact congrArg (fun h : Bˣ => (h : Bˣ ⧸ MulAction.stabilizer Bˣ F₂))
        (φ.apply_symm_apply g)

@[simp]
theorem orbitQuotientEquiv_mk
    (e : A ≃+* B) (F₁ : TripotentFrame A) (F₂ : TripotentFrame B)
    (he : MapsFrame e F₁ F₂) (g : Aˣ) :
    orbitQuotientEquiv e F₁ F₂ he (QuotientGroup.mk g) =
      QuotientGroup.mk (unitEquivOfRingEquiv e g) := rfl

/-- **Equivariance of the Induced Quotient Map:**
`orbitQuotientEquiv` intertwines the left multiplication action of `Aˣ` and `Bˣ`. -/
theorem orbitQuotientEquiv_smul
    (e : A ≃+* B) (F₁ : TripotentFrame A) (F₂ : TripotentFrame B)
    (he : MapsFrame e F₁ F₂) (g : Aˣ) (x : Aˣ ⧸ MulAction.stabilizer Aˣ F₁) :
    orbitQuotientEquiv e F₁ F₂ he (g • x) =
      (unitEquivOfRingEquiv e g) • orbitQuotientEquiv e F₁ F₂ he x := by
  induction x using Quotient.inductionOn with
  | h k =>
    rw [MulAction.Quotient.smul_mk, orbitQuotientEquiv_mk,
      orbitQuotientEquiv_mk, MulAction.Quotient.smul_mk]
    exact congrArg QuotientGroup.mk ((unitEquivOfRingEquiv e).map_mul g k)

/-- **Orbit Equivalence:**
Induces `MulAction.orbit Aˣ F₁ ≃ MulAction.orbit Bˣ F₂` via the homogeneous quotient equivalence. -/
noncomputable def orbitEquiv
    (e : A ≃+* B) (F₁ : TripotentFrame A) (F₂ : TripotentFrame B)
    (he : MapsFrame e F₁ F₂) :
    MulAction.orbit Aˣ F₁ ≃ MulAction.orbit Bˣ F₂ :=
  (orbitEquivHomogeneousQuotient F₁).trans
    ((orbitQuotientEquiv e F₁ F₂ he).trans (homogeneousQuotientEquivOrbit F₂))

end OrbitAndStabilizerTransport

section FrameAlgebraCategory

universe u

attribute [local instance] conjugationAction

/-- A unital ring equipped with a fixed pair of orthogonal idempotents. -/
structure TripotentFrameAlgebraObj where
  A : Type u
  [ringInst : Ring A]
  frame : TripotentFrame A

attribute [instance] TripotentFrameAlgebraObj.ringInst

/-- Two matrix units used to witness that the concrete frame carrier is genuinely
noncommutative. -/
def matrix3E01 : Matrix (Fin 3) (Fin 3) ℤ := !![0, 1, 0; 0, 0, 0; 0, 0, 0]

def matrix3E10 : Matrix (Fin 3) (Fin 3) ℤ := !![0, 0, 0; 1, 0, 0; 0, 0, 0]

theorem matrix3_matrixUnits_do_not_commute :
    matrix3E01 * matrix3E10 ≠ matrix3E10 * matrix3E01 := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℤ => M 0 0) h
  have hone : (1 : ℤ) = 0 := by
    simpa [matrix3E01, matrix3E10, Matrix.mul_apply, Fin.sum_univ_three] using h00
  exact one_ne_zero hone

/-- A concrete three-corner matrix algebra witnesses that the frame category has a
nonzero object with all three Peirce sectors present. -/
def matrix3FrameAlgebraObj : TripotentFrameAlgebraObj where
  A := Matrix (Fin 3) (Fin 3) ℤ
  ringInst := inferInstance
  frame :=
    { Pp := !![1, 0, 0; 0, 0, 0; 0, 0, 0]
      Pm := !![0, 0, 0; 0, 0, 0; 0, 0, 1]
      hpp := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_three]
      hmm := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_three]
      hpm := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_three]
      hmp := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_three] }

instance instInhabitedTripotentFrameAlgebraObj :
    Inhabited TripotentFrameAlgebraObj := ⟨matrix3FrameAlgebraObj⟩

theorem matrix3FrameAlgebraObj_has_three_nonzero_sectors :
    matrix3FrameAlgebraObj.frame.Pp ≠ 0 ∧
      matrix3FrameAlgebraObj.frame.P0 ≠ 0 ∧
      matrix3FrameAlgebraObj.frame.Pm ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℤ => M 0 0) h
    change (1 : ℤ) = 0 at h00
    exact one_ne_zero h00
  · intro h
    have h11 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℤ => M 1 1) h
    change (1 : ℤ) = 0 at h11
    exact one_ne_zero h11
  · intro h
    have h22 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℤ => M 2 2) h
    change (1 : ℤ) = 0 at h22
    exact one_ne_zero h22

/-- Morphisms are unital ring equivalences that transport the distinguished frame. -/
structure TripotentFrameAlgebraHom (X Y : TripotentFrameAlgebraObj.{u}) where
  toRingEquiv : X.A ≃+* Y.A
  mapsFrame : MapsFrame toRingEquiv X.frame Y.frame

namespace TripotentFrameAlgebraHom

@[ext]
theorem ext {X Y : TripotentFrameAlgebraObj.{u}}
    {f g : TripotentFrameAlgebraHom X Y} (h : f.toRingEquiv = g.toRingEquiv) : f = g := by
  cases f
  cases g
  cases h
  rfl

def id (X : TripotentFrameAlgebraObj.{u}) : TripotentFrameAlgebraHom X X where
  toRingEquiv := RingEquiv.refl X.A
  mapsFrame := ⟨rfl, rfl⟩

def matrix3FrameAlgebraIdentity :
    TripotentFrameAlgebraHom matrix3FrameAlgebraObj matrix3FrameAlgebraObj :=
  id matrix3FrameAlgebraObj

instance instInhabitedEndo (X : TripotentFrameAlgebraObj.{u}) :
    Inhabited (TripotentFrameAlgebraHom X X) := ⟨id X⟩

def comp {X Y Z : TripotentFrameAlgebraObj.{u}}
    (f : TripotentFrameAlgebraHom X Y) (g : TripotentFrameAlgebraHom Y Z) :
    TripotentFrameAlgebraHom X Z where
  toRingEquiv := f.toRingEquiv.trans g.toRingEquiv
  mapsFrame := mapsFrame_trans f.toRingEquiv g.toRingEquiv
    X.frame Y.frame Z.frame f.mapsFrame g.mapsFrame

end TripotentFrameAlgebraHom

instance instCategoryTripotentFrameAlgebraObj :
    CategoryTheory.Category.{u, u + 1} TripotentFrameAlgebraObj.{u} where
  Hom X Y := TripotentFrameAlgebraHom X Y
  id X := TripotentFrameAlgebraHom.id X
  comp f g := TripotentFrameAlgebraHom.comp f g
  id_comp f := by
    apply TripotentFrameAlgebraHom.ext
    ext x
    rfl
  comp_id f := by
    apply TripotentFrameAlgebraHom.ext
    ext x
    rfl
  assoc f g h := by
    apply TripotentFrameAlgebraHom.ext
    ext x
    rfl

/-- The frame-preserving unital-equivalence category maps to its pointed unit-conjugacy orbits.
The pointed carrier is the actual orbit subtype from `TripotentFrameHomogeneousOrbit`; its
transitivity is supplied by `orbit_isHomogeneousSpace`, and its action compatibility is proved
by `orbitQuotientEquiv_smul` and `mapTripotentFrame_smul`. -/
noncomputable def tripotentFrameOrbitFunctor :
    CategoryTheory.Functor TripotentFrameAlgebraObj Pointed where
  obj X := Pointed.of (orbitBasepoint X.frame)
  map {X Y} f :=
    ⟨orbitMap f.toRingEquiv X.frame Y.frame f.mapsFrame,
      orbitMap_basepoint f.toRingEquiv X.frame Y.frame f.mapsFrame⟩
  map_id X := by
    apply Pointed.Hom.ext
    funext x
    exact orbitMap_refl X.frame x
  map_comp {X Y Z} f g := by
    apply Pointed.Hom.ext
    funext x
    exact orbitMap_trans f.toRingEquiv g.toRingEquiv
      X.frame Y.frame Z.frame f.mapsFrame g.mapsFrame x

end FrameAlgebraCategory

#print axioms map_gradeP1
#print axioms stabilizer_iff_map_stabilizer
#print axioms stabilizer_map_eq
#print axioms orbitQuotientEquiv
#print axioms orbitEquiv
#print axioms tripotentFrameOrbitFunctor
#print axioms orbitQuotientEquiv_smul

end FrameTransport

end InfoGeometry.SuperGrassmannian.TripotentFrameOrbitTransport
