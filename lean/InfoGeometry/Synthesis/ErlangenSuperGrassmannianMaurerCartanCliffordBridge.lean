/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Algebra.SuperGrassmannianClifford
import InfoGeometry.Categorical.Erlangen2FunctorOntology
import InfoGeometry.Categorical.ErlangenNOperatorFrechetBridge
import InfoGeometry.Clifford.Cl11SplitTowerMatrixEquiv
import InfoGeometry.OperatorAlgebra.MaurerCartanTower
import InfoGeometry.Optics.OperatorDerivationForms
import InfoGeometry.SuperGrassmannian.TripotentFrameHomogeneousOrbit
import InfoGeometry.SuperGrassmannian.TripotentFrameOrbitTransport
import Mathlib.Analysis.Matrix.Normed
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Noncommutative Erlangen frames, Maurer--Cartan forms, and the split Clifford tower

At stage `n`, the operator algebra is the actual three-sector matrix algebra
`Mat₃(Clsplit n)`.  Its diagonal Peirce idempotents define a tripotent frame,
and its unit group acts on that frame by the conjugation action of
`TripotentFrameHomogeneousOrbit`.  The isometric inclusion
`Clsplit n →ₐ[ℝ] Clsplit (n+1)` induces a unital map of these operator algebras.
We prove that this map carries the frame, all five Peirce grades, and the
corresponding frame orbit to the next stage.

The same maps form a tower of noncommutative Maurer--Cartan stages.  Its
compatible `TowerForm` operations work in every degree `r`; the unit
left-logarithmic form is proved flat at every stage.  We also specialize the
existing Erlangen commutator `NOperatorForm` to the three frame idempotents and
prove its naturality along the Clifford tower.  Finally, the existing
Clifford-to-exterior map is lifted entrywise and proved to preserve the
transported Clifford geometric product.  The exterior wedge product remains a
separate operation.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Synthesis.ErlangenSuperGrassmannianMaurerCartanCliffordBridge

open InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare
open InfoGeometry.Categorical.Erlangen2FunctorOntology
open InfoGeometry.Categorical.ErlangenNOperatorFrechetBridge
open InfoGeometry.Categorical.FiveGradedSuperalgebraCategory
open InfoGeometry.OperatorAlgebra.MaurerCartanTower
open InfoGeometry.SuperGrassmannian.TripotentFrameHomogeneousOrbit
open InfoGeometry.SuperGrassmannian.TripotentFrameOrbitTransport
open InfoGeometry.Algebra.SuperGrassmannianClifford
open InfoGeometry.Optics.OperatorDerivationForms
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-! ## The concrete operator carrier and its three Peirce sectors -/

/-- The noncommutative operator carrier at Clifford stage `n`. -/
abbrev CliffordOperatorCarrier (n : ℕ) :=
  GLThreeSector 1 1 1 (InfoGeometry.CliffordTower.Clsplit n)

/-- The exterior carrier at Clifford stage `n`, used only with its transported
Clifford geometric product below. -/
abbrev ExteriorOperatorCarrier (n : ℕ) :=
  GLThreeSector 1 1 1 (SplitExteriorStage n)

/-- The actual tripotent frame of the three-sector Clifford operator algebra. -/
def cliffordTripotentFrame (n : ℕ) : TripotentFrame (CliffordOperatorCarrier n) :=
  splitPeirceEquivTripotent (CliffordOperatorCarrier n)
    (noncommThreeSectorFrame (InfoGeometry.CliffordTower.Clsplit n))

@[simp] theorem cliffordTripotentFrame_Pp (n : ℕ) :
    (cliffordTripotentFrame n).Pp = sectorPp 1 1 1
      (InfoGeometry.CliffordTower.Clsplit n) := rfl

@[simp] theorem cliffordTripotentFrame_Pm (n : ℕ) :
    (cliffordTripotentFrame n).Pm = sectorPm 1 1 1
      (InfoGeometry.CliffordTower.Clsplit n) := rfl

@[simp] theorem cliffordTripotentFrame_P0 (n : ℕ) :
    (cliffordTripotentFrame n).P0 = sectorP0 1 1 1
      (InfoGeometry.CliffordTower.Clsplit n) := by
  change (splitPeirceEquivTripotent _
      (noncommThreeSectorFrame (InfoGeometry.CliffordTower.Clsplit n))).P0 = _
  rw [splitPeirceEquivTripotent_P0, noncommThreeSectorFrame_P0]

/-! ## Ring-hom transport of frames and their homogeneous orbits -/

/-- Transport an orthogonal-idempotent frame along an arbitrary unital ring
homomorphism. -/
def ringHomTripotentFrame {A B : Type*} [Ring A] [Ring B]
    (f : A →+* B) (F : TripotentFrame A) : TripotentFrame B where
  Pp := f F.Pp
  Pm := f F.Pm
  hpp := by
    calc
      f F.Pp * f F.Pp = f (F.Pp * F.Pp) := (map_mul f _ _).symm
      _ = f F.Pp := congrArg f F.hpp
  hmm := by
    calc
      f F.Pm * f F.Pm = f (F.Pm * F.Pm) := (map_mul f _ _).symm
      _ = f F.Pm := congrArg f F.hmm
  hpm := by
    calc
      f F.Pp * f F.Pm = f (F.Pp * F.Pm) := (map_mul f _ _).symm
      _ = 0 := by rw [F.hpm, map_zero]
  hmp := by
    calc
      f F.Pm * f F.Pp = f (F.Pm * F.Pp) := (map_mul f _ _).symm
      _ = 0 := by rw [F.hmp, map_zero]

private theorem tripotentFrame_ext {A : Type*} [Ring A]
    {F G : TripotentFrame A} (hPp : F.Pp = G.Pp) (hPm : F.Pm = G.Pm) : F = G := by
  cases F with
  | mk Fp Fm hpp hmm hpm hmp =>
    cases G with
    | mk Gp Gm hpp' hmm' hpm' hmp' =>
      simp only at hPp hPm
      subst Fp
      subst Fm
      rfl

@[simp] theorem ringHomTripotentFrame_P0 {A B : Type*} [Ring A] [Ring B]
    (f : A →+* B) (F : TripotentFrame A) :
    (ringHomTripotentFrame f F).P0 = f F.P0 := by
  simp [ringHomTripotentFrame, TripotentFrame.P0]

theorem ringHomTripotentFrame_gradeP2 {A B : Type*} [Ring A] [Ring B]
    (f : A →+* B) (F : TripotentFrame A) (X : A) :
    f (F.gradeP2 X) = (ringHomTripotentFrame f F).gradeP2 (f X) := by
  simp [TripotentFrame.gradeP2, ringHomTripotentFrame]

theorem ringHomTripotentFrame_gradeP1 {A B : Type*} [Ring A] [Ring B]
    (f : A →+* B) (F : TripotentFrame A) (X : A) :
    f (F.gradeP1 X) = (ringHomTripotentFrame f F).gradeP1 (f X) := by
  simp [TripotentFrame.gradeP1, TripotentFrame.P0, ringHomTripotentFrame]

theorem ringHomTripotentFrame_grade0 {A B : Type*} [Ring A] [Ring B]
    (f : A →+* B) (F : TripotentFrame A) (X : A) :
    f (F.grade0 X) = (ringHomTripotentFrame f F).grade0 (f X) := by
  simp [TripotentFrame.grade0, TripotentFrame.P0, ringHomTripotentFrame]

theorem ringHomTripotentFrame_gradeM1 {A B : Type*} [Ring A] [Ring B]
    (f : A →+* B) (F : TripotentFrame A) (X : A) :
    f (F.gradeM1 X) = (ringHomTripotentFrame f F).gradeM1 (f X) := by
  simp [TripotentFrame.gradeM1, TripotentFrame.P0, ringHomTripotentFrame]

theorem ringHomTripotentFrame_gradeM2 {A B : Type*} [Ring A] [Ring B]
    (f : A →+* B) (F : TripotentFrame A) (X : A) :
    f (F.gradeM2 X) = (ringHomTripotentFrame f F).gradeM2 (f X) := by
  simp [TripotentFrame.gradeM2, ringHomTripotentFrame]

local instance tripotentFrameConjugationAction {A : Type*} [Ring A] :
    MulAction Aˣ (TripotentFrame A) :=
  InfoGeometry.SuperGrassmannian.TripotentFrameHomogeneousOrbit.conjugationAction

theorem ringHomTripotentFrame_conjugateFrame {A B : Type*} [Ring A] [Ring B]
    (f : A →+* B) (g : Aˣ) (F : TripotentFrame A) :
    ringHomTripotentFrame f (conjugateFrame g F) =
      conjugateFrame (Units.map f.toMonoidHom g) (ringHomTripotentFrame f F) := by
  apply tripotentFrame_ext
  · simp [ringHomTripotentFrame, conjugateFrame, Units.coe_map, Units.coe_map_inv,
      map_mul]
  · simp [ringHomTripotentFrame, conjugateFrame, Units.coe_map, Units.coe_map_inv,
      map_mul]

/-- The induced map on actual conjugacy orbits for a unital ring homomorphism.
Unlike transport by a ring equivalence, this is a map and makes no bijectivity
claim. -/
noncomputable def ringHomOrbitMap {A B : Type*} [Ring A] [Ring B]
    (f : A →+* B) (F : TripotentFrame A) :
    MulAction.orbit Aˣ F → MulAction.orbit Bˣ (ringHomTripotentFrame f F) := by
  classical
  intro x
  refine ⟨ringHomTripotentFrame f x.1, ?_⟩
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp x.2
  rw [← hg]
  change ringHomTripotentFrame f (conjugateFrame g F) ∈
    MulAction.orbit Bˣ (ringHomTripotentFrame f F)
  rw [ringHomTripotentFrame_conjugateFrame]
  exact MulAction.mem_orbit_iff.mpr ⟨Units.map f.toMonoidHom g, rfl⟩

@[simp] theorem ringHomOrbitMap_val {A B : Type*} [Ring A] [Ring B]
    (f : A →+* B) (F : TripotentFrame A) (x : MulAction.orbit Aˣ F) :
    (ringHomOrbitMap f F x).1 = ringHomTripotentFrame f x.1 := rfl

@[simp] theorem ringHomOrbitMap_basepoint {A B : Type*} [Ring A] [Ring B]
    (f : A →+* B) (F : TripotentFrame A) :
    ringHomOrbitMap f F (orbitBasepoint F) = orbitBasepoint (ringHomTripotentFrame f F) := by
  apply Subtype.ext
  rw [ringHomOrbitMap_val]
  rfl

/-- Frame transport commutes with composition of unital ring homomorphisms. -/
theorem ringHomTripotentFrame_comp {A B C : Type*}
    [Ring A] [Ring B] [Ring C] (f : A →+* B) (g : B →+* C)
    (F : TripotentFrame A) :
    ringHomTripotentFrame (g.comp f) F =
      ringHomTripotentFrame g (ringHomTripotentFrame f F) := by
  apply tripotentFrame_ext <;> rfl

/-- The induced maps on conjugacy orbits compose exactly; this is the
point-set functoriality of noncommutative frame-orbit transport. -/
theorem ringHomOrbitMap_comp {A B C : Type*}
    [Ring A] [Ring B] [Ring C] (f : A →+* B) (g : B →+* C)
    (F : TripotentFrame A) (x : MulAction.orbit Aˣ F) :
    ringHomOrbitMap (g.comp f) F x =
      ringHomOrbitMap g (ringHomTripotentFrame f F) (ringHomOrbitMap f F x) := by
  apply Subtype.ext
  rw [ringHomOrbitMap_val, ringHomOrbitMap_val]
  exact ringHomTripotentFrame_comp f g x.1

/-! ## The Clifford-stage algebra map and the super-Grassmannian orbit maps -/

/-- Entrywise unital algebra map induced by the existing split Clifford-stage
inclusion. -/
def cliffordSectorAlgMap (n : ℕ) :
    CliffordOperatorCarrier n →ₐ[ℝ] CliffordOperatorCarrier (n + 1) :=
  (InfoGeometry.Algebra.SuperGrassmannianClifford.splitStageCliffordMap n).mapMatrix

/-- Its underlying ring homomorphism. -/
def cliffordSectorRingHom (n : ℕ) :
    CliffordOperatorCarrier n →+* CliffordOperatorCarrier (n + 1) :=
  (cliffordSectorAlgMap n).toRingHom

@[simp] theorem cliffordSectorAlgMap_sectorPp (n : ℕ) :
    cliffordSectorAlgMap n (sectorPp 1 1 1 (InfoGeometry.CliffordTower.Clsplit n)) =
      sectorPp 1 1 1 (InfoGeometry.CliffordTower.Clsplit (n + 1)) := by
  simp [cliffordSectorAlgMap, sectorPp]

@[simp] theorem cliffordSectorAlgMap_sectorP0 (n : ℕ) :
    cliffordSectorAlgMap n (sectorP0 1 1 1 (InfoGeometry.CliffordTower.Clsplit n)) =
      sectorP0 1 1 1 (InfoGeometry.CliffordTower.Clsplit (n + 1)) := by
  simp [cliffordSectorAlgMap, sectorP0]

@[simp] theorem cliffordSectorAlgMap_sectorPm (n : ℕ) :
    cliffordSectorAlgMap n (sectorPm 1 1 1 (InfoGeometry.CliffordTower.Clsplit n)) =
      sectorPm 1 1 1 (InfoGeometry.CliffordTower.Clsplit (n + 1)) := by
  simp [cliffordSectorAlgMap, sectorPm]

theorem cliffordSectorRingHom_frame (n : ℕ) :
    ringHomTripotentFrame (cliffordSectorRingHom n) (cliffordTripotentFrame n) =
      cliffordTripotentFrame (n + 1) := by
  apply tripotentFrame_ext
  · change cliffordSectorAlgMap n ((cliffordTripotentFrame n).Pp) = _
    rw [cliffordTripotentFrame_Pp, cliffordTripotentFrame_Pp]
    exact cliffordSectorAlgMap_sectorPp n
  · change cliffordSectorAlgMap n ((cliffordTripotentFrame n).Pm) = _
    rw [cliffordTripotentFrame_Pm, cliffordTripotentFrame_Pm]
    exact cliffordSectorAlgMap_sectorPm n

theorem cliffordSectorAlgMap_gradeP2 (n : ℕ) (X : CliffordOperatorCarrier n) :
    cliffordSectorAlgMap n ((cliffordTripotentFrame n).gradeP2 X) =
      (cliffordTripotentFrame (n + 1)).gradeP2 (cliffordSectorAlgMap n X) := by
  rw [← cliffordSectorRingHom_frame]
  exact ringHomTripotentFrame_gradeP2 (cliffordSectorRingHom n)
    (cliffordTripotentFrame n) X

theorem cliffordSectorAlgMap_gradeP1 (n : ℕ) (X : CliffordOperatorCarrier n) :
    cliffordSectorAlgMap n ((cliffordTripotentFrame n).gradeP1 X) =
      (cliffordTripotentFrame (n + 1)).gradeP1 (cliffordSectorAlgMap n X) := by
  rw [← cliffordSectorRingHom_frame]
  exact ringHomTripotentFrame_gradeP1 (cliffordSectorRingHom n)
    (cliffordTripotentFrame n) X

theorem cliffordSectorAlgMap_grade0 (n : ℕ) (X : CliffordOperatorCarrier n) :
    cliffordSectorAlgMap n ((cliffordTripotentFrame n).grade0 X) =
      (cliffordTripotentFrame (n + 1)).grade0 (cliffordSectorAlgMap n X) := by
  rw [← cliffordSectorRingHom_frame]
  exact ringHomTripotentFrame_grade0 (cliffordSectorRingHom n)
    (cliffordTripotentFrame n) X

theorem cliffordSectorAlgMap_gradeM1 (n : ℕ) (X : CliffordOperatorCarrier n) :
    cliffordSectorAlgMap n ((cliffordTripotentFrame n).gradeM1 X) =
      (cliffordTripotentFrame (n + 1)).gradeM1 (cliffordSectorAlgMap n X) := by
  rw [← cliffordSectorRingHom_frame]
  exact ringHomTripotentFrame_gradeM1 (cliffordSectorRingHom n)
    (cliffordTripotentFrame n) X

theorem cliffordSectorAlgMap_gradeM2 (n : ℕ) (X : CliffordOperatorCarrier n) :
    cliffordSectorAlgMap n ((cliffordTripotentFrame n).gradeM2 X) =
      (cliffordTripotentFrame (n + 1)).gradeM2 (cliffordSectorAlgMap n X) := by
  rw [← cliffordSectorRingHom_frame]
  exact ringHomTripotentFrame_gradeM2 (cliffordSectorRingHom n)
    (cliffordTripotentFrame n) X

/-- The split Clifford inclusion induces a map of the actual tripotent-frame
orbits. -/
noncomputable def cliffordFrameOrbitStep (n : ℕ) :
    MulAction.orbit (CliffordOperatorCarrier n)ˣ (cliffordTripotentFrame n) →
      MulAction.orbit (CliffordOperatorCarrier (n + 1))ˣ
        (cliffordTripotentFrame (n + 1)) := by
  classical
  intro x
  refine ⟨ringHomTripotentFrame (cliffordSectorRingHom n) x.1, ?_⟩
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp x.2
  rw [← hg]
  change ringHomTripotentFrame (cliffordSectorRingHom n)
      (conjugateFrame g (cliffordTripotentFrame n)) ∈
    MulAction.orbit (CliffordOperatorCarrier (n + 1))ˣ
      (cliffordTripotentFrame (n + 1))
  rw [ringHomTripotentFrame_conjugateFrame, cliffordSectorRingHom_frame]
  exact MulAction.mem_orbit_iff.mpr
    ⟨Units.map (cliffordSectorRingHom n).toMonoidHom g, rfl⟩

@[simp] theorem cliffordFrameOrbitStep_val (n : ℕ)
    (x : MulAction.orbit (CliffordOperatorCarrier n)ˣ (cliffordTripotentFrame n)) :
    (cliffordFrameOrbitStep n x).1 =
      ringHomTripotentFrame (cliffordSectorRingHom n) x.1 := rfl

/-- The split Clifford stage inclusion sends the distinguished orbit point to
the distinguished point at the next stage. -/
@[simp] theorem cliffordFrameOrbitStep_basepoint (n : ℕ) :
    cliffordFrameOrbitStep n (orbitBasepoint (cliffordTripotentFrame n)) =
      orbitBasepoint (cliffordTripotentFrame (n + 1)) := by
  apply Subtype.ext
  rw [cliffordFrameOrbitStep_val]
  exact cliffordSectorRingHom_frame n

/-! ## The Maurer--Cartan tower of noncommutative Clifford operators -/

/-- Maurer--Cartan stage on the `n`-th noncommutative super-Grassmannian
operator algebra, with the inner commutator action. -/
abbrev cliffordMaurerCartanStage (n : ℕ) : MaurerCartanStage ℝ where
  A := CliffordOperatorCarrier n
  lane := innerAlgLieActionLane ℝ (CliffordOperatorCarrier n)
  isLeibniz := innerAlgLieActionLane_isLeibniz ℝ (CliffordOperatorCarrier n)

/-- An algebra homomorphism induces a Lie homomorphism for the commutator
Lie brackets on its source and target associative algebras. -/
private def algHomToCommutatorLieHom {A B : Type*} [Ring A] [Ring B]
    [Algebra ℝ A] [Algebra ℝ B] (f : A →ₐ[ℝ] B) : A →ₗ⁅ℝ⁆ B where
  toFun := f
  map_add' := map_add f
  map_smul' r a := by
    change f (r • a) = r • f a
    simp only [Algebra.smul_def, map_mul, f.commutes]
  map_lie' := by
    intro x y
    change f (x * y - y * x) = f x * f y - f y * f x
    simp only [map_sub, map_mul]

/-- The existing split Clifford tower, equipped stagewise with the genuine
inner-action Maurer--Cartan complex. -/
def cliffordMaurerCartanTower : MaurerCartanTower ℝ where
  stage := cliffordMaurerCartanStage
  step n :=
    { algHom := cliffordSectorRingHom n
      map_smul' := fun r X => by
        change cliffordSectorAlgMap n (r • X) = r • cliffordSectorAlgMap n X
        exact map_smul (cliffordSectorAlgMap n) r X
      lieHom := algHomToCommutatorLieHom (cliffordSectorAlgMap n)
      intertwine := by
        intro X Y
        change cliffordSectorRingHom n X * cliffordSectorRingHom n Y -
            cliffordSectorRingHom n Y * cliffordSectorRingHom n X =
          cliffordSectorRingHom n (X * Y - Y * X)
        simp only [map_sub, map_mul] }

/-- Every degree-`r` compatible form on the concrete Clifford tower; `r` is
the actual Chevalley--Eilenberg degree. -/
abbrev CliffordTowerForm (r : ℕ) :=
  MaurerCartanTower.TowerForm cliffordMaurerCartanTower r

@[simp] theorem cliffordTowerForm_d_atStage {r : ℕ}
    (ω : CliffordTowerForm r) (n : ℕ) :
    (MaurerCartanTower.TowerForm.d ω).atStage n =
      (cliffordMaurerCartanTower.stage n).d r (ω.atStage n) := rfl

@[simp] theorem cliffordTowerForm_wedge_atStage {p q : ℕ}
    (ω : CliffordTowerForm p) (η : CliffordTowerForm q) (n : ℕ) :
    (MaurerCartanTower.TowerForm.wedge ω η).atStage n =
      (cliffordMaurerCartanTower.stage n).wedge (ω.atStage n) (η.atStage n) := rfl

@[simp] theorem cliffordTowerForm_covariantDerivative_atStage {r : ℕ}
    (Γ : CliffordTowerForm 1) (ω : CliffordTowerForm r) (n : ℕ) :
    (MaurerCartanTower.TowerForm.covariantDeriv Γ ω).atStage n =
      (cliffordMaurerCartanTower.stage n).covariantDeriv
        (Γ.atStage n) r (ω.atStage n) := rfl

/-- The left Maurer--Cartan form of a stage-zero unit, transported through all
Clifford stages as one compatible degree-one form. -/
def cliffordUnitThetaL (g₀ : (cliffordMaurerCartanTower.stage 0).Aˣ) :
    CliffordTowerForm 1 :=
  MaurerCartanTower.TowerForm.unitThetaL cliffordMaurerCartanTower g₀

/-- The transported unit Maurer--Cartan form is flat at every Clifford stage. -/
theorem cliffordUnitThetaL_flat
    (g₀ : (cliffordMaurerCartanTower.stage 0).Aˣ) (n : ℕ) :
    (cliffordMaurerCartanTower.stage n).IsFlat
      ((cliffordUnitThetaL g₀).atStage n) :=
  MaurerCartanTower.TowerForm.flat_thetaL cliffordMaurerCartanTower g₀ n

/-- Expanded Maurer--Cartan equation in every stage:
`d θ_L + θ_L ∧ θ_L = 0`. -/
theorem cliffordUnitThetaL_maurerCartan
    (g₀ : (cliffordMaurerCartanTower.stage 0).Aˣ) (n : ℕ) :
    (cliffordMaurerCartanTower.stage n).d 1
        ((cliffordUnitThetaL g₀).atStage n) +
      (cliffordMaurerCartanTower.stage n).wedge
        ((cliffordUnitThetaL g₀).atStage n) ((cliffordUnitThetaL g₀).atStage n) = 0 := by
  simpa [MaurerCartanStage.IsFlat, MaurerCartanStage.curvature,
    MaurerCartanStage.d, MaurerCartanStage.wedge, actionCurvature] using
      cliffordUnitThetaL_flat g₀ n

/-- The all-degree covariant Bianchi identity specializes to each stage of
the Clifford operator tower. -/
theorem cliffordTower_bianchi (Γ : CliffordTowerForm 1) (n : ℕ) :
    (cliffordMaurerCartanTower.stage n).covariantDeriv
      (Γ.atStage n) 2
      ((cliffordMaurerCartanTower.stage n).curvature (Γ.atStage n)) = 0 :=
  (cliffordMaurerCartanTower.stage n).curvature_bianchi (Γ.atStage n)

/-! ## Peirce N-operator forms on the same carrier -/

/-- The three frame observables, in the order `P₊, P₀, P₋`. -/
def cliffordFrameObservables (n : ℕ) (i : Fin 3) : CliffordOperatorCarrier n :=
  if i.val = 0 then sectorPp 1 1 1 (InfoGeometry.CliffordTower.Clsplit n)
  else if i.val = 1 then sectorP0 1 1 1 (InfoGeometry.CliffordTower.Clsplit n)
  else sectorPm 1 1 1 (InfoGeometry.CliffordTower.Clsplit n)

@[simp] theorem cliffordFrameObservables_map (n : ℕ) (i : Fin 3) :
    cliffordSectorAlgMap n (cliffordFrameObservables n i) =
      cliffordFrameObservables (n + 1) i := by
  fin_cases i <;>
    simp [cliffordFrameObservables, cliffordSectorAlgMap, sectorPp, sectorP0, sectorPm]

/-- The actual Erlangen commutator `NOperatorForm` of the three Peirce
observables at stage `n`. -/
def cliffordFrameNOperatorForm (n : ℕ) :
    NOperatorForm 3 (Point := Unit) (Tangent := AssocLie (CliffordOperatorCarrier n))
      (Value := CliffordOperatorCarrier n) :=
  erlangenAdjointNOperatorForm 3 (cliffordFrameObservables n)

@[simp] theorem cliffordFrameNOperatorForm_apply (n : ℕ) (i : Fin 3)
    (x : AssocLie (CliffordOperatorCarrier n)) :
    cliffordFrameNOperatorForm n i () x =
      x.val * cliffordFrameObservables n i - cliffordFrameObservables n i * x.val := rfl

/-- The Peirce `NOperatorForm` is natural under the actual Clifford-stage
operator map. -/
theorem cliffordFrameNOperatorForm_natural (n : ℕ) (i : Fin 3)
    (x : AssocLie (CliffordOperatorCarrier n)) :
    cliffordFrameNOperatorForm (n + 1) i ()
        (AssocLie.mapHom (cliffordSectorAlgMap n).toNonUnitalAlgHom x) =
      cliffordSectorAlgMap n (cliffordFrameNOperatorForm n i () x) := by
  let f := cliffordSectorRingHom n
  change f x.val * cliffordFrameObservables (n + 1) i -
      cliffordFrameObservables (n + 1) i * f x.val =
    f (x.val * cliffordFrameObservables n i - cliffordFrameObservables n i * x.val)
  calc
    f x.val * cliffordFrameObservables (n + 1) i -
        cliffordFrameObservables (n + 1) i * f x.val
      = f x.val * f (cliffordFrameObservables n i) -
        f (cliffordFrameObservables n i) * f x.val := by
          rw [← cliffordFrameObservables_map]
          simp [f, cliffordSectorRingHom]
    _ = f (x.val * cliffordFrameObservables n i) -
        f (cliffordFrameObservables n i * x.val) := by
          rw [← f.map_mul, ← f.map_mul]
    _ = f (x.val * cliffordFrameObservables n i - cliffordFrameObservables n i * x.val) := by
          rw [← f.map_sub]

/-! ## Faithful normed-complex realization and the Fréchet derivative -/

/-- The complex matrix coefficient algebra obtained by scalar-extending the
existing real matrix realization of `Clsplit n`. -/
abbrev ComplexCliffordCoefficient (n : ℕ) :=
  Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ

/-- Three-sector operator carrier after the faithful complex matrix
realization of the split Clifford coefficient algebra. -/
abbrev ComplexCliffordOperatorCarrier (n : ℕ) :=
  GLThreeSector 1 1 1 (ComplexCliffordCoefficient n)

/-- The canonical real-algebra representation of `Clsplit n` on complex
matrices: include the Clifford factor into `Clsplit n ⊗[ℝ] ℂ`, then use the
existing matrix-equivalence owner. -/
noncomputable def cliffordCoefficientComplexification (n : ℕ) :
    InfoGeometry.CliffordTower.Clsplit n →ₐ[ℝ] ComplexCliffordCoefficient n :=
  (InfoGeometry.Clifford.Cl11SplitTowerMatrixEquiv.cliffordTensorEquivMatrix
    n ℂ).toAlgHom.comp
      (Algebra.TensorProduct.includeLeft :
        InfoGeometry.CliffordTower.Clsplit n →ₐ[ℝ]
          InfoGeometry.CliffordTower.Clsplit n ⊗[ℝ] ℂ)

/-- The complexified matrix realization carries the existing Clifford-stage
inclusion to its induced map on complex matrix coefficients. -/
noncomputable def cliffordCoefficientComplexificationStep (n : ℕ) :
    ComplexCliffordCoefficient n →ₐ[ℝ] ComplexCliffordCoefficient (n + 1) :=
  (InfoGeometry.Clifford.Cl11SplitTowerMatrixEquiv.cliffordTensorEquivMatrix
    (n + 1) ℂ).toAlgHom.comp
      ((Algebra.TensorProduct.map
        (InfoGeometry.Algebra.SuperGrassmannianClifford.splitStageCliffordMap n)
        (AlgHom.id ℝ ℂ)).comp
        (InfoGeometry.Clifford.Cl11SplitTowerMatrixEquiv.cliffordTensorEquivMatrix
          n ℂ).symm.toAlgHom)

/-- Complexification and the split Clifford successor map form a commuting
square, by functoriality of scalar extension. -/
theorem cliffordCoefficientComplexification_natural (n : ℕ)
    (x : InfoGeometry.CliffordTower.Clsplit n) :
    cliffordCoefficientComplexification (n + 1)
        (InfoGeometry.Algebra.SuperGrassmannianClifford.splitStageCliffordMap n x) =
      cliffordCoefficientComplexificationStep n
        (cliffordCoefficientComplexification n x) := by
  let E := InfoGeometry.Clifford.Cl11SplitTowerMatrixEquiv.cliffordTensorEquivMatrix
    (n + 1) ℂ
  let Eₙ := InfoGeometry.Clifford.Cl11SplitTowerMatrixEquiv.cliffordTensorEquivMatrix n ℂ
  change E (Algebra.TensorProduct.includeLeft
      (R := ℝ) (S := ℝ)
      (A := InfoGeometry.CliffordTower.Clsplit (n + 1)) (B := ℂ)
      (InfoGeometry.Algebra.SuperGrassmannianClifford.splitStageCliffordMap n x)) =
    E (Algebra.TensorProduct.map
      (InfoGeometry.Algebra.SuperGrassmannianClifford.splitStageCliffordMap n)
      (AlgHom.id ℝ ℂ)
      (Eₙ.symm (Eₙ (Algebra.TensorProduct.includeLeft
        (R := ℝ) (S := ℝ) (A := InfoGeometry.CliffordTower.Clsplit n) (B := ℂ) x))))
  apply congrArg E
  rw [Eₙ.symm_apply_apply]
  simp [Algebra.TensorProduct.includeLeft_apply]

/-- Entrywise extension of the coefficient representation to the
three-sector operator algebra. -/
noncomputable def cliffordSectorComplexification (n : ℕ) :
    CliffordOperatorCarrier n →ₐ[ℝ] ComplexCliffordOperatorCarrier n :=
  (cliffordCoefficientComplexification n).mapMatrix

/-- The induced complex matrix map between successive three-sector carriers. -/
noncomputable def cliffordSectorComplexificationStep (n : ℕ) :
    ComplexCliffordOperatorCarrier n →ₐ[ℝ] ComplexCliffordOperatorCarrier (n + 1) :=
  (cliffordCoefficientComplexificationStep n).mapMatrix

/-- The coefficient representation is injective: scalar extension by `ℂ`
injects the real Clifford algebra, and the matrix equivalence is bijective. -/
theorem cliffordCoefficientComplexification_injective (n : ℕ) :
    Function.Injective (cliffordCoefficientComplexification n) := by
  intro x y hxy
  apply InfoGeometry.Clifford.Cl11SplitTowerMatrixEquiv.includeLeft_injective n ℂ
  exact (InfoGeometry.Clifford.Cl11SplitTowerMatrixEquiv.cliffordTensorEquivMatrix
    n ℂ).injective hxy

/-- The induced three-sector complex matrix representation remains faithful. -/
theorem cliffordSectorComplexification_injective (n : ℕ) :
    Function.Injective (cliffordSectorComplexification n) := by
  intro X Y hXY
  ext i j
  apply cliffordCoefficientComplexification_injective n
  have hentry := congrArg (fun M : ComplexCliffordOperatorCarrier n => M i j) hXY
  simpa [cliffordSectorComplexification] using hentry

/-- The faithful complex matrix realizations commute with the actual
three-sector successor map of the split Clifford tower. -/
theorem cliffordSectorComplexification_natural (n : ℕ)
    (X : CliffordOperatorCarrier n) :
    cliffordSectorComplexification (n + 1) (cliffordSectorAlgMap n X) =
      cliffordSectorComplexificationStep n (cliffordSectorComplexification n X) := by
  change (fun i j => cliffordCoefficientComplexification (n + 1)
      (InfoGeometry.Algebra.SuperGrassmannianClifford.splitStageCliffordMap n (X i j))) =
    (fun i j => cliffordCoefficientComplexificationStep n
      (cliffordCoefficientComplexification n (X i j)))
  funext i j
  exact cliffordCoefficientComplexification_natural n (X i j)

section FrechetRepresentation

local instance complexCliffordCoefficientNormedRing (n : ℕ) :
    NormedRing (ComplexCliffordCoefficient n) :=
  Matrix.frobeniusNormedRing

local instance complexCliffordCoefficientNormedAlgebra (n : ℕ) :
    NormedAlgebra ℂ (ComplexCliffordCoefficient n) :=
  Matrix.frobeniusNormedAlgebra

local instance complexCliffordOperatorNormedRing (n : ℕ) :
    NormedRing (ComplexCliffordOperatorCarrier n) :=
  Matrix.linftyOpNormedRing

local instance complexCliffordOperatorNormedAlgebra (n : ℕ) :
    NormedAlgebra ℂ (ComplexCliffordOperatorCarrier n) :=
  Matrix.linftyOpNormedAlgebra

/-- After the faithful complex matrix representation, the split-Clifford
Peirce `NOperatorForm` is exactly the Fréchet derivative of the corresponding
continuous inner derivation, at every base point of the normed operator
algebra. -/
theorem cliffordFrameNOperatorForm_frechetDerivative
    (n : ℕ) (i : Fin 3) (x : AssocLie (CliffordOperatorCarrier n))
    (b : ComplexCliffordOperatorCarrier n) :
    cliffordSectorComplexification n (cliffordFrameNOperatorForm n i () x) =
      fderiv ℝ
        (InfoGeometry.Canonical.OperatorFrechetDerivationJet.restrictScalarsReal
          (erlangenComplexInnerFrechetDerivation
            ((AssocLie.mapHom
              (cliffordSectorComplexification n).toNonUnitalAlgHom x).val)))
        b (cliffordSectorComplexification n (cliffordFrameObservables n i)) := by
  let f := cliffordSectorComplexification n
  let y : AssocLie (ComplexCliffordOperatorCarrier n) :=
    AssocLie.mapHom f.toNonUnitalAlgHom x
  let a : Fin 3 → ComplexCliffordOperatorCarrier n :=
    fun j => f (cliffordFrameObservables n j)
  calc
    f (cliffordFrameNOperatorForm n i () x) =
        f x.val * f (cliffordFrameObservables n i) -
          f (cliffordFrameObservables n i) * f x.val := by
      rw [cliffordFrameNOperatorForm_apply, map_sub, map_mul, map_mul]
    _ = erlangenAdjointNOperatorForm 3 a i () y := by
      rfl
    _ = fderiv ℝ
        (InfoGeometry.Canonical.OperatorFrechetDerivationJet.restrictScalarsReal
          (erlangenComplexInnerFrechetDerivation y.val)) b (a i) :=
      erlangenAdjointNOperatorForm_eq_frechetDerivative 3 a i y b

/-- The Fréchet realization of each Peirce commutator is natural under the
complexified successor map, so the operator-form/derivative square commutes
from stage `n` to stage `n + 1`. -/
theorem cliffordFrameNOperatorForm_frechetDerivative_natural
    (n : ℕ) (i : Fin 3) (x : AssocLie (CliffordOperatorCarrier n))
    (b : ComplexCliffordOperatorCarrier n) :
    cliffordSectorComplexificationStep n
        (fderiv ℝ
          (InfoGeometry.Canonical.OperatorFrechetDerivationJet.restrictScalarsReal
            (erlangenComplexInnerFrechetDerivation
              ((AssocLie.mapHom
                (cliffordSectorComplexification n).toNonUnitalAlgHom x).val)))
          b (cliffordSectorComplexification n (cliffordFrameObservables n i))) =
      fderiv ℝ
        (InfoGeometry.Canonical.OperatorFrechetDerivationJet.restrictScalarsReal
          (erlangenComplexInnerFrechetDerivation
            ((AssocLie.mapHom
              (cliffordSectorComplexification (n + 1)).toNonUnitalAlgHom
              (AssocLie.mapHom (cliffordSectorAlgMap n).toNonUnitalAlgHom x)).val)))
        (cliffordSectorComplexificationStep n b)
        (cliffordSectorComplexification (n + 1)
          (cliffordFrameObservables (n + 1) i)) := by
  let x' : AssocLie (CliffordOperatorCarrier (n + 1)) :=
    AssocLie.mapHom (cliffordSectorAlgMap n).toNonUnitalAlgHom x
  calc
    cliffordSectorComplexificationStep n
        (fderiv ℝ
          (InfoGeometry.Canonical.OperatorFrechetDerivationJet.restrictScalarsReal
            (erlangenComplexInnerFrechetDerivation
              ((AssocLie.mapHom
                (cliffordSectorComplexification n).toNonUnitalAlgHom x).val)))
          b (cliffordSectorComplexification n (cliffordFrameObservables n i))) =
        cliffordSectorComplexificationStep n
          (cliffordSectorComplexification n
            (cliffordFrameNOperatorForm n i () x)) := by
      rw [← cliffordFrameNOperatorForm_frechetDerivative n i x b]
    _ = cliffordSectorComplexification (n + 1)
          (cliffordSectorAlgMap n (cliffordFrameNOperatorForm n i () x)) :=
      (cliffordSectorComplexification_natural n
        (cliffordFrameNOperatorForm n i () x)).symm
    _ = cliffordSectorComplexification (n + 1)
          (cliffordFrameNOperatorForm (n + 1) i () x') := by
      rw [← cliffordFrameNOperatorForm_natural n i x]
    _ = fderiv ℝ
          (InfoGeometry.Canonical.OperatorFrechetDerivationJet.restrictScalarsReal
            (erlangenComplexInnerFrechetDerivation
              ((AssocLie.mapHom
                (cliffordSectorComplexification (n + 1)).toNonUnitalAlgHom x').val)))
          (cliffordSectorComplexificationStep n b)
          (cliffordSectorComplexification (n + 1)
            (cliffordFrameObservables (n + 1) i)) := by
      exact cliffordFrameNOperatorForm_frechetDerivative (n + 1) i x'
        (cliffordSectorComplexificationStep n b)

end FrechetRepresentation

/-! ## Coefficientwise map to the exterior model with the Clifford product -/

local instance splitTwoInvertible : Invertible (2 : ℝ) :=
  invertibleOfNonzero (by norm_num)

/-- At each fixed stage, identify Clifford coefficients with their exterior
carrier using the existing linear equivalence. Multiplication on the target
is the transported Clifford geometric product defined by the owner module. -/
def cliffordCoefficientExteriorMap (n : ℕ) :
    InfoGeometry.CliffordTower.Clsplit n →ₗ[ℝ] SplitExteriorStage n :=
  (cliffordExteriorEquiv (InfoGeometry.CliffordTower.Qsplit n)).toLinearMap

@[simp] theorem cliffordCoefficientExteriorMap_natural (n : ℕ)
    (x : InfoGeometry.CliffordTower.Clsplit n) :
    cliffordCoefficientExteriorMap (n + 1)
        (InfoGeometry.Algebra.SuperGrassmannianClifford.splitStageCliffordMap n x) =
      InfoGeometry.Algebra.SuperGrassmannianClifford.splitStageExteriorMap n
        (cliffordCoefficientExteriorMap n x) := by
  simp [cliffordCoefficientExteriorMap,
    InfoGeometry.Algebra.SuperGrassmannianClifford.splitStageExteriorMap]

/-- Apply the fixed-stage Clifford/exterior carrier equivalence to each
operator-matrix coefficient. -/
def cliffordSectorExteriorMap (n : ℕ) :
    CliffordOperatorCarrier n →ₗ[ℝ] ExteriorOperatorCarrier n :=
  (cliffordCoefficientExteriorMap n).mapMatrix

/-- The exterior encodings at adjacent Clifford stages commute with the
existing split Clifford and exterior tower inclusions. -/
theorem cliffordSectorExteriorMap_natural (n : ℕ)
    (X : CliffordOperatorCarrier n) :
    cliffordSectorExteriorMap (n + 1) (cliffordSectorAlgMap n X) =
      (InfoGeometry.Algebra.SuperGrassmannianClifford.splitStageExteriorMap n).mapMatrix
        (cliffordSectorExteriorMap n X) := by
  ext i j
  exact cliffordCoefficientExteriorMap_natural n (X i j)

/-- Matrix product in the exterior carrier using the transported Clifford
geometric product on each coefficient. -/
def exteriorSectorGeometricProduct (n : ℕ) (X Y : ExteriorOperatorCarrier n) :
    ExteriorOperatorCarrier n := fun i j =>
      ∑ k, geometricProduct (InfoGeometry.CliffordTower.Qsplit n) (X i k) (Y k j)

@[simp] theorem cliffordSectorExteriorMap_entry (n : ℕ)
    (X : CliffordOperatorCarrier n) (i j : ThreeSectorIdx 1 1 1) :
    cliffordSectorExteriorMap n X i j =
      cliffordCoefficientExteriorMap n (X i j) := rfl

/-- The exterior encoding of the operator tower map preserves the full
matrix geometric product, not merely the exterior wedge product. -/
theorem cliffordSectorExteriorMap_geometricProduct (n : ℕ)
    (X Y : CliffordOperatorCarrier n) :
    cliffordSectorExteriorMap n (X * Y) =
      exteriorSectorGeometricProduct n (cliffordSectorExteriorMap n X)
        (cliffordSectorExteriorMap n Y) := by
  ext i j
  change cliffordCoefficientExteriorMap n
      (∑ k, X i k * Y k j) =
    ∑ k, geometricProduct (InfoGeometry.CliffordTower.Qsplit n)
      (cliffordCoefficientExteriorMap n (X i k))
      (cliffordCoefficientExteriorMap n (Y k j))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  simp [cliffordCoefficientExteriorMap, geometricProduct]

/-- The Clifford/exterior encoding carries the two defining idempotents and
their orthogonality relations to the matrix algebra with transported Clifford
geometric product. -/
theorem cliffordSectorExteriorMap_preservesFrameRelations (n : ℕ) :
    exteriorSectorGeometricProduct n
        (cliffordSectorExteriorMap n (cliffordTripotentFrame n).Pp)
        (cliffordSectorExteriorMap n (cliffordTripotentFrame n).Pp) =
      cliffordSectorExteriorMap n (cliffordTripotentFrame n).Pp ∧
    exteriorSectorGeometricProduct n
        (cliffordSectorExteriorMap n (cliffordTripotentFrame n).Pm)
        (cliffordSectorExteriorMap n (cliffordTripotentFrame n).Pm) =
      cliffordSectorExteriorMap n (cliffordTripotentFrame n).Pm ∧
    exteriorSectorGeometricProduct n
        (cliffordSectorExteriorMap n (cliffordTripotentFrame n).Pp)
        (cliffordSectorExteriorMap n (cliffordTripotentFrame n).Pm) = 0 ∧
    exteriorSectorGeometricProduct n
        (cliffordSectorExteriorMap n (cliffordTripotentFrame n).Pm)
        (cliffordSectorExteriorMap n (cliffordTripotentFrame n).Pp) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc
      exteriorSectorGeometricProduct n
          (cliffordSectorExteriorMap n (cliffordTripotentFrame n).Pp)
          (cliffordSectorExteriorMap n (cliffordTripotentFrame n).Pp) =
        cliffordSectorExteriorMap n
          ((cliffordTripotentFrame n).Pp * (cliffordTripotentFrame n).Pp) :=
            (cliffordSectorExteriorMap_geometricProduct n _ _).symm
      _ = cliffordSectorExteriorMap n (cliffordTripotentFrame n).Pp := by
        rw [(cliffordTripotentFrame n).hpp]
  · calc
      exteriorSectorGeometricProduct n
          (cliffordSectorExteriorMap n (cliffordTripotentFrame n).Pm)
          (cliffordSectorExteriorMap n (cliffordTripotentFrame n).Pm) =
        cliffordSectorExteriorMap n
          ((cliffordTripotentFrame n).Pm * (cliffordTripotentFrame n).Pm) :=
            (cliffordSectorExteriorMap_geometricProduct n _ _).symm
      _ = cliffordSectorExteriorMap n (cliffordTripotentFrame n).Pm := by
        rw [(cliffordTripotentFrame n).hmm]
  · calc
      exteriorSectorGeometricProduct n
          (cliffordSectorExteriorMap n (cliffordTripotentFrame n).Pp)
          (cliffordSectorExteriorMap n (cliffordTripotentFrame n).Pm) =
        cliffordSectorExteriorMap n
          ((cliffordTripotentFrame n).Pp * (cliffordTripotentFrame n).Pm) :=
            (cliffordSectorExteriorMap_geometricProduct n _ _).symm
      _ = 0 := by rw [(cliffordTripotentFrame n).hpm, map_zero]
  · calc
      exteriorSectorGeometricProduct n
          (cliffordSectorExteriorMap n (cliffordTripotentFrame n).Pm)
          (cliffordSectorExteriorMap n (cliffordTripotentFrame n).Pp) =
        cliffordSectorExteriorMap n
          ((cliffordTripotentFrame n).Pm * (cliffordTripotentFrame n).Pp) :=
            (cliffordSectorExteriorMap_geometricProduct n _ _).symm
      _ = 0 := by rw [(cliffordTripotentFrame n).hmp, map_zero]

/-! Axiom audit for the structural transport results in this module. -/
#print axioms ringHomOrbitMap_comp
#print axioms cliffordSectorAlgMap_gradeP2
#print axioms cliffordFrameOrbitStep_basepoint
#print axioms cliffordUnitThetaL_maurerCartan
#print axioms cliffordTower_bianchi
#print axioms cliffordFrameNOperatorForm_natural
#print axioms cliffordCoefficientComplexification_injective
#print axioms cliffordCoefficientComplexification_natural
#print axioms cliffordSectorComplexification_injective
#print axioms cliffordSectorComplexification_natural
#print axioms cliffordFrameNOperatorForm_frechetDerivative
#print axioms cliffordFrameNOperatorForm_frechetDerivative_natural
#print axioms cliffordCoefficientExteriorMap_natural
#print axioms cliffordSectorExteriorMap_geometricProduct
#print axioms cliffordSectorExteriorMap_preservesFrameRelations

end InfoGeometry.Synthesis.ErlangenSuperGrassmannianMaurerCartanCliffordBridge

end
