/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
/-
InfoGeometry/OperatorAlgebra/RealKreinModularSpectralTriple.lean

Real Krein modular spectral triple socket.

This module bridges modular sign/CPT data to phase-real spectral geometry:

  eps = modular sign,
  J = modular/CPT reflection,
  Kmod = J eps = Hestenes phase axis,
  D = commutator metric sensor.
-/

import Mathlib.Tactic
import InfoGeometry.Algebra.FiniteSpinAlgebra
import InfoGeometry.OperatorAlgebra.ModularSignCPT
import InfoGeometry.OperatorAlgebra.RealPhaseSpectralTriple
import InfoGeometry.OperatorAlgebra.RenormalizedTrace

noncomputable section

namespace InfoGeometry.OperatorAlgebra.RealKreinModularSpectralTriple

open scoped ENNReal
open InfoGeometry.OperatorAlgebra.ModularSignCPT
open InfoGeometry.OperatorAlgebra.RealPhaseSpectralTriple

/-! ## 1. Krein and modular phase data -/

/-- Bounded real-linear endomorphisms. -/
abbrev RealEnd
    (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H] :=
  H →L[ℝ] H

/-- A genuine symmetric nondegenerate real Krein bilinear form. -/
structure KreinPairing
    (H : Type*) [AddCommMonoid H] [Module ℝ H] where
  pair : LinearMap.BilinForm ℝ H
  symmetric : pair.IsSymm
  nondegenerate : pair.Nondegenerate

namespace KreinPairing

variable {H : Type*} [AddCommMonoid H] [Module ℝ H]
variable (K : KreinPairing H)

/-- The Krein bilinear form is symmetric. -/
theorem pair_comm (u v : H) :
    K.pair u v = K.pair v u :=
  K.symmetric.eq u v

/-- The Krein bilinear form has trivial radical. -/
theorem pair_nondegenerate :
    K.pair.Nondegenerate :=
  K.nondegenerate

end KreinPairing

/--
The phase axis reconstructed from full/gapped modular sign-CPT data.
-/
def modularPhaseAxis
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (M : ModularSignCPTDatum H) :
    PhaseAxis H where
  K := M.Kmod
  K_sq := M.Kmod_square

/-! ## 2. Real Krein modular spectral triple -/

/--
Real Krein modular spectral triple socket.

The carrier is fixed; modular signs, chiral sectors, spectral commutators,
weights, core traces, and renormalized readouts are attached as proof-carrying
operator data.
-/
structure RealKreinModularTriple
    (A H Core : Type*)
    [Ring A] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [AddCommMonoid Core] [Mul Core] where
  representedAlgebra : RepresentedAlgebra A H
  modularCPT : ModularSignCPTDatum H
  phaseAxis : PhaseAxis H
  phaseAxis_eq_modular :
    phaseAxis.K = modularCPT.Kmod
  realStructure : PhaseRealStructure H phaseAxis
  chiralGrading : ChiralGrading H phaseAxis
  spectralGenerator : SpectralGenerator H
  order_one : OrderOneCondition representedAlgebra spectralGenerator
  kreinPairing : KreinPairing H
  modularWeight : ModularWeightDatum (RealEnd H)
  coreTrace : CoreTraceDatum (RealEnd H) Core
  renormalizedTrace : Option (TypeIIIRenormalizedTraceDatum (RealEnd H) Core)

namespace RealKreinModularTriple

variable
    {A H Core : Type*}
    [Ring A] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [AddCommMonoid Core] [Mul Core]
    (T : RealKreinModularTriple A H Core)

/-- The modularly generated Hestenes phase axis. -/
def Kmod : RealEnd H :=
  T.modularCPT.Kmod

/-- The spectral Lipschitz readout from `D`. -/
def lipschitz (a : A) : ℝ :=
  lipschitzSeminorm T.representedAlgebra T.spectralGenerator a

theorem lipschitz_nonneg (a : A) :
    0 ≤ T.lipschitz a :=
  lipschitzSeminorm_nonneg T.representedAlgebra T.spectralGenerator a

/-- Re-export that the modular phase axis squares to `-1`. -/
theorem Kmod_square :
    T.Kmod.comp T.Kmod = -(1 : RealEnd H) :=
  T.modularCPT.Kmod_square

theorem lipschitz_add_le (a b : A) :
    T.lipschitz (a + b) ≤ T.lipschitz a + T.lipschitz b := by
  change ‖commutator T.spectralGenerator.D
      (T.representedAlgebra.rep (a + b))‖ ≤ _
  have hcomm :
      commutator T.spectralGenerator.D (T.representedAlgebra.rep (a + b)) =
        commutator T.spectralGenerator.D (T.representedAlgebra.rep a) +
          commutator T.spectralGenerator.D (T.representedAlgebra.rep b) := by
    ext x
    simp [InfoGeometry.OperatorAlgebra.RealPhaseSpectralTriple.commutator,
      map_add, sub_eq_add_neg, add_assoc, add_comm, add_left_comm]
  rw [hcomm]
  exact norm_add_le _ _

theorem lipschitz_zero : T.lipschitz 0 = 0 := by
  simp [lipschitz, lipschitzSeminorm,
    InfoGeometry.OperatorAlgebra.RealPhaseSpectralTriple.commutator]

theorem lipschitz_neg (a : A) : T.lipschitz (-a) = T.lipschitz a := by
  change ‖commutator T.spectralGenerator.D
      (T.representedAlgebra.rep (-a))‖ = _
  rw [map_neg]
  have h :
      commutator T.spectralGenerator.D (-T.representedAlgebra.rep a) =
        -commutator T.spectralGenerator.D (T.representedAlgebra.rep a) := by
    ext x
    simp [InfoGeometry.OperatorAlgebra.RealPhaseSpectralTriple.commutator,
      sub_eq_add_neg, add_comm]
  rw [h, norm_neg]
  rfl

end RealKreinModularTriple

private def realMulKreinPairing : KreinPairing ℝ where
  pair := LinearMap.mul ℝ ℝ
  symmetric := ⟨fun x y => mul_comm x y⟩
  nondegenerate := ⟨fun x hx => by simpa using hx 1, fun x hx => by simpa using hx 1⟩

instance : Inhabited (KreinPairing ℝ) := ⟨realMulKreinPairing⟩

private def complexConjKrein : RealEnd ℂ :=
  Complex.conjCLE.toContinuousLinearMap

private def complexIConjKrein : RealEnd ℂ :=
  { toFun := fun z => Complex.I * starRingEnd ℂ z
    map_add' := fun a b => by simp [mul_add]
    map_smul' := fun r z => by
      simp [Complex.real_smul, mul_left_comm]
    cont := continuous_const.mul Complex.continuous_conj }

private def complexModularCPTKrein : ModularSignCPTDatum ℂ where
  eps := complexConjKrein
  J := complexIConjKrein
  Kmod := complexIConjKrein.comp complexConjKrein
  eps_square := by ext z; simp [complexConjKrein]
  J_square := by
    ext z
    simp [complexIConjKrein, ← mul_assoc, Complex.I_mul_I]
  J_eps_anticomm := by
    ext z
    simp [complexIConjKrein, complexConjKrein]
  Kmod_eq := rfl
  Kmod_square := by
    ext z
    simp [complexIConjKrein, complexConjKrein, ← mul_assoc, Complex.I_mul_I]

private def complexKreinPairing : KreinPairing ℂ where
  pair :=
    { toFun := fun z =>
        { toFun := fun w => z.re * w.re + z.im * w.im
          map_add' := fun a b => by simp [mul_add]; abel
          map_smul' := fun r a => by simp [Complex.real_smul]; ring }
      map_add' := fun a b => by ext w; simp [add_mul]; abel
      map_smul' := fun r a => by ext w; simp [Complex.real_smul]; ring }
  symmetric := ⟨fun x y => by simp [mul_comm]⟩
  nondegenerate := by
    constructor <;>
    · intro x hx
      apply Complex.ext
      · simpa using hx 1
      · simpa using hx Complex.I

private def complexModularPhaseAxisKrein : PhaseAxis ℂ :=
  modularPhaseAxis complexModularCPTKrein

private def complexRepAlgKrein : RepresentedAlgebra ℝ ℂ where
  rep :=
    { toFun := fun r => r • ContinuousLinearMap.id ℝ ℂ
      map_one' := by ext z; simp
      map_mul' := fun r s => by ext z; simp [Complex.real_smul]; ring
      map_zero' := by ext z; simp
      map_add' := fun r s => by ext z; simp [add_smul] }

private def complexSpectralGenKrein : SpectralGenerator ℂ where
  D := 0

instance : Inhabited (RealKreinModularTriple ℝ ℂ PUnit) where
  default :=
    { representedAlgebra := complexRepAlgKrein
      modularCPT := complexModularCPTKrein
      phaseAxis := complexModularPhaseAxisKrein
      phaseAxis_eq_modular := rfl
      realStructure :=
        { J := complexConjKrein
          J_square := by ext z; simp [complexConjKrein]
          J_reverses_phase := by
            ext z
            simp [complexModularPhaseAxisKrein, modularPhaseAxis,
              complexModularCPTKrein, complexConjKrein, complexIConjKrein] }
      chiralGrading :=
        { chi := ContinuousLinearMap.id ℝ ℂ
          chi_square := by ext z; rfl
          chi_phase_linear := by ext z; rfl }
      spectralGenerator := complexSpectralGenKrein
      order_one := fun a b => by
        ext z
        simp [complexSpectralGenKrein, InfoGeometry.OperatorAlgebra.RealPhaseSpectralTriple.commutator]
      kreinPairing := complexKreinPairing
      modularWeight :=
        { weight :=
            { positiveCone := {0}
              positiveLE := fun _ _ => True
              integral := fun _ => 0
              normality := fun _ _ _ _ => by simp
              faithfulness := fun _ hx _ => hx
              semifiniteness := ⟨{0}, Set.Subset.rfl, fun _ _ => ENNReal.zero_lt_top⟩ }
          modularFlow := fun _ T => T
          flow_zero := fun _ => rfl
          flow_add := fun _ _ _ => rfl
          weight_invariant := fun _ _ => rfl }
      coreTrace :=
        { embed := fun _ => ()
          coreTrace := fun _ => 0
          dualAction := fun _ T => T
          dualAction_zero := fun _ => rfl
          dualAction_add := fun _ _ _ => rfl
          traceProperty := fun _ _ => rfl
          traceScalingUnderDualFlow := fun _ _ => rfl }
      renormalizedTrace := none }

end InfoGeometry.OperatorAlgebra.RealKreinModularSpectralTriple
