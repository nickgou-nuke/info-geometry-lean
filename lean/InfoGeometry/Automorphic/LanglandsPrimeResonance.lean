/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

/-
InfoGeometry/Automorphic/LanglandsPrimeResonance.lean

Langlands prime resonance / Sugawara bridge.

This module sits above the operator-first Siegel-Eisenstein splitting and the
existing automorphic L-function resonance data.

Constructive finite/algebraic witness layer for the Langlands prime resonance /
Sugawara bridge above `SiegelEisensteinWitness` and `LFunctionResonance`.

Scope: builds on the operator-first Siegel-Eisenstein splitting and
automorphic L-resonance owners without claiming global geometric Langlands or
analytic RH theorems.

It packages the conservative bridge:

  Sugawara central/stress readout on the Siegel boundary
    =
  completed L-function readout on the same boundary datum.

Consequences proved here:

* central-zero iff completed-L zero;
* boundary resonance iff Sugawara central zero;
* bulk resonance is read through the Siegel constant term;
* applying the boundary projector does not change the resonance readout.

This is the PR-safe closure of the AQL-discovered Langlands/Siegel corridor.
-/

import Mathlib.Tactic
import InfoGeometry.Algebra.FiniteSpinAlgebra
import InfoGeometry.Automorphic.SiegelResonance
import InfoGeometry.Automorphic.LFunctionResonance
import InfoGeometry.Meta.OwnerTarget

noncomputable section

namespace InfoGeometry.Automorphic.LanglandsPrimeResonance

open InfoGeometry.Automorphic.SiegelResonance
open InfoGeometry.Automorphic.LFunctionResonance

universe uBulk uBoundary uStress uSpectral uScalar uHecke

variable {Bulk : Type uBulk} {Boundary : Type uBoundary}
variable [AddCommGroup Bulk] [Module ℝ Bulk]
variable [AddCommGroup Boundary] [Module ℝ Boundary]

/-! ## 1. Completed L-function and Sugawara readouts -/

/--
Completed L-function readout attached to Siegel boundary data.

`Spectral` is the spectral/Langlands parameter type.
`Scalar` is the value type, usually `ℂ`.

This file only uses the pointwise completed-L readout and its zero locus;
functional-equation theorems belong to concrete completed-L backends.
-/
structure CompletedLReadout
    (Boundary : Type uBoundary)
    (Spectral : Type uSpectral)
    (Scalar : Type uScalar)
    [Zero Scalar] where
  /-- Spectral parameter extracted from boundary data. -/
  spectralOfBoundary :
    Boundary → Spectral

  /-- Completed L-function value. -/
  completedL :
    Spectral → Scalar

namespace CompletedLReadout

variable
    {Spectral : Type uSpectral}
    {Scalar : Type uScalar}
    [Zero Scalar]

variable (L : CompletedLReadout Boundary Spectral Scalar)

/-- Boundary datum lies on the completed-L zero locus. -/
def IsBoundaryLZero
    (b : Boundary) : Prop :=
  L.completedL (L.spectralOfBoundary b) = 0

end CompletedLReadout

/--
Affine/Sugawara stress readout attached to Siegel boundary data.

This is deliberately abstract.  Later E9/Virasoro modules may instantiate
`Stress` with boundary stress modes or affine current/Sugawara data.
-/
structure SugawaraCentralReadout
    (Boundary : Type uBoundary)
    (Stress : Type uStress)
    (Scalar : Type uScalar)
    [Zero Scalar] where
  /-- Boundary stress/current datum. -/
  stressOfBoundary :
    Boundary → Stress

  /-- Central/stress/anomaly scalar readout. -/
  centralReadout :
    Stress → Scalar

namespace SugawaraCentralReadout

variable
    {Stress : Type uStress}
    {Scalar : Type uScalar}
    [Zero Scalar]

variable (S : SugawaraCentralReadout Boundary Stress Scalar)

/-- Boundary datum has zero Sugawara central/stress readout. -/
def HasCentralZero
    (b : Boundary) : Prop :=
  S.centralReadout (S.stressOfBoundary b) = 0

end SugawaraCentralReadout

/-! ## 2. Siegel/Sugawara/completed-L bridge -/

/--
Siegel/Sugawara bridge.

The bridge says that the Sugawara central/stress readout of the Siegel boundary
datum equals the completed L-function readout at the corresponding spectral
parameter.
-/
def LanglandsSugawaraBridge
    (W : SiegelEisensteinWitness Bulk Boundary)
    {Stress : Type uStress}
    {Spectral : Type uSpectral}
    {Scalar : Type uScalar}
    [Zero Scalar]
    (L : CompletedLReadout Boundary Spectral Scalar)
    (S : SugawaraCentralReadout Boundary Stress Scalar) : Prop :=
  ∀ b : Boundary,
    S.centralReadout (S.stressOfBoundary b) =
      L.completedL (L.spectralOfBoundary b)

namespace LanglandsSugawaraBridge

variable
    {W : SiegelEisensteinWitness Bulk Boundary}
    {Stress : Type uStress}
    {Spectral : Type uSpectral}
    {Scalar : Type uScalar}
    [Zero Scalar]
    {L : CompletedLReadout Boundary Spectral Scalar}
    {S : SugawaraCentralReadout Boundary Stress Scalar}

/-- Sugawara central-zero iff completed-L zero on a boundary datum. -/
theorem central_zero_iff_L_zero
    (B : LanglandsSugawaraBridge W L S)
    (b : Boundary) :
    S.HasCentralZero b ↔ L.IsBoundaryLZero b := by
  dsimp [SugawaraCentralReadout.HasCentralZero,
    CompletedLReadout.IsBoundaryLZero]
  rw [B b]

/-- Completed-L zero implies Sugawara central-zero. -/
theorem central_zero_of_L_zero
    (B : LanglandsSugawaraBridge W L S)
    (b : Boundary)
    (h : L.IsBoundaryLZero b) :
    S.HasCentralZero b :=
  (central_zero_iff_L_zero B b).mpr h

/-- Sugawara central-zero implies completed-L zero. -/
theorem L_zero_of_central_zero
    (B : LanglandsSugawaraBridge W L S)
    (b : Boundary)
    (h : S.HasCentralZero b) :
    L.IsBoundaryLZero b :=
  (central_zero_iff_L_zero B b).mp h

end LanglandsSugawaraBridge

/-! ## 3. Bulk resonance through Siegel boundary extraction -/

/--
A bulk state has Langlands prime resonance when its Siegel boundary datum lies
on the completed-L zero locus.
-/
def IsBulkLanglandsPrimeResonance
    (W : SiegelEisensteinWitness Bulk Boundary)
    {Spectral : Type uSpectral}
    {Scalar : Type uScalar}
    [Zero Scalar]
    (L : CompletedLReadout Boundary Spectral Scalar)
    (F : Bulk) : Prop :=
  L.IsBoundaryLZero (W.siegel F)

/--
A bulk state has Sugawara central-zero when the Sugawara readout of its Siegel
boundary datum vanishes.
-/
def HasBulkSugawaraCentralZero
    (W : SiegelEisensteinWitness Bulk Boundary)
    {Stress : Type uStress}
    {Scalar : Type uScalar}
    [Zero Scalar]
    (S : SugawaraCentralReadout Boundary Stress Scalar)
    (F : Bulk) : Prop :=
  S.HasCentralZero (W.siegel F)

namespace LanglandsSugawaraBridge

variable
    {W : SiegelEisensteinWitness Bulk Boundary}
    {Stress : Type uStress}
    {Spectral : Type uSpectral}
    {Scalar : Type uScalar}
    [Zero Scalar]
    {L : CompletedLReadout Boundary Spectral Scalar}
    {S : SugawaraCentralReadout Boundary Stress Scalar}

/-- For bulk states, Sugawara central-zero iff completed-L prime resonance. -/
theorem bulk_central_zero_iff_prime_resonance
    (B : LanglandsSugawaraBridge W L S)
    (F : Bulk) :
    HasBulkSugawaraCentralZero W S F ↔
      IsBulkLanglandsPrimeResonance W L F := by
  dsimp [HasBulkSugawaraCentralZero,
    IsBulkLanglandsPrimeResonance]
  exact central_zero_iff_L_zero B (W.siegel F)

/-- A bulk Sugawara central-zero condition gives Langlands prime resonance. -/
theorem bulk_prime_resonance_of_central_zero
    (B : LanglandsSugawaraBridge W L S)
    (F : Bulk)
    (h : HasBulkSugawaraCentralZero W S F) :
  IsBulkLanglandsPrimeResonance W L F :=
  (bulk_central_zero_iff_prime_resonance B F).mp h

/-- A bulk Langlands prime resonance gives Sugawara central-zero. -/
theorem bulk_central_zero_of_prime_resonance
    (B : LanglandsSugawaraBridge W L S)
    (F : Bulk)
    (h : IsBulkLanglandsPrimeResonance W L F) :
  HasBulkSugawaraCentralZero W S F :=
  (bulk_central_zero_iff_prime_resonance B F).mpr h

/--
Applying the boundary projector does not change the bulk prime-resonance
readout, because it does not change the Siegel boundary datum.
-/
theorem bulk_prime_resonance_boundaryProjector_iff
    (F : Bulk) :
    IsBulkLanglandsPrimeResonance W L (W.boundaryProjector F) ↔
      IsBulkLanglandsPrimeResonance W L F := by
  dsimp [IsBulkLanglandsPrimeResonance]
  have h :
      W.siegel (W.boundaryProjector F) = W.siegel F := by
    have h0 :=
      congrArg
        (fun f : Bulk →ₗ[ℝ] Boundary => f F)
        W.siegel_comp_boundaryProjector
    simp [LinearMap.comp_apply] at h0 ⊢
  rw [h]

/--
Applying the boundary projector does not change the bulk Sugawara central-zero
readout.
-/
theorem bulk_central_zero_boundaryProjector_iff
    (F : Bulk) :
    HasBulkSugawaraCentralZero W S (W.boundaryProjector F) ↔
      HasBulkSugawaraCentralZero W S F := by
  dsimp [HasBulkSugawaraCentralZero]
  have h :
      W.siegel (W.boundaryProjector F) = W.siegel F := by
    have h0 :=
      congrArg
        (fun f : Bulk →ₗ[ℝ] Boundary => f F)
        W.siegel_comp_boundaryProjector
    simp [LinearMap.comp_apply] at h0 ⊢
  rw [h]

/--
Embedding a boundary datum via the Eisenstein lift preserves both the
completed-L zero locus and the Sugawara central-zero locus.
-/
theorem eisenstein_preserves_boundary_resonance
    (b : Boundary) :
    IsBulkLanglandsPrimeResonance W L (W.eisenstein b) ↔ L.IsBoundaryLZero b := by
  dsimp [IsBulkLanglandsPrimeResonance]
  have h : W.siegel (W.eisenstein b) = b := by
    have h0 :=
      congrArg
        (fun f : Boundary →ₗ[ℝ] Boundary => f b)
        W.section_axiom
    simpa [LinearMap.comp_apply] using h0
  rw [h]

/--
Embedding a boundary datum via the Eisenstein lift preserves the Sugawara
central-zero locus and equates it with the boundary completed-L zero locus.
-/
theorem eisenstein_preserves_central_zero
    (B : LanglandsSugawaraBridge W L S)
    (b : Boundary) :
    HasBulkSugawaraCentralZero W S (W.eisenstein b) ↔ L.IsBoundaryLZero b :=
  (bulk_central_zero_iff_prime_resonance B (W.eisenstein b)).trans
    (eisenstein_preserves_boundary_resonance b)

/--
Idempotent stability: double boundary projection preserves the bulk Sugawara
central-zero locus.
-/
theorem boundaryProjector_idem_central_zero
    (F : Bulk) :
    HasBulkSugawaraCentralZero W S (W.boundaryProjector (W.boundaryProjector F)) ↔
      HasBulkSugawaraCentralZero W S F :=
  (bulk_central_zero_boundaryProjector_iff (W.boundaryProjector F)).trans
    (bulk_central_zero_boundaryProjector_iff F)

end LanglandsSugawaraBridge

/--
Non-vacuity realization: concrete split `ℝ × ℝ →ₗ[ℝ] ℝ` Siegel-Eisenstein
witness carrying an explicit Sugawara/completed-L bridge with both a resonant
bulk state `(0, 1)` and a non-resonant state `(1, 0)`.
-/
theorem concrete_langlands_sugawara_nonvacuous :
    ∃ (W : SiegelEisensteinWitness (ℝ × ℝ) ℝ)
      (L : CompletedLReadout ℝ ℝ ℝ)
      (S : SugawaraCentralReadout ℝ ℝ ℝ),
      LanglandsSugawaraBridge W L S ∧
      (HasBulkSugawaraCentralZero W S (0, 1) ∧ IsBulkLanglandsPrimeResonance W L (0, 1)) ∧
      (¬ HasBulkSugawaraCentralZero W S (1, 0) ∧ ¬ IsBulkLanglandsPrimeResonance W L (1, 0)) := by
  let W : SiegelEisensteinWitness (ℝ × ℝ) ℝ :=
    { siegel := LinearMap.fst ℝ ℝ ℝ
      eisenstein :=
        { toFun := fun b => (b, 0)
          map_add' := fun x y => by ext <;> simp
          map_smul' := fun r x => by ext <;> simp }
      section_axiom := by ext x <;> rfl }
  let L : CompletedLReadout ℝ ℝ ℝ :=
    { spectralOfBoundary := id
      completedL := id }
  let S : SugawaraCentralReadout ℝ ℝ ℝ :=
    { stressOfBoundary := id
      centralReadout := id }
  have hB : LanglandsSugawaraBridge W L S := fun _ => rfl
  refine ⟨W, L, S, hB, ?_, ?_⟩
  · constructor <;> simp [W, L, S, HasBulkSugawaraCentralZero, SugawaraCentralReadout.HasCentralZero,
      IsBulkLanglandsPrimeResonance, CompletedLReadout.IsBoundaryLZero]
  · constructor <;> simp [W, L, S, HasBulkSugawaraCentralZero, SugawaraCentralReadout.HasCentralZero,
      IsBulkLanglandsPrimeResonance, CompletedLReadout.IsBoundaryLZero]

/-! ## 4. Prime resonance witness package -/

/--
Langlands prime resonance witness.

This combines the existing automorphic L-resonance package with the new
Sugawara/completed-L bridge.
-/
structure LanglandsPrimeResonanceWitness
    (W : SiegelEisensteinWitness Bulk Boundary)
    {Stress : Type uStress}
    {Spectral : Type uSpectral}
    {Scalar : Type uScalar}
    [Zero Scalar] where
  /-- Existing automorphic L-resonance data. -/
  automorphic :
    AutomorphicLResonanceWitness.{uBulk, uBoundary, uHecke} W

  /-- Completed L-function readout on boundary data. -/
  completed :
    CompletedLReadout Boundary Spectral Scalar

  /-- Sugawara central/stress readout on boundary data. -/
  sugawara :
    SugawaraCentralReadout Boundary Stress Scalar

  /-- Bridge equating the Sugawara and completed-L readouts. -/
  bridge :
    LanglandsSugawaraBridge W completed sugawara

namespace LanglandsPrimeResonanceWitness

variable
    {W : SiegelEisensteinWitness Bulk Boundary}
    {Stress : Type uStress}
    {Spectral : Type uSpectral}
    {Scalar : Type uScalar}
    [Zero Scalar]

variable
    (R :
      LanglandsPrimeResonanceWitness.{uBulk, uBoundary, uStress, uSpectral, uScalar, uHecke}
        (Bulk := Bulk) (Boundary := Boundary)
        (Stress := Stress) (Spectral := Spectral) (Scalar := Scalar) W)

/-- Bulk central-zero iff bulk prime resonance for the witness. -/
theorem bulk_central_zero_iff_prime_resonance
    (F : Bulk) :
    HasBulkSugawaraCentralZero W R.sugawara F ↔
      IsBulkLanglandsPrimeResonance W R.completed F :=
  LanglandsSugawaraBridge.bulk_central_zero_iff_prime_resonance R.bridge F

/-- Sugawara central-zero produces Langlands prime resonance for the witness. -/
theorem bulk_prime_resonance_of_central_zero
    (F : Bulk)
    (h : HasBulkSugawaraCentralZero W R.sugawara F) :
    IsBulkLanglandsPrimeResonance W R.completed F :=
  LanglandsSugawaraBridge.bulk_prime_resonance_of_central_zero R.bridge F h

/-- The boundary projector preserves the witness's prime-resonance readout. -/
theorem boundaryProjector_preserves_prime_resonance
    (F : Bulk) :
    IsBulkLanglandsPrimeResonance W R.completed (W.boundaryProjector F) ↔
      IsBulkLanglandsPrimeResonance W R.completed F :=
  LanglandsSugawaraBridge.bulk_prime_resonance_boundaryProjector_iff F

end LanglandsPrimeResonanceWitness

/-! ## 5. Admissibility and owner target -/

/--
Admissibility package for constructing a Langlands prime resonance witness.

This keeps the owner target conditional: arbitrary Siegel splittings do not
automatically carry completed L-functions or Sugawara stress readouts.
-/
structure LanglandsPrimeResonanceAdmissible
    (W : SiegelEisensteinWitness Bulk Boundary)
    {Stress : Type uStress}
    {Spectral : Type uSpectral}
    {Scalar : Type uScalar}
    [Zero Scalar] where
  automorphic :
    AutomorphicLResonanceWitness.{uBulk, uBoundary, uHecke} W

  completed :
    CompletedLReadout Boundary Spectral Scalar

  sugawara :
    SugawaraCentralReadout Boundary Stress Scalar

  bridge :
    LanglandsSugawaraBridge W completed sugawara

/-- A Langlands prime resonance witness from admissible data. -/
def langlandsPrimeResonanceWitness_of_admissible
    {W : SiegelEisensteinWitness Bulk Boundary}
    {Stress : Type uStress}
    {Spectral : Type uSpectral}
    {Scalar : Type uScalar}
    [Zero Scalar]
    (h :
      LanglandsPrimeResonanceAdmissible.{uBulk, uBoundary, uStress, uSpectral, uScalar, uHecke}
        (Bulk := Bulk) (Boundary := Boundary)
        (Stress := Stress) (Spectral := Spectral) (Scalar := Scalar) W) :
    LanglandsPrimeResonanceWitness.{uBulk, uBoundary, uStress, uSpectral, uScalar, uHecke}
      (Bulk := Bulk) (Boundary := Boundary)
      (Stress := Stress) (Spectral := Spectral) (Scalar := Scalar) W :=
  {
    automorphic := h.automorphic
    completed := h.completed
    sugawara := h.sugawara
    bridge := h.bridge
  }

end InfoGeometry.Automorphic.LanglandsPrimeResonance
