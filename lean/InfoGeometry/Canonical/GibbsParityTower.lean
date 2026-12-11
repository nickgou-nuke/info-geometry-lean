/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.CuntzMatrixCompatibleStateNet
import InfoGeometry.Canonical.FiniteMatrixGibbsParity
set_option autoImplicit false

/-! Finite Gibbs parity transport from any seed stage. No Hamiltonian family
propagated from stage zero is required. The colimit consumer takes actual
functional compatibility explicitly; it does not construct a new state. -/
noncomputable section
namespace InfoGeometry.Canonical.CuntzMatrixCompatibleStateNet
open InfoGeometry.Canonical.CuntzMatrixTowerInstantiation
open InfoGeometry.Canonical.CuntzMatrixTraceTower
open InfoGeometry.Canonical.CuntzMatrixAlgebraicStarColimit
open InfoGeometry.Canonical.FiniteMatrixGibbsFunctional

/-- Every filtered matrix-tower star algebra transition preserves
Hermitian Hamiltonians by its proved star-map law. -/
theorem rawMap_preserves_isHermitian {i j : ℕ} (hij : i ≤ j)
    (H : MatrixStage i) (hH : H.IsHermitian) :
    (rawMap hij H).IsHermitian := by
  change star (rawMap hij H) = rawMap hij H
  rw [← map_star]
  exact congrArg (rawMap hij) hH

/-- Continuous functional calculus is compatible with every finite-stage
transition in the filtered matrix tower.  The scalar function need only be
continuous on the source spectrum. The target Hamiltonian is constructed as the
actual transition image, and its self-adjointness follows from the star-map
law. -/
theorem cfc_rawMap {i j : ℕ} (hij : i ≤ j)
    (H : MatrixStage i) (hH : H.IsHermitian) (f : ℝ → ℝ)
    (hf : ContinuousOn f (spectrum ℝ H)) :
    rawMap hij (hH.cfc f) =
      (rawMap_preserves_isHermitian hij H hH).cfc f := by
  let hH' := rawMap_preserves_isHermitian hij H hH
  rw [← hH.cfc_eq, ← hH'.cfc_eq]
  exact StarAlgHom.map_cfc (rawMap hij) f H hf
    ((rawMap hij).toAlgHom.toLinearMap.continuous_of_finiteDimensional) hH hH'

/-- The stagewise continuous functional-calculus value is independent of
moving a compatible self-adjoint representative forward in the algebraic
direct limit. The later representative is the actual transition image. -/
theorem cfc_stageInjection_compatible {i j : ℕ} (hij : i ≤ j)
    (H : MatrixStage i) (hH : H.IsHermitian) (f : ℝ → ℝ)
    (hf : ContinuousOn f (spectrum ℝ H)) :
    stageInjection j ((rawMap_preserves_isHermitian hij H hH).cfc f) =
      stageInjection i (hH.cfc f) := by
  rw [← cfc_rawMap hij H hH f hf]
  exact stageInjection_transition hij (hH.cfc f)

/-- Any two equal stage representatives of a self-adjoint algebraic-colimit
element give the same stagewise CFC value, for globally continuous scalar
functions.  Thus the calculus on finite-stage representatives is well-defined
in the algebraic direct limit. -/
theorem cfc_stageInjection_eq_of_eq {i j : ℕ}
    (H : MatrixStage i) (H' : MatrixStage j)
    (hH : H.IsHermitian) (hH' : H'.IsHermitian)
    (f : ℝ → ℝ) (hf : Continuous f)
    (hEq : stageInjection i H = stageInjection j H') :
    stageInjection i (hH.cfc f) = stageInjection j (hH'.cfc f) := by
  have hrel := Quotient.exact hEq
  rcases hrel with ⟨k, hik, hjk, hstage⟩
  let Hk := rawMap hik H
  let H'k := rawMap hjk H'
  have hHk : Hk.IsHermitian := by
    change star (rawMap hik H) = rawMap hik H
    rw [← map_star]
    exact congrArg (rawMap hik) hH
  have hH'k : H'k.IsHermitian := by
    change star (rawMap hjk H') = rawMap hjk H'
    rw [← map_star]
    exact congrArg (rawMap hjk) hH'
  change Hk = H'k at hstage
  have hfc : hHk.cfc f = hH'k.cfc f := by
    rw [← hHk.cfc_eq, ← hH'k.cfc_eq, hstage]
  calc
    stageInjection i (hH.cfc f) = stageInjection k (hHk.cfc f) :=
      (cfc_stageInjection_compatible hik H hH f hf.continuousOn).symm
    _ = stageInjection k (hH'k.cfc f) := congrArg (stageInjection k) hfc
    _ = stageInjection j (hH'.cfc f) :=
      cfc_stageInjection_compatible hjk H' hH' f hf.continuousOn

/-- A representative of a self-adjoint element from a finite matrix stage. -/
def HermitianStageRepresentative : Type :=
  Σ n : ℕ, { v : MatrixStage n // v.IsHermitian }

def HermitianStageRepresentative.level (A : HermitianStageRepresentative) : ℕ := A.1
def HermitianStageRepresentative.value (A : HermitianStageRepresentative) : MatrixStage A.level :=
  A.2.1
theorem HermitianStageRepresentative.hermitian (A : HermitianStageRepresentative) :
    A.value.IsHermitian := A.2.2

/-- Two representatives are identified exactly when they define the same
algebraic-colimit element. -/
def hermitianStageRepresentativeSetoid :
    Setoid HermitianStageRepresentative where
  r := fun A B => stageInjection A.level A.value = stageInjection B.level B.value
  iseqv := {
    refl := by intro A; rfl
    symm := by intro A B h; exact h.symm
    trans := by intro A B C h₁ h₂; exact h₁.trans h₂
  }

/-- The algebraic-colimit element represented by a Hermitian stage matrix. -/
def HermitianStageRepresentative.toColimit
    (A : HermitianStageRepresentative) : Carrier :=
  stageInjection A.level A.value

/-- Continuous functional calculus on one finite-stage representative. -/
def HermitianStageRepresentative.stageCFC
    (A : HermitianStageRepresentative) (f : ℝ → ℝ) : Carrier :=
  stageInjection A.level (A.hermitian.cfc f)

/-- CFC values agree for all representatives of the same algebraic-colimit
element. -/
theorem HermitianStageRepresentative.stageCFC_congr
    (A B : HermitianStageRepresentative) (f : ℝ → ℝ) (hf : Continuous f)
    (hAB : A.toColimit = B.toColimit) :
    A.stageCFC f = B.stageCFC f := by
  exact cfc_stageInjection_eq_of_eq A.value B.value A.hermitian B.hermitian
    f hf hAB

/-- The stagewise continuous functional calculus descended to the quotient of
Hermitian stage representatives.  This is an algebraic direct-limit operation;
it does not assert a CFC on a norm completion. -/
def algebraicStagewiseCFC (f : ℝ → ℝ) (hf : Continuous f) :
    Quotient hermitianStageRepresentativeSetoid → Carrier :=
  Quotient.lift (fun A => A.stageCFC f) (by
    intro A B hAB
    exact A.stageCFC_congr B f hf hAB)

@[simp] theorem algebraicStagewiseCFC_mk (f : ℝ → ℝ) (hf : Continuous f)
    (A : HermitianStageRepresentative) :
    algebraicStagewiseCFC f hf (Quotient.mk _ A) = A.stageCFC f := rfl

/-- CFC density transport along an arbitrary native matrix-tower transition. -/
theorem gibbsDensity_rawMap {i j : ℕ} (hij : i ≤ j)
    (H : MatrixStage i) (H' : MatrixStage j)
    (hH : H.IsHermitian) (hH' : H'.IsHermitian)
    (hstep : H' = rawMap hij H) (β : ℝ) :
    rawMap hij (gibbsDensity H hH β) = gibbsDensity H' hH' β := by
  cases hstep
  change rawMap hij (hH.cfc (expWeight β)) = hH'.cfc (expWeight β)
  rw [← hH.cfc_eq, ← hH'.cfc_eq]
  exact StarAlgHom.map_cfc (rawMap hij) (expWeight β) H
    (by unfold expWeight; fun_prop)
    ((rawMap hij).toAlgHom.toLinearMap.continuous_of_finiteDimensional) hH hH'

/-- Normalized Gibbs transport, without any extension below the seed stage. -/
theorem gibbsFunctional_rawMap {i j : ℕ} (hij : i ≤ j)
    (H : MatrixStage i) (H' : MatrixStage j)
    (hH : H.IsHermitian) (hH' : H'.IsHermitian)
    (hstep : H' = rawMap hij H) (β : ℝ) (X : MatrixStage i) :
    gibbsFunctional H' hH' β (rawMap hij X) = gibbsFunctional H hH β X := by
  have hh (k : ℕ) (hik : i ≤ k) : (rawMap hik H).IsHermitian := by
    change star (rawMap hik H) = rawMap hik H
    rw [← map_star]
    exact congrArg (rawMap hik) hH
  have ht : ∀ {k : ℕ} (hik : i ≤ k),
      gibbsFunctional (rawMap hik H) (hh k hik) β (rawMap hik X) =
        gibbsFunctional H hH β X := by
    intro k hik
    induction hik with
    | refl =>
        simp [rawMap, concreteMap_id]
    | @step k hik ih =>
        have hs (Z : MatrixStage i) :
            rawMap (Nat.le.step hik) Z = concreteStep k (rawMap hik Z) := by
          simpa [rawMap, concreteData, concreteMap, map_succ] using
            congrArg (fun f => f Z) (map_succ concreteData hik)
        rw [hs X]
        exact (gibbsFunctional_concreteStep k (rawMap hik H)
          (rawMap (Nat.le.step hik) H) (hh k hik) (hh (k + 1) (Nat.le.step hik))
          (hs H) β (rawMap hik X)).trans ih
  cases hstep
  exact ht hij

/-- One-step cancellation uses only the original stage's parity hypotheses. -/
theorem gibbsFunctional_concreteStep_odd_zero (n : ℕ)
    (H Γ X : MatrixStage n) (H' : MatrixStage (n + 1))
    (hH : H.IsHermitian) (hH' : H'.IsHermitian)
    (hstep : H' = concreteStep n H) (hcomm : Commute H Γ)
    (hΓ : Γ * Γ = 1) (hodd : X * Γ = -(Γ * X)) (β : ℝ) :
    gibbsFunctional H' hH' β (concreteStep n X) = 0 := by
  rw [gibbsFunctional_concreteStep n H H' hH hH' hstep β X]
  exact gibbsFunctional_odd_zero H Γ X hH hcomm hΓ hodd β

/-- Cancellation at every later stage, from an arbitrary finite seed. -/
theorem gibbsFunctional_rawMap_odd_zero {i j : ℕ} (hij : i ≤ j)
    (H Γ X : MatrixStage i) (H' : MatrixStage j)
    (hH : H.IsHermitian) (hH' : H'.IsHermitian)
    (hstep : H' = rawMap hij H) (hcomm : Commute H Γ)
    (hΓ : Γ * Γ = 1) (hodd : X * Γ = -(Γ * X)) (β : ℝ) :
    gibbsFunctional H' hH' β (rawMap hij X) = 0 := by
  rw [gibbsFunctional_rawMap hij H H' hH hH' hstep β X]
  exact gibbsFunctional_odd_zero H Γ X hH hcomm hΓ hodd β

/-- Conditional colimit readout: compatibility is of functionals, not a
Hamiltonian extension from the scalar stage zero. -/
theorem gibbsColimitFunctional_transport_odd_zero
    (H : ∀ n, MatrixStage n) (hH : ∀ n, (H n).IsHermitian) (β : ℝ)
    (hCompat : Compatible (gibbsStageFunctional H hH β))
    {i j : ℕ} (hij : i ≤ j) (Γ X : MatrixStage i)
    (hcomm : Commute (H i) Γ) (hΓ : Γ * Γ = 1)
    (hodd : X * Γ = -(Γ * X)) :
    gibbsColimitFunctional H hH β hCompat (stageInjection j (rawMap hij X)) = 0 := by
  rw [gibbsColimitFunctional_stage]
  have hc := hCompat hij X
  change gibbsFunctional (H j) (hH j) β (rawMap hij X) =
    gibbsFunctional (H i) (hH i) β X at hc
  rw [hc]
  exact gibbsFunctional_odd_zero (H i) Γ X (hH i) hcomm hΓ hodd β

end InfoGeometry.Canonical.CuntzMatrixCompatibleStateNet
