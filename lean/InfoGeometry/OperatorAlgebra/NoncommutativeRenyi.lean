/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib
import InfoGeometry.Algebra.FiniteSpinAlgebra
set_option autoImplicit false

/-!
# Noncommutative Rényi operator kernels

This file owns the operator expressions underlying the Petz and sandwiched
Rényi constructions.  It deliberately stops before taking a logarithm or
dividing by `α - 1`: those are downstream scalar readouts and require
positivity/nonvanishing hypotheses on the chosen functional.

No simultaneous diagonalization is used.  Real powers are Mathlib continuous
functional calculus powers in the ambient noncommutative C-star algebra.
-/

namespace InfoGeometry.OperatorAlgebra.NoncommutativeRenyi

open scoped ComplexOrder

variable {A : Type*}
variable [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- A positive functional is tracial when it is cyclic on every product. -/
def IsTracial (τ : A →ₚ[ℂ] ℂ) : Prop :=
  ∀ a b : A, τ (a * b) = τ (b * a)

/--
The Petz Rényi operator kernel

`ρ ^ α * σ ^ (1 - α)`.

The order of multiplication is part of the definition and is not erased by a
commutativity or diagonalizability assumption.
-/
noncomputable def petzKernel (α : ℝ) (ρ σ : A) : A :=
  ρ ^ α * σ ^ (1 - α)

/--
The exponent used to conjugate `ρ` in the sandwiched Rényi kernel.

The order `α = 0` is excluded by the mathematical application, but the
operator expression is kept total at the definition level.  The appropriate
nonzero/order hypothesis belongs on the theorem that consumes it.
-/
noncomputable def sandwichExponent (α : ℝ) : ℝ :=
  (1 - α) / (2 * α)

/--
The positive-conjugation expression occurring before the outer Rényi power:

`σ ^ ((1 - α) / (2 * α)) * ρ * σ ^ ((1 - α) / (2 * α))`.
-/
noncomputable def sandwichedCore (α : ℝ) (ρ σ : A) : A :=
  star (σ ^ sandwichExponent α) * ρ * σ ^ sandwichExponent α

/--
The sandwiched Rényi operator kernel

`(σ ^ ((1 - α) / (2 * α)) * ρ *
    σ ^ ((1 - α) / (2 * α))) ^ α`.
-/
noncomputable def sandwichedKernel (α : ℝ) (ρ σ : A) : A :=
  sandwichedCore α ρ σ ^ α

/--
The operator-valued state surprisal `-log ρ`, formed by Mathlib continuous
functional calculus in the ambient noncommutative C-star algebra.

This is not a scalar entropy and no trace or simultaneous diagonalization is
taken here.
-/
noncomputable def stateSurprisal (ρ : A) : A :=
  -cfc Real.log ρ

/--
The relative log-density operator `log ρ - log σ`.

It is the noncommutative logarithmic likelihood-ratio kernel before weighting
by the source state or applying a positive functional.
-/
noncomputable def relativeLogDensity (ρ σ : A) : A :=
  cfc Real.log ρ - cfc Real.log σ

/--
The Umegaki relative-entropy operator kernel

`ρ * (log ρ - log σ)`.

The multiplication order is retained.  A scalar relative entropy is only a
downstream readout of this operator through an explicitly supplied positive
functional.
-/
noncomputable def umegakiKernel (ρ σ : A) : A :=
  ρ * relativeLogDensity ρ σ

/-- Downstream Petz moment supplied by a genuine Mathlib positive functional. -/
noncomputable def petzMoment
    (τ : A →ₚ[ℂ] ℂ) (α : ℝ) (ρ σ : A) : ℂ :=
  τ (petzKernel α ρ σ)

/--
Downstream sandwiched moment supplied by a genuine Mathlib positive
functional.
-/
noncomputable def sandwichedMoment
    (τ : A →ₚ[ℂ] ℂ) (α : ℝ) (ρ σ : A) : ℂ :=
  τ (sandwichedKernel α ρ σ)

/--
The Umegaki relative-entropy readout of the operator kernel through a genuine
Mathlib positive functional.
-/
noncomputable def umegakiRelativeEntropy
    (τ : A →ₚ[ℂ] ℂ) (ρ σ : A) : ℂ :=
  τ (umegakiKernel ρ σ)

@[simp]
theorem stateSurprisal_apply (ρ : A) :
    stateSurprisal ρ = -cfc Real.log ρ :=
  rfl

@[simp]
theorem relativeLogDensity_apply (ρ σ : A) :
    relativeLogDensity ρ σ = cfc Real.log ρ - cfc Real.log σ :=
  rfl

@[simp]
theorem relativeLogDensity_self (ρ : A) :
    relativeLogDensity ρ ρ = 0 := by
  simp [relativeLogDensity]

@[simp]
theorem umegakiKernel_apply (ρ σ : A) :
    umegakiKernel ρ σ = ρ * (cfc Real.log ρ - cfc Real.log σ) :=
  rfl

/-- Exact three-state decomposition of the ordered Umegaki kernel. This is an
algebraic identity in the ambient noncommutative algebra; it requires no
commutativity, positivity, normalization, or trace assumptions. Any entropy
or Pythagorean interpretation belongs to a later readout with its own
hypotheses. -/
theorem umegakiKernel_three_state (ρ σ τ : A) :
    umegakiKernel ρ τ = umegakiKernel ρ σ + umegakiKernel σ τ +
      (ρ - σ) * (cfc Real.log σ - cfc Real.log τ) := by
  simp only [umegakiKernel_apply]
  noncomm_ring

/-- Three-state decomposition after applying an arbitrary positive linear
functional. This remains an exact algebraic readout; positivity of the
functional alone does not assert trace-one state hypotheses or a metric
Pythagorean interpretation. -/
theorem umegakiRelativeEntropy_three_state
    (ω : A →ₚ[ℂ] ℂ) (ρ σ τ : A) :
    umegakiRelativeEntropy ω ρ τ =
      umegakiRelativeEntropy ω ρ σ + umegakiRelativeEntropy ω σ τ +
        ω ((ρ - σ) * (cfc Real.log σ - cfc Real.log τ)) := by
  change ω (umegakiKernel ρ τ) =
    ω (umegakiKernel ρ σ) + ω (umegakiKernel σ τ) +
      ω ((ρ - σ) * (cfc Real.log σ - cfc Real.log τ))
  rw [umegakiKernel_three_state ρ σ τ]
  simp only [map_add]

/-- The exact Umegaki Pythagorean equality is equivalent to vanishing of the
ordered logarithmic cross readout. -/
theorem umegakiRelativeEntropy_pythagorean_iff
    (ω : A →ₚ[ℂ] ℂ) (ρ σ τ : A) :
    umegakiRelativeEntropy ω ρ τ =
        umegakiRelativeEntropy ω ρ σ + umegakiRelativeEntropy ω σ τ ↔
      ω ((ρ - σ) * (cfc Real.log σ - cfc Real.log τ)) = 0 := by
  constructor
  · intro h
    have hthree := umegakiRelativeEntropy_three_state ω ρ σ τ
    have h' := hthree.symm.trans h
    have h'' :
        (umegakiRelativeEntropy ω ρ σ + umegakiRelativeEntropy ω σ τ) +
            ω ((ρ - σ) * (cfc Real.log σ - cfc Real.log τ)) =
          (umegakiRelativeEntropy ω ρ σ + umegakiRelativeEntropy ω σ τ) + 0 := by
      simpa using h'
    exact add_left_cancel h''
  · intro h
    calc
      umegakiRelativeEntropy ω ρ τ =
          umegakiRelativeEntropy ω ρ σ + umegakiRelativeEntropy ω σ τ +
            ω ((ρ - σ) * (cfc Real.log σ - cfc Real.log τ)) :=
        umegakiRelativeEntropy_three_state ω ρ σ τ
      _ = umegakiRelativeEntropy ω ρ σ + umegakiRelativeEntropy ω σ τ := by
        rw [h, add_zero]

@[simp]
theorem umegakiKernel_self (ρ : A) :
    umegakiKernel ρ ρ = 0 := by
  simp [umegakiKernel]

@[simp]
theorem umegakiRelativeEntropy_apply
    (τ : A →ₚ[ℂ] ℂ) (ρ σ : A) :
    umegakiRelativeEntropy τ ρ σ =
      τ (ρ * (cfc Real.log ρ - cfc Real.log σ)) :=
  rfl

@[simp]
theorem umegakiRelativeEntropy_self
    (τ : A →ₚ[ℂ] ℂ) (ρ : A) :
    umegakiRelativeEntropy τ ρ ρ = 0 := by
  simp [umegakiRelativeEntropy]

/-- The Umegaki readout is covariant under a star-algebra homomorphism when
the source and target positive functionals agree on mapped elements.  This
uses the noncommutative CFC logarithm and does not assume commutation of the
two operators.  It is an equality/covariance result, not a monotonicity theorem
for arbitrary quantum channels. -/
theorem umegakiRelativeEntropy_starAlgHom_eq
    {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (φ : A →⋆ₐ[ℂ] B)
    (τA : A →ₚ[ℂ] ℂ) (τB : B →ₚ[ℂ] ℂ)
    (hτ : ∀ x : A, τB (φ x) = τA x) (ρ σ : A)
    (hρ : IsSelfAdjoint ρ) (hσ : IsSelfAdjoint σ)
    (hρc : ContinuousOn Real.log (spectrum ℝ ρ))
    (hσc : ContinuousOn Real.log (spectrum ℝ σ)) :
    umegakiRelativeEntropy τA ρ σ =
      umegakiRelativeEntropy τB (φ ρ) (φ σ) := by
  have hlogρ : φ (cfc Real.log ρ) = cfc Real.log (φ ρ) :=
    φ.map_cfc Real.log ρ (hf := hρc) (ha := hρ) (hφa := hρ.map φ)
  have hlogσ : φ (cfc Real.log σ) = cfc Real.log (φ σ) :=
    φ.map_cfc Real.log σ (hf := hσc) (ha := hσ) (hφa := hσ.map φ)
  calc
    umegakiRelativeEntropy τA ρ σ = τB (φ (umegakiKernel ρ σ)) := by
      dsimp [umegakiRelativeEntropy]
      exact (hτ (umegakiKernel ρ σ)).symm
    _ = umegakiRelativeEntropy τB (φ ρ) (φ σ) := by
      simp [umegakiRelativeEntropy, umegakiKernel, relativeLogDensity,
        map_mul, map_sub, hlogρ, hlogσ]

@[simp]
theorem petzMoment_apply
    (τ : A →ₚ[ℂ] ℂ) (α : ℝ) (ρ σ : A) :
    petzMoment τ α ρ σ = τ (ρ ^ α * σ ^ (1 - α)) :=
  rfl

@[simp]
theorem sandwichedMoment_apply
    (τ : A →ₚ[ℂ] ℂ) (α : ℝ) (ρ σ : A) :
    sandwichedMoment τ α ρ σ =
      τ ((star (σ ^ ((1 - α) / (2 * α))) * ρ *
        σ ^ ((1 - α) / (2 * α))) ^ α) :=
  rfl

/--
The sandwiched core is positive whenever the state operator `ρ` is positive.

This is the native star-ordered-ring conjugation theorem; no commutation or
diagonalization hypothesis is used.
-/
theorem sandwichedCore_nonneg
    (α : ℝ) {ρ σ : A} (hρ : 0 ≤ ρ) :
    0 ≤ sandwichedCore α ρ σ := by
  exact star_left_conjugate_nonneg hρ (σ ^ sandwichExponent α)

/-- The outer CFC real power keeps the sandwiched Rényi kernel positive. -/
theorem sandwichedKernel_nonneg
    (α : ℝ) (ρ σ : A) :
    0 ≤ sandwichedKernel α ρ σ :=
  CFC.rpow_nonneg

/-- Traciality is symmetric under swapping the two factors. -/
theorem IsTracial.swap
    {τ : A →ₚ[ℂ] ℂ} (hτ : IsTracial τ) (a b : A) :
    τ (b * a) = τ (a * b) :=
  (hτ a b).symm

end InfoGeometry.OperatorAlgebra.NoncommutativeRenyi
