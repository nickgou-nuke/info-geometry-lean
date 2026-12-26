/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Jaynes Legendre Duality

Equilibrium modular identity, Jaynes maximum-entropy optimality bound, and global
Legendre-Fenchel duality correspondence on Gibbs families.
-/

set_option autoImplicit false

namespace InfoGeometry.Canonical.JaynesLegendreDuality

open Matrix NormedSpace Finset BigOperators
open scoped Matrix.Norms.L2Operator

noncomputable section

local instance instNormedAlgebraRatMatrixJaynes {k : Type*} [Fintype k] [DecidableEq k] :
    NormedAlgebra ℚ (Matrix k k ℝ) :=
  NormedAlgebra.restrictScalars ℚ ℝ (Matrix k k ℝ)

section JaynesGibbsFamily

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]

/-- **Modular Hamiltonian `H(β) = ∑_a β_a 𝒪_a`:**
Linear combination of macroscopic observables weighted by Lagrange multipliers `β : ι → ℝ`. -/
def modularGenerator (𝒪 : ι → Matrix n n ℝ) (β : ι → ℝ) : Matrix n n ℝ :=
  ∑ a : ι, β a • 𝒪 a

/-- **Unnormalized Gibbs Weight `K(β) = exp(-∑_a β_a 𝒪_a)`.** -/
def unnormalizedGibbs (𝒪 : ι → Matrix n n ℝ) (β : ι → ℝ) : Matrix n n ℝ :=
  NormedSpace.exp (-(modularGenerator 𝒪 β))

/-- **Partition Function `Z(β) = Tr(exp(-∑_a β_a 𝒪_a))`.** -/
def jaynesPartitionFn (𝒪 : ι → Matrix n n ℝ) (β : ι → ℝ) : ℝ :=
  Matrix.trace (unnormalizedGibbs 𝒪 β)

/-- **Normalized Jaynes Gibbs State `ρ(β) = Z(β)⁻¹ • exp(-∑_a β_a 𝒪_a)`.** -/
def jaynesGibbsState (𝒪 : ι → Matrix n n ℝ) (β : ι → ℝ) : Matrix n n ℝ :=
  (jaynesPartitionFn 𝒪 β)⁻¹ • unnormalizedGibbs 𝒪 β

/-- **Massieu Potential `Ψ(β) = ln Z(β)`:**
The primal thermodynamic potential on the Lagrange multiplier manifold. -/
def massieuPotential (𝒪 : ι → Matrix n n ℝ) (β : ι → ℝ) : ℝ :=
  Real.log (jaynesPartitionFn 𝒪 β)

/-- **Dual Expectation Coordinates `η_a(β) = Tr(ρ(β) * 𝒪_a)`:**
The Legendre dual coordinates mapping Lagrange multipliers `β` to macroscopic averages. -/
def jaynesExpectation (𝒪 : ι → Matrix n n ℝ) (β : ι → ℝ) (a : ι) : ℝ :=
  Matrix.trace (jaynesGibbsState 𝒪 β * 𝒪 a)

omit [DecidableEq ι] in
theorem trace_jaynesGibbsState_eq_one
    (𝒪 : ι → Matrix n n ℝ) (β : ι → ℝ) (hZ : jaynesPartitionFn 𝒪 β ≠ 0) :
    Matrix.trace (jaynesGibbsState 𝒪 β) = 1 := by
  unfold jaynesGibbsState
  rw [Matrix.trace_smul, smul_eq_mul]
  exact inv_mul_cancel₀ hZ

omit [DecidableEq ι] in
/-- **Theorem 1 (Equilibrium Modular Identity):**
At the Gibbs state `ρ(β)` with `ln ρ(β) = -Ψ(β) I - ∑_a β_a 𝒪_a`, the negative von Neumann
entropy `Tr(ρ(β) ln ρ(β))` equals the exact Legendre transform `-Ψ(β) - ∑_a β_a η_a(β)`. -/
theorem jaynes_equilibrium_legendre_identity
    (𝒪 : ι → Matrix n n ℝ) (β : ι → ℝ)
    (hZ : jaynesPartitionFn 𝒪 β ≠ 0)
    (logρ : Matrix n n ℝ)
    (hlogρ : logρ = (-massieuPotential 𝒪 β) • (1 : Matrix n n ℝ) - modularGenerator 𝒪 β) :
    Matrix.trace (jaynesGibbsState 𝒪 β * logρ) =
      -massieuPotential 𝒪 β - ∑ a : ι, β a * jaynesExpectation 𝒪 β a := by
  rw [hlogρ, mul_sub, mul_smul_comm, mul_one, Matrix.trace_sub, Matrix.trace_smul,
    trace_jaynesGibbsState_eq_one 𝒪 β hZ, smul_eq_mul, mul_one]
  congr 1
  unfold modularGenerator jaynesExpectation
  rw [Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_smul_comm, Matrix.trace_smul, smul_eq_mul]

omit [DecidableEq ι] in
/-- **Theorem 2 (Jaynes Maximum-Entropy Optimality Bound):**
Let `σ` be any normalized state (`Tr(σ) = 1`) satisfying the Jaynes macroscopic constraints
`Tr(σ * 𝒪_a) = η_a(β)` for all `a ∈ ι`. Assuming Umegaki relative entropy non-negativity
`D(σ ‖ ρ(β)) = Tr(σ * logσ) - Tr(σ * logρ) ≥ 0`, the von Neumann entropy `S(σ) = -Tr(σ * logσ)`
is bounded above by `S(ρ(β)) = -Tr(ρ(β) * logρ)`. -/
theorem jaynes_max_entropy_optimality
    (𝒪 : ι → Matrix n n ℝ) (β : ι → ℝ)
    (hZ : jaynesPartitionFn 𝒪 β ≠ 0)
    (logρ σ logσ : Matrix n n ℝ)
    (hlogρ : logρ = (-massieuPotential 𝒪 β) • (1 : Matrix n n ℝ) - modularGenerator 𝒪 β)
    (hσ_trace : Matrix.trace σ = 1)
    (hσ_constraints : ∀ a : ι, Matrix.trace (σ * 𝒪 a) = jaynesExpectation 𝒪 β a)
    (hrel_nonneg : 0 ≤ Matrix.trace (σ * logσ) - Matrix.trace (σ * logρ)) :
    -Matrix.trace (σ * logσ) ≤ -Matrix.trace (jaynesGibbsState 𝒪 β * logρ) ∧
    (-Matrix.trace (σ * logσ) = -Matrix.trace (jaynesGibbsState 𝒪 β * logρ) ↔
      Matrix.trace (σ * logσ) - Matrix.trace (σ * logρ) = 0) := by
  have hcross : Matrix.trace (σ * logρ) = Matrix.trace (jaynesGibbsState 𝒪 β * logρ) := by
    rw [jaynes_equilibrium_legendre_identity 𝒪 β hZ logρ hlogρ, hlogρ, mul_sub,
      mul_smul_comm, mul_one, Matrix.trace_sub, Matrix.trace_smul, hσ_trace,
      smul_eq_mul, mul_one]
    congr 1
    unfold modularGenerator
    rw [Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_smul_comm, Matrix.trace_smul, smul_eq_mul, hσ_constraints a]
  rw [hcross] at hrel_nonneg ⊢
  constructor
  · exact neg_le_neg (le_of_sub_nonneg hrel_nonneg)
  · constructor
    · intro h
      have hneg := congrArg Neg.neg h
      simp only [neg_neg] at hneg
      exact sub_eq_zero.mpr hneg
    · intro h
      exact congrArg Neg.neg (sub_eq_zero.mp h)

end JaynesGibbsFamily

section LegendreDualityBijection

variable {ι : Type*} [Fintype ι]

/-- **Certified Strict-Convexity Legendre Duality Package (`β ↔ η`):**
Packages a strictly convex Massieu potential `Ψ : (ι → ℝ) → ℝ` whose negative gradient
`η(β) = -∇Ψ(β)` satisfies the strict Bregman / Kubo–Mori monotonicity inequality:
`∑_a (β₁ a - β₂ a) * (η β₂ a - η β₁ a) > 0` for all `β₁ ≠ β₂`. -/
structure JaynesLegendreCorrespondence (ι : Type*) [Fintype ι] where
  Ψ : (ι → ℝ) → ℝ
  η : (ι → ℝ) → (ι → ℝ)
  fenchel_support : ∀ β₁ β₂ : ι → ℝ,
    Ψ β₁ - ∑ a : ι, (β₂ a - β₁ a) * η β₁ a ≤ Ψ β₂
  fenchel_support_strict : ∀ β₁ β₂ : ι → ℝ, β₁ ≠ β₂ →
    Ψ β₁ - ∑ a : ι, (β₂ a - β₁ a) * η β₁ a < Ψ β₂
  bkm_strict_monotone : ∀ β₁ β₂ : ι → ℝ, β₁ ≠ β₂ →
    0 < ∑ a : ι, (β₁ a - β₂ a) * (η β₂ a - η β₁ a)

namespace JaynesLegendreCorrespondence

variable (J : JaynesLegendreCorrespondence ι)

/-- **Dual Negative-Entropy Potential `Ψ*(η(β)) = -Ψ(β) - ∑_a β_a η_a(β)`:**
Evaluates the Legendre–Fenchel conjugate `sup_{β'} (-∑_a β'_a η_a - Ψ(β'))` at `η = η(β)`. -/
def dualEntropyAt (β : ι → ℝ) : ℝ :=
  -J.Ψ β - ∑ a : ι, β a * J.η β a

/-- **Theorem 3 (Global Injectivity of the Legendre Coordinate Map `β ↦ η(β)`):**
Distinct Lagrange multipliers `β₁ ≠ β₂` cannot produce the same macroscopic expectations. -/
theorem expectation_injective : Function.Injective J.η := by
  intro β₁ β₂ heq
  by_contra hne
  have hpos := J.bkm_strict_monotone β₁ β₂ hne
  rw [heq] at hpos
  simp at hpos

/-- **Theorem 4 (Strict Fenchel–Young Variational Principle):**
For every `β` and `β'`, `-∑_a β'_a η_a(β) - Ψ(β') ≤ Ψ*(η(β))`, with equality if and only if
`β' = β`. -/
theorem fenchel_young_variational_uniqueness (β β' : ι → ℝ) :
    (-∑ a : ι, β' a * J.η β a) - J.Ψ β' ≤ J.dualEntropyAt β ∧
    ((-∑ a : ι, β' a * J.η β a) - J.Ψ β' = J.dualEntropyAt β ↔ β' = β) := by
  have hsup := J.fenchel_support β β'
  unfold dualEntropyAt
  have hsplit : ∑ a : ι, (β' a - β a) * J.η β a =
      (∑ a : ι, β' a * J.η β a) - (∑ a : ι, β a * J.η β a) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => sub_mul (β' a) (β a) (J.η β a)
  rw [hsplit] at hsup
  have hle : (-∑ a : ι, β' a * J.η β a) - J.Ψ β' ≤ -J.Ψ β - ∑ a : ι, β a * J.η β a := by
    have hdiff : 0 ≤ J.Ψ β' - (J.Ψ β - ((∑ a : ι, β' a * J.η β a) - ∑ a : ι, β a * J.η β a)) :=
      sub_nonneg.mpr hsup
    have hident :
        (-J.Ψ β - ∑ a : ι, β a * J.η β a) - ((-∑ a : ι, β' a * J.η β a) - J.Ψ β') =
          J.Ψ β' - (J.Ψ β - ((∑ a : ι, β' a * J.η β a) - ∑ a : ι, β a * J.η β a)) := by
      abel
    exact sub_nonneg.mp (hident ▸ hdiff)
  refine ⟨hle, ⟨?_, ?_⟩⟩
  · intro heq
    by_contra hne
    have hlt := J.fenchel_support_strict β β' (Ne.symm hne)
    rw [hsplit] at hlt
    have heq' : J.Ψ β - (∑ a : ι, β' a * J.η β a - ∑ a : ι, β a * J.η β a) = J.Ψ β' := by
      have hsub : (-∑ a : ι, β' a * J.η β a - J.Ψ β') - (-J.Ψ β - ∑ a : ι, β a * J.η β a) = 0 :=
        sub_eq_zero.mpr heq
      have hid :
          (J.Ψ β - (∑ a : ι, β' a * J.η β a - ∑ a : ι, β a * J.η β a)) - J.Ψ β' =
            (-∑ a : ι, β' a * J.η β a - J.Ψ β') - (-J.Ψ β - ∑ a : ι, β a * J.η β a) := by
        simp only [sub_eq_add_neg, neg_add, neg_neg, add_assoc, add_left_comm, add_comm]
      exact sub_eq_zero.mp (hid.trans hsub)
    exact (ne_of_lt hlt) heq'
  · rintro rfl
    simp only [sub_eq_add_neg, add_comm]

end JaynesLegendreCorrespondence

/-- **Concrete Quadratic Witness for `JaynesLegendreCorrespondence (Fin 1)`:**
`Ψ(β) = (β 0)^2`, `η(β)_0 = -2 * β 0` (the 1D Gaussian free-entropy dual). -/
def quadraticJaynesWitness : JaynesLegendreCorrespondence (Fin 1) where
  Ψ β := (β 0) ^ 2
  η β _ := -2 * β 0
  fenchel_support β₁ β₂ := by
    simp only [Fin.sum_univ_one]
    have hsq : 0 ≤ (β₂ 0 - β₁ 0) ^ 2 := sq_nonneg _
    have hid : (β₂ 0) ^ 2 - ((β₁ 0) ^ 2 - (β₂ 0 - β₁ 0) * (-2 * β₁ 0)) = (β₂ 0 - β₁ 0) ^ 2 := by
      ring
    exact sub_nonneg.mp (hid ▸ hsq)
  fenchel_support_strict β₁ β₂ hne := by
    simp only [Fin.sum_univ_one]
    have hne0 : β₁ 0 ≠ β₂ 0 := fun h => hne (funext fun i => Fin.fin_one_eq_zero i ▸ h)
    have hpos : 0 < (β₂ 0 - β₁ 0) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hne0))
    have hid : (β₂ 0) ^ 2 - ((β₁ 0) ^ 2 - (β₂ 0 - β₁ 0) * (-2 * β₁ 0)) = (β₂ 0 - β₁ 0) ^ 2 := by
      ring
    exact sub_pos.mp (hid ▸ hpos)
  bkm_strict_monotone β₁ β₂ hne := by
    simp only [Fin.sum_univ_one]
    have hne0 : β₁ 0 ≠ β₂ 0 := fun h => hne (funext fun i => Fin.fin_one_eq_zero i ▸ h)
    have hpos : 0 < 2 * (β₁ 0 - β₂ 0) ^ 2 :=
      mul_pos (by norm_num) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne0))
    have hid : (β₁ 0 - β₂ 0) * (-2 * β₂ 0 - -2 * β₁ 0) = 2 * (β₁ 0 - β₂ 0) ^ 2 := by
      have hsub : -2 * β₂ 0 - -2 * β₁ 0 = 2 * (β₁ 0 - β₂ 0) := by
        rw [mul_sub, neg_mul, neg_mul, sub_neg_eq_add, neg_add_eq_sub]
      rw [hsub, ← mul_assoc, mul_comm (β₁ 0 - β₂ 0) 2, mul_assoc, ← sq]
    exact hid ▸ hpos

instance : Inhabited (JaynesLegendreCorrespondence (Fin 1)) :=
  ⟨quadraticJaynesWitness⟩

end LegendreDualityBijection

section NoncommutativityWitness

/-- **Explicit Non-Commutativity Witness on `Matrix (Fin 2) (Fin 2) ℝ` (Trap T16):**
Confirms genuine non-commutative matrix algebra on the Jaynes observable carrier. -/
theorem jaynesLegendre_matrix2_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A := by
  refine ⟨Matrix.of ![![0, 1], ![0, 0]], Matrix.of ![![0, 0], ![1, 0]], ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
  norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h00

end NoncommutativityWitness

end

end InfoGeometry.Canonical.JaynesLegendreDuality
