/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.CausalFermion.FiniteDiscreteAction
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Calculus.LocalExtr.Basic

set_option autoImplicit false

/-!
# Exact variation of the finite weighted CFS action

The endpoint-symmetric finite closed-chain Lagrangian makes the finite
double-sum action a quadratic form in its site weights. These identities are
finite algebra only; they do not supply a measure-theoretic CFS variation,
admissibility of a perturbed positive measure, or a simplex-constrained
measure-theoretic minimizer theorem. The linewise local-minimum result below
concerns the real-valued affine extension and is stated separately.
-/

namespace InfoGeometry.CausalFermion

open scoped BigOperators
open scoped Topology

/-- The finite probability simplex expressed on function-valued weights by
the image of Mathlib's native finitely supported `StdSimplex` weights. -/
noncomputable def finiteProbabilitySimplex {M : Type*} [Fintype M] :
    Set (M → ℝ) :=
  Set.range (fun p : Convexity.StdSimplex ℝ M => (p.weights : M → ℝ))

/-- Membership in the function-valued image of `StdSimplex` is exactly
nonnegativity together with unit total mass. -/
theorem mem_finiteProbabilitySimplex_iff {M : Type*} [Fintype M]
    (u : M → ℝ) :
    u ∈ finiteProbabilitySimplex (M := M) ↔
      (∀ x, 0 ≤ u x) ∧ ∑ x, u x = 1 := by
  change u ∈ Set.range
    (fun p : Convexity.StdSimplex ℝ M => (p.weights : M → ℝ)) ↔ _
  rw [Convexity.StdSimplex.range_toFun_comp_weights]
  simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]

/-- The finite probability simplex is compact in the product topology on
site weights. It is the continuous image of Mathlib's compact standard
simplex. -/
theorem finiteProbabilitySimplex_isCompact {M : Type*} [Fintype M] :
    IsCompact (finiteProbabilitySimplex (M := M)) := by
  unfold finiteProbabilitySimplex
  exact isCompact_range (continuous_pi fun x => by fun_prop)

/-- The finite probability simplex is nonempty whenever the site type is. -/
theorem finiteProbabilitySimplex_nonempty {M : Type*} [Fintype M]
    [Nonempty M] : (finiteProbabilitySimplex (M := M)).Nonempty := by
  obtain ⟨x⟩ := ‹Nonempty M›
  exact ⟨(Convexity.StdSimplex.single x).weights,
    ⟨Convexity.StdSimplex.single x, rfl⟩⟩

/-- The finite discrete causal action is continuous in the real site weights.
The pointwise spectral Lagrangians are fixed coefficients in this polynomial. -/
theorem finiteDiscreteCausalAction_continuous (n : ℕ) {M H : Type*}
    [Fintype M] [DecidableEq M] [Fintype H] [DecidableEq H]
    (κ : ℝ) (η : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ)
    (E : M → Matrix (Fin (2 * n)) H ℂ) :
    Continuous (fun w : M → ℝ => finiteDiscreteCausalAction n κ η E w) := by
  unfold finiteDiscreteCausalAction
  fun_prop

/-- Every nonempty finite site system has a global minimum of the finite
discrete causal action on Mathlib's probability simplex. This is a finite
existence theorem, not existence of a measure-theoretic CFS minimizer. -/
theorem exists_finiteDiscreteCausalAction_minimizer (n : ℕ)
    {M H : Type*} [Fintype M] [DecidableEq M] [Nonempty M]
    [Fintype H] [DecidableEq H] (κ : ℝ)
    (η : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ)
    (E : M → Matrix (Fin (2 * n)) H ℂ) :
    ∃ w ∈ finiteProbabilitySimplex (M := M),
      IsMinOn (fun u => finiteDiscreteCausalAction n κ η E u)
        finiteProbabilitySimplex w := by
  exact (finiteProbabilitySimplex_isCompact (M := M)).exists_isMinOn
    (finiteProbabilitySimplex_nonempty (M := M))
    (finiteDiscreteCausalAction_continuous n κ η E).continuousOn

/-- The finite point-pair kernel used by the discrete CFS action. -/
noncomputable def finiteDiscreteCausalKernel (n : ℕ) {M H : Type*}
    [Fintype H] [DecidableEq H] (κ : ℝ)
    (η : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ)
    (E : M → Matrix (Fin (2 * n)) H ℂ) (x y : M) : ℝ :=
  finiteClosedChainKappaLagrangian n κ η (E x) (E y)

theorem finiteDiscreteCausalKernel_symm (n : ℕ) {M H : Type*}
    [Fintype H] [DecidableEq H] (κ : ℝ)
    (η : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ)
    (E : M → Matrix (Fin (2 * n)) H ℂ) (x y : M) :
    finiteDiscreteCausalKernel n κ η E x y =
      finiteDiscreteCausalKernel n κ η E y x := by
  exact finiteClosedChainKappaLagrangian_swap n κ η (E x) (E y)

/-- Symmetric bilinear form obtained by integrating the finite point-pair
kernel against two real site-weight functions. -/
noncomputable def finiteDiscreteCausalBilinear (n : ℕ) {M H : Type*}
    [Fintype M] [DecidableEq M] [Fintype H] [DecidableEq H]
    (κ : ℝ) (η : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ)
    (E : M → Matrix (Fin (2 * n)) H ℂ) (u v : M → ℝ) : ℝ :=
  ∑ x : M, ∑ y : M,
    (u x * v y) * finiteDiscreteCausalKernel n κ η E x y

theorem finiteDiscreteCausalBilinear_add_left (n : ℕ) {M H : Type*}
    [Fintype M] [DecidableEq M] [Fintype H] [DecidableEq H]
    (κ : ℝ) (η : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ)
    (E : M → Matrix (Fin (2 * n)) H ℂ) (u v w : M → ℝ) :
    finiteDiscreteCausalBilinear n κ η E (u + v) w =
      finiteDiscreteCausalBilinear n κ η E u w +
        finiteDiscreteCausalBilinear n κ η E v w := by
  simp [finiteDiscreteCausalBilinear, Pi.add_apply, add_mul,
    Finset.sum_add_distrib]

theorem finiteDiscreteCausalBilinear_add_right (n : ℕ) {M H : Type*}
    [Fintype M] [DecidableEq M] [Fintype H] [DecidableEq H]
    (κ : ℝ) (η : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ)
    (E : M → Matrix (Fin (2 * n)) H ℂ) (u v w : M → ℝ) :
    finiteDiscreteCausalBilinear n κ η E u (v + w) =
      finiteDiscreteCausalBilinear n κ η E u v +
        finiteDiscreteCausalBilinear n κ η E u w := by
  simp [finiteDiscreteCausalBilinear, Pi.add_apply, mul_add,
    add_mul, Finset.sum_add_distrib]

theorem finiteDiscreteCausalBilinear_smul_left (n : ℕ) {M H : Type*}
    [Fintype M] [DecidableEq M] [Fintype H] [DecidableEq H]
    (κ a : ℝ) (η : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ)
    (E : M → Matrix (Fin (2 * n)) H ℂ) (u v : M → ℝ) :
    finiteDiscreteCausalBilinear n κ η E (a • u) v =
      a * finiteDiscreteCausalBilinear n κ η E u v := by
  simp [finiteDiscreteCausalBilinear, Pi.smul_apply, Finset.mul_sum,
    mul_assoc]

theorem finiteDiscreteCausalBilinear_smul_right (n : ℕ) {M H : Type*}
    [Fintype M] [DecidableEq M] [Fintype H] [DecidableEq H]
    (κ a : ℝ) (η : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ)
    (E : M → Matrix (Fin (2 * n)) H ℂ) (u v : M → ℝ) :
    finiteDiscreteCausalBilinear n κ η E u (a • v) =
      a * finiteDiscreteCausalBilinear n κ η E u v := by
  simp [finiteDiscreteCausalBilinear, Pi.smul_apply, Finset.mul_sum,
    mul_assoc, mul_left_comm]

theorem finiteDiscreteCausalBilinear_swap (n : ℕ) {M H : Type*}
    [Fintype M] [DecidableEq M] [Fintype H] [DecidableEq H]
    (κ : ℝ) (η : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ)
    (E : M → Matrix (Fin (2 * n)) H ℂ) (u v : M → ℝ) :
    finiteDiscreteCausalBilinear n κ η E u v =
      finiteDiscreteCausalBilinear n κ η E v u := by
  unfold finiteDiscreteCausalBilinear
  calc
    (∑ x : M, ∑ y : M,
        (u x * v y) * finiteDiscreteCausalKernel n κ η E x y) =
      ∑ y : M, ∑ x : M,
        (u x * v y) * finiteDiscreteCausalKernel n κ η E x y := by
          exact Finset.sum_comm
    _ = ∑ y : M, ∑ x : M,
        (v y * u x) * finiteDiscreteCausalKernel n κ η E y x := by
          apply Finset.sum_congr rfl
          intro y hy
          apply Finset.sum_congr rfl
          intro x hx
          rw [finiteDiscreteCausalKernel_symm]
          have hscalar : (u x * v y) * finiteDiscreteCausalKernel n κ η E y x = (v y * u x) * finiteDiscreteCausalKernel n κ η E y x := by
            ring
          exact hscalar
    _ = ∑ x : M, ∑ y : M,
        (v x * u y) * finiteDiscreteCausalKernel n κ η E x y := by
          rw [Finset.sum_comm]

/-- The pointwise finite action is the diagonal of its associated symmetric
bilinear form. -/
theorem finiteDiscreteCausalAction_eq_bilinear (n : ℕ) {M H : Type*}
    [Fintype M] [DecidableEq M] [Fintype H] [DecidableEq H]
    (κ : ℝ) (η : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ)
    (E : M → Matrix (Fin (2 * n)) H ℂ) (w : M → ℝ) :
    finiteDiscreteCausalAction n κ η E w =
      finiteDiscreteCausalBilinear n κ η E w w := by
  rfl

/-- First variation of the finite action in a direction `v`, at weights `w`.
This is an exact algebraic coefficient identity, not an analytic derivative
or a claim that the perturbation remains nonnegative. -/
theorem finiteDiscreteCausalAction_variation (n : ℕ) {M H : Type*}
    [Fintype M] [DecidableEq M] [Fintype H] [DecidableEq H]
    (κ t : ℝ) (η : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ)
    (E : M → Matrix (Fin (2 * n)) H ℂ) (w v : M → ℝ) :
    finiteDiscreteCausalAction n κ η E (fun x => w x + t * v x) =
      finiteDiscreteCausalAction n κ η E w +
        t * (2 * finiteDiscreteCausalBilinear n κ η E v w) +
        t ^ 2 * finiteDiscreteCausalAction n κ η E v := by
  unfold finiteDiscreteCausalAction finiteDiscreteCausalBilinear
  simp_rw [finiteDiscreteCausalKernel]
  -- The remaining identity is the quadratic expansion of a symmetric kernel.
  simp only [Finset.sum_add_distrib, mul_add, add_mul]
  have hcross :
      (∑ x : M, ∑ y : M,
          (w x * (t * v y)) *
            finiteClosedChainKappaLagrangian n κ η (E x) (E y)) =
        t * (∑ x : M, ∑ y : M,
          (v x * w y) *
            finiteClosedChainKappaLagrangian n κ η (E x) (E y)) := by
    calc
      (∑ x : M, ∑ y : M,
          (w x * (t * v y)) *
            finiteClosedChainKappaLagrangian n κ η (E x) (E y)) =
        ∑ x : M, t * ∑ y : M,
          (w x * v y) *
            finiteClosedChainKappaLagrangian n κ η (E x) (E y) := by
              apply Finset.sum_congr rfl
              intro x hx
              simp_rw [show ∀ y, (w x * (t * v y)) *
                  finiteClosedChainKappaLagrangian n κ η (E x) (E y) =
                  t * ((w x * v y) *
                    finiteClosedChainKappaLagrangian n κ η (E x) (E y)) by
                intro y
                have hscalar : (w x * (t * v y)) * finiteClosedChainKappaLagrangian n κ η (E x) (E y) = t * ((w x * v y) * finiteClosedChainKappaLagrangian n κ η (E x) (E y)) := by
                  ring
                exact hscalar]
              rw [← Finset.mul_sum]
      _ = t * (∑ x : M, ∑ y : M,
          (w x * v y) *
            finiteClosedChainKappaLagrangian n κ η (E x) (E y)) := by
              rw [← Finset.mul_sum]
      _ = t * (∑ x : M, ∑ y : M,
          (v x * w y) *
            finiteClosedChainKappaLagrangian n κ η (E x) (E y)) := by
              congr 1
              change finiteDiscreteCausalBilinear n κ η E w v =
                finiteDiscreteCausalBilinear n κ η E v w
              exact finiteDiscreteCausalBilinear_swap n κ η E w v
  have hcross₂ :
      (∑ x : M, ∑ y : M,
          ((t * v x) * w y) *
            finiteClosedChainKappaLagrangian n κ η (E x) (E y)) =
        t * (∑ x : M, ∑ y : M,
          (v x * w y) *
            finiteClosedChainKappaLagrangian n κ η (E x) (E y)) := by
    calc
      (∑ x : M, ∑ y : M,
          ((t * v x) * w y) *
            finiteClosedChainKappaLagrangian n κ η (E x) (E y)) =
        ∑ x : M, t * ∑ y : M,
          (v x * w y) *
            finiteClosedChainKappaLagrangian n κ η (E x) (E y) := by
          apply Finset.sum_congr rfl
          intro x hx
          simp_rw [show ∀ y, ((t * v x) * w y) *
              finiteClosedChainKappaLagrangian n κ η (E x) (E y) =
              t * ((v x * w y) *
                finiteClosedChainKappaLagrangian n κ η (E x) (E y)) by
            intro y
            have hscalar : ((t * v x) * w y) * finiteClosedChainKappaLagrangian n κ η (E x) (E y) = t * ((v x * w y) * finiteClosedChainKappaLagrangian n κ η (E x) (E y)) := by
              ring
            exact hscalar]
          rw [← Finset.mul_sum]
      _ = t * (∑ x : M, ∑ y : M,
          (v x * w y) *
            finiteClosedChainKappaLagrangian n κ η (E x) (E y)) := by
          rw [← Finset.mul_sum]
  have hquad :
      (∑ x : M, ∑ y : M,
          ((t * v x) * (t * v y)) *
            finiteClosedChainKappaLagrangian n κ η (E x) (E y)) =
        t ^ 2 * (∑ x : M, ∑ y : M,
          (v x * v y) *
            finiteClosedChainKappaLagrangian n κ η (E x) (E y)) := by
    calc
      (∑ x : M, ∑ y : M,
          ((t * v x) * (t * v y)) *
            finiteClosedChainKappaLagrangian n κ η (E x) (E y)) =
        ∑ x : M, t ^ 2 * ∑ y : M,
          (v x * v y) *
            finiteClosedChainKappaLagrangian n κ η (E x) (E y) := by
          apply Finset.sum_congr rfl
          intro x hx
          simp_rw [show ∀ y, ((t * v x) * (t * v y)) *
              finiteClosedChainKappaLagrangian n κ η (E x) (E y) =
              t ^ 2 * ((v x * v y) *
                finiteClosedChainKappaLagrangian n κ η (E x) (E y)) by
            intro y
            have hscalar : ((t * v x) * (t * v y)) * finiteClosedChainKappaLagrangian n κ η (E x) (E y) = t ^ 2 * ((v x * v y) * finiteClosedChainKappaLagrangian n κ η (E x) (E y)) := by
              ring
            exact hscalar]
          rw [← Finset.mul_sum]
      _ = t ^ 2 * (∑ x : M, ∑ y : M,
          (v x * v y) *
            finiteClosedChainKappaLagrangian n κ η (E x) (E y)) := by
          rw [← Finset.mul_sum]
  rw [hcross]
  rw [hcross₂]
  rw [hquad]
  let actionAtW : ℝ := ∑ x : M, ∑ y : M, (w x * w y) * finiteClosedChainKappaLagrangian n κ η (E x) (E y)
  let firstCoefficient : ℝ := ∑ x : M, ∑ y : M, (v x * w y) * finiteClosedChainKappaLagrangian n κ η (E x) (E y)
  let secondCoefficient : ℝ := ∑ x : M, ∑ y : M, (v x * v y) * finiteClosedChainKappaLagrangian n κ η (E x) (E y)
  have hscalar : actionAtW + t * firstCoefficient + t * firstCoefficient + t ^ 2 * secondCoefficient = actionAtW + t * (2 * firstCoefficient) + t ^ 2 * secondCoefficient := by
    ring
  simpa [actionAtW, firstCoefficient, secondCoefficient, add_assoc] using hscalar

/-- The associated potential at a site for a finite weight function. -/
noncomputable def finiteDiscreteCausalPotential (n : ℕ) {M H : Type*}
    [Fintype M] [DecidableEq M] [Fintype H] [DecidableEq H]
    (κ : ℝ) (η : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ)
    (E : M → Matrix (Fin (2 * n)) H ℂ) (w : M → ℝ) (x : M) : ℝ :=
  ∑ y : M, w y * finiteDiscreteCausalKernel n κ η E x y

private theorem finiteDiscreteCausalBilinear_eq_weightedPotential
    (n : ℕ) {M H : Type*} [Fintype M] [DecidableEq M]
    [Fintype H] [DecidableEq H] (κ : ℝ)
    (η : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ)
    (E : M → Matrix (Fin (2 * n)) H ℂ) (u w : M → ℝ) :
    finiteDiscreteCausalBilinear n κ η E u w =
      ∑ x : M, u x * finiteDiscreteCausalPotential n κ η E w x := by
  unfold finiteDiscreteCausalBilinear finiteDiscreteCausalPotential
  calc
    (∑ x : M, ∑ y : M,
        (u x * w y) * finiteDiscreteCausalKernel n κ η E x y) =
      ∑ x : M, u x * ∑ y : M,
        w y * finiteDiscreteCausalKernel n κ η E x y := by
          congr 1
          ext x
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro y hy
          ring
    _ = ∑ x : M, u x * ∑ y : M,
        w y * finiteDiscreteCausalKernel n κ η E x y := rfl

/-- If the finite first-variation coefficient vanishes in every direction
of zero total mass, then the associated potential is constant. -/
theorem finiteDiscreteCausalPotential_eq_const_of_stationary
    (n : ℕ) {M H : Type*} [Fintype M] [DecidableEq M] [Nonempty M]
    [Fintype H] [DecidableEq H] (κ : ℝ)
    (η : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ)
    (E : M → Matrix (Fin (2 * n)) H ℂ) (w : M → ℝ)
    (hstationary : ∀ v : M → ℝ,
      (∑ x : M, v x = 0) →
        finiteDiscreteCausalBilinear n κ η E v w = 0) :
    ∃ c : ℝ, ∀ x : M,
      finiteDiscreteCausalPotential n κ η E w x = c := by
  classical
  let x₀ : M := Classical.choice ‹Nonempty M›
  refine ⟨finiteDiscreteCausalPotential n κ η E w x₀, ?_⟩
  intro x
  by_cases hx : x = x₀
  · simp [hx]
  · let v : M → ℝ := Pi.single x (1 : ℝ) - Pi.single x₀ 1
    have hmass : ∑ z : M, v z = 0 := by
      simp [v]
    have hfirst := hstationary v hmass
    have hrepresentation :=
      finiteDiscreteCausalBilinear_eq_weightedPotential n κ η E v w
    have hdifference :
        finiteDiscreteCausalBilinear n κ η E v w =
          finiteDiscreteCausalPotential n κ η E w x -
            finiteDiscreteCausalPotential n κ η E w x₀ := by
      rw [hrepresentation]
      change (∑ z : M,
          ((Pi.single x (1 : ℝ) : M → ℝ) z -
            (Pi.single x₀ (1 : ℝ) : M → ℝ) z) *
            finiteDiscreteCausalPotential n κ η E w z) = _
      simp_rw [sub_mul]
      rw [Finset.sum_sub_distrib]
      simp [Pi.single_apply]
    rw [hdifference] at hfirst
    exact sub_eq_zero.mp hfirst

/-- Constant potential annihilates the first-variation coefficient along a
zero-total-mass direction. -/
theorem finiteDiscreteCausalBilinear_eq_zero_of_constantPotential
    (n : ℕ) {M H : Type*} [Fintype M] [DecidableEq M]
    [Fintype H] [DecidableEq H] (κ c : ℝ)
    (η : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ)
    (E : M → Matrix (Fin (2 * n)) H ℂ) (w v : M → ℝ)
    (hpotential : ∀ x, finiteDiscreteCausalPotential n κ η E w x = c)
    (hmass : ∑ x : M, v x = 0) :
    finiteDiscreteCausalBilinear n κ η E v w = 0 := by
  unfold finiteDiscreteCausalBilinear finiteDiscreteCausalPotential at *
  calc
    (∑ x : M, ∑ y : M,
        (v x * w y) * finiteDiscreteCausalKernel n κ η E x y) =
      ∑ x : M, v x * ∑ y : M,
        w y * finiteDiscreteCausalKernel n κ η E x y := by
          congr 1
          ext x
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro y hy
          have hscalar : (v x * w y) *
              finiteDiscreteCausalKernel n κ η E x y =
            v x * (w y * finiteDiscreteCausalKernel n κ η E x y) := by
            ring
          exact hscalar
    _ = ∑ x : M, v x * c := by
          apply Finset.sum_congr rfl
          intro x hx
          rw [hpotential x]
    _ = 0 := by rw [← Finset.sum_mul, hmass, zero_mul]

/-- On a finite nonempty site type, constant potential is equivalent to
vanishing of the first-variation coefficient in every zero-total-mass
direction. This is the exact finite Euler–Lagrange stationarity criterion;
it makes no positivity or continuum claim. -/
theorem finiteDiscreteCausal_stationary_iff_constantPotential
    (n : ℕ) {M H : Type*} [Fintype M] [DecidableEq M] [Nonempty M]
    [Fintype H] [DecidableEq H] (κ : ℝ)
    (η : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ)
    (E : M → Matrix (Fin (2 * n)) H ℂ) (w : M → ℝ) :
    (∀ v : M → ℝ,
      (∑ x : M, v x = 0) →
        finiteDiscreteCausalBilinear n κ η E v w = 0) ↔
      ∃ c : ℝ, ∀ x : M,
        finiteDiscreteCausalPotential n κ η E w x = c := by
  constructor
  · exact finiteDiscreteCausalPotential_eq_const_of_stationary n κ η E w
  · rintro ⟨c, hc⟩ v hmass
    exact finiteDiscreteCausalBilinear_eq_zero_of_constantPotential
      n κ c η E w v hc hmass

/-- The real one-parameter restriction of the finite weighted CFS action to
an affine weight direction. -/
noncomputable def finiteDiscreteCausalActionAlong
    (n : ℕ) {M H : Type*} [Fintype M] [DecidableEq M]
    [Fintype H] [DecidableEq H] (κ : ℝ)
    (η : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ)
    (E : M → Matrix (Fin (2 * n)) H ℂ) (w v : M → ℝ) : ℝ → ℝ :=
  fun t => finiteDiscreteCausalAction n κ η E (fun x => w x + t * v x)

/-- The exact quadratic variation identity identifies the derivative of the
action along an affine weight line with twice its bilinear coefficient. -/
theorem finiteDiscreteCausalActionAlong_hasDerivAt_zero
    (n : ℕ) {M H : Type*} [Fintype M] [DecidableEq M]
    [Fintype H] [DecidableEq H] (κ : ℝ)
    (η : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ)
    (E : M → Matrix (Fin (2 * n)) H ℂ) (w v : M → ℝ) :
    HasDerivAt (finiteDiscreteCausalActionAlong n κ η E w v)
      (2 * finiteDiscreteCausalBilinear n κ η E v w) 0 := by
  let actionW := finiteDiscreteCausalAction n κ η E w
  let actionV := finiteDiscreteCausalAction n κ η E v
  let firstVariation := finiteDiscreteCausalBilinear n κ η E v w
  have hpoly :
      finiteDiscreteCausalActionAlong n κ η E w v =
        fun t => actionW + t * (2 * firstVariation) + t ^ 2 * actionV := by
    funext t
    exact finiteDiscreteCausalAction_variation n κ t η E w v
  have hlinear : HasDerivAt (fun t : ℝ => t * (2 * firstVariation))
      (2 * firstVariation) 0 :=
    by simpa using (hasDerivAt_id (0 : ℝ)).mul_const (2 * firstVariation)
  have hquad : HasDerivAt (fun t : ℝ => t ^ 2 * actionV) 0 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).pow 2).mul_const actionV
    convert h using 1 <;> norm_num
  have hbase : HasDerivAt (fun t : ℝ => actionW + t * (2 * firstVariation))
      (2 * firstVariation) 0 :=
    hlinear.const_add actionW
  have hpolyDeriv :
      HasDerivAt (fun t : ℝ => actionW + t * (2 * firstVariation) +
        t ^ 2 * actionV) (2 * firstVariation) 0 := by
    have hadd := hbase.add hquad
    have hfun :
        (fun t : ℝ => actionW + t * (2 * firstVariation)) +
            (fun t => t ^ 2 * actionV) =
          (fun t : ℝ => actionW + t * (2 * firstVariation) +
            t ^ 2 * actionV) := by
      funext t
      rfl
    rw [hfun] at hadd
    simpa using hadd
  have heq :
      finiteDiscreteCausalActionAlong n κ η E w v =ᶠ[𝓝 0]
        fun t => actionW + t * (2 * firstVariation) + t ^ 2 * actionV := by
    exact Filter.Eventually.of_forall (fun t => congrFun hpoly t)
  have h := hpolyDeriv.congr_of_eventuallyEq heq
  simpa [firstVariation] using h

/-- If every zero-total-mass affine direction has a local minimum of the
real extension of the finite action at the base weight, then the associated
finite potential is constant. This is a linewise local-minimum hypothesis;
it does not assert that a constrained simplex minimum has been transported
to these lines. -/
theorem finiteDiscreteCausalPotential_eq_const_of_linewise_localMin
    (n : ℕ) {M H : Type*} [Fintype M] [DecidableEq M] [Nonempty M]
    [Fintype H] [DecidableEq H] (κ : ℝ)
    (η : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ)
    (E : M → Matrix (Fin (2 * n)) H ℂ) (w : M → ℝ)
    (hmin : ∀ v : M → ℝ, (∑ x : M, v x = 0) →
      IsLocalMin (finiteDiscreteCausalActionAlong n κ η E w v) 0) :
    ∃ c : ℝ, ∀ x : M,
      finiteDiscreteCausalPotential n κ η E w x = c := by
  apply (finiteDiscreteCausal_stationary_iff_constantPotential
    n κ η E w).mp
  intro v hmass
  have hderiv := finiteDiscreteCausalActionAlong_hasDerivAt_zero n κ η E w v
  have hzero := (hmin v hmass).hasDerivAt_eq_zero hderiv
  have htwob := (mul_eq_zero.mp hzero).resolve_left (by norm_num)
  exact htwob

/-- Strict positivity gives a neighborhood of feasible parameters along every
zero-mass affine line through an interior point of the finite simplex. -/
theorem finiteProbabilitySimplex_affineLine_feasible_near_zero
    {M : Type*} [Fintype M] (w v : M → ℝ)
    (hw : ∀ x, 0 < w x) (hwsum : ∑ x, w x = 1)
    (hvsum : ∑ x, v x = 0) :
    ∃ T : Set ℝ, T ∈ 𝓝 (0 : ℝ) ∧ (0 : ℝ) ∈ T ∧
      ∀ t ∈ T, (fun x => w x + t * v x) ∈ finiteProbabilitySimplex (M := M) := by
  let path : ℝ → M → ℝ := fun t x => w x + t * v x
  let positive : Set (M → ℝ) := Set.pi Set.univ (fun _ : M => Set.Ioi (0 : ℝ))
  have hpositiveOpen : IsOpen positive :=
    isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioi)
  have hwmem : w ∈ positive := by
    change ∀ x ∈ Set.univ, 0 < w x
    intro x _
    exact hw x
  have hpathCont : Continuous path := by
    apply continuous_pi
    intro x
    exact continuous_const.add (continuous_id.mul continuous_const)
  refine ⟨path ⁻¹' positive,
    hpathCont.continuousAt.preimage_mem_nhds
      (hpositiveOpen.mem_nhds (by simpa [path] using hwmem)),
    (by simpa [path] using hwmem), ?_⟩
  intro t ht
  have htpos : ∀ x, 0 < w x + t * v x := by
    change path t ∈ positive at ht
    change ∀ x ∈ Set.univ, 0 < path t x at ht
    intro x
    exact ht x (Set.mem_univ _)
  rw [mem_finiteProbabilitySimplex_iff]
  refine ⟨fun x => le_of_lt (htpos x), ?_⟩
  change (∑ x, path t x) = 1
  change (∑ x, (w x + t * v x)) = 1
  calc
    ∑ x, (w x + t * v x) = (∑ x, w x) + ∑ x, t * v x := by
      rw [Finset.sum_add_distrib]
    _ = 1 + t * ∑ x, v x := by rw [hwsum, ← Finset.mul_sum]
    _ = 1 := by rw [hvsum]; ring

/-- A local minimum of the finite discrete action on Mathlib's probability
simplex, attained at a strictly positive weight, forces the finite potential
to be constant. Strict positivity supplies two-sided feasibility along every
zero-mass direction. This is a finite-dimensional result and does not assert
the measure-theoretic CFS Euler--Lagrange theorem. -/
theorem finiteDiscreteCausalPotential_eq_const_of_simplex_localMin
    (n : ℕ) {M H : Type*} [Fintype M] [DecidableEq M] [Nonempty M]
    [Fintype H] [DecidableEq H] (κ : ℝ)
    (η : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ)
    (E : M → Matrix (Fin (2 * n)) H ℂ) (w : M → ℝ)
    (hw : ∀ x, 0 < w x) (hwsum : ∑ x, w x = 1)
    (hmin : IsLocalMinOn
      (fun u => finiteDiscreteCausalAction n κ η E u)
      finiteProbabilitySimplex w) :
    ∃ c : ℝ, ∀ x : M,
      finiteDiscreteCausalPotential n κ η E w x = c := by
  apply finiteDiscreteCausalPotential_eq_const_of_linewise_localMin n κ η E w
  intro v hvsum
  obtain ⟨T, hTnhds, h0T, hfeasible⟩ :=
    finiteProbabilitySimplex_affineLine_feasible_near_zero w v hw hwsum hvsum
  let path : ℝ → M → ℝ := fun t x => w x + t * v x
  have hpathCont : Continuous path := by
    apply continuous_pi
    intro x
    exact continuous_const.add (continuous_id.mul continuous_const)
  have hlineMinOn : IsLocalMinOn
      (fun t : ℝ => finiteDiscreteCausalAction n κ η E (path t)) T 0 := by
    have hmin' : IsLocalMinOn
        (fun u => finiteDiscreteCausalAction n κ η E u)
        finiteProbabilitySimplex (path 0) := by
      simpa [path] using hmin
    apply hmin'.comp_continuousOn
    · intro t ht
      exact hfeasible t ht
    · exact hpathCont.continuousOn
    · exact h0T
  have hlineMin := hlineMinOn.isLocalMin hTnhds
  change IsLocalMin
    (fun t => finiteDiscreteCausalAction n κ η E
      (fun x => w x + t * v x)) 0
  change IsLocalMin
    (fun t => finiteDiscreteCausalAction n κ η E
      (fun x => w x + t * v x)) 0 at hlineMin
  exact hlineMin

/-- At a local minimum of the finite action on the probability simplex, the
potential is bounded below by its weight average at every site and equals
that average on the support of the minimizing weights. This is the boundary
first-order condition; it does not imply a globally constant potential when
some weights vanish, and it is only a finite discrete statement. -/
theorem finiteDiscreteCausalPotential_boundaryKKT
    (n : ℕ) {M H : Type*} [Fintype M] [DecidableEq M] [Nonempty M]
    [Fintype H] [DecidableEq H] (κ : ℝ)
    (η : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ)
    (E : M → Matrix (Fin (2 * n)) H ℂ) (w : M → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hwsum : ∑ x : M, w x = 1)
    (hmin : IsLocalMinOn
      (fun u => finiteDiscreteCausalAction n κ η E u)
      finiteProbabilitySimplex w) :
    (∀ j : M,
      (∑ x : M, w x * finiteDiscreteCausalPotential n κ η E w x) ≤
        finiteDiscreteCausalPotential n κ η E w j) ∧
    (∀ i : M, 0 < w i →
      finiteDiscreteCausalPotential n κ η E w i =
        ∑ x : M, w x * finiteDiscreteCausalPotential n κ η E w x) := by
  let pot : M → ℝ := finiteDiscreteCausalPotential n κ η E w
  let avg : ℝ := ∑ x : M, w x * pot x
  have hpotential : ∀ j : M, avg ≤ pot j := by
    intro j
    let vertex : M → ℝ := fun x => if x = j then 1 else 0
    let v : M → ℝ := vertex - w
    let path : ℝ → M → ℝ := fun t x => w x + t * v x
    have hpathCont : Continuous path := by
      apply continuous_pi
      intro x
      exact continuous_const.add (continuous_id.mul continuous_const)
    have hpathZero : path 0 = w := by
      funext x
      simp [path]
    have hfeasible : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        path t ∈ finiteProbabilitySimplex (M := M) := by
      intro t ht
      rw [mem_finiteProbabilitySimplex_iff]
      constructor
      · intro x
        change 0 ≤ w x + t * (vertex x - w x)
        have ht0 : 0 ≤ t := ht.1
        have ht1 : t ≤ 1 := ht.2
        by_cases hx : x = j
        · subst x
          simp only [vertex, ite_true]
          have hrewrite : w j + t * (1 - w j) = (1 - t) * w j + t := by ring
          rw [hrewrite]
          exact add_nonneg (mul_nonneg (by linarith) (hw j)) ht0
        · simp only [vertex, hx, ite_false]
          have hrewrite : w x + t * (0 - w x) = (1 - t) * w x := by ring
          rw [hrewrite]
          exact mul_nonneg (by linarith) (hw x)
      · have hvsum : ∑ x : M, v x = 0 := by
          dsimp [v]
          rw [Finset.sum_sub_distrib]
          simp [vertex, hwsum]
        change (∑ x : M, path t x) = 1
        simp only [path]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hvsum, hwsum]
        ring
    have hlineMin : IsLocalMinOn
        (fun t : ℝ => finiteDiscreteCausalAction n κ η E (path t))
        (Set.Icc (0 : ℝ) 1) 0 := by
      have hmin' : IsLocalMinOn
          (fun u => finiteDiscreteCausalAction n κ η E u)
          finiteProbabilitySimplex (path 0) := by
        simpa [hpathZero] using hmin
      exact hmin'.comp_continuousOn hfeasible hpathCont.continuousOn (by simp)
    have htan : (1 : ℝ) ∈ posTangentConeAt (Set.Icc (0 : ℝ) 1) 0 := by
      apply mem_posTangentConeAt_of_segment_subset
      intro z hz
      have hz' : z ∈ Set.Icc (0 : ℝ) 1 := by
        simpa only [zero_add, segment_eq_Icc (by norm_num : (0 : ℝ) ≤ 1)] using hz
      exact hz'
    have hderiv := finiteDiscreteCausalActionAlong_hasDerivAt_zero
      n κ η E w v
    have hline : (fun t : ℝ => finiteDiscreteCausalAction n κ η E (path t)) =
        finiteDiscreteCausalActionAlong n κ η E w v := by
      funext t
      rfl
    have hderiv' : HasDerivAt
        (fun t : ℝ => finiteDiscreteCausalAction n κ η E (path t))
        (2 * finiteDiscreteCausalBilinear n κ η E v w) 0 := by
      rw [hline]
      exact hderiv
    have hnonneg := hlineMin.hasFDerivWithinAt_nonneg
      hderiv'.hasFDerivAt.hasFDerivWithinAt htan
    have hbil : finiteDiscreteCausalBilinear n κ η E v w = pot j - avg := by
      rw [finiteDiscreteCausalBilinear_eq_weightedPotential]
      dsimp [v, vertex]
      simp_rw [sub_mul]
      rw [Finset.sum_sub_distrib]
      have hsingle :
          (∑ x : M, (if x = j then (1 : ℝ) else 0) *
            finiteDiscreteCausalPotential n κ η E w x) =
            finiteDiscreteCausalPotential n κ η E w j := by
        simp
      rw [hsingle]
    rw [hbil] at hnonneg
    dsimp [pot, avg] at hnonneg ⊢
    norm_num at hnonneg
    linarith
  refine ⟨hpotential, ?_⟩
  intro i hi
  have hzero : ∑ x : M, w x * (pot x - avg) = 0 := by
    calc
      (∑ x : M, w x * (pot x - avg)) =
          (∑ x : M, w x * pot x) - ∑ x : M, w x * avg := by
            rw [← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro x hx
            ring
      _ =
          avg - (∑ x : M, w x) * avg := by
            simp only [avg]
            rw [← Finset.sum_mul]
      _ = 0 := by rw [hwsum]; dsimp [avg]; ring
  have hterm : ∀ x : M, 0 ≤ w x * (pot x - avg) := by
    intro x
    exact mul_nonneg (hw x) (sub_nonneg.mpr (hpotential x))
  have hsingle : w i * (pot i - avg) ≤
      ∑ x : M, w x * (pot x - avg) := by
    exact Finset.single_le_sum (fun x _ => hterm x) (Finset.mem_univ i)
  rw [hzero] at hsingle
  have hgap : pot i - avg = 0 := by
    nlinarith [hterm i, hsingle, hi]
  change pot i = avg
  linarith

/-- The boundary first-order inequality is sufficient for global minimality
on the finite probability simplex when the quadratic action is nonnegative
on every signed mass-preserving direction. This positivity hypothesis is
essentially a conditional positive-semidefiniteness assumption on the actual
finite closed-chain kernel; it is not inferred from pointwise nonnegativity
of that kernel. -/
theorem finiteDiscreteCausalPotential_boundaryKKT_sufficient
    (n : ℕ) {M H : Type*} [Fintype M] [DecidableEq M] [Nonempty M]
    [Fintype H] [DecidableEq H] (κ : ℝ)
    (η : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ)
    (E : M → Matrix (Fin (2 * n)) H ℂ) (w : M → ℝ)
    (hw : w ∈ finiteProbabilitySimplex (M := M))
    (hpotential : ∀ j : M,
      (∑ x : M, w x * finiteDiscreteCausalPotential n κ η E w x) ≤
        finiteDiscreteCausalPotential n κ η E w j)
    (hconditionalPSD : ∀ v : M → ℝ, (∑ x : M, v x = 0) →
      0 ≤ finiteDiscreteCausalAction n κ η E v) :
    IsMinOn (fun u => finiteDiscreteCausalAction n κ η E u)
      finiteProbabilitySimplex w := by
  rw [mem_finiteProbabilitySimplex_iff] at hw
  change ∀ u ∈ finiteProbabilitySimplex (M := M),
    finiteDiscreteCausalAction n κ η E w ≤
      finiteDiscreteCausalAction n κ η E u
  intro u hu
  rw [mem_finiteProbabilitySimplex_iff] at hu
  obtain ⟨hu_nonneg, hu_sum⟩ := hu
  let v : M → ℝ := fun x => u x - w x
  have hv_sum : ∑ x : M, v x = 0 := by
    simp only [v, Finset.sum_sub_distrib, hu_sum, hw.2, sub_self]
  have hlin_nonneg :
      0 ≤ finiteDiscreteCausalBilinear n κ η E v w := by
    have hbil : finiteDiscreteCausalBilinear n κ η E v w =
        (∑ x : M, u x * finiteDiscreteCausalPotential n κ η E w x) -
          (∑ x : M, w x * finiteDiscreteCausalPotential n κ η E w x) := by
      rw [finiteDiscreteCausalBilinear_eq_weightedPotential]
      simp only [v]
      calc
        (∑ x : M, (u x - w x) * finiteDiscreteCausalPotential n κ η E w x) =
            ∑ x : M, (u x * finiteDiscreteCausalPotential n κ η E w x -
              w x * finiteDiscreteCausalPotential n κ η E w x) := by
                apply Finset.sum_congr rfl
                intro x hx
                exact sub_mul (u x) (w x)
                  (finiteDiscreteCausalPotential n κ η E w x)
        _ = (∑ x : M, u x * finiteDiscreteCausalPotential n κ η E w x) -
            (∑ x : M, w x * finiteDiscreteCausalPotential n κ η E w x) := by
              rw [Finset.sum_sub_distrib]
    have havg :
        ∑ x : M, w x * finiteDiscreteCausalPotential n κ η E w x =
          finiteDiscreteCausalAction n κ η E w := by
      rw [← finiteDiscreteCausalBilinear_eq_weightedPotential,
        finiteDiscreteCausalAction_eq_bilinear]
    have hgap_nonneg :
        0 ≤ ∑ x : M, u x *
          (finiteDiscreteCausalPotential n κ η E w x -
            ∑ y : M, w y * finiteDiscreteCausalPotential n κ η E w y) :=
      Finset.sum_nonneg fun x _ =>
        mul_nonneg (hu_nonneg x) (sub_nonneg.mpr (hpotential x))
    rw [hbil, havg]
    have hgap_eq :
        (∑ x : M, u x *
            (finiteDiscreteCausalPotential n κ η E w x -
              ∑ y : M, w y * finiteDiscreteCausalPotential n κ η E w y)) =
            (∑ x : M, u x * finiteDiscreteCausalPotential n κ η E w x) -
              (∑ x : M, u x) *
                (∑ y : M, w y * finiteDiscreteCausalPotential n κ η E w y) := by
      calc
        _ = ∑ x : M, (u x * finiteDiscreteCausalPotential n κ η E w x -
            u x * (∑ y : M, w y * finiteDiscreteCausalPotential n κ η E w y)) := by
              apply Finset.sum_congr rfl
              intro x hx
              exact mul_sub (u x)
                (finiteDiscreteCausalPotential n κ η E w x)
                (∑ y : M, w y * finiteDiscreteCausalPotential n κ η E w y)
        _ = (∑ x : M, u x * finiteDiscreteCausalPotential n κ η E w x) -
            (∑ x : M, u x) *
              (∑ y : M, w y * finiteDiscreteCausalPotential n κ η E w y) := by
              rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
    calc
      0 ≤ ∑ x : M, u x *
          (finiteDiscreteCausalPotential n κ η E w x -
            ∑ y : M, w y * finiteDiscreteCausalPotential n κ η E w y) := hgap_nonneg
      _ = (∑ x : M, u x * finiteDiscreteCausalPotential n κ η E w x) -
          finiteDiscreteCausalAction n κ η E w := by
            rw [hgap_eq, hu_sum, havg]
            simp
  have hquad_nonneg : 0 ≤ finiteDiscreteCausalAction n κ η E v :=
    hconditionalPSD v hv_sum
  have hvariation := finiteDiscreteCausalAction_variation
    n κ 1 η E w v
  have hpath : (fun x : M => w x + (1 : ℝ) * v x) = u := by
    funext x
    simp [v]
  rw [hpath] at hvariation
  rw [show finiteDiscreteCausalAction n κ η E u =
      finiteDiscreteCausalAction n κ η E w +
        2 * finiteDiscreteCausalBilinear n κ η E v w +
        finiteDiscreteCausalAction n κ η E v by
      simpa using hvariation]
  linarith

/-- A global minimizer of the finite discrete action exists on every
nonempty finite probability simplex and satisfies the boundary KKT condition
for the finite causal potential. This is a finite-dimensional existence and
first-order theorem only. -/
theorem exists_finiteDiscreteCausalAction_minimizer_boundaryKKT
    (n : ℕ) {M H : Type*} [Fintype M] [DecidableEq M] [Nonempty M]
    [Fintype H] [DecidableEq H] (κ : ℝ)
    (η : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ)
    (E : M → Matrix (Fin (2 * n)) H ℂ) :
    ∃ w ∈ finiteProbabilitySimplex (M := M),
      IsMinOn (fun u => finiteDiscreteCausalAction n κ η E u)
          finiteProbabilitySimplex w ∧
        (∀ j : M,
          (∑ x : M, w x * finiteDiscreteCausalPotential n κ η E w x) ≤
            finiteDiscreteCausalPotential n κ η E w j) ∧
        (∀ i : M, 0 < w i →
          finiteDiscreteCausalPotential n κ η E w i =
            ∑ x : M, w x * finiteDiscreteCausalPotential n κ η E w x) := by
  obtain ⟨w, hw, hmin⟩ :=
    exists_finiteDiscreteCausalAction_minimizer n κ η E
  rw [mem_finiteProbabilitySimplex_iff] at hw
  have hkkt := finiteDiscreteCausalPotential_boundaryKKT
    n κ η E w hw.1 hw.2 hmin.isLocalMinOn
  exact ⟨w, (mem_finiteProbabilitySimplex_iff w).2 ⟨hw.1, hw.2⟩,
    hmin, hkkt.1, hkkt.2⟩

/-- At a constant-potential finite critical configuration, a mass-preserving
direction has no linear term. The remaining exact change is quadratic; its
sign is not asserted. -/
theorem finiteDiscreteCausalAction_stationary_massPreserving
    (n : ℕ) {M H : Type*} [Fintype M] [DecidableEq M]
    [Fintype H] [DecidableEq H] (κ c t : ℝ)
    (η : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ)
    (E : M → Matrix (Fin (2 * n)) H ℂ) (w v : M → ℝ)
    (hpotential : ∀ x, finiteDiscreteCausalPotential n κ η E w x = c)
    (hmass : ∑ x : M, v x = 0) :
    finiteDiscreteCausalAction n κ η E (fun x => w x + t * v x) =
      finiteDiscreteCausalAction n κ η E w +
        t ^ 2 * finiteDiscreteCausalAction n κ η E v := by
  rw [finiteDiscreteCausalAction_variation]
  rw [finiteDiscreteCausalBilinear_eq_zero_of_constantPotential
    n κ c η E w v hpotential hmass]
  simp

end InfoGeometry.CausalFermion
