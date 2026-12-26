/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import InfoGeometry.Physics.PrimeDistributionalHessian

set_option autoImplicit false

noncomputable section

namespace GaloisMatrixDistributionalHessian

open Matrix MeasureTheory PrimeDistributionalHessian
open scoped BigOperators ComplexOrder

/-- Weyl–Galois invariant positive-definite metric `H_G = ∑ g, ρ(g)ᴴ * ρ(g)`. -/
def weylMetric {G : Type*} [Group G] [Fintype G] {d : ℕ}
    (ρ : G →* (Matrix (Fin d) (Fin d) ℂ)ˣ) : Matrix (Fin d) (Fin d) ℂ :=
  ∑ g : G, ((ρ g : Matrix (Fin d) (Fin d) ℂ))ᴴ * (ρ g : Matrix (Fin d) (Fin d) ℂ)

theorem weylMetric_invariant {G : Type*} [Group G] [Fintype G] {d : ℕ}
    (ρ : G →* (Matrix (Fin d) (Fin d) ℂ)ˣ) (σ : G) :
    ((ρ σ : Matrix (Fin d) (Fin d) ℂ))ᴴ * weylMetric ρ *
        (ρ σ : Matrix (Fin d) (Fin d) ℂ) = weylMetric ρ := by
  unfold weylMetric
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Fintype.sum_equiv (Equiv.mulRight σ) _ _ fun g => ?_
  change _ = ((ρ (g * σ) : Matrix (Fin d) (Fin d) ℂ))ᴴ * (ρ (g * σ) : Matrix (Fin d) (Fin d) ℂ)
  rw [map_mul, Units.val_mul, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem weylMetric_posDef {G : Type*} [Group G] [Fintype G] {d : ℕ}
    (ρ : G →* (Matrix (Fin d) (Fin d) ℂ)ˣ) :
    (weylMetric ρ).PosDef := by
  classical
  unfold weylMetric
  apply Matrix.posDef_sum Finset.univ_nonempty
  intro g _
  exact Matrix.PosDef.conjTranspose_mul_self _ (Matrix.mulVec_injective_of_isUnit (ρ g).isUnit)

/-- Nonnegative Galois-covariant quadratic weight `‖(1 + ρ(σ)) u‖²_{H_G}`. -/
def galoisSymmetricWeight {G : Type*} [Group G] [Fintype G] {d : ℕ}
    (ρ : G →* (Matrix (Fin d) (Fin d) ℂ)ˣ) (σ : G) (u : Fin d → ℂ) : ℝ :=
  let w := ((1 : Matrix (Fin d) (Fin d) ℂ) + (ρ σ : Matrix (Fin d) (Fin d) ℂ)) *ᵥ u
  (star w ⬝ᵥ (weylMetric ρ *ᵥ w)).re

theorem galoisSymmetricWeight_nonneg {G : Type*} [Group G] [Fintype G] {d : ℕ}
    (ρ : G →* (Matrix (Fin d) (Fin d) ℂ)ˣ) (σ : G) (u : Fin d → ℂ) :
    0 ≤ galoisSymmetricWeight ρ σ u := by
  dsimp [galoisSymmetricWeight]
  set w := ((1 : Matrix (Fin d) (Fin d) ℂ) + (ρ σ : Matrix (Fin d) (Fin d) ℂ)) *ᵥ u
  by_cases hw : w = 0
  · simp [hw]
  · exact (show 0 < (star w ⬝ᵥ (weylMetric ρ *ᵥ w)).re by
      simpa [RCLike.re_to_complex] using (weylMetric_posDef ρ).re_dotProduct_pos hw).le

/-- Galois-weighted convex Chebyshev potential
    `ℱ_{ρ,N}(x) = ∑_{1 ≤ n ≤ N} Λ(n) * w_n * (x - n)₊`. -/
def galoisConvexPotential {G : Type*} [Group G] [Fintype G] {d : ℕ}
    (ρ : G →* (Matrix (Fin d) (Fin d) ℂ)ˣ) (frob : ℕ → G)
    (u : Fin d → ℂ) (N : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N,
    ArithmeticFunction.vonMangoldt n * galoisSymmetricWeight ρ (frob n) u * hinge (n : ℝ) x

/-- Galois-weighted distributional Hessian pairing `⟨ℱ_{ρ,N}'', φ⟩`. -/
def galoisHessianPairing {G : Type*} [Group G] [Fintype G] {d : ℕ}
    (ρ : G →* (Matrix (Fin d) (Fin d) ℂ)ˣ) (frob : ℕ → G)
    (u : Fin d → ℂ) (N : ℕ) (φ : ℝ → ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N,
    ArithmeticFunction.vonMangoldt n * galoisSymmetricWeight ρ (frob n) u * φ (n : ℝ)

theorem galoisConvexPotential_convexOn {G : Type*} [Group G] [Fintype G] {d : ℕ}
    (ρ : G →* (Matrix (Fin d) (Fin d) ℂ)ˣ) (frob : ℕ → G)
    (u : Fin d → ℂ) (N : ℕ) :
    ConvexOn ℝ Set.univ (galoisConvexPotential ρ frob u N) := by
  unfold galoisConvexPotential
  classical
  induction (Finset.Icc 1 N) using Finset.induction_on with
  | empty => simpa using convexOn_const (0 : ℝ) convex_univ
  | @insert n s hn ih =>
      simp only [Finset.sum_insert hn]
      have hw : 0 ≤ ArithmeticFunction.vonMangoldt n * galoisSymmetricWeight ρ (frob n) u :=
        mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (galoisSymmetricWeight_nonneg ρ (frob n) u)
      exact ConvexOn.add ((hinge_convexOn (n : ℝ)).smul hw) ih

theorem galoisHessianPairing_nonneg {G : Type*} [Group G] [Fintype G] {d : ℕ}
    (ρ : G →* (Matrix (Fin d) (Fin d) ℂ)ˣ) (frob : ℕ → G)
    (u : Fin d → ℂ) (N : ℕ) {φ : ℝ → ℝ} (hφ : ∀ x, 0 ≤ φ x) :
    0 ≤ galoisHessianPairing ρ frob u N φ := by
  unfold galoisHessianPairing
  refine Finset.sum_nonneg fun n _ => ?_
  exact mul_nonneg
    (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (galoisSymmetricWeight_nonneg ρ (frob n) u))
    (hφ (n : ℝ))

/-- **Galois Distributional Hessian Theorem**:
    `∫₀^{N+1} ℱ_{ρ,N}(x) φ''(x) dx = ⟨ℱ_{ρ,N}'', φ⟩`. -/
theorem galois_distributional_hessian_ibp {G : Type*} [Group G] [Fintype G] {d : ℕ}
    (ρ : G →* (Matrix (Fin d) (Fin d) ℂ)ˣ) (frob : ℕ → G)
    (u : Fin d → ℂ) (N : ℕ) (φ φ' φ'' : ℝ → ℝ)
    (hφ : ∀ x ∈ Set.Icc (0 : ℝ) ((N : ℝ) + 1), HasDerivAt φ (φ' x) x)
    (hφ' : ∀ x ∈ Set.Icc (0 : ℝ) ((N : ℝ) + 1), HasDerivAt φ' (φ'' x) x)
    (hcont' : ContinuousOn φ' (Set.Icc (0 : ℝ) ((N : ℝ) + 1)))
    (hcont'' : ContinuousOn φ'' (Set.Icc (0 : ℝ) ((N : ℝ) + 1)))
    (hB0 : φ ((N : ℝ) + 1) = 0) (hB1 : φ' ((N : ℝ) + 1) = 0) :
    (∫ x in (0 : ℝ)..((N : ℝ) + 1), galoisConvexPotential ρ frob u N x * φ'' x) =
      galoisHessianPairing ρ frob u N φ := by
  unfold galoisConvexPotential galoisHessianPairing
  simp_rw [Finset.sum_mul, mul_assoc]
  have hint : ∀ n ∈ Finset.Icc 1 N,
      IntervalIntegrable (fun x =>
        ArithmeticFunction.vonMangoldt n *
          (galoisSymmetricWeight ρ (frob n) u * (hinge (n : ℝ) x * φ'' x)))
        volume 0 ((N : ℝ) + 1) := by
    intro n _
    have hhinge : Continuous (hinge (n : ℝ)) :=
      (continuous_id.sub continuous_const).max continuous_const
    exact (continuousOn_const.mul (continuousOn_const.mul ((hhinge.continuousOn).mul hcont''))).intervalIntegrable_of_Icc
      (by positivity)
  have hsum : ∀ s : Finset ℕ, (∀ n ∈ s, n ∈ Finset.Icc 1 N) →
      (∫ x in (0 : ℝ)..((N : ℝ) + 1),
        ∑ n ∈ s, ArithmeticFunction.vonMangoldt n *
          (galoisSymmetricWeight ρ (frob n) u * (hinge (n : ℝ) x * φ'' x))) =
      ∑ n ∈ s, ∫ x in (0 : ℝ)..((N : ℝ) + 1),
        ArithmeticFunction.vonMangoldt n *
          (galoisSymmetricWeight ρ (frob n) u * (hinge (n : ℝ) x * φ'' x)) := by
    intro s hs
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert n s hns ih =>
        have hstep : (fun x => ∑ i ∈ insert n s,
            ArithmeticFunction.vonMangoldt i *
              (galoisSymmetricWeight ρ (frob i) u * (hinge (i : ℝ) x * φ'' x))) =
          fun x =>
            ArithmeticFunction.vonMangoldt n *
              (galoisSymmetricWeight ρ (frob n) u * (hinge (n : ℝ) x * φ'' x)) +
            ∑ i ∈ s, ArithmeticFunction.vonMangoldt i *
              (galoisSymmetricWeight ρ (frob i) u * (hinge (i : ℝ) x * φ'' x)) :=
          funext fun _ => Finset.sum_insert hns
        have hrest : IntervalIntegrable
            (fun x => ∑ i ∈ s, ArithmeticFunction.vonMangoldt i *
              (galoisSymmetricWeight ρ (frob i) u * (hinge (i : ℝ) x * φ'' x)))
            volume 0 ((N : ℝ) + 1) := by
          convert IntervalIntegrable.sum s fun q hq =>
            hint q (hs q (Finset.mem_insert_of_mem hq)) using 1
          funext x
          exact (Finset.sum_apply x s (fun i (y : ℝ) =>
            ArithmeticFunction.vonMangoldt i *
              (galoisSymmetricWeight ρ (frob i) u * (hinge (i : ℝ) y * φ'' y)))).symm
        rw [hstep, Finset.sum_insert hns]
        rw [intervalIntegral.integral_add
            (f := fun x => ArithmeticFunction.vonMangoldt n *
              (galoisSymmetricWeight ρ (frob n) u * (hinge (n : ℝ) x * φ'' x)))
            (g := fun x => ∑ i ∈ s, ArithmeticFunction.vonMangoldt i *
              (galoisSymmetricWeight ρ (frob i) u * (hinge (i : ℝ) x * φ'' x)))
            (hint n (hs n (Finset.mem_insert_self n s))) hrest,
          ih (fun q hq => hs q (Finset.mem_insert_of_mem hq))]
  rw [hsum (Finset.Icc 1 N) (fun _ h => h)]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  congr 2
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hnB : (n : ℝ) ≤ (N : ℝ) + 1 := by
    have hle : n ≤ N := (Finset.mem_Icc.mp hn).2
    exact_mod_cast Nat.le_succ_of_le hle
  have hsub : Set.Icc (n : ℝ) ((N : ℝ) + 1) ⊆ Set.Icc (0 : ℝ) ((N : ℝ) + 1) :=
    Set.Icc_subset_Icc_left hn0
  exact integral_hinge_mul_secondDeriv hn0 hnB φ φ' φ''
    (fun x hx => hφ x (hsub hx))
    (fun x hx => hφ' x (hsub hx))
    (hcont''.mono hsub)
    hB0 hB1

/-- Artin–Mellin partial Dirichlet series `∑_{1 ≤ n ≤ N} Λ(n) Tr(ρ(frob n)) n^{-s}`,
    invariant under conjugating `frob` by any `g ∈ G`. -/
def artinHessianMellin {G : Type*} [Group G] {d : ℕ}
    (ρ : G →* (Matrix (Fin d) (Fin d) ℂ)ˣ) (frob : ℕ → G) (N : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N,
    (ArithmeticFunction.vonMangoldt n : ℂ) *
      Matrix.trace ((ρ (frob n) : Matrix (Fin d) (Fin d) ℂ)) * (n : ℂ) ^ (-s)

theorem artinHessianMellin_conj_invariant {G : Type*} [Group G] {d : ℕ}
    (ρ : G →* (Matrix (Fin d) (Fin d) ℂ)ˣ) (frob : ℕ → G) (g : G) (N : ℕ) (s : ℂ) :
    artinHessianMellin ρ (fun n => g * frob n * g⁻¹) N s = artinHessianMellin ρ frob N s := by
  unfold artinHessianMellin
  refine Finset.sum_congr rfl fun n _ => ?_
  have htr : Matrix.trace ((ρ (g * frob n * g⁻¹) : Matrix (Fin d) (Fin d) ℂ)) =
      Matrix.trace ((ρ (frob n) : Matrix (Fin d) (Fin d) ℂ)) := by
    rw [map_mul, map_mul, Units.val_mul, Units.val_mul, Matrix.trace_mul_comm]
    have hinv : ((ρ g⁻¹ : (Matrix (Fin d) (Fin d) ℂ)ˣ) : Matrix (Fin d) (Fin d) ℂ) *
        ((ρ g : (Matrix (Fin d) (Fin d) ℂ)ˣ) : Matrix (Fin d) (Fin d) ℂ) = 1 := by
      rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
    rw [← Matrix.mul_assoc, hinv, Matrix.one_mul]
  rw [htr]

end GaloisMatrixDistributionalHessian
