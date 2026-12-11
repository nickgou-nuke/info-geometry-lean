/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib
import InfoGeometry.Categorical.MarkovCategoryAndColimitInformation
import InfoGeometry.Routing.BirkhoffVonNeumann
set_option autoImplicit false

/-!
# Birkhoff transport as a finite Markov endomorphism

A doubly stochastic matrix is a row-stochastic Markov kernel and also preserves
the uniform probability distribution. This file connects those existing
carriers: it does not identify finite Markov kernels with smooth
volume-preserving diffeomorphisms.
-/

noncomputable section

namespace InfoGeometry.Categorical.BirkhoffMarkovKernelBridge

open InfoGeometry.Categorical.MarkovCategoryAndColimitInformation
open InfoGeometry.Epistemology.VariationalRG
open CategoryTheory
open Matrix

/-- A monoid action on a finite state space is a functor into the finite
Markov category by sending each acting element to its deterministic kernel.
The image consists of reversible action channels when the acting monoid is a
group; general Markov kernels need not lie in that image. -/
def actionKernelFunctor {G : Type*} [Monoid G] (α : Type*)
    [Fintype α] [DecidableEq α] [MulAction G α] :
    CategoryTheory.SingleObj G ⥤ FinSampleSpace where
  obj _ := FinSampleSpace.of α
  map {X Y} g := detKernel (fun a : α => g • a)
  map_id X := by
    rw [CategoryTheory.SingleObj.id_as_one]
    change detKernel (fun a : α => (1 : G) • a) = idKernel α
    have hfun : (fun a : α => (1 : G) • a) = id := by
      funext a
      exact one_smul G a
    rw [hfun]
    exact detKernel_id α
  map_comp {X Y Z} f g := by
    change detKernel (fun a : α => (g * f) • a) =
      InfoGeometry.Epistemology.VariationalRG.compose
        (detKernel (fun a : α => f • a))
        (detKernel (fun a : α => g • a))
    rw [detKernel_comp]
    apply markovKernel_ext
    intro a b
    simp [detKernel, Function.comp_apply, mul_smul]

/-- The deterministic Markov matrix of a permutation is exactly the native
permutation matrix, with the same source-row/target-column convention. -/
theorem detKernel_permMatrix {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (detKernel (fun i : Fin n => σ i)).T = σ.permMatrix ℝ := by
  ext i j
  simp [detKernel, Equiv.Perm.permMatrix, Equiv.toPEquiv]

/-- A reversible finite-state action channel is doubly stochastic: its
deterministic transition matrix lies in the Birkhoff polytope. -/
theorem detKernel_permMatrix_mem_doublyStochastic {n : ℕ}
    (σ : Equiv.Perm (Fin n)) :
    (detKernel (fun i : Fin n => σ i)).T ∈ doublyStochastic ℝ (Fin n) := by
  rw [detKernel_permMatrix]
  exact permMatrix_mem_doublyStochastic (R := ℝ) (n := Fin n) (σ := σ)

/-- Every arrow of a group action on a finite ordinal gives a permutation
matrix in the Birkhoff polytope. The permutation is induced by the actual
`MulAction.toPermHom`, not chosen independently of the action. -/
theorem actionKernel_map_mem_doublyStochastic
    {G : Type*} [Group G] {n : ℕ} [MulAction G (Fin n)] (g : G) :
    ((actionKernelFunctor (G := G) (Fin n)).map
      (X := CategoryTheory.SingleObj.star G)
      (Y := CategoryTheory.SingleObj.star G) g).T ∈ doublyStochastic ℝ (Fin n) := by
  change (detKernel (fun i : Fin n => g • i)).T ∈ doublyStochastic ℝ (Fin n)
  let σ : Equiv.Perm (Fin n) := MulAction.toPermHom G (Fin n) g
  have hfun : (fun i : Fin n => g • i) = fun i => σ i := by
    funext i
    simp [σ, MulAction.toPermHom_apply]
  rw [hfun]
  exact detKernel_permMatrix_mem_doublyStochastic σ

/-- A doubly stochastic matrix, read row-wise, is a Markov endomorphism of its
finite state space. -/
def ofDoublyStochastic {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : M ∈ doublyStochastic ℝ (Fin n)) :
    MarkovKernel (Fin n) (Fin n) where
  T := M
  nonneg := (mem_doublyStochastic_iff_sum.mp hM).1
  sum_one := (mem_doublyStochastic_iff_sum.mp hM).2.1

/-- Uniform mass is a probability distribution on every nonempty finite
ordinal. -/
def uniformProbability {n : ℕ} (hn : 0 < n) : ProbDist (Fin n) where
  p _ := 1 / (n : ℝ)
  nonneg _ := by positivity
  sum_one := by
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
    simp [Finset.sum_const, hnR]

/-- Every doubly stochastic Markov endomorphism fixes the uniform
distribution under the categorical state pushforward. -/
theorem pushforward_uniformProbability_eq {n : ℕ} (hn : 0 < n)
    (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : M ∈ doublyStochastic ℝ (Fin n)) :
    pushforward (ofDoublyStochastic M hM) (uniformProbability hn) =
      uniformProbability hn := by
  apply probDist_ext
  funext j
  change (∑ i : Fin n, (1 / (n : ℝ)) * M i j) = 1 / (n : ℝ)
  rw [← Finset.mul_sum, sum_col_of_mem_doublyStochastic hM j, mul_one]

/-- Every reversible finite-state channel fixes the uniform probability law.
This transports the permutation/Birkhoff invariant through the actual
categorical `MarkovKernel` carrier. -/
theorem pushforward_uniformProbability_eq_of_perm {n : ℕ} (hn : 0 < n)
    (σ : Equiv.Perm (Fin n)) :
    pushforward (detKernel (fun i : Fin n => σ i)) (uniformProbability hn) =
      uniformProbability hn := by
  let M := (detKernel (fun i : Fin n => σ i)).T
  have hM : M ∈ doublyStochastic ℝ (Fin n) := by
    exact detKernel_permMatrix_mem_doublyStochastic σ
  have hkernel : detKernel (fun i : Fin n => σ i) = ofDoublyStochastic M hM := by
    apply markovKernel_ext
    intro i j
    rfl
  rw [hkernel]
  exact pushforward_uniformProbability_eq hn M hM

/-- The finite action functor preserves the uniform state distribution on
every group arrow, via its induced permutation and Birkhoff matrix. -/
theorem actionKernel_map_uniformProbability
    {G : Type*} [Group G] {n : ℕ} [MulAction G (Fin n)]
    (hn : 0 < n) (g : G) :
    pushforward ((actionKernelFunctor (G := G) (Fin n)).map
      (X := CategoryTheory.SingleObj.star G)
      (Y := CategoryTheory.SingleObj.star G) g) (uniformProbability hn) =
      uniformProbability hn := by
  change pushforward (detKernel (fun i : Fin n => g • i))
    (uniformProbability hn) = uniformProbability hn
  let σ : Equiv.Perm (Fin n) := MulAction.toPermHom G (Fin n) g
  have hfun : (fun i : Fin n => g • i) = fun i => σ i := by
    funext i
    simp [σ, MulAction.toPermHom_apply]
  rw [hfun]
  exact pushforward_uniformProbability_eq_of_perm hn σ

/-- Every finite doubly stochastic transition matrix is a convex combination
of the transition matrices of deterministic reversible Markov kernels. This is
the Birkhoff decomposition expressed on the existing `MarkovKernel` carrier. -/
theorem doublyStochastic_eq_convex_sum_detKernel {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : M ∈ doublyStochastic ℝ (Fin n)) :
    ∃ w : Equiv.Perm (Fin n) → ℝ,
      (∀ σ, 0 ≤ w σ) ∧
      (∑ σ, w σ = 1) ∧
      ∑ σ, w σ • (detKernel (fun i : Fin n => σ i)).T = M := by
  have hDS : BirkhoffRouting.IsDoublyStochastic M := by
    simpa [BirkhoffRouting.IsDoublyStochastic, mem_doublyStochastic_iff_sum] using hM
  obtain ⟨w, hw_nonneg, hw_sum, hw_matrix⟩ :=
    BirkhoffRouting.birkhoff_von_neumann_decomposition M hDS
  refine ⟨w, hw_nonneg, hw_sum, ?_⟩
  let D : Equiv.Perm (Fin n) → Matrix (Fin n) (Fin n) ℝ :=
    fun σ => (detKernel (fun i : Fin n => σ i)).T
  have hsum : (∑ σ, w σ • D σ) = ∑ σ, w σ • σ.permMatrix ℝ := by
    apply Finset.sum_congr rfl
    intro σ hσ
    exact congrArg (fun N : Matrix (Fin n) (Fin n) ℝ => w σ • N)
      (detKernel_permMatrix σ)
  change (∑ σ, w σ • D σ) = M
  rw [hsum]
  exact hw_matrix

end InfoGeometry.Categorical.BirkhoffMarkovKernelBridge
