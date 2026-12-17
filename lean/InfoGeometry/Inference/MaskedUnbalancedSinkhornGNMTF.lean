/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Inference.LatentCoincidenceTriFactor
import InfoGeometry.Inference.PoissonBregman
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Masked Unbalanced Sinkhorn, Convolved Dictionaries, and Backfitted GNMTF-U

Provides the operator-algebraic and information-geometric bridge connecting:
1. **Mask support preservation (`MaskSupport E S`)**: both two-sided Sinkhorn diagonal
   scalings `diagScale u v S` and multiplicative Hadamard updates `hadamardMul S G`,
   as well as underapproximations `0 ≤ S₁ ≤ S` and residuals `S - S₁`, strictly preserve
   zero entries outside the directed edge set `E : A → B → Prop`.
2. **Convolved marginalizable dictionaries (`IsColStochastic K`)**: convolving nonnegative
   latent peak templates `W` through a column-stochastic detector response kernel `K`
   preserves column-stochasticity and exact total coincidence mass `∑ M = ∑ S`.
3. **Backfitted single-edge underapproximation updates (`replaceEdge`)**: preserves `E`-support
   and enforces `latentCoincidence U (replaceEdge S a₀ b₀ s') V ≤ M` whenever `s'` obeys the
   rank-1 backfitting residual bound against `backfitResidual`.
4. **Masked unnormalized KL / Poisson-Bregman decomposition**: when both `S` and reference `S₀`
   are supported inside `E`, forbidden entries `(a, b) ∉ E` contribute identically `0` to
   `poissonKlMat S S₀`.
-/

noncomputable section
set_option autoImplicit false

namespace InfoGeometry.Inference.MaskedUnbalancedSinkhornGNMTF

open InfoGeometry.Inference.LatentCoincidenceTriFactor
open InfoGeometry.Inference
open scoped BigOperators Matrix

section MaskPreservation

variable {A B : Type*}

/-- Support containment predicate: `S` vanishes strictly outside the directed edge mask `E`. -/
def MaskSupport (E : A → B → Prop) (S : Matrix A B ℝ) : Prop :=
  ∀ a b, ¬ E a b → S a b = 0

/-- Two-sided unbalanced Sinkhorn diagonal scaling `diag(u) * S * diag(v)`. -/
def diagScale (u : A → ℝ) (v : B → ℝ) (S : Matrix A B ℝ) : Matrix A B ℝ :=
  Matrix.of fun a b => u a * S a b * v b

@[simp] theorem diagScale_apply (u : A → ℝ) (v : B → ℝ) (S : Matrix A B ℝ) (a : A) (b : B) :
    diagScale u v S a b = u a * S a b * v b := rfl

theorem diagScale_preserves_mask {E : A → B → Prop} {S : Matrix A B ℝ}
    (u : A → ℝ) (v : B → ℝ) (hS : MaskSupport E S) :
    MaskSupport E (diagScale u v S) := by
  intro a b hE
  simp [diagScale, hS a b hE]

theorem diagScale_nonneg {u : A → ℝ} {v : B → ℝ} {S : Matrix A B ℝ}
    (hu : ∀ a, 0 ≤ u a) (hv : ∀ b, 0 ≤ v b) (hS : ∀ a b, 0 ≤ S a b) :
    ∀ a b, 0 ≤ diagScale u v S a b := fun a b =>
  mul_nonneg (mul_nonneg (hu a) (hS a b)) (hv b)

/-- Entrywise multiplicative (Hadamard) update `S ⊙ G`. -/
def hadamardMul (S G : Matrix A B ℝ) : Matrix A B ℝ :=
  Matrix.of fun a b => S a b * G a b

@[simp] theorem hadamardMul_apply (S G : Matrix A B ℝ) (a : A) (b : B) :
    hadamardMul S G a b = S a b * G a b := rfl

theorem hadamardMul_preserves_mask {E : A → B → Prop} {S : Matrix A B ℝ}
    (G : Matrix A B ℝ) (hS : MaskSupport E S) :
    MaskSupport E (hadamardMul S G) := by
  intro a b hE
  simp [hadamardMul, hS a b hE]

theorem hadamardMul_nonneg {S G : Matrix A B ℝ}
    (hS : ∀ a b, 0 ≤ S a b) (hG : ∀ a b, 0 ≤ G a b) :
    ∀ a b, 0 ≤ hadamardMul S G a b := fun a b =>
  mul_nonneg (hS a b) (hG a b)

theorem underapprox_preserves_mask {E : A → B → Prop} {S S₁ : Matrix A B ℝ}
    (hS₁ : ∀ a b, 0 ≤ S₁ a b) (hle : ∀ a b, S₁ a b ≤ S a b)
    (hmask : MaskSupport E S) : MaskSupport E S₁ := by
  intro a b hE
  have hzero : S a b = 0 := hmask a b hE
  linarith [hS₁ a b, hle a b]

theorem residual_preserves_mask {E : A → B → Prop} {S S₁ : Matrix A B ℝ}
    (hS : MaskSupport E S) (hS₁ : MaskSupport E S₁) :
    MaskSupport E (S - S₁) := by
  intro a b hE
  simp [Matrix.sub_apply, hS a b hE, hS₁ a b hE]

end MaskPreservation

section ConvolvedDictionaries

variable {I J KIdx A B : Type*}
  [Fintype I] [Fintype J] [Fintype KIdx] [Fintype A] [Fintype B]

/-- Entrywise nonnegative matrix with unit column sums (`1ᵀ K = 1ᵀ`). -/
def IsColStochastic (K : Matrix I KIdx ℝ) : Prop :=
  (∀ i k, 0 ≤ K i k) ∧ (∀ k, ∑ i : I, K i k = 1)

omit [Fintype I] [Fintype A] in
theorem convolveDict_nonneg (K : Matrix I KIdx ℝ) (W : Matrix KIdx A ℝ)
    (hK : ∀ i k, 0 ≤ K i k) (hW : ∀ k a, 0 ≤ W k a) :
    ∀ i a, 0 ≤ (K * W) i a := fun i a => by
  rw [Matrix.mul_apply]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (hK i k) (hW k a)

omit [Fintype A] in
theorem convolveDict_colSum_eq (K : Matrix I KIdx ℝ) (W : Matrix KIdx A ℝ)
    (hK : IsColStochastic K) :
    ∀ a : A, ∑ i : I, (K * W) i a = ∑ k : KIdx, W k a := fun a => by
  calc
    ∑ i : I, (K * W) i a
        = ∑ i : I, ∑ k : KIdx, K i k * W k a := by
          refine Finset.sum_congr rfl fun i _ => by rw [Matrix.mul_apply]
    _ = ∑ k : KIdx, ∑ i : I, K i k * W k a := Finset.sum_comm
    _ = ∑ k : KIdx, (∑ i : I, K i k) * W k a := by
          refine Finset.sum_congr rfl fun k _ => (Finset.sum_mul _ _ _).symm
    _ = ∑ k : KIdx, 1 * W k a := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hK.2 k]
    _ = ∑ k : KIdx, W k a := by
          refine Finset.sum_congr rfl fun k _ => one_mul (W k a)

omit [Fintype A] in
theorem convolveDict_isColStochastic {K : Matrix I KIdx ℝ} {W : Matrix KIdx A ℝ}
    (hK : IsColStochastic K) (hW : IsColStochastic W) :
    IsColStochastic (K * W) := by
  refine ⟨convolveDict_nonneg K W hK.1 hW.1, fun a => ?_⟩
  rw [convolveDict_colSum_eq K W hK a, hW.2 a]

theorem convolved_triFactor_totalMass
    (U : Matrix I A ℝ) (S : Matrix A B ℝ) (V : Matrix J B ℝ)
    (hU : IsColStochastic U) (hV : IsColStochastic V) :
    ∑ i : I, ∑ j : J, latentCoincidence U S V i j = ∑ a : A, ∑ b : B, S a b := by
  calc
    ∑ i : I, ∑ j : J, latentCoincidence U S V i j
        = ∑ i : I, ∑ j : J, ∑ a : A, ∑ b : B, (U i a * S a b) * V j b := rfl
    _ = ∑ i : I, ∑ a : A, ∑ j : J, ∑ b : B, (U i a * S a b) * V j b := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ a : A, ∑ i : I, ∑ j : J, ∑ b : B, (U i a * S a b) * V j b := Finset.sum_comm
    _ = ∑ a : A, ∑ b : B, ∑ i : I, ∑ j : J, (U i a * S a b) * V j b := by
          refine Finset.sum_congr rfl fun a _ => by
            calc
              ∑ i : I, ∑ j : J, ∑ b : B, (U i a * S a b) * V j b
                  = ∑ i : I, ∑ b : B, ∑ j : J, (U i a * S a b) * V j b :=
                    Finset.sum_congr rfl fun i _ => Finset.sum_comm
              _ = ∑ b : B, ∑ i : I, ∑ j : J, (U i a * S a b) * V j b := Finset.sum_comm
    _ = ∑ a : A, ∑ b : B, S a b := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          calc
            ∑ i : I, ∑ j : J, (U i a * S a b) * V j b
                = ∑ i : I, (U i a * S a b) * ∑ j : J, V j b := by
                  refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
            _ = ∑ i : I, U i a * S a b := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [hV.2 b, mul_one]
            _ = (∑ i : I, U i a) * S a b := (Finset.sum_mul _ _ _).symm
            _ = S a b := by rw [hU.2 a, one_mul]

end ConvolvedDictionaries

section BackfittingNMU

variable {I J A B : Type*} [Fintype A] [Fintype B]

/-- Single-edge coordinate update `S[a₀, b₀] ← s'` leaving all other entries unchanged. -/
def replaceEdge [DecidableEq A] [DecidableEq B]
    (S : Matrix A B ℝ) (a₀ : A) (b₀ : B) (s' : ℝ) : Matrix A B ℝ :=
  Matrix.of fun a b => if a = a₀ ∧ b = b₀ then s' else S a b

/-- Residual excluding the contribution of edge `(a₀, b₀)`:
`R^{(-a₀b₀)} = M - U S Vᵀ + S_{a₀b₀} u_{a₀} v_{b₀}ᵀ`. -/
def backfitResidual
    (M : Matrix I J ℝ) (U : Matrix I A ℝ) (S : Matrix A B ℝ) (V : Matrix J B ℝ)
    (a₀ : A) (b₀ : B) : Matrix I J ℝ :=
  Matrix.of fun i j => M i j - latentCoincidence U S V i j + S a₀ b₀ * U i a₀ * V j b₀

omit [Fintype A] [Fintype B] in
theorem replaceEdge_preserves_mask [DecidableEq A] [DecidableEq B]
    {E : A → B → Prop} {S : Matrix A B ℝ}
    (hS : MaskSupport E S) {a₀ : A} {b₀ : B} (hE : E a₀ b₀) (s' : ℝ) :
    MaskSupport E (replaceEdge S a₀ b₀ s') := by
  intro a b hnot
  by_cases ha : a = a₀
  · by_cases hb : b = b₀
    · exfalso
      subst ha; subst hb
      exact hnot hE
    · simp [replaceEdge, hb, hS a b hnot]
  · simp [replaceEdge, ha, hS a b hnot]

omit [Fintype A] [Fintype B] in
theorem replaceEdge_nonneg [DecidableEq A] [DecidableEq B]
    {S : Matrix A B ℝ} (hS : ∀ a b, 0 ≤ S a b) (a₀ : A) (b₀ : B) {s' : ℝ} (hs' : 0 ≤ s') :
    ∀ a b, 0 ≤ replaceEdge S a₀ b₀ s' a b := fun a b => by
  by_cases h : a = a₀ ∧ b = b₀
  · simp [replaceEdge, h, hs']
  · simp [replaceEdge, h, hS a b]

theorem latentCoincidence_replaceEdge [DecidableEq A] [DecidableEq B]
    (U : Matrix I A ℝ) (S : Matrix A B ℝ) (V : Matrix J B ℝ)
    (a₀ : A) (b₀ : B) (s' : ℝ) (i : I) (j : J) :
    latentCoincidence U (replaceEdge S a₀ b₀ s') V i j =
      latentCoincidence U S V i j + (s' - S a₀ b₀) * U i a₀ * V j b₀ := by
  unfold latentCoincidence
  have hpoint (a : A) (b : B) :
      (U i a * replaceEdge S a₀ b₀ s' a b) * V j b =
        (U i a * S a b) * V j b +
          if a = a₀ then (if b = b₀ then (s' - S a₀ b₀) * U i a₀ * V j b₀ else 0) else 0 := by
    by_cases ha : a = a₀
    · by_cases hb : b = b₀
      · subst ha; subst hb
        simp [replaceEdge]
        ring
      · simp [replaceEdge, ha, hb]
    · simp [replaceEdge, ha]
  calc
    ∑ a : A, ∑ b : B, (U i a * replaceEdge S a₀ b₀ s' a b) * V j b
        = ∑ a : A, ∑ b : B,
            ((U i a * S a b) * V j b +
              if a = a₀ then (if b = b₀ then (s' - S a₀ b₀) * U i a₀ * V j b₀ else 0) else 0) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hpoint a b
    _ = (∑ a : A, ∑ b : B, (U i a * S a b) * V j b) +
          ∑ a : A, ∑ b : B,
            (if a = a₀ then (if b = b₀ then (s' - S a₀ b₀) * U i a₀ * V j b₀ else 0) else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_add_distrib
    _ = (∑ a : A, ∑ b : B, (U i a * S a b) * V j b) +
          (s' - S a₀ b₀) * U i a₀ * V j b₀ := by
          congr 1
          simp

/-- Backfitting single-edge underapproximation theorem: choosing `s'` bounded entrywise by
`backfitResidual` guarantees global underapproximation `latentCoincidence U (replaceEdge S a₀ b₀ s') V ≤ M`. -/
theorem backfit_preserves_underapprox [DecidableEq A] [DecidableEq B]
    (M : Matrix I J ℝ) (U : Matrix I A ℝ) (S : Matrix A B ℝ) (V : Matrix J B ℝ)
    (a₀ : A) (b₀ : B) (s' : ℝ)
    (hcap : ∀ i j, s' * U i a₀ * V j b₀ ≤ backfitResidual M U S V a₀ b₀ i j) :
    ∀ i j, latentCoincidence U (replaceEdge S a₀ b₀ s') V i j ≤ M i j := by
  intro i j
  rw [latentCoincidence_replaceEdge U S V a₀ b₀ s' i j]
  have h := hcap i j
  dsimp [backfitResidual, latentCoincidence] at h
  unfold latentCoincidence
  linarith

end BackfittingNMU

section MaskedPoissonKL

variable {A B : Type*} [Fintype A] [Fintype B]

/-- Matrix unnormalized KL / Poisson-Bregman divergence `∑_{a,b} poissonBregman (S a b) (S₀ a b)`. -/
def poissonKlMat (S S₀ : Matrix A B ℝ) : ℝ :=
  ∑ a : A, ∑ b : B, poissonBregman (S a b) (S₀ a b)

theorem poissonKlMat_nonneg {S S₀ : Matrix A B ℝ}
    (hS : ∀ a b, 0 ≤ S a b) (hS₀ : ∀ a b, 0 < S₀ a b) :
    0 ≤ poissonKlMat S S₀ :=
  Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
    poissonBregman_nonneg (hS a b) (hS₀ a b)

omit [Fintype A] [Fintype B] in
theorem poissonKlMat_masked_zero_term {E : A → B → Prop} {S S₀ : Matrix A B ℝ}
    (hS : MaskSupport E S) (hS₀ : MaskSupport E S₀) {a : A} {b : B} (hE : ¬ E a b) :
    poissonBregman (S a b) (S₀ a b) = 0 := by
  rw [hS a b hE, hS₀ a b hE, poissonBregman_self 0]

/-- When both `S` and reference `S₀` vanish outside edge mask `E`, the forbidden entries
outside `E` contribute identically `0` to the unnormalized KL / Poisson-Bregman divergence. -/
theorem poissonKlMat_eq_masked_sum {E : A → B → Prop} [∀ a b, Decidable (E a b)]
    {S S₀ : Matrix A B ℝ} (hS : MaskSupport E S) (hS₀ : MaskSupport E S₀) :
    poissonKlMat S S₀ =
      ∑ a : A, ∑ b : B, if E a b then poissonBregman (S a b) (S₀ a b) else 0 := by
  unfold poissonKlMat
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases hE : E a b
  · simp [hE]
  · simp [hE, poissonKlMat_masked_zero_term hS hS₀ hE]

end MaskedPoissonKL

end InfoGeometry.Inference.MaskedUnbalancedSinkhornGNMTF
