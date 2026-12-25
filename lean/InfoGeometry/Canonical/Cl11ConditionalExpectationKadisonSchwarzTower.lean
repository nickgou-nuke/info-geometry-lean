/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.CliffordTowerSpectralPermanenceSkeletonBridge
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic

/-!
# Multi-Step Conditional Expectation Tower, Kadison–Schwarz Inequality & Data-Processing Monotonicity

Lifts the single-step conditional expectation `stageRestrict` (`Cl11ConditionalExpectation`) to a
multi-step renormalization tower on `MatStage` and proves the core operator-inequality laws:

1. **Multi-Step Embedding & Conditional-Expectation Tower**:
   `stageEmbedSeq n m : MatStage n →ₐ[ℝ] MatStage (n + m)` and
   `stageRestrictSeq n m : MatStage (n + m) →ₗ[ℝ] MatStage n` satisfy left-inversion, bimodule
   pull-through, `PosSemidef` preservation, normalized-trace invariance, and idempotent projection
   `stageExpectationSeq n m`.
2. **Exact Operator Variance Identity & Multi-Step Kadison–Schwarz Inequality**:
   Proves the algebraic operator variance identity
   $$\mathbb{E}_{n,m}\!\left((Y - \iota_{n,m}\mathbb{E}_{n,m}(Y))^{\mathsf{T}}(Y - \iota_{n,m}\mathbb{E}_{n,m}(Y))\right)
     = \mathbb{E}_{n,m}(Y^{\mathsf{T}} Y) - \mathbb{E}_{n,m}(Y)^{\mathsf{T}}\mathbb{E}_{n,m}(Y)$$
   and deduces the genuine Loewner / `Matrix.PosSemidef` **Kadison–Schwarz inequality**:
   `0 ≼ stageRestrictSeq n m (Yᵀ * Y) - (stageRestrictSeq n m Y)ᵀ * stageRestrictSeq n m Y`.
3. **Pythagorean Energy Decomposition & Coarse-Graining Data-Processing Inequality**:
   Proves exact Pythagorean decomposition of normalized Hilbert–Schmidt energy
   $\tau_{n+m}(Y^{\mathsf{T}} Y) = \tau_n(\mathbb{E}_{n,m}(Y)^{\mathsf{T}}\mathbb{E}_{n,m}(Y))
     + \tau_{n+m}((Y - \mathbb{E}_{\mathrm{proj}}(Y))^{\mathsf{T}}(Y - \mathbb{E}_{\mathrm{proj}}(Y)))$,
   monotonic **data-processing contraction** under coarse-graining, and the strict drop witness
   `0 < 1 / 2` on `fineCreation n`.
-/

noncomputable section

namespace InfoGeometry.Canonical.Cl11ConditionalExpectationKadisonSchwarzTower

open scoped BigOperators
open Matrix
open InfoGeometry.Clifford.TowerMatrix
open InfoGeometry.Clifford.Cl11TensorTower
open InfoGeometry.Canonical.Cl11CompatibleLocalStateNet
open InfoGeometry.Canonical.CliffordTowerSpectralPermanenceSkeletonBridge

/-! ## Section 1: Multi-Step Upward Embedding & Downward Conditional-Expectation Tower -/

section MultiStepTower

/-- `m`-step upward tensor embedding `MatStage n →ₐ[ℝ] MatStage (n + m)`. -/
def stageEmbedSeq (n : ℕ) : (m : ℕ) → MatStage n →ₐ[ℝ] MatStage (n + m)
  | 0 => AlgHom.id ℝ (MatStage n)
  | m + 1 => (stageEmbed (n + m)).comp (stageEmbedSeq n m)

/-- `m`-step downward conditional expectation `MatStage (n + m) →ₗ[ℝ] MatStage n`. -/
def stageRestrictSeq (n : ℕ) : (m : ℕ) → MatStage (n + m) →ₗ[ℝ] MatStage n
  | 0 => LinearMap.id
  | m + 1 => (stageRestrictSeq n m).comp (stageRestrict (n + m))

@[simp]
theorem stageEmbedSeq_zero (n : ℕ) (A : MatStage n) :
    stageEmbedSeq n 0 A = A := rfl

@[simp]
theorem stageEmbedSeq_succ (n m : ℕ) (A : MatStage n) :
    stageEmbedSeq n (m + 1) A = stageEmbed (n + m) (stageEmbedSeq n m A) := rfl

@[simp]
theorem stageRestrictSeq_zero (n : ℕ) (Y : MatStage n) :
    stageRestrictSeq n 0 Y = Y := rfl

@[simp]
theorem stageRestrictSeq_succ (n m : ℕ) (Y : MatStage (n + m + 1)) :
    stageRestrictSeq n (m + 1) Y = stageRestrictSeq n m (stageRestrict (n + m) Y) := rfl

/-- Upward `m`-step tensor embeddings commute with `star` (transpose). -/
theorem stageEmbedSeq_star (n : ℕ) : ∀ m (A : MatStage n),
    star (stageEmbedSeq n m A) = stageEmbedSeq n m (star A)
  | 0, _ => rfl
  | m + 1, A => by
      dsimp only [stageEmbedSeq, AlgHom.comp_apply]
      rw [← stageEmbed_star (n + m) (stageEmbedSeq n m A), stageEmbedSeq_star n m A]

/-- Upward `m`-step tensor embeddings commute with matrix transpose. -/
theorem stageEmbedSeq_transpose (n m : ℕ) (A : MatStage n) :
    (stageEmbedSeq n m A)ᵀ = stageEmbedSeq n m Aᵀ := by
  have hs := stageEmbedSeq_star n m A
  simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hs

/-- Downward `m`-step conditional expectations commute with matrix transpose. -/
theorem stageRestrictSeq_transpose (n : ℕ) : ∀ m (Y : MatStage (n + m)),
    stageRestrictSeq n m Yᵀ = (stageRestrictSeq n m Y)ᵀ
  | 0, _ => rfl
  | m + 1, Y => by
      rw [stageRestrictSeq_succ, stageRestrictSeq_succ, stageRestrict_transpose (n + m),
        stageRestrictSeq_transpose n m]

/-- Downward `m`-step conditional expectations commute with `star`. -/
theorem stageRestrictSeq_star (n m : ℕ) (Y : MatStage (n + m)) :
    stageRestrictSeq n m (star Y) = star (stageRestrictSeq n m Y) := by
  simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    stageRestrictSeq_transpose n m Y

/-- Multi-step left-inverse property: `stageRestrictSeq n m ∘ stageEmbedSeq n m = id`. -/
@[simp]
theorem stageRestrictSeq_stageEmbedSeq (n : ℕ) : ∀ m (A : MatStage n),
    stageRestrictSeq n m (stageEmbedSeq n m A) = A
  | 0, _ => rfl
  | m + 1, A => by
      rw [stageEmbedSeq_succ, stageRestrictSeq_succ, stageRestrict_stageEmbed,
        stageRestrictSeq_stageEmbedSeq n m A]

/-- Left bimodule law across `m` renormalization steps. -/
theorem stageRestrictSeq_embed_mul (n : ℕ) : ∀ m (A : MatStage n) (Y : MatStage (n + m)),
    stageRestrictSeq n m (stageEmbedSeq n m A * Y) = A * stageRestrictSeq n m Y
  | 0, _, _ => rfl
  | m + 1, A, Y => by
      dsimp only [stageEmbedSeq, stageRestrictSeq, AlgHom.comp_apply, LinearMap.comp_apply]
      rw [stageRestrict_embed_mul (n + m), stageRestrictSeq_embed_mul n m A]

/-- Right bimodule law across `m` renormalization steps. -/
theorem stageRestrictSeq_mul_embed (n : ℕ) : ∀ m (Y : MatStage (n + m)) (A : MatStage n),
    stageRestrictSeq n m (Y * stageEmbedSeq n m A) = stageRestrictSeq n m Y * A
  | 0, _, _ => rfl
  | m + 1, Y, A => by
      dsimp only [stageEmbedSeq, stageRestrictSeq, AlgHom.comp_apply, LinearMap.comp_apply]
      rw [stageRestrict_mul_embed (n + m), stageRestrictSeq_mul_embed n m _ A]

/-- Full two-sided bimodule pull-through across `m` renormalization steps. -/
theorem stageRestrictSeq_bimodule (n m : ℕ) (A B : MatStage n) (Y : MatStage (n + m)) :
    stageRestrictSeq n m (stageEmbedSeq n m A * Y * stageEmbedSeq n m B) =
      A * stageRestrictSeq n m Y * B := by
  rw [stageRestrictSeq_mul_embed, stageRestrictSeq_embed_mul]

/-- Multi-step conditional expectation preserves positive semidefiniteness (`Matrix.PosSemidef`). -/
theorem stageRestrictSeq_posSemidef (n : ℕ) : ∀ m {Y : MatStage (n + m)},
    Y.PosSemidef → (stageRestrictSeq n m Y).PosSemidef
  | 0, _, hY => hY
  | m + 1, _, hY => stageRestrictSeq_posSemidef n m (stageRestrict_posSemidef (n + m) hY)

/-- Normalized trace is strictly invariant under multi-step conditional expectation. -/
theorem normalizedTrace_stageRestrictSeq (n : ℕ) : ∀ m (Y : MatStage (n + m)),
    normalizedTrace n (stageRestrictSeq n m Y) = normalizedTrace (n + m) Y
  | 0, _ => rfl
  | m + 1, Y => by
      dsimp only [stageRestrictSeq, LinearMap.comp_apply]
      rw [normalizedTrace_stageRestrictSeq n m,
        CliffordTowerSpectralPermanenceSkeletonBridge.normalizedTrace_stageRestrict (n + m)]
      rfl

/-- Re-embedded `m`-step conditional expectation projection on `MatStage (n + m)`. -/
def stageExpectationSeq (n m : ℕ) : MatStage (n + m) →ₗ[ℝ] MatStage (n + m) :=
  (stageEmbedSeq n m).toLinearMap.comp (stageRestrictSeq n m)

@[simp]
theorem stageExpectationSeq_apply (n m : ℕ) (Y : MatStage (n + m)) :
    stageExpectationSeq n m Y = stageEmbedSeq n m (stageRestrictSeq n m Y) := rfl

/-- Multi-step conditional expectation projection is idempotent. -/
theorem stageExpectationSeq_idempotent (n m : ℕ) :
    stageExpectationSeq n m ∘ₗ stageExpectationSeq n m = stageExpectationSeq n m := by
  apply LinearMap.ext
  intro Y
  simp only [LinearMap.comp_apply, stageExpectationSeq_apply, stageRestrictSeq_stageEmbedSeq]

/-- Multi-step residual `Y - stageExpectationSeq n m Y` lies in the kernel of `stageRestrictSeq`. -/
theorem stageRestrictSeq_residual (n m : ℕ) (Y : MatStage (n + m)) :
    stageRestrictSeq n m (Y - stageExpectationSeq n m Y) = 0 := by
  rw [map_sub, stageExpectationSeq_apply, stageRestrictSeq_stageEmbedSeq, sub_self]

end MultiStepTower

/-! ## Section 2: Exact Operator Variance Identity & Kadison–Schwarz Inequality -/

section KadisonSchwarz

private theorem mat_transpose_mul_self_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) : (Mᵀ * M).PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self M

/-- **Exact Single-Step Operator Variance Identity:**
`𝔼ₙ((Y - 𝔼_proj(Y))ᵀ (Y - 𝔼_proj(Y))) = 𝔼ₙ(Yᵀ Y) - 𝔼ₙ(Y)ᵀ 𝔼ₙ(Y)`. -/
theorem stageRestrict_residual_gram (n : ℕ) (Y : MatStage (n + 1)) :
    stageRestrict n ((Y - stageExpectation n Y)ᵀ * (Y - stageExpectation n Y)) =
      stageRestrict n (Yᵀ * Y) - (stageRestrict n Y)ᵀ * stageRestrict n Y := by
  let E : MatStage n := stageRestrict n Y
  have hEt : (stageEmbed n E)ᵀ = stageEmbed n Eᵀ := by
    have hs := stageEmbed_star n E
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hs.symm
  have h1 : (Y - stageExpectation n Y)ᵀ * (Y - stageExpectation n Y) =
      Yᵀ * Y - Yᵀ * stageEmbed n E - stageEmbed n Eᵀ * Y +
        stageEmbed n Eᵀ * stageEmbed n E := by
    change (Y - stageEmbed n E)ᵀ * (Y - stageEmbed n E) = _
    rw [Matrix.transpose_sub, hEt, sub_mul, mul_sub, mul_sub]
    abel
  rw [h1, map_add, map_sub, map_sub,
    stageRestrict_mul_embed n Yᵀ E,
    stageRestrict_embed_mul n Eᵀ Y,
    stageRestrict_embed_mul n Eᵀ (stageEmbed n E),
    stageRestrict_stageEmbed,
    stageRestrict_transpose]
  change stageRestrict n (Yᵀ * Y) - Eᵀ * E - Eᵀ * E + Eᵀ * E =
    stageRestrict n (Yᵀ * Y) - Eᵀ * E
  abel

/-- **Single-Step Kadison–Schwarz Inequality (`Matrix.PosSemidef`):**
The conditional-expectation variance matrix `𝔼ₙ(Yᵀ Y) - 𝔼ₙ(Y)ᵀ 𝔼ₙ(Y)` is positive semidefinite. -/
theorem stageRestrict_kadison_schwarz (n : ℕ) (Y : MatStage (n + 1)) :
    (stageRestrict n (Yᵀ * Y) - (stageRestrict n Y)ᵀ * stageRestrict n Y).PosSemidef := by
  rw [← stageRestrict_residual_gram n Y]
  exact stageRestrict_posSemidef n (mat_transpose_mul_self_posSemidef (Y - stageExpectation n Y))

/-- **Exact Multi-Step Operator Variance Identity:**
`𝔼_{n,m}((Y - 𝔼_proj(Y))ᵀ (Y - 𝔼_proj(Y))) = 𝔼_{n,m}(Yᵀ Y) - 𝔼_{n,m}(Y)ᵀ 𝔼_{n,m}(Y)`. -/
theorem stageRestrictSeq_residual_gram (n m : ℕ) (Y : MatStage (n + m)) :
    stageRestrictSeq n m ((Y - stageExpectationSeq n m Y)ᵀ * (Y - stageExpectationSeq n m Y)) =
      stageRestrictSeq n m (Yᵀ * Y) - (stageRestrictSeq n m Y)ᵀ * stageRestrictSeq n m Y := by
  let E : MatStage n := stageRestrictSeq n m Y
  have h1 : (Y - stageExpectationSeq n m Y)ᵀ * (Y - stageExpectationSeq n m Y) =
      Yᵀ * Y - Yᵀ * stageEmbedSeq n m E - stageEmbedSeq n m Eᵀ * Y +
        stageEmbedSeq n m Eᵀ * stageEmbedSeq n m E := by
    change (Y - stageEmbedSeq n m E)ᵀ * (Y - stageEmbedSeq n m E) = _
    rw [Matrix.transpose_sub, stageEmbedSeq_transpose, sub_mul, mul_sub, mul_sub]
    abel
  rw [h1, map_add, map_sub, map_sub,
    stageRestrictSeq_mul_embed n m Yᵀ E,
    stageRestrictSeq_embed_mul n m Eᵀ Y,
    stageRestrictSeq_embed_mul n m Eᵀ (stageEmbedSeq n m E),
    stageRestrictSeq_stageEmbedSeq,
    stageRestrictSeq_transpose]
  change stageRestrictSeq n m (Yᵀ * Y) - Eᵀ * E - Eᵀ * E + Eᵀ * E =
    stageRestrictSeq n m (Yᵀ * Y) - Eᵀ * E
  abel

/-- **Multi-Step Kadison–Schwarz Inequality (`Matrix.PosSemidef`):**
For any renormalization depth `m`, `𝔼_{n,m}(Yᵀ Y) - 𝔼_{n,m}(Y)ᵀ 𝔼_{n,m}(Y)` is positive semidefinite. -/
theorem stageRestrictSeq_kadison_schwarz (n m : ℕ) (Y : MatStage (n + m)) :
    (stageRestrictSeq n m (Yᵀ * Y) -
      (stageRestrictSeq n m Y)ᵀ * stageRestrictSeq n m Y).PosSemidef := by
  rw [← stageRestrictSeq_residual_gram n m Y]
  exact stageRestrictSeq_posSemidef n m
    (mat_transpose_mul_self_posSemidef (Y - stageExpectationSeq n m Y))

end KadisonSchwarz

/-! ## Section 3: Pythagorean Energy Decomposition & Data-Processing Inequality -/

section EnergyDataProcessing

/-- Normalized trace of any positive semidefinite matrix in `MatStage n` is nonnegative. -/
theorem normalizedTrace_posSemidef_nonneg (n : ℕ) {A : MatStage n} (hA : A.PosSemidef) :
    0 ≤ normalizedTrace n A := by
  unfold normalizedTrace Matrix.trace Matrix.diag
  apply div_nonneg
  · exact Finset.sum_nonneg fun i _ => hA.diag_nonneg
  · positivity

/-- **Pythagorean Hilbert–Schmidt Energy Decomposition under Multi-Step Coarse-Graining:**
$$\tau_{n+m}(Y^{\mathsf{T}} Y)
  = \tau_n(\mathbb{E}_{n,m}(Y)^{\mathsf{T}} \mathbb{E}_{n,m}(Y))
  + \tau_{n+m}((Y - \mathbb{E}_{\mathrm{proj}}(Y))^{\mathsf{T}} (Y - \mathbb{E}_{\mathrm{proj}}(Y))).$$ -/
theorem normalizedTrace_pythagorean_coarse_graining (n m : ℕ) (Y : MatStage (n + m)) :
    normalizedTrace (n + m) (Yᵀ * Y) =
      normalizedTrace n ((stageRestrictSeq n m Y)ᵀ * stageRestrictSeq n m Y) +
        normalizedTrace (n + m)
          ((Y - stageExpectationSeq n m Y)ᵀ * (Y - stageExpectationSeq n m Y)) := by
  rw [← normalizedTrace_stageRestrictSeq n m (Yᵀ * Y),
    ← normalizedTrace_stageRestrictSeq n m
      ((Y - stageExpectationSeq n m Y)ᵀ * (Y - stageExpectationSeq n m Y)),
    stageRestrictSeq_residual_gram n m Y]
  unfold normalizedTrace
  rw [Matrix.trace_sub, sub_div]
  ring

/-- **Coarse-Graining Data-Processing Inequality:**
Coarse-graining by `stageRestrictSeq n m` never increases the normalized Hilbert–Schmidt energy
`τ_n(𝔼(Y)ᵀ 𝔼(Y)) ≤ τ_{n+m}(Yᵀ Y)`. -/
theorem normalizedTrace_coarse_graining_dpi (n m : ℕ) (Y : MatStage (n + m)) :
    normalizedTrace n ((stageRestrictSeq n m Y)ᵀ * stageRestrictSeq n m Y) ≤
      normalizedTrace (n + m) (Yᵀ * Y) := by
  have hpy := normalizedTrace_pythagorean_coarse_graining n m Y
  have hres := normalizedTrace_posSemidef_nonneg (n + m)
    (mat_transpose_mul_self_posSemidef (Y - stageExpectationSeq n m Y))
  linarith

/-- **Strict Energy Drop Witness (`0 < 1 / 2`):**
`fineCreation n` has zero coarse-grained energy (`0`) despite having fine-stage normalized
Hilbert–Schmidt energy `1 / 2`. -/
theorem normalizedTrace_coarse_graining_strict_drop (n : ℕ) :
    normalizedTrace n ((stageRestrict n (fineCreation n))ᵀ * stageRestrict n (fineCreation n)) =
      0 ∧
    normalizedTrace (n + 1) ((fineCreation n)ᵀ * fineCreation n) = (1 / 2 : ℝ) ∧
    normalizedTrace n ((stageRestrict n (fineCreation n))ᵀ * stageRestrict n (fineCreation n)) <
      normalizedTrace (n + 1) ((fineCreation n)ᵀ * fineCreation n) := by
  have hzero :
      normalizedTrace n
          ((stageRestrict n (fineCreation n))ᵀ * stageRestrict n (fineCreation n)) = 0 := by
    rw [stageRestrict_fineCreation n, Matrix.transpose_zero, zero_mul]
    simp [normalizedTrace]
  have hhalf : normalizedTrace (n + 1) ((fineCreation n)ᵀ * fineCreation n) = (1 / 2 : ℝ) := by
    have hstar : (fineCreation n)ᵀ = star (fineCreation n) := by
      simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    rw [hstar]
    exact (skeleton_erases_fine_mode_retains_gram n).2.2.2
  refine ⟨hzero, hhalf, ?_⟩
  rw [hzero, hhalf]
  norm_num

end EnergyDataProcessing

/-- Transporting a one-step restriction across an equality of stage indices commutes with the restriction. -/
theorem stageRestrict_cast {a b : ℕ} (h : a = b) (Y : MatStage (a + 1)) :
    cast (congrArg MatStage h) (stageRestrict a Y) =
      stageRestrict b (cast (congrArg (fun n => MatStage (n + 1)) h) Y) := by
  cases h
  rfl

/-- Exact tower law for successive coarse-graining maps. The cast transports the source stage along associativity of addition. -/
theorem stageRestrictSeq_tower (n m k : ℕ)
    (Y : MatStage ((n + m) + k)) :
    stageRestrictSeq n m (stageRestrictSeq (n + m) k Y) =
      stageRestrictSeq n (m + k)
        (cast (congrArg MatStage (Nat.add_assoc n m k)) Y) := by
  induction k with
  | zero =>
      simp [stageRestrictSeq]
  | succ k ih =>
      simp only [stageRestrictSeq_succ]
      rw [ih]
      change stageRestrictSeq n (m + k)
          (cast (congrArg MatStage (Nat.add_assoc n m k))
            (stageRestrict (n + m + k) Y)) =
        stageRestrictSeq n (m + k)
          (stageRestrict (n + (m + k))
            (cast (congrArg MatStage (Nat.add_assoc n m (k + 1))) Y))
      exact congrArg (stageRestrictSeq n (m + k))
        (stageRestrict_cast (Nat.add_assoc n m k) Y)

/-! ## Section 4: Master Synthesis -/

section Summary

/-- Combines multi-step tower retraction, normalized-trace invariance, Kadison–Schwarz positivity,
Pythagorean energy decomposition, coarse-graining DPI, strict energy drop on `fineCreation`, and
the carrier-matched noncommutativity witness on `MatStage 1`. -/
theorem cl11_conditional_expectation_kadison_schwarz_dpi_summary
    (n m : ℕ) (A : MatStage n) (Y : MatStage (n + m)) :
    (stageRestrictSeq n m (stageEmbedSeq n m A) = A) ∧
    (normalizedTrace n (stageRestrictSeq n m Y) = normalizedTrace (n + m) Y) ∧
    (stageRestrictSeq n m (Yᵀ * Y) -
      (stageRestrictSeq n m Y)ᵀ * stageRestrictSeq n m Y).PosSemidef ∧
    (normalizedTrace (n + m) (Yᵀ * Y) =
      normalizedTrace n ((stageRestrictSeq n m Y)ᵀ * stageRestrictSeq n m Y) +
        normalizedTrace (n + m)
          ((Y - stageExpectationSeq n m Y)ᵀ * (Y - stageExpectationSeq n m Y))) ∧
    (normalizedTrace n ((stageRestrictSeq n m Y)ᵀ * stageRestrictSeq n m Y) ≤
      normalizedTrace (n + m) (Yᵀ * Y)) ∧
    (normalizedTrace n ((stageRestrict n (fineCreation n))ᵀ * stageRestrict n (fineCreation n)) <
      normalizedTrace (n + 1) ((fineCreation n)ᵀ * fineCreation n)) ∧
    (∃ X₁ X₂ : MatStage 1, X₁ * X₂ ≠ X₂ * X₁) :=
  ⟨stageRestrictSeq_stageEmbedSeq n m A,
    normalizedTrace_stageRestrictSeq n m Y,
    stageRestrictSeq_kadison_schwarz n m Y,
    normalizedTrace_pythagorean_coarse_graining n m Y,
    normalizedTrace_coarse_graining_dpi n m Y,
    (normalizedTrace_coarse_graining_strict_drop n).2.2,
    matStage_one_noncommutative⟩

end Summary

end InfoGeometry.Canonical.Cl11ConditionalExpectationKadisonSchwarzTower
