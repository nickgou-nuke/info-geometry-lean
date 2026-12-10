/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Quantum.ContextReduction
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Analysis.Real.Sqrt

/-!
# Unnormalized semantic operators

Columns are labelled alternatives. Tracing out the label gives an incoherent
mixture of feature vectors, including when two alternatives have identical
features. Nested selections on one ensemble give a positive difference
and reverse inclusion of null spaces. This comparison uses the same weights
at both resolutions, before normalizing.
-/

noncomputable section

namespace InfoGeometry.LLM.SemanticDensity

open Matrix InfoGeometry.Quantum.ContextReduction

variable {W D : Type*} [Fintype D] [DecidableEq D]

/-- Keep the latent label until the partial trace. -/
def amplitude (p : D → ℝ) (U : Matrix W D ℝ) (s : Finset D) : Matrix W D ℝ :=
  Matrix.of fun i d => if d ∈ s then Real.sqrt (p d) * U i d else 0

/-- Event operator on features. The trace can be smaller than one. -/
def density (p : D → ℝ) (U : Matrix W D ℝ) (s : Finset D) : Matrix W W ℝ :=
  reduced (amplitude p U s)

theorem from_joint (p : D → ℝ) (U : Matrix W D ℝ) (s : Finset D) :
    traceContext (joint (amplitude p U s)) = density p U s :=
  traceContext_joint _

theorem positive [Fintype W] (p : D → ℝ) (U : Matrix W D ℝ) (s : Finset D) :
    (density p U s).PosSemidef :=
  reduced_posSemidef _

theorem density_apply (p : D → ℝ) (hp : ∀ d, 0 ≤ p d) (U : Matrix W D ℝ)
    (s : Finset D) (i j : W) :
    density p U s i j = ∑ d, if d ∈ s then p d * (U i d * U j d) else 0 := by
  rw [density, reduced_apply]
  apply Finset.sum_congr rfl
  intro d _
  by_cases h : d ∈ s
  · simp only [amplitude, Matrix.of_apply, ite_eq_left h]
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (hp d)]
  · simp [amplitude, h]

/-- At any two nested levels the extra mass is itself an event operator. -/
theorem refinement (p : D → ℝ) (hp : ∀ d, 0 ≤ p d) (U : Matrix W D ℝ)
    {s t : Finset D} (h : s ⊆ t) :
    density p U t - density p U s = density p U (t \ s) := by
  ext i j
  rw [Matrix.sub_apply, density_apply p hp, density_apply p hp, density_apply p hp,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro d _
  by_cases hs : d ∈ s
  · simp [hs, h hs]
  · simp [hs]

theorem refinement_positive [Fintype W] (p : D → ℝ) (hp : ∀ d, 0 ≤ p d) (U : Matrix W D ℝ)
    {s t : Finset D} (h : s ⊆ t) :
    (density p U t - density p U s).PosSemidef := by
  rw [refinement p hp U h]
  exact positive _ _ _

variable [Fintype W]

theorem trace_mass (p : D → ℝ) (hp : ∀ d, 0 ≤ p d)
    (U : Matrix W D ℝ) (hu : ∀ d, ∑ i, U i d ^ 2 = 1) (s : Finset D) :
    trace (density p U s) = ∑ d, if d ∈ s then p d else 0 := by
  simp only [Matrix.trace, diag_apply, density_apply p hp]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  by_cases h : d ∈ s
  · simp only [ite_eq_left h, ← Finset.mul_sum, ← pow_two, hu d, mul_one]
  · simp [h]

/-- Conditional density is used only at strictly positive mass. -/
theorem conditional (p : D → ℝ) (U : Matrix W D ℝ) (s : Finset D)
    (hm : 0 < trace (density p U s)) :
    let X := (trace (density p U s))⁻¹ • density p U s
    X.PosSemidef ∧ trace X = 1 := by
  dsimp only
  have hρ := positive p U s
  constructor
  · refine PosSemidef.of_dotProduct_mulVec_nonneg (hρ.isHermitian.smul (star_trivial _)) ?_
    intro v
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr hm.le) (hρ.dotProduct_mulVec_nonneg v)
  · rw [Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ hm.ne']

omit [DecidableEq D] in
/-- The Gram operator kills exactly the probes annihilating every column. -/
theorem reduced_null_iff (A : Matrix W D ℝ) (v : W → ℝ) :
    reduced A *ᵥ v = 0 ↔ Aᵀ *ᵥ v = 0 := by
  rw [reduced, ← Matrix.mulVec_mulVec]
  constructor
  · intro h
    have h' := congrArg (dotProduct v) h
    rwa [dotProduct_mulVec, dotProduct_zero, ← mulVec_transpose, dotProduct_self_eq_zero] at h'
  · intro h
    rw [h, mulVec_zero]

/-- Support inclusion expressed by reversed kernel inclusion. There is no
assumption of independence or orthogonality of the feature columns. -/
theorem null_antitone (p : D → ℝ) (U : Matrix W D ℝ) {s t : Finset D} (h : s ⊆ t)
    (v : W → ℝ) (hv : density p U t *ᵥ v = 0) :
    density p U s *ᵥ v = 0 := by
  rw [density, reduced_null_iff] at hv ⊢
  funext d
  by_cases hs : d ∈ s
  · simpa [Matrix.mulVec, dotProduct, amplitude, hs, h hs] using congrFun hv d
  · simp [Matrix.mulVec, dotProduct, amplitude, hs]

end InfoGeometry.LLM.SemanticDensity
