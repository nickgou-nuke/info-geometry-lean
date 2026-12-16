/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Quantum.ContextReduction

/-!
# Normalization and semantic context reduction

Reconstructed on 2026-12-15 over the preserved real partial-trace owner.
The channel is the actual sum over a context register, with its Kraus and
reference-positivity theorems supplied by `Quantum.ContextReduction`.

This module proves that normalization commutes with that channel and gives
the corresponding positive, trace-one joint and reduced operators. The
normalization expression is algebraically defined at every trace, but its
conditional-state theorems explicitly require positive trace.
-/

noncomputable section

namespace InfoGeometry.LLM.ContextReduction

open Matrix

variable {W C : Type*} [Fintype W]

/-- Divide an unnormalized real operator by its trace. Theorems interpreting
this as a state require a strictly positive trace. -/
def normalize (X : Matrix W W ℝ) : Matrix W W ℝ :=
  (trace X)⁻¹ • X

theorem normalize_posSemidef (X : Matrix W W ℝ) (hX : X.PosSemidef)
    (hm : 0 < trace X) : (normalize X).PosSemidef := by
  unfold normalize
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (hX.isHermitian.smul (star_trivial _)) ?_
  intro v
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr hm.le) (hX.dotProduct_mulVec_nonneg v)

theorem trace_normalize (X : Matrix W W ℝ) (hm : 0 < trace X) :
    trace (normalize X) = 1 := by
  rw [normalize, Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ hm.ne']

variable [Fintype C]

/-- The partial trace preserves the normalization denominator as well as
the operator's linear scaling. -/
theorem normalize_traceContext (X : Matrix (W × C) (W × C) ℝ) :
    normalize (InfoGeometry.Quantum.ContextReduction.traceContext X) =
      InfoGeometry.Quantum.ContextReduction.traceContext (normalize X) := by
  simp only [normalize, InfoGeometry.Quantum.ContextReduction.trace_traceContext, map_smul]

/-- A nonzero amplitude table produces a positive trace-one joint state
whose partial trace is exactly the normalized Gram operator. -/
theorem normalized_reduction (F : Matrix W C ℝ)
    (hm : 0 < trace (InfoGeometry.Quantum.ContextReduction.reduced F)) :
    (normalize (InfoGeometry.Quantum.ContextReduction.joint F)).PosSemidef ∧
    trace (normalize (InfoGeometry.Quantum.ContextReduction.joint F)) = 1 ∧
    InfoGeometry.Quantum.ContextReduction.traceContext
        (normalize (InfoGeometry.Quantum.ContextReduction.joint F)) =
      normalize (InfoGeometry.Quantum.ContextReduction.reduced F) ∧
    (normalize (InfoGeometry.Quantum.ContextReduction.reduced F)).PosSemidef ∧
    trace (normalize (InfoGeometry.Quantum.ContextReduction.reduced F)) = 1 := by
  have hj : 0 < trace (InfoGeometry.Quantum.ContextReduction.joint F) := by
    rw [← InfoGeometry.Quantum.ContextReduction.trace_traceContext,
      InfoGeometry.Quantum.ContextReduction.traceContext_joint]
    exact hm
  refine ⟨normalize_posSemidef _
      (InfoGeometry.Quantum.ContextReduction.joint_posSemidef F) hj,
    trace_normalize _ hj, ?_,
    normalize_posSemidef _ (InfoGeometry.Quantum.ContextReduction.reduced_posSemidef F) hm,
    trace_normalize _ hm⟩
  rw [← normalize_traceContext, InfoGeometry.Quantum.ContextReduction.traceContext_joint]

/-- Forgetting registers in two stages commutes with the same normalization.
The reindexing retains the ordered factor structure. -/
theorem normalize_two_registers {B : Type*} [Fintype B]
    (X : Matrix ((W × B) × C) ((W × B) × C) ℝ) :
    InfoGeometry.Quantum.ContextReduction.traceContext
        (InfoGeometry.Quantum.ContextReduction.traceContext (normalize X)) =
      normalize (InfoGeometry.Quantum.ContextReduction.traceContext
        (X.submatrix (Equiv.prodAssoc W B C).symm (Equiv.prodAssoc W B C).symm)) := by
  rw [← normalize_traceContext, ← normalize_traceContext,
    InfoGeometry.Quantum.ContextReduction.traceContext_twice]

/-- Identical classical cell probabilities do not determine the reduced
operator. The two witnesses differ only by a real relative sign. -/
theorem classical_frequencies_do_not_determine_reduction :
    ∃ F G : Matrix Bool Bool ℝ,
      (∀ i j, F i j ^ 2 = G i j ^ 2) ∧
      trace (InfoGeometry.Quantum.ContextReduction.reduced F) = 1 ∧
      trace (InfoGeometry.Quantum.ContextReduction.reduced G) = 1 ∧
      InfoGeometry.Quantum.ContextReduction.reduced F ≠
        InfoGeometry.Quantum.ContextReduction.reduced G := by
  refine ⟨InfoGeometry.Quantum.ContextReduction.binaryAmplitude false,
    InfoGeometry.Quantum.ContextReduction.binaryAmplitude true, ?_,
    InfoGeometry.Quantum.ContextReduction.binary_mass false,
    InfoGeometry.Quantum.ContextReduction.binary_mass true, ?_⟩
  · intro i j
    rw [InfoGeometry.Quantum.ContextReduction.binary_probabilities,
      InfoGeometry.Quantum.ContextReduction.binary_probabilities]
  · intro h
    have hp := InfoGeometry.Quantum.ContextReduction.binary_flat_pure
    rw [h] at hp
    exact InfoGeometry.Quantum.ContextReduction.binary_signed_mixed.2 hp

end InfoGeometry.LLM.ContextReduction
