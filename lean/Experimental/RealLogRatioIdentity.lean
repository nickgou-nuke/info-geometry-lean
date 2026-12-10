/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Real logarithm of a ratio

The previous experimental likelihood packet stored an alleged spinor carrier
and logarithmic identities as independent proposition fields, although it
defined no spinor space or bilinear map. The mathematical content that is
actually determined by the scalar data is the ordinary real-logarithm identity
proved here. This theorem makes no claim about spinor geometry, entropy
minimization, or a Fenchel duality construction.

## Epistemic scope

- BUCKET 1: the real-logarithm identity below, from Mathlib's `Real.log_div`.
- BUCKET 2: none; no proposition-valued data fields are supplied.
- BUCKET 3: connecting this scalar identity to spinors or likelihood models
  requires an actual spinor carrier and a defined bilinear observable.
-/

namespace Experimental.RealLogRatioIdentity

/-- For nonzero numerator and denominator, the log-ratio and denominator
potential add to the numerator potential. This is the scalar identity behind
the stated likelihood decomposition. Nonvanishing is required: Mathlib's real
logarithm is totalized at zero, where the identity can fail. -/
theorem log_ratio_add_denominator (numerator denominator : ℝ)
    (hn : numerator ≠ 0) (hd : denominator ≠ 0) :
    Real.log (numerator / denominator) + Real.log denominator =
      Real.log numerator := by
  rw [Real.log_div hn hd]
  ring

end Experimental.RealLogRatioIdentity
