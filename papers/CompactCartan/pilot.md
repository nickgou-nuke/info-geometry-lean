# Consumer port specification

The native result is pinned to Lean 4.34.1. The intended consumer is an independent Lean 4.36.0 workspace. No compatibility certificate for that workspace is included.

## Import order

The companion JSON lists exact roots, file hashes, repository imports, native Mathlib imports and a dependency-first source order. Use the original module paths so imported constants keep their identities. Recheck the consumer's own Mathlib revision and the source declarations in that environment.

1. For Pilot 1A, import `InfoGeometry.OperatorAlgebra.PeirceSpine.Basic`. Check `invS`, `grade_projection_laws`, `evenGrade_mul` and `oddGrade_mul` for an associative ring and an idempotent. This stage needs no quaternion modules.
2. For Pilot 1B, compile the listed dependency closure before the seven compact roots. Preserve the distinction between `ZornVectorMatrix ℝ` with its nonassociative product and the associative endomorphism ring on it. Use the latter when applying the first pilot. Preserve `Compact` as a separate real Lie carrier and use its coordinate equivalence at type boundaries.
3. Compare the scalar CE differentials with their formulas. Confirm the same domain for arbitrary weighted-trace tests and fixed-base two-cochain changes. Repeat the native declaration audit over each target, including generated and private declarations. Compare claims by type and proof dependencies even if Mathlib names have changed.

## Normalization checks

For the ordered basis, check the bracket factor −2, Killing coefficient −8, Cartan coefficient −4, tangent associator −2 K₀, ambient defect 4 K₀ and weighted trace 16. The normalized sectional quotient requires nonzero Gram determinant. The coefficient of the contact volume is 2 and the specified Chern–Simons polynomial is minus the Cartan form. Preserve the trivial coefficient action for scalar CE and the orientation reversal in the quaternion coordinate map.
