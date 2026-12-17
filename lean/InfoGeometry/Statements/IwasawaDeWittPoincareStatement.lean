/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Pure-Mathlib Contract: Global Iwasawa `KAN` Cone & DeWitt–Poincaré `ℍ³` Metric

Zero-internal-import mathematical statement for independent external auditing.
-/

namespace InfoGeometry.Statements

/-- Standalone claim on `2×2` complex positive-cone Iwasawa coordinates `(φ, χ, ζ)`:
1. `det(N(ζ)ᴴ A(φ, χ)² N(ζ)) = exp(2φ)` depends solely on the Weyl ray `φ`.
2. Pullback trace equals `2 dφ`.
3. DeWitt quadratic form splits orthogonally into `- (dφ)²` (Weyl time) plus the
   Poincaré `ℍ³` hyperbolic metric `(dχ)² + exp(2χ) * |dζ|²`. -/
noncomputable def IwasawaDeWittPoincareClaim : Prop :=
  ∀ (φ χ dφ dχ : ℝ) (ζ dζ : ℂ),
    let N : Matrix (Fin 2) (Fin 2) ℂ := !![1, ζ; 0, 1]
    let A : Matrix (Fin 2) (Fin 2) ℂ :=
      !![Complex.exp (((φ : ℂ) + (χ : ℂ)) / 2), 0;
         0, Complex.exp (((φ : ℂ) - (χ : ℂ)) / 2)]
    let V := N.conjTranspose * (A * A) * N
    let Y : Matrix (Fin 2) (Fin 2) ℂ :=
      !![(dφ : ℂ) + (dχ : ℂ), Complex.exp (χ : ℂ) * dζ;
         Complex.exp (χ : ℂ) * star dζ, (dφ : ℂ) - (dχ : ℂ)]
    V.det = Complex.exp (2 * (φ : ℂ)) ∧
    Matrix.trace Y = 2 * (dφ : ℂ) ∧
    (Matrix.trace Y) ^ 2 - Matrix.trace (Y * Y) =
      2 * ((dφ : ℂ) ^ 2 - ((dχ : ℂ) ^ 2 + Complex.exp (2 * (χ : ℂ)) * (dζ * star dζ)))

end InfoGeometry.Statements
