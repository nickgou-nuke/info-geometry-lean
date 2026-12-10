/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Ring
set_option autoImplicit false

/-!
# Compact and split Hopf quadratic identities

The scalar parameter `ε` specifies the two-coordinate quadratic form
`a² - ε*b²`. Over `ℝ`, at `ε = -1` the four-coordinate source and
three-coordinate target forms are positive sums of squares; at `ε = 1` their
signatures are `(2,2)` and `(2,1)`. The polynomial identity below holds over every
commutative ring, including characteristic two. It constructs a map of
normalized quadratic loci; no fiber or bundle classification is asserted here.
-/

namespace InfoGeometry.Projective.HopfQuadraticMap

variable {R : Type*} [CommRing R]

/-- The sum of the two parameterized two-coordinate norms. -/
def sourceNorm (ε : R) : QuadraticForm R (Fin 4 → R) :=
  QuadraticMap.proj 0 0 - ε • QuadraticMap.proj 1 1 +
    QuadraticMap.proj 2 2 - ε • QuadraticMap.proj 3 3

/-- The three-coordinate norm of the quadratic Hopf image. -/
def targetNorm (ε : R) : QuadraticForm R (Fin 3 → R) :=
  QuadraticMap.proj 0 0 + QuadraticMap.proj 1 1 - ε • QuadraticMap.proj 2 2

/-- Real-coordinate Hopf map with the compact/split sign retained explicitly. -/
def hopf (ε : R) (z : Fin 4 → R) : Fin 3 → R :=
  ![z 0 ^ 2 - ε * z 1 ^ 2 - z 2 ^ 2 + ε * z 3 ^ 2,
    2 * (z 0 * z 2 - ε * z 1 * z 3),
    2 * (z 1 * z 2 - z 0 * z 3)]

/-- Norm composition for the full quadratic map, without normalization. -/
theorem norm_hopf (ε : R) (z : Fin 4 → R) :
    targetNorm ε (hopf ε z) = sourceNorm ε z ^ 2 := by
  simp [targetNorm, sourceNorm, hopf, QuadraticMap.proj_apply]
  ring

/-- The polynomial map restricts to the actual normalized source and target. -/
def normalizedHopf (ε : R) :
    {z : Fin 4 → R // sourceNorm ε z = 1} →
      {w : Fin 3 → R // targetNorm ε w = 1} :=
  fun z => ⟨hopf ε z.val, by rw [norm_hopf, z.property, one_pow]⟩

end InfoGeometry.Projective.HopfQuadraticMap
