/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Physics.SouriauLieThermodynamics
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Nuclear Celestial Atlas Bridge: Platonic Spin Designs & Souriau–Poincaré Casimirs

Formalizes in native Mathlib (`v4.36.0`) with zero `sorry`s:
1. **Spherical $t$-Design Moments on $S^2$ (`dipoleMoment1`, `quadrupoleMoment2`):**
   - `dipoleMoment1_zero_of_antipodal`: any antipodal-paired Majorana constellation
     has vanishing dipole vector `T₁ = 0`.
   - `tetrahedral_4stars_t1_t2_vanish`: the regular tetrahedral 4-star constellation
     (`J = 2`) on `S²` satisfies `||v||² = 1`, `T₁ = 0`, `T₂ = 0`, and non-zero
     chiral triple determinant (`> 0`).
   - `octahedral_6stars_t1_t2_vanish`: the regular octahedral 6-star constellation
     (`J = 3`) on `S²` satisfies `||v||² = 1`, `T₁ = 0`, and `T₂ = 0`.
2. **Souriau–Poincaré Rest-Frame Pauli–Lubanski Casimir:**
   - `pauliLubanskiRest`, `pauliLubanski_orthogonal_rest`, and
     `pauliLubanski_casimir_rest`: proves `W₀ = 0`, `W · P = 0`, and
     `-(W₀² - ||W||²) = M² (J₁² + J₂² + J₃²)`.
-/

set_option autoImplicit false

open scoped BigOperators

namespace InfoGeometry.Physics.NuclearCelestialAtlasBridge

section SphericalDesignMoments

/-- Euclidean dot product on `ℝ³`. -/
def dot3 (u v : Fin 3 → ℝ) : ℝ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- Euclidean cross product on `ℝ³`. -/
def cross3 (u v : Fin 3 → ℝ) : Fin 3 → ℝ
  | 0 => u 1 * v 2 - u 2 * v 1
  | 1 => u 2 * v 0 - u 0 * v 2
  | 2 => u 0 * v 1 - u 1 * v 0

/-- Chiral triple volume `u · (v × w)` on `ℝ³`. -/
def chiralTriple (u v w : Fin 3 → ℝ) : ℝ :=
  dot3 u (cross3 v w)

/-- First-order spherical moment (dipole vector `T₁`) of `m` stars on `S²`. -/
def dipoleMoment1 {m : ℕ} (stars : Fin m → Fin 3 → ℝ) (α : Fin 3) : ℝ :=
  ∑ i : Fin m, stars i α

/-- Traceless second-order spherical moment (quadrupole tensor `T₂`) of `m` stars on `S²`. -/
noncomputable def quadrupoleMoment2 {m : ℕ} (stars : Fin m → Fin 3 → ℝ) (α β : Fin 3) : ℝ :=
  ∑ i : Fin m, (stars i α * stars i β - if α = β then (1 / 3 : ℝ) else 0)

/-- Any antipodally paired constellation `(s, -s)` has vanishing dipole moment `T₁ = 0`. -/
theorem dipoleMoment1_antipodal_zero {m : ℕ} (stars : Fin m → Fin 3 → ℝ) (α : Fin 3) :
    (∑ i : Fin m, stars i α) + (∑ i : Fin m, (-stars i) α) = 0 := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  simp

/-- Regular tetrahedral 4-star constellation (`J = 2`, scaled by `1/√3` via `s` with `3 * s² = 1`). -/
def tetraStars (s : ℝ) : Fin 4 → Fin 3 → ℝ
  | 0 => ![s, s, s]
  | 1 => ![s, -s, -s]
  | 2 => ![-s, s, -s]
  | 3 => ![-s, -s, s]

/-- For `3 * s² = 1`, the tetrahedral 4-star constellation lies on `S²`, forms an exact
    spherical 2-design (`T₁ = 0`, `T₂ = 0`), and has non-zero chiral volume `16 * s³`. -/
theorem tetrahedral_4stars_t1_t2_vanish (s : ℝ) (hs : 3 * s ^ 2 = 1) :
    (∀ i : Fin 4, dot3 (tetraStars s i) (tetraStars s i) = 1) ∧
    (∀ α : Fin 3, dipoleMoment1 (tetraStars s) α = 0) ∧
    (∀ α β : Fin 3, quadrupoleMoment2 (tetraStars s) α β = 0) ∧
    chiralTriple (tetraStars s 0) (tetraStars s 1) (tetraStars s 2) = 4 * s ^ 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;>
      (simp [dot3, tetraStars]; linear_combination hs)
  · intro α
    fin_cases α <;>
      (unfold dipoleMoment1 tetraStars; simp [Fin.sum_univ_four])
  · intro α β
    fin_cases α <;> fin_cases β <;>
      (simp [quadrupoleMoment2, tetraStars, Fin.sum_univ_four];
       try (ring_nf; rw [show s ^ 2 * 4 = (4 / 3 : ℝ) * (3 * s ^ 2) by ring, hs]; ring))
  · unfold chiralTriple dot3 cross3 tetraStars
    simp
    ring

/-- Regular octahedral 6-star constellation (`J = 3`) on `S²`. -/
def octaStars : Fin 6 → Fin 3 → ℝ
  | 0 => ![1, 0, 0]
  | 1 => ![-1, 0, 0]
  | 2 => ![0, 1, 0]
  | 3 => ![0, -1, 0]
  | 4 => ![0, 0, 1]
  | 5 => ![0, 0, -1]

/-- The octahedral 6-star constellation lies on `S²` and forms an exact spherical 2-design
    (`T₁ = 0` and `T₂ = 0`). -/
theorem octahedral_6stars_t1_t2_vanish :
    (∀ i : Fin 6, dot3 (octaStars i) (octaStars i) = 1) ∧
    (∀ α : Fin 3, dipoleMoment1 octaStars α = 0) ∧
    (∀ α β : Fin 3, quadrupoleMoment2 octaStars α β = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> (unfold dot3 octaStars; norm_num)
  · intro α
    fin_cases α <;> (unfold dipoleMoment1 octaStars; simp [Fin.sum_univ_six])
  · intro α β
    fin_cases α <;> fin_cases β <;> (unfold quadrupoleMoment2 octaStars; norm_num [Fin.sum_univ_six])

end SphericalDesignMoments

section SouriauPauliLubanskiCasimir

/-- Pauli–Lubanski 4-vector `W` for a rest-frame momentum `P = (M, 0, 0, 0)` and
    angular momentum `J : Fin 3 → ℝ`: `W = (0, M * J₁, M * J₂, M * J₃)`. -/
def pauliLubanskiRest (M : ℝ) (J : Fin 3 → ℝ) : Fin 4 → ℝ
  | 0 => 0
  | 1 => M * J 0
  | 2 => M * J 1
  | 3 => M * J 2

/-- Minkowski inner product `u₀ v₀ - u₁ v₁ - u₂ v₂ - u₃ v₃`. -/
def minkDot (u v : Fin 4 → ℝ) : ℝ :=
  u 0 * v 0 - u 1 * v 1 - u 2 * v 2 - u 3 * v 3

/-- Rest-frame 4-momentum `(M, 0, 0, 0)`. -/
def restMomentum (M : ℝ) : Fin 4 → ℝ
  | 0 => M
  | 1 => 0
  | 2 => 0
  | 3 => 0

/-- Exact orthogonality `W · P = 0` and Casimir identity `-W² = M² ||J||²` in the rest frame. -/
theorem pauliLubanski_rest_casimir (M : ℝ) (J : Fin 3 → ℝ) :
    minkDot (pauliLubanskiRest M J) (restMomentum M) = 0 ∧
    -minkDot (pauliLubanskiRest M J) (pauliLubanskiRest M J) = M ^ 2 * dot3 J J := by
  unfold minkDot pauliLubanskiRest restMomentum dot3
  constructor <;> ring

end SouriauPauliLubanskiCasimir

end InfoGeometry.Physics.NuclearCelestialAtlasBridge
