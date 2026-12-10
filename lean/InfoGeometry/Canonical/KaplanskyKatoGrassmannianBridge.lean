/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Abel

/-!
# Kaplansky Retraction, Kato Unitary Intertwiner, C*-Fiber Norm, and Holomorphic Freeze

This owner formalizes five geometric and operator-algebraic bridges linking oblique
idempotents (`e * e = e`) and self-adjoint star projections (`IsStarProjection P`):

1. **Star-ring Kaplansky retraction** (`kaplanskyZ`, `kaplanskyProj`):
   For `e² = e`, `z := 1 + (e - star e) * (star e - e)` satisfies `star z = z`,
   `e * z = e * star e * e = z * e`, and `(e * star e)² = (e * star e) * z`.
   Whenever `z` is a unit, `P := e * star e * z⁻¹` is the unique star projection
   sharing the principal right ideal of `e`, satisfies `P * e = e` and `e * P = P`,
   and connects to `e` via the idempotent affine segment `P + t • (e - P)`.
2. **Krein null-cone obstruction** (`not_isUnit_kaplanskyZ_of_triple_zero`):
   If `e² = e`, `e ≠ 0`, and `e * star e * e = 0`, then `kaplanskyZ e` is not a unit.
3. **Unconditional C*-algebra Kaplansky retraction & oblique fiber norm**:
   In any `[CStarAlgebra A]`, `kaplanskyZ e` is always invertible (`isUnit_kaplanskyZ_cstar`),
   yielding `cstarKaplanskyProj e`, and every oblique shear `P + u` (`u = P * u * (1 - P)`)
   of a nonzero star projection `P` satisfies `‖P + u‖ ^ 2 = 1 + ‖u‖ ^ 2`.
4. **Kato bare intertwiner and polar unitary intertwiner**:
   Algebraically, `W := P * Q + (1 - P) * (1 - Q)` satisfies `W * Q = P * W` and
   `W * star W = 1 - (P - Q)² = star W * W`. In `[CStarAlgebra A]`, when `‖P - Q‖ < 1`,
   `U := W * (1 - (P - Q)²)^(-1/2)` is unitary and satisfies `U * Q * star U = P`.
5. **Holomorphic self-adjoint freeze**:
   A complex-differentiable map into a Banach `*`-space (with conjugate-linear `star`)
   taking self-adjoint values has zero `fderiv ℂ` and is constant on each connected
   component of an open domain.
-/

namespace InfoGeometry.Canonical.KaplanskyKatoGrassmannianBridge

open NNReal

/-! ## Section 1: Pure Star-Ring Kaplansky Retraction & Krein Obstruction -/

section StarRingKaplansky

variable {R : Type*} [Ring R] [StarRing R]

/-- The self-adjoint Kaplansky denominator `z = 1 + (e - e*)(e* - e)`. -/
def kaplanskyZ (e : R) : R :=
  1 + (e - star e) * (star e - e)

/-- `kaplanskyZ e` is self-adjoint in every involutive ring. -/
theorem kaplanskyZ_isSelfAdjoint (e : R) : IsSelfAdjoint (kaplanskyZ e) := by
  rw [isSelfAdjoint_iff]
  simp only [kaplanskyZ, star_add, star_one, star_mul, star_sub, star_star]

/-- Right multiplication of an idempotent by `kaplanskyZ e` yields `e * star e * e`. -/
theorem mul_kaplanskyZ {e : R} (he : e * e = e) :
    e * kaplanskyZ e = e * star e * e := by
  have hstar : star e * star e = star e := by rw [← star_mul, he]
  simp only [kaplanskyZ]
  calc
    e * (1 + (e - star e) * (star e - e))
        = e + (e * e) * star e - (e * e) * e - e * (star e * star e) + e * star e * e := by
          noncomm_ring
    _ = e + e * star e - e - e * star e + e * star e * e := by
          rw [he, hstar, he]
    _ = e * star e * e := by abel

/-- Left multiplication of an idempotent by `kaplanskyZ e` yields `e * star e * e`. -/
theorem kaplanskyZ_mul {e : R} (he : e * e = e) :
    kaplanskyZ e * e = e * star e * e := by
  have hstar : star e * star e = star e := by rw [← star_mul, he]
  simp only [kaplanskyZ]
  calc
    (1 + (e - star e) * (star e - e)) * e
        = e + e * star e * e - e * (e * e) - (star e * star e) * e + star e * (e * e) := by
          noncomm_ring
    _ = e + e * star e * e - e - star e * e + star e * e := by
          rw [he, hstar, he]
    _ = e * star e * e := by abel

/-- Every idempotent commutes with `kaplanskyZ e`. -/
theorem commute_kaplanskyZ {e : R} (he : e * e = e) :
    Commute e (kaplanskyZ e) := by
  rw [Commute, SemiconjBy, mul_kaplanskyZ he, kaplanskyZ_mul he]

/-- The adjoint of an idempotent also commutes with `kaplanskyZ e`. -/
theorem commute_star_kaplanskyZ {e : R} (he : e * e = e) :
    Commute (star e) (kaplanskyZ e) := by
  have h := congrArg star (commute_kaplanskyZ he).eq
  have hsz : star (kaplanskyZ e) = kaplanskyZ e := (kaplanskyZ_isSelfAdjoint e).star_eq
  simp only [star_mul, hsz] at h
  exact h.symm

/-- Key square identity `(e * star e)² = (e * star e) * kaplanskyZ e`. -/
theorem mul_star_sq_eq_mul_kaplanskyZ {e : R} (he : e * e = e) :
    (e * star e) * (e * star e) = (e * star e) * kaplanskyZ e := by
  calc
    (e * star e) * (e * star e)
        = (e * star e * e) * star e := by noncomm_ring
    _ = (e * kaplanskyZ e) * star e := by rw [← mul_kaplanskyZ he]
    _ = e * (kaplanskyZ e * star e) := by rw [mul_assoc]
    _ = e * (star e * kaplanskyZ e) := by rw [(commute_star_kaplanskyZ he).eq]
    _ = (e * star e) * kaplanskyZ e := by rw [← mul_assoc]

/-- Krein null-cone obstruction: if `e` is a nonzero idempotent with `e * star e * e = 0`,
then `kaplanskyZ e` cannot be invertible. -/
theorem not_isUnit_kaplanskyZ_of_triple_zero {e : R} (he : e * e = e)
    (hne : e ≠ 0) (htriple : e * star e * e = 0) :
    ¬ IsUnit (kaplanskyZ e) := by
  rintro ⟨u, hu⟩
  have hmul : e * (u : R) = 0 := by
    rw [hu, mul_kaplanskyZ he, htriple]
  have he0 : e = 0 := by
    calc
      e = e * 1 := (mul_one e).symm
      _ = e * ((u : R) * (↑u⁻¹ : R)) := by rw [Units.mul_inv]
      _ = (e * (u : R)) * (↑u⁻¹ : R) := (mul_assoc e (u : R) (↑u⁻¹ : R)).symm
      _ = 0 := by rw [hmul, zero_mul]
  exact hne he0

/-- Unit-witness Kaplansky retraction `P = e * star e * z⁻¹`. -/
def kaplanskyProj (e : R) (z : Rˣ) : R :=
  e * star e * (↑z⁻¹ : R)

section UnitWitness

variable {e : R} {z : Rˣ}

/-- The inverse of `kaplanskyZ e` is self-adjoint. -/
theorem kaplanskyZ_inv_isSelfAdjoint (hz : (z : R) = kaplanskyZ e) :
    IsSelfAdjoint (↑z⁻¹ : R) := by
  rw [isSelfAdjoint_iff]
  have hsz : star (z : R) = (z : R) := by
    rw [hz]
    exact (kaplanskyZ_isSelfAdjoint e).star_eq
  calc
    star (↑z⁻¹ : R) = star (↑z⁻¹ : R) * ((z : R) * (↑z⁻¹ : R)) := by
          rw [Units.mul_inv, mul_one]
    _ = (star (↑z⁻¹ : R) * star (z : R)) * (↑z⁻¹ : R) := by
          rw [hsz, mul_assoc]
    _ = star ((z : R) * (↑z⁻¹ : R)) * (↑z⁻¹ : R) := by
          rw [← star_mul]
    _ = (↑z⁻¹ : R) := by
          rw [Units.mul_inv, star_one, one_mul]

/-- An idempotent commutes with `(kaplanskyZ e)⁻¹`. -/
theorem commute_kaplanskyZ_inv (he : e * e = e) (hz : (z : R) = kaplanskyZ e) :
    Commute e (↑z⁻¹ : R) := by
  have hc : Commute e (z : R) := hz ▸ commute_kaplanskyZ he
  exact hc.units_inv_right

/-- The adjoint `star e` commutes with `(kaplanskyZ e)⁻¹`. -/
theorem commute_star_kaplanskyZ_inv (he : e * e = e) (hz : (z : R) = kaplanskyZ e) :
    Commute (star e) (↑z⁻¹ : R) := by
  have hc : Commute (star e) (z : R) := hz ▸ commute_star_kaplanskyZ he
  exact hc.units_inv_right

/-- `kaplanskyProj e z` is a self-adjoint idempotent (`IsStarProjection`). -/
theorem kaplanskyProj_isStarProjection (he : e * e = e) (hz : (z : R) = kaplanskyZ e) :
    IsStarProjection (kaplanskyProj e z) := by
  have hcommNumInv : Commute (e * star e) (↑z⁻¹ : R) :=
    (commute_kaplanskyZ_inv he hz).mul_left (commute_star_kaplanskyZ_inv he hz)
  refine ⟨?_, ?_⟩
  · show kaplanskyProj e z * kaplanskyProj e z = kaplanskyProj e z
    calc
      (e * star e * (↑z⁻¹ : R)) * (e * star e * (↑z⁻¹ : R))
          = (e * star e) * ((↑z⁻¹ : R) * (e * star e)) * (↑z⁻¹ : R) := by
            noncomm_ring
      _ = ((e * star e) * (e * star e)) * (↑z⁻¹ : R) * (↑z⁻¹ : R) := by
            rw [← hcommNumInv.eq]; noncomm_ring
      _ = ((e * star e) * (z : R)) * (↑z⁻¹ : R) * (↑z⁻¹ : R) := by
            rw [hz, mul_star_sq_eq_mul_kaplanskyZ he]
      _ = (e * star e) * ((z : R) * (↑z⁻¹ : R)) * (↑z⁻¹ : R) := by
            noncomm_ring
      _ = e * star e * (↑z⁻¹ : R) := by
            rw [Units.mul_inv, mul_one]
  · show IsSelfAdjoint (kaplanskyProj e z)
    rw [isSelfAdjoint_iff]
    calc
      star (e * star e * (↑z⁻¹ : R))
          = star (↑z⁻¹ : R) * (star (star e) * star e) := by
            simp only [star_mul, mul_assoc]
      _ = (↑z⁻¹ : R) * (e * star e) := by
            rw [(kaplanskyZ_inv_isSelfAdjoint hz).star_eq, star_star]
      _ = e * star e * (↑z⁻¹ : R) := hcommNumInv.eq.symm

/-- Left absorption onto the oblique idempotent: `P * e = e`. -/
theorem kaplanskyProj_mul_self (he : e * e = e) (hz : (z : R) = kaplanskyZ e) :
    kaplanskyProj e z * e = e := by
  calc
    (e * star e * (↑z⁻¹ : R)) * e
        = (e * star e) * ((↑z⁻¹ : R) * e) := by rw [mul_assoc]
    _ = (e * star e * e) * (↑z⁻¹ : R) := by
        rw [← (commute_kaplanskyZ_inv he hz).eq]; noncomm_ring
    _ = (e * (z : R)) * (↑z⁻¹ : R) := by
        rw [hz, mul_kaplanskyZ he]
    _ = e * ((z : R) * (↑z⁻¹ : R)) := by rw [mul_assoc]
    _ = e := by rw [Units.mul_inv, mul_one]

/-- Right absorption: `e * P = P`. -/
theorem self_mul_kaplanskyProj (he : e * e = e) :
    e * kaplanskyProj e z = kaplanskyProj e z := by
  calc
    e * (e * star e * (↑z⁻¹ : R))
        = (e * e) * star e * (↑z⁻¹ : R) := by noncomm_ring
    _ = e * star e * (↑z⁻¹ : R) := by rw [he]

/-- Noncommutative commutator asymmetry: `P * e - e * P = e - P`. -/
theorem kaplanskyProj_commutator (he : e * e = e) (hz : (z : R) = kaplanskyZ e) :
    kaplanskyProj e z * e - e * kaplanskyProj e z = e - kaplanskyProj e z := by
  rw [kaplanskyProj_mul_self he hz, self_mul_kaplanskyProj he]

/-- `kaplanskyProj e z` generates the exact same right multiplication range as `e`. -/
theorem kaplanskyProj_range_eq (he : e * e = e) (hz : (z : R) = kaplanskyZ e) :
    Set.range (fun x : R => kaplanskyProj e z * x) = Set.range (fun x : R => e * x) := by
  apply Set.ext
  intro y
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨kaplanskyProj e z * x, ?_⟩
    calc
      e * (kaplanskyProj e z * x) = (e * kaplanskyProj e z) * x := (mul_assoc _ _ _).symm
      _ = kaplanskyProj e z * x := by rw [self_mul_kaplanskyProj he]
  · rintro ⟨x, rfl⟩
    refine ⟨e * x, ?_⟩
    calc
      kaplanskyProj e z * (e * x) = (kaplanskyProj e z * e) * x := (mul_assoc _ _ _).symm
      _ = e * x := by rw [kaplanskyProj_mul_self he hz]

/-- Uniqueness of the Kaplansky orthogonal projection: any star projection `P'`
with the same right multiplication range as `e` equals `kaplanskyProj e z`. -/
theorem kaplanskyProj_unique (he : e * e = e) (hz : (z : R) = kaplanskyZ e)
    {P' : R} (hP' : IsStarProjection P')
    (hrange : Set.range (fun x : R => P' * x) = Set.range (fun x : R => e * x)) :
    P' = kaplanskyProj e z := by
  have hP := kaplanskyProj_isStarProjection he hz
  have hsame : Set.range (fun x : R => P' * x) =
      Set.range (fun x : R => kaplanskyProj e z * x) :=
    hrange.trans (kaplanskyProj_range_eq he hz).symm
  obtain ⟨a, ha⟩ : P' ∈ Set.range (fun x : R => kaplanskyProj e z * x) := by
    rw [← hsame]
    exact ⟨1, mul_one P'⟩
  obtain ⟨b, hb⟩ : kaplanskyProj e z ∈ Set.range (fun x : R => P' * x) := by
    rw [hsame]
    exact ⟨1, mul_one _⟩
  dsimp at ha hb
  have hPP' : kaplanskyProj e z * P' = P' := by
    calc
      kaplanskyProj e z * P' = kaplanskyProj e z * (kaplanskyProj e z * a) := by rw [← ha]
      _ = (kaplanskyProj e z * kaplanskyProj e z) * a := (mul_assoc _ _ _).symm
      _ = kaplanskyProj e z * a := by rw [hP.isIdempotentElem.eq]
      _ = P' := ha
  have hP'P : P' * kaplanskyProj e z = kaplanskyProj e z := by
    calc
      P' * kaplanskyProj e z = P' * (P' * b) := by rw [← hb]
      _ = (P' * P') * b := (mul_assoc _ _ _).symm
      _ = P' * b := by rw [hP'.isIdempotentElem.eq]
      _ = kaplanskyProj e z := hb
  calc
    P' = star P' := hP'.isSelfAdjoint.star_eq.symm
    _ = star (kaplanskyProj e z * P') := by rw [hPP']
    _ = star P' * star (kaplanskyProj e z) := star_mul _ _
    _ = P' * kaplanskyProj e z := by rw [hP'.isSelfAdjoint.star_eq, hP.isSelfAdjoint.star_eq]
    _ = kaplanskyProj e z := hP'P

/-- Affine homotopy equivalence: the straight-line path `P + t • (e - P)` stays in
the idempotent locus for every central scalar `t` (`[SMulCommClass S R R]` and
`[IsScalarTower S R R]`). -/
theorem kaplansky_affine_homotopy {S : Type*} [Semiring S] [Module S R]
    [SMulCommClass S R R] [IsScalarTower S R R]
    (he : e * e = e) (hz : (z : R) = kaplanskyZ e) (t : S) :
    let P := kaplanskyProj e z
    (P + t • (e - P)) * (P + t • (e - P)) = P + t • (e - P) := by
  intro P
  have hPidem : P * P = P := (kaplanskyProj_isStarProjection he hz).isIdempotentElem.eq
  have hPe : P * e = e := kaplanskyProj_mul_self he hz
  have heP : e * P = P := self_mul_kaplanskyProj he
  have h1 : P * (e - P) = e - P := by rw [mul_sub, hPe, hPidem]
  have h2 : (e - P) * P = 0 := by rw [sub_mul, heP, hPidem, sub_self]
  have h3 : (e - P) * (e - P) = 0 := by
    calc
      (e - P) * (e - P) = e * e - e * P - P * e + P * P := by noncomm_ring
      _ = e - P - e + P := by rw [he, heP, hPe, hPidem]
      _ = 0 := by abel
  calc
    (P + t • (e - P)) * (P + t • (e - P))
        = P * (P + t • (e - P)) + (t • (e - P)) * (P + t • (e - P)) := add_mul _ _ _
    _ = P * P + t • (P * (e - P)) + (t • ((e - P) * P) + (t * t) • ((e - P) * (e - P))) := by
          simp only [mul_add, mul_smul_comm, smul_mul_assoc, smul_smul]
    _ = P + t • (e - P) := by
          rw [hPidem, h1, h2, h3]
          simp

end UnitWitness

/-- Algebraic factorization on an oblique fiber `e = P + u` with `P* = P² = P`
and `u ∈ P R (1 - P)`: `(P + u)(P + u)* = P + u u*`. -/
theorem oblique_fiber_mul_star {P u : R} (hP : IsStarProjection P)
    (hu : u = P * u * (1 - P)) :
    (P + u) * star (P + u) = P + u * star u := by
  have hPid : P * P = P := hP.isIdempotentElem.eq
  have hPs : star P = P := hP.isSelfAdjoint.star_eq
  have hPu : P * u = u := by
    calc
      P * u = P * (P * u * (1 - P)) := congrArg (fun y => P * y) hu
      _ = (P * P) * u * (1 - P) := by noncomm_ring
      _ = P * u * (1 - P) := by rw [hPid]
      _ = u := hu.symm
  have hsuP : star u * P = star u := by
    have h := congrArg star hPu
    simpa only [star_mul, hPs] using h
  have huP : u * P = 0 := by
    have hqp : (1 - P) * P = 0 := by noncomm_ring [hPid]
    calc
      u * P = (P * u * (1 - P)) * P := congrArg (fun y => y * P) hu
      _ = P * u * ((1 - P) * P) := by noncomm_ring
      _ = 0 := by rw [hqp, mul_zero]
  have hPsu : P * star u = 0 := by
    have h := congrArg star huP
    simpa only [star_mul, hPs, star_zero] using h
  calc
    (P + u) * star (P + u) = (P + u) * (P + star u) := by rw [star_add, hPs]
    _ = P * P + P * star u + u * P + u * star u := by noncomm_ring
    _ = P + u * star u := by rw [hPid, hPsu, huP, add_zero, add_zero]

end StarRingKaplansky

/-! ## Section 2: Unconditional C*-Algebra Kaplansky Retraction & Oblique Fiber Norm -/

section CStarKaplanskyAndFiber

variable {A : Type*} [CStarAlgebra A]

/-- In any unital C*-algebra, `kaplanskyZ e = 1 + (e* - e)*(e* - e)` is unconditionally
invertible because `(e* - e)*(e* - e) ≥ 0` and `1` is strictly positive. -/
theorem isUnit_kaplanskyZ_cstar (e : A) : IsUnit (kaplanskyZ e) := by
  by_cases hnt : Nontrivial A
  · let _ := hnt
    let _ := CStarAlgebra.spectralOrder A
    let _ := CStarAlgebra.spectralOrderedRing A
    have hone : IsStrictlyPositive (1 : A) := by
      rw [StarOrderedRing.isStrictlyPositive_iff_spectrum_pos (R := ℝ) (1 : A)
        (by simp [isSelfAdjoint_iff])]
      intro x hx
      have hx1 : x = 1 := by
        by_contra hne
        apply spectrum.mem_iff.mp hx
        have hnz : (x - 1 : ℝ) ≠ 0 := sub_ne_zero.mpr hne
        rw [← map_one (algebraMap ℝ A), ← map_sub]
        exact (Ne.isUnit hnz).map (algebraMap ℝ A)
      linarith
    have hsq : 0 ≤ star (star e - e) * (star e - e) := star_mul_self_nonneg _
    have hz_eq : kaplanskyZ e = 1 + star (star e - e) * (star e - e) := by
      simp only [kaplanskyZ, star_sub, star_star]
    rw [hz_eq]
    exact CStarAlgebra.isUnit_of_le (1 : A) (le_add_of_nonneg_right hsq) hone
  · rw [not_nontrivial_iff_subsingleton] at hnt
    exact isUnit_of_subsingleton _

/-- Canonical Kaplansky orthogonal projection on any unital C*-algebra. -/
noncomputable def cstarKaplanskyProj (e : A) : A :=
  kaplanskyProj e (isUnit_kaplanskyZ_cstar e).unit

theorem cstarKaplanskyProj_isStarProjection {e : A} (he : e * e = e) :
    IsStarProjection (cstarKaplanskyProj e) :=
  kaplanskyProj_isStarProjection he (isUnit_kaplanskyZ_cstar e).unit_spec

theorem cstarKaplanskyProj_mul_self {e : A} (he : e * e = e) :
    cstarKaplanskyProj e * e = e :=
  kaplanskyProj_mul_self he (isUnit_kaplanskyZ_cstar e).unit_spec

theorem self_mul_cstarKaplanskyProj {e : A} (he : e * e = e) :
    e * cstarKaplanskyProj e = cstarKaplanskyProj e :=
  self_mul_kaplanskyProj he

theorem cstarKaplanskyProj_unique {e P' : A} (he : e * e = e)
    (hP' : IsStarProjection P')
    (hrange : Set.range (fun x : A => P' * x) = Set.range (fun x : A => e * x)) :
    P' = cstarKaplanskyProj e :=
  kaplanskyProj_unique he (isUnit_kaplanskyZ_cstar e).unit_spec hP' hrange

/-- Corner spectrum shift: if `a` sits inside the corner `P A P` (`P a = a = a P`)
for an idempotent `P`, then any nonzero `r ∈ spectrum ℝ a` shifts to
`1 + r ∈ spectrum ℝ (P + a)`. -/
theorem one_add_mem_spectrum_of_corner {P a : A} (hP : P * P = P)
    (hPa : P * a = a) (haP : a * P = a) {r : ℝ} (hr : r ≠ 0)
    (hm : r ∈ spectrum ℝ a) :
    1 + r ∈ spectrum ℝ (P + a) := by
  intro hu
  apply hm
  rcases hu with ⟨u, hu⟩
  have hu_eq : (u : A) = algebraMap ℝ A (1 + r) - (P + a) := hu
  have hcommP : P * (u : A) = (u : A) * P := by
    rw [hu_eq, mul_sub, sub_mul, mul_add, add_mul, hP, hPa, haP,
      Algebra.commutes (1 + r) P]
  have hcommInv : P * (↑u⁻¹ : A) = (↑u⁻¹ : A) * P :=
    (Commute.units_inv_right hcommP).eq
  let c : A := P * (↑u⁻¹ : A) + algebraMap ℝ A r⁻¹ * (1 - P)
  have hcorner : P * (algebraMap ℝ A r - a) = P * (u : A) := by
    calc
      P * (algebraMap ℝ A r - a)
          = P * algebraMap ℝ A r - P * a := by noncomm_ring
      _ = P * algebraMap ℝ A (1 + r) - (P * P + P * a) := by
          rw [map_add, map_one, mul_add, mul_one, hP]
          noncomm_ring
      _ = P * (algebraMap ℝ A (1 + r) - (P + a)) := by noncomm_ring
      _ = P * (u : A) := by rw [← hu_eq]
  have hcornerR : (algebraMap ℝ A r - a) * P = (u : A) * P := by
    calc
      (algebraMap ℝ A r - a) * P
          = algebraMap ℝ A r * P - a * P := by noncomm_ring
      _ = algebraMap ℝ A (1 + r) * P - (P * P + a * P) := by
          rw [map_add, map_one, add_mul, one_mul, hP]
          noncomm_ring
      _ = (algebraMap ℝ A (1 + r) - (P + a)) * P := by noncomm_ring
      _ = (u : A) * P := by rw [← hu_eq]
  have hcomp : (1 - P) * P = 0 := by noncomm_ring [hP]
  have hcompR : P * (1 - P) = 0 := by noncomm_ring [hP]
  have hcompSq : (1 - P) * (1 - P) = 1 - P := by noncomm_ring [hP]
  have ha_comp : a * (1 - P) = 0 := by
    calc
      a * (1 - P) = (a * P) * (1 - P) := by rw [haP]
      _ = a * (P * (1 - P)) := by rw [mul_assoc]
      _ = 0 := by rw [hcompR, mul_zero]
  have comp_ha : (1 - P) * a = 0 := by
    calc
      (1 - P) * a = (1 - P) * (P * a) := by rw [hPa]
      _ = ((1 - P) * P) * a := (mul_assoc _ _ _).symm
      _ = 0 := by rw [hcomp, zero_mul]
  have hleft : c * (algebraMap ℝ A r - a) = 1 := by
    have h1 : (P * (↑u⁻¹ : A)) * (algebraMap ℝ A r - a) = P := by
      calc
        P * (↑u⁻¹ : A) * (algebraMap ℝ A r - a)
            = (↑u⁻¹ : A) * (P * (algebraMap ℝ A r - a)) := by
              rw [hcommInv, mul_assoc]
        _ = (↑u⁻¹ : A) * (P * (u : A)) := by rw [hcorner]
        _ = (↑u⁻¹ : A) * ((u : A) * P) := by rw [hcommP]
        _ = ((↑u⁻¹ : A) * (u : A)) * P := (mul_assoc _ _ _).symm
        _ = P := by rw [Units.inv_mul, one_mul]
    have h2 : (algebraMap ℝ A r⁻¹ * (1 - P)) * (algebraMap ℝ A r - a) = 1 - P := by
      calc
        algebraMap ℝ A r⁻¹ * (1 - P) * (algebraMap ℝ A r - a)
            = algebraMap ℝ A r⁻¹ * ((1 - P) * algebraMap ℝ A r - (1 - P) * a) := by
              noncomm_ring
        _ = (algebraMap ℝ A r⁻¹ * algebraMap ℝ A r) * (1 - P) := by
              rw [comp_ha, sub_zero, ← Algebra.commutes r (1 - P), mul_assoc]
        _ = algebraMap ℝ A (r⁻¹ * r) * (1 - P) := by rw [map_mul]
        _ = 1 - P := by rw [inv_mul_cancel₀ hr, map_one, one_mul]
    change (P * (↑u⁻¹ : A) + algebraMap ℝ A r⁻¹ * (1 - P)) * (algebraMap ℝ A r - a) = 1
    rw [add_mul, h1, h2, add_sub_cancel]
  have hright : (algebraMap ℝ A r - a) * c = 1 := by
    have h1 : (algebraMap ℝ A r - a) * (P * (↑u⁻¹ : A)) = P := by
      calc
        (algebraMap ℝ A r - a) * (P * (↑u⁻¹ : A))
            = ((algebraMap ℝ A r - a) * P) * (↑u⁻¹ : A) := (mul_assoc _ _ _).symm
        _ = ((u : A) * P) * (↑u⁻¹ : A) := by rw [hcornerR]
        _ = (u : A) * (P * (↑u⁻¹ : A)) := mul_assoc _ _ _
        _ = (u : A) * ((↑u⁻¹ : A) * P) := by rw [hcommInv]
        _ = ((u : A) * (↑u⁻¹ : A)) * P := (mul_assoc _ _ _).symm
        _ = P := by rw [Units.mul_inv, one_mul]
    have h2 : (algebraMap ℝ A r - a) * (algebraMap ℝ A r⁻¹ * (1 - P)) = 1 - P := by
      calc
        (algebraMap ℝ A r - a) * (algebraMap ℝ A r⁻¹ * (1 - P))
            = algebraMap ℝ A r * (algebraMap ℝ A r⁻¹ * (1 - P)) -
                a * (algebraMap ℝ A r⁻¹ * (1 - P)) := by rw [sub_mul]
        _ = (algebraMap ℝ A r * algebraMap ℝ A r⁻¹) * (1 - P) -
                (a * (1 - P)) * algebraMap ℝ A r⁻¹ := by
              rw [mul_assoc (algebraMap ℝ A r),
                Algebra.commutes r⁻¹ (1 - P), ← mul_assoc a (1 - P)]
        _ = 1 - P := by
              rw [ha_comp, zero_mul, sub_zero, ← map_mul, mul_inv_cancel₀ hr, map_one, one_mul]
    change (algebraMap ℝ A r - a) * (P * (↑u⁻¹ : A) + algebraMap ℝ A r⁻¹ * (1 - P)) = 1
    rw [mul_add, h1, h2, add_sub_cancel]
  exact ⟨⟨algebraMap ℝ A r - a, c, hright, hleft⟩, rfl⟩

/-- Exact C*-norm identity on the oblique affine fiber: for any nonzero orthogonal
projection `P` (`IsStarProjection P`, `P ≠ 0`) and shear `u = P * u * (1 - P)`,
`‖P + u‖ ^ 2 = 1 + ‖u‖ ^ 2`. -/
theorem norm_sq_oblique_fiber {P u : A} (hP : IsStarProjection P)
    (hP0 : P ≠ 0) (hu : u = P * u * (1 - P)) :
    ‖P + u‖ ^ 2 = 1 + ‖u‖ ^ 2 := by
  have hnorm_P : ‖P‖ = 1 := by
    have hmul : ‖P‖ * ‖P‖ = ‖P‖ := by
      calc
        ‖P‖ * ‖P‖ = ‖star P * P‖ := (CStarRing.norm_star_mul_self (x := P)).symm
        _ = ‖P * P‖ := by rw [hP.isSelfAdjoint.star_eq]
        _ = ‖P‖ := by rw [hP.isIdempotentElem.eq]
    rcases eq_or_ne ‖P‖ 0 with h0 | hne
    · exact False.elim (hP0 (norm_eq_zero.mp h0))
    · exact mul_right_cancel₀ hne (by simpa [one_mul] using hmul)
  have hsq : ‖P + u‖ ^ 2 = ‖P + u * star u‖ := by
    rw [pow_two, ← CStarRing.norm_self_mul_star, oblique_fiber_mul_star hP hu]
  rw [hsq]
  by_cases hu0 : u = 0
  · subst hu0
    simp [hnorm_P]
  · let _ : Nontrivial A := ⟨⟨P, 0, hP0⟩⟩
    let _ := CStarAlgebra.spectralOrder A
    let _ := CStarAlgebra.spectralOrderedRing A
    set a : A := u * star u
    have ha_nonneg : 0 ≤ a := mul_star_self_nonneg u
    have hna : ‖a‖ = ‖u‖ ^ 2 := by
      rw [pow_two]
      exact CStarRing.norm_self_mul_star
    have hna_pos : 0 < ‖a‖ := by
      rw [hna]
      exact pow_pos (norm_pos_iff.mpr hu0) 2
    have hmem_a : ‖a‖ ∈ spectrum ℝ a :=
      CStarAlgebra.norm_mem_spectrum_of_nonneg a ha_nonneg
    have hPu : P * u = u := by
      calc
        P * u = P * (P * u * (1 - P)) := congrArg (fun y => P * y) hu
        _ = (P * P) * u * (1 - P) := by noncomm_ring
        _ = P * u * (1 - P) := by rw [hP.isIdempotentElem.eq]
        _ = u := hu.symm
    have hsuP : star u * P = star u := by
      have h := congrArg star hPu
      simpa only [star_mul, hP.isSelfAdjoint.star_eq] using h
    have hPa : P * a = a := by
      calc
        P * (u * star u) = (P * u) * star u := (mul_assoc _ _ _).symm
        _ = u * star u := by rw [hPu]
    have haP : a * P = a := by
      calc
        (u * star u) * P = u * (star u * P) := mul_assoc _ _ _
        _ = u * star u := by rw [hsuP]
    have hmem_sum : 1 + ‖a‖ ∈ spectrum ℝ (P + a) :=
      one_add_mem_spectrum_of_corner hP.isIdempotentElem.eq hPa haP hna_pos.ne' hmem_a
    have hlower : 1 + ‖a‖ ≤ ‖P + a‖ := by
      have hle := spectrum.norm_le_norm_of_mem hmem_sum
      have hnonneg : 0 ≤ 1 + ‖a‖ := by positivity
      simpa [Real.norm_of_nonneg hnonneg] using hle
    have hupper : ‖P + a‖ ≤ 1 + ‖a‖ := by
      calc
        ‖P + a‖ ≤ ‖P‖ + ‖a‖ := norm_add_le P a
        _ = 1 + ‖a‖ := by rw [hnorm_P]
    rw [le_antisymm hupper hlower, hna]

end CStarKaplanskyAndFiber

/-! ## Section 3: Kato Bare Intertwiner & Polar Unitary (`‖P - Q‖ < 1`) -/

section KatoAlgebraic

variable {R : Type*} [Ring R]

/-- Kato's bare intertwiner `W(P, Q) = P Q + (1 - P)(1 - Q)`. -/
def katoW (P Q : R) : R :=
  P * Q + (1 - P) * (1 - Q)

theorem katoW_mul_right {P Q : R} (hQ : Q * Q = Q) :
    katoW P Q * Q = P * Q := by
  have hcomp : (1 - Q) * Q = 0 := by noncomm_ring [hQ]
  unfold katoW
  calc
    (P * Q + (1 - P) * (1 - Q)) * Q
        = P * (Q * Q) + (1 - P) * ((1 - Q) * Q) := by noncomm_ring
    _ = P * Q := by rw [hQ, hcomp, mul_zero, add_zero]

theorem mul_katoW_left {P Q : R} (hP : P * P = P) :
    P * katoW P Q = P * Q := by
  have hcomp : P * (1 - P) = 0 := by noncomm_ring [hP]
  unfold katoW
  calc
    P * (P * Q + (1 - P) * (1 - Q))
        = (P * P) * Q + (P * (1 - P)) * (1 - Q) := by noncomm_ring
    _ = P * Q := by rw [hP, hcomp, zero_mul, add_zero]

/-- Exact intertwining law `P * W(P, Q) = W(P, Q) * Q` for any two idempotents. -/
theorem katoW_intertwines {P Q : R} (hP : P * P = P) (hQ : Q * Q = Q) :
    P * katoW P Q = katoW P Q * Q := by
  rw [mul_katoW_left hP, katoW_mul_right hQ]

theorem katoW_mul_swap {P Q : R} (hP : P * P = P) (hQ : Q * Q = Q) :
    katoW P Q * katoW Q P = 1 - (P - Q) * (P - Q) := by
  unfold katoW
  calc
    (P * Q + (1 - P) * (1 - Q)) * (Q * P + (1 - Q) * (1 - P))
        = (P * Q) * (Q * P) + (P * Q) * ((1 - Q) * (1 - P)) +
            ((1 - P) * (1 - Q)) * (Q * P) + ((1 - P) * (1 - Q)) * ((1 - Q) * (1 - P)) := by
          noncomm_ring
    _ = P * (Q * Q) * P + P * (Q * (1 - Q)) * (1 - P) +
            (1 - P) * ((1 - Q) * Q) * P + (1 - P) * ((1 - Q) * (1 - Q)) * (1 - P) := by
          simp only [mul_assoc]
    _ = P * Q * P + 0 + 0 + (1 - P) * (1 - Q) * (1 - P) := by
          have h1 : Q * (1 - Q) = 0 := by noncomm_ring [hQ]
          have h2 : (1 - Q) * Q = 0 := by noncomm_ring [hQ]
          have h3 : (1 - Q) * (1 - Q) = 1 - Q := by noncomm_ring [hQ]
          rw [hQ, h1, h2, h3, mul_zero, zero_mul, mul_zero, zero_mul]
    _ = 1 - (P - Q) * (P - Q) := by noncomm_ring [hP, hQ]

theorem katoW_swap_mul {P Q : R} (hP : P * P = P) (hQ : Q * Q = Q) :
    katoW Q P * katoW P Q = 1 - (P - Q) * (P - Q) := by
  rw [katoW_mul_swap hQ hP]
  have hsq : (Q - P) * (Q - P) = (P - Q) * (P - Q) := by noncomm_ring
  rw [hsq]

theorem commute_diff_sq_left {P Q : R} (hP : P * P = P) (hQ : Q * Q = Q) :
    Commute P ((P - Q) * (P - Q)) := by
  rw [Commute, SemiconjBy]
  have hL : P * ((P - Q) * (P - Q)) = P - P * Q * P := by
    calc
      P * ((P - Q) * (P - Q))
          = P * P - (P * P) * Q - P * Q * P + P * (Q * Q) := by
            noncomm_ring
            simp only [← mul_assoc, hP]
            abel
      _ = P - P * Q * P := by rw [hP, hQ]; abel
  have hR : ((P - Q) * (P - Q)) * P = P - P * Q * P := by
    calc
      ((P - Q) * (P - Q)) * P
          = (P * P) * P - P * Q * P - Q * (P * P) + Q * Q * P := by noncomm_ring
      _ = P - P * Q * P := by rw [hP, hP, hQ]; abel
  rw [hL, hR]

theorem commute_diff_sq_right {P Q : R} (hP : P * P = P) (hQ : Q * Q = Q) :
    Commute Q ((P - Q) * (P - Q)) := by
  have h := commute_diff_sq_left hQ hP
  have hsq : (Q - P) * (Q - P) = (P - Q) * (P - Q) := by noncomm_ring
  simpa only [hsq] using h

theorem commute_katoW_diff_sq {P Q : R} (hP : P * P = P) (hQ : Q * Q = Q) :
    Commute (katoW P Q) ((P - Q) * (P - Q)) := by
  unfold katoW
  have h1 := commute_diff_sq_left hP hQ
  have h2 := commute_diff_sq_right hP hQ
  exact (h1.mul_left h2).add_left (((Commute.one_left _).sub_left h1).mul_left ((Commute.one_left _).sub_left h2))

variable [StarRing R]

theorem katoW_star {P Q : R} (hPs : star P = P) (hQs : star Q = Q) :
    star (katoW P Q) = katoW Q P := by
  unfold katoW
  simp only [star_add, star_mul, star_sub, star_one, hPs, hQs]

theorem katoW_star_mul_self {P Q : R} (hP : IsStarProjection P)
    (hQ : IsStarProjection Q) :
    star (katoW P Q) * katoW P Q = 1 - (P - Q) * (P - Q) := by
  rw [katoW_star hP.isSelfAdjoint.star_eq hQ.isSelfAdjoint.star_eq]
  exact katoW_swap_mul hP.isIdempotentElem.eq hQ.isIdempotentElem.eq

theorem katoW_mul_star_self {P Q : R} (hP : IsStarProjection P)
    (hQ : IsStarProjection Q) :
    katoW P Q * star (katoW P Q) = 1 - (P - Q) * (P - Q) := by
  rw [katoW_star hP.isSelfAdjoint.star_eq hQ.isSelfAdjoint.star_eq]
  exact katoW_mul_swap hP.isIdempotentElem.eq hQ.isIdempotentElem.eq

end KatoAlgebraic

section KatoAnalytic

variable {A : Type*} [CStarAlgebra A]

/-- When `P` and `Q` are star projections with `‖P - Q‖ < 1`, the denominator
`1 - (P - Q)²` is strictly positive (hence invertible with positive square roots). -/
theorem isStrictlyPositive_one_sub_diff_sq [PartialOrder A] [StarOrderedRing A]
    {P Q : A} (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hdist : ‖P - Q‖ < 1) :
    IsStrictlyPositive (1 - (P - Q) * (P - Q)) := by
  have hDsa : IsSelfAdjoint (P - Q) := hP.isSelfAdjoint.sub hQ.isSelfAdjoint
  set D : A := (P - Q) * (P - Q)
  have hD_star : D = star (P - Q) * (P - Q) := by
    rw [hDsa.star_eq]
  have hD_nonneg : 0 ≤ D := by
    rw [hD_star]
    exact star_mul_self_nonneg _
  have hD_norm : ‖D‖ = ‖P - Q‖ ^ 2 := by
    rw [hD_star, CStarRing.norm_star_mul_self, pow_two]
  have hD_norm_lt : ‖D‖ < 1 := by
    rw [hD_norm]
    nlinarith [norm_nonneg (P - Q)]
  have hD_le : D ≤ algebraMap ℝ A ‖D‖ :=
    (CStarAlgebra.norm_le_iff_le_algebraMap D (norm_nonneg D) hD_nonneg).mp le_rfl
  have hgap_le : algebraMap ℝ A (1 - ‖D‖) ≤ 1 - D := by
    rw [map_sub, map_one]
    exact sub_le_sub_left hD_le 1
  have hgap_pos : IsStrictlyPositive (algebraMap ℝ A (1 - ‖D‖)) := by
    rw [StarOrderedRing.isStrictlyPositive_iff_spectrum_pos (R := ℝ) (algebraMap ℝ A (1 - ‖D‖))
      (by simp [isSelfAdjoint_iff, Algebra.algebraMap_eq_smul_one])]
    intro x hx
    have hx_eq : x = 1 - ‖D‖ := by
      by_contra hne
      apply spectrum.mem_iff.mp hx
      have hnz : (x - (1 - ‖D‖) : ℝ) ≠ 0 := sub_ne_zero.mpr hne
      rw [← map_sub]
      exact (Ne.isUnit hnz).map (algebraMap ℝ A)
    linarith
  exact IsStrictlyPositive.of_le hgap_pos hgap_le

/-- Kato's polar-normalized unitary intertwiner `U = W(P, Q) * (1 - (P - Q)²)^(-1/2)`. -/
noncomputable def katoUnitary [PartialOrder A] [StarOrderedRing A] (P Q : A) : A :=
  katoW P Q * (1 - (P - Q) * (P - Q)) ^ (-(1 / 2) : ℝ)

private theorem katoRpow_commutes [PartialOrder A] [StarOrderedRing A]
    {P Q x : A} (hx : Commute x ((P - Q) * (P - Q))) :
    Commute x ((1 - (P - Q) * (P - Q)) ^ (-(1 / 2) : ℝ)) := by
  rw [CFC.rpow_def]
  exact (Commute.cfc_nnreal ((Commute.one_right x).sub_right hx).symm
    (fun r : ℝ≥0 => r ^ (-(1 / 2) : ℝ))).symm

theorem katoUnitary_mem_unitary [PartialOrder A] [StarOrderedRing A]
    {P Q : A} (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hdist : ‖P - Q‖ < 1) :
    katoUnitary P Q ∈ unitary A := by
  set D : A := 1 - (P - Q) * (P - Q)
  set H : A := D ^ (-(1 / 2) : ℝ)
  have hDpos : IsStrictlyPositive D := isStrictlyPositive_one_sub_diff_sq hP hQ hdist
  have hH_sa : star H = H := (IsSelfAdjoint.of_nonneg (CFC.rpow_nonneg)).star_eq
  have hcomm_W : Commute (katoW P Q) H :=
    katoRpow_commutes (commute_katoW_diff_sq hP.isIdempotentElem.eq hQ.isIdempotentElem.eq)
  have hcomm_W_star : Commute (star (katoW P Q)) H := by
    have h := congrArg star hcomm_W.eq
    simp only [star_mul, hH_sa] at h
    exact h.symm
  have hH_conj : H * D * H = 1 := CFC.conjugate_rpow_neg_one_half D hDpos
  rw [Unitary.mem_iff]
  constructor
  · calc
      star (katoUnitary P Q) * katoUnitary P Q
          = (star H * star (katoW P Q)) * (katoW P Q * H) := by
            simp only [katoUnitary, star_mul]
            rfl
      _ = H * (star (katoW P Q) * katoW P Q) * H := by
            rw [hH_sa]; noncomm_ring
      _ = H * D * H := by rw [katoW_star_mul_self hP hQ]
      _ = 1 := hH_conj
  · calc
      katoUnitary P Q * star (katoUnitary P Q)
          = (katoW P Q * H) * (star H * star (katoW P Q)) := by
            simp only [katoUnitary, star_mul]
            rfl
      _ = (katoW P Q * H) * (H * star (katoW P Q)) := by rw [hH_sa]
      _ = (H * katoW P Q) * (star (katoW P Q) * H) := by
            rw [hcomm_W.eq, hcomm_W_star.eq]
      _ = H * (katoW P Q * star (katoW P Q)) * H := by noncomm_ring
      _ = H * D * H := by rw [katoW_mul_star_self hP hQ]
      _ = 1 := hH_conj

theorem katoUnitary_conj_eq [PartialOrder A] [StarOrderedRing A]
    {P Q : A} (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hdist : ‖P - Q‖ < 1) :
    katoUnitary P Q * Q * star (katoUnitary P Q) = P := by
  set D : A := 1 - (P - Q) * (P - Q)
  set H : A := D ^ (-(1 / 2) : ℝ)
  have hDpos : IsStrictlyPositive D := isStrictlyPositive_one_sub_diff_sq hP hQ hdist
  have hH_sa : star H = H := (IsSelfAdjoint.of_nonneg (CFC.rpow_nonneg)).star_eq
  have hcomm_Q : Commute Q H :=
    katoRpow_commutes (commute_diff_sq_right hP.isIdempotentElem.eq hQ.isIdempotentElem.eq)
  have hcomm_P : Commute P H :=
    katoRpow_commutes (commute_diff_sq_left hP.isIdempotentElem.eq hQ.isIdempotentElem.eq)
  have hU : katoUnitary P Q ∈ unitary A := katoUnitary_mem_unitary hP hQ hdist
  have hcomm_Q_star : Q * star H = star H * Q := by
    rw [hH_sa]
    exact hcomm_Q.eq
  have hcomm_WQ : katoW P Q * H * Q = P * (katoW P Q * H) := by
    calc
      katoW P Q * H * Q = katoW P Q * (H * Q) := mul_assoc _ _ _
      _ = katoW P Q * (Q * H) := by rw [hcomm_Q.eq]
      _ = (katoW P Q * Q) * H := (mul_assoc _ _ _).symm
      _ = (P * katoW P Q) * H := by
          rw [katoW_intertwines hP.isIdempotentElem.eq hQ.isIdempotentElem.eq]
      _ = P * (katoW P Q * H) := mul_assoc _ _ _
  calc
    katoUnitary P Q * Q * star (katoUnitary P Q)
        = (katoUnitary P Q * Q) * star (katoUnitary P Q) := rfl
    _ = (P * katoUnitary P Q) * star (katoUnitary P Q) := by
        dsimp only [katoUnitary]
        rw [hcomm_WQ]
    _ = P * (katoUnitary P Q * star (katoUnitary P Q)) := mul_assoc _ _ _
    _ = P * 1 := by rw [(Unitary.mem_iff.mp hU).2]
    _ = P := mul_one P

/-- Existence of Kato's unitary intertwiner between nearby star projections (`‖P - Q‖ < 1`)
in an arbitrary unital C*-algebra, without requiring a `PartialOrder` hypothesis in scope. -/
theorem exists_kato_unitary_intertwiner {P Q : A} (hP : IsStarProjection P)
    (hQ : IsStarProjection Q) (hdist : ‖P - Q‖ < 1) :
    ∃ U ∈ unitary A, U * Q * star U = P := by
  let _ := CStarAlgebra.spectralOrder A
  let _ := CStarAlgebra.spectralOrderedRing A
  exact ⟨katoUnitary P Q, katoUnitary_mem_unitary hP hQ hdist,
    katoUnitary_conj_eq hP hQ hdist⟩

end KatoAnalytic

/-! ## Section 4: Holomorphic Self-Adjoint Freeze -/

section HolomorphicFreeze

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [StarAddMonoid F] [StarModule ℂ F]
  [ContinuousStar F]

/-- Any complex-differentiable map into a Banach `*`-space (with conjugate-linear `star`)
that is locally self-adjoint near `z` has vanishing complex Fréchet derivative at `z`. -/
theorem fderiv_eq_zero_of_isSelfAdjoint_eventually {f : E → F} {z : E}
    (hf : DifferentiableAt ℂ f z) (hsa : ∀ᶠ w in nhds z, IsSelfAdjoint (f w)) :
    fderiv ℂ f z = 0 := by
  let _ : StarModule ℝ F :=
    ⟨fun r x => by simp⟩
  have hfR : HasFDerivAt f ((fderiv ℂ f z).restrictScalars ℝ) z :=
    hf.hasFDerivAt.restrictScalars ℝ
  have hfStar : HasFDerivAt (fun w => star (f w))
      (((starL' ℝ : F ≃L[ℝ] F) : F →L[ℝ] F) ∘L (fderiv ℂ f z).restrictScalars ℝ) z :=
    hfR.star
  have hfStar' : HasFDerivAt f
      (((starL' ℝ : F ≃L[ℝ] F) : F →L[ℝ] F) ∘L (fderiv ℂ f z).restrictScalars ℝ) z :=
    hfStar.congr_of_eventuallyEq (hsa.mono fun _ hw => hw.star_eq.symm)
  have hlin : ((starL' ℝ : F ≃L[ℝ] F) : F →L[ℝ] F) ∘L (fderiv ℂ f z).restrictScalars ℝ =
      (fderiv ℂ f z).restrictScalars ℝ :=
    hfStar'.unique hfR
  have hstar_val : ∀ v : E, star (fderiv ℂ f z v) = fderiv ℂ f z v := fun v =>
    DFunLike.congr_fun hlin v
  ext v
  have hI := hstar_val (Complex.I • v)
  rw [ContinuousLinearMap.map_smul, star_smul, Complex.star_def, Complex.conj_I,
    neg_smul, hstar_val v] at hI
  have hsum : Complex.I • fderiv ℂ f z v + Complex.I • fderiv ℂ f z v = 0 := by
    calc
      Complex.I • fderiv ℂ f z v + Complex.I • fderiv ℂ f z v
          = -(Complex.I • fderiv ℂ f z v) + Complex.I • fderiv ℂ f z v :=
            congrArg (· + Complex.I • fderiv ℂ f z v) hI.symm
      _ = 0 := neg_add_cancel _
  have htwoI : ((2 : ℂ) * Complex.I) • fderiv ℂ f z v = 0 := by
    calc
      ((2 : ℂ) * Complex.I) • fderiv ℂ f z v
          = ((1 + 1 : ℂ) * Complex.I) • fderiv ℂ f z v := by norm_num
      _ = (Complex.I + Complex.I) • fderiv ℂ f z v := by rw [add_mul, one_mul]
      _ = Complex.I • fderiv ℂ f z v + Complex.I • fderiv ℂ f z v := add_smul _ _ _
      _ = 0 := hsum
  have hne : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  exact (smul_eq_zero.mp htwoI).resolve_left hne

/-- A holomorphic self-adjoint family on a connected open subset is constant. -/
theorem is_const_of_differentiableOn_isSelfAdjoint {s : Set E}
    (hs_open : IsOpen s) (hs_conn : IsPreconnected s) {f : E → F}
    (hf : DifferentiableOn ℂ f s) (hsa : ∀ w ∈ s, IsSelfAdjoint (f w))
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    f x = f y := by
  have hfR : DifferentiableOn ℝ f s := hf.restrictScalars ℝ
  have hf'_zero : s.EqOn (fderiv ℝ f) 0 := by
    intro w hw
    have hdiff : DifferentiableAt ℂ f w := hf.differentiableAt (hs_open.mem_nhds hw)
    have hev : ∀ᶠ u in nhds w, IsSelfAdjoint (f u) :=
      Filter.Eventually.mono (hs_open.mem_nhds hw) fun u hu => hsa u hu
    have hzero : fderiv ℂ f w = 0 := fderiv_eq_zero_of_isSelfAdjoint_eventually hdiff hev
    rw [hdiff.fderiv_restrictScalars ℝ, hzero]
    rfl
  exact hs_open.is_const_of_fderiv_eq_zero hs_conn hfR hf'_zero hx hy

/-- Every holomorphic map from a connected open domain into the orthogonal projection
Grassmannian of a unital C*-algebra is constant. -/
theorem is_const_of_differentiableOn_isStarProjection {A : Type*} [CStarAlgebra A]
    {s : Set E} (hs_open : IsOpen s) (hs_conn : IsPreconnected s) {P : E → A}
    (hP : DifferentiableOn ℂ P s) (hproj : ∀ w ∈ s, IsStarProjection (P w))
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    P x = P y :=
  is_const_of_differentiableOn_isSelfAdjoint hs_open hs_conn hP
    (fun w hw => (hproj w hw).isSelfAdjoint) hx hy

end HolomorphicFreeze

/-! ## Section 5: Sharpness Witnesses & Boundary Counterexamples -/

section SharpnessAndCounterexamples

/-- Non-central left multiplication in `M₂(ℤ)` violates affine homotopy idempotence:
with `P = e₁₁`, `d = e₁₂`, and `t = e₁₁ + e₂₁`, `P + t * d` is not idempotent. -/
theorem noncentral_affine_homotopy_not_idempotent :
    let P : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, 0]
    let d : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 0, 0]
    let t : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 1, 0]
    P * P = P ∧ P * d = d ∧ d * P = 0 ∧ d * d = 0 ∧
      (P + t * d) * (P + t * d) ≠ P + t * d := by
  decide

/-- Fundamental Krein symmetry `η = diag(1, -1)` on `M₂(ℝ)`. -/
def kreinEta : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 0; 0, -1]

/-- Indefinite Krein adjoint `X♯ = η Xᵀ η` on `M₂(ℝ)`. -/
def kreinStar (X : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  kreinEta * X.transpose * kreinEta

/-- Kaplansky denominator under the indefinite Krein involution `kreinStar`. -/
def kreinKaplanskyZ (X : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  1 + (X - kreinStar X) * (kreinStar X - X)

theorem kreinEta_mul_self : kreinEta * kreinEta = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [kreinEta, Matrix.mul_apply, Fin.sum_univ_two]

theorem kreinStar_mul (X Y : Matrix (Fin 2) (Fin 2) ℝ) :
    kreinStar (X * Y) = kreinStar Y * kreinStar X := by
  unfold kreinStar
  calc
    kreinEta * (X * Y).transpose * kreinEta
        = kreinEta * (Y.transpose * X.transpose) * kreinEta := by rw [Matrix.transpose_mul]
    _ = (kreinEta * Y.transpose) * 1 * (X.transpose * kreinEta) := by
          simp only [mul_one, Matrix.mul_assoc]
    _ = (kreinEta * Y.transpose) * (kreinEta * kreinEta) * (X.transpose * kreinEta) := by
          rw [kreinEta_mul_self]
    _ = (kreinEta * Y.transpose * kreinEta) * (kreinEta * X.transpose * kreinEta) := by
          simp only [Matrix.mul_assoc]

private lemma kreinStar_of (a b c d : ℝ) :
    kreinStar !![a, b; c, d] = !![a, -c; -b, d] := by
  ext i j
  rw [kreinStar, Matrix.mul_apply, Fin.sum_univ_two]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [kreinEta]

/-- Null-kernel oblique idempotent `[[1, 1], [0, 0]]`: `e e♯ = 0` and `z_♯ = 0`, yet
the Krein-orthogonal projection `diag(1, 0)` still shares the right ideal `e R`. -/
def kreinNullKernelE : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 1; 0, 0]

/-- Diagonal Krein projection sharing the range of `kreinNullKernelE`. -/
def kreinDiagP : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 0; 0, 0]

theorem krein_null_kernel_zero_z_yet_projection_exists :
    kreinNullKernelE * kreinNullKernelE = kreinNullKernelE ∧
    kreinNullKernelE * kreinStar kreinNullKernelE = 0 ∧
    kreinKaplanskyZ kreinNullKernelE = 0 ∧
    ¬ IsUnit (kreinKaplanskyZ kreinNullKernelE) ∧
    (kreinDiagP * kreinDiagP = kreinDiagP ∧ kreinStar kreinDiagP = kreinDiagP) ∧
    (kreinDiagP * kreinNullKernelE = kreinNullKernelE ∧
      kreinNullKernelE * kreinDiagP = kreinDiagP) := by
  have heStarVal : kreinStar kreinNullKernelE = !![1, 0; -1, 0] := by
    rw [kreinNullKernelE, kreinStar_of]; simp
  have he2 : kreinNullKernelE * kreinNullKernelE = kreinNullKernelE := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [kreinNullKernelE, Matrix.mul_apply, Fin.sum_univ_two]
  have hestar : kreinNullKernelE * kreinStar kreinNullKernelE = 0 := by
    rw [heStarVal]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [kreinNullKernelE, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.zero_apply] <;> simp
  have hz0 : kreinKaplanskyZ kreinNullKernelE = 0 := by
    rw [kreinKaplanskyZ, heStarVal]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [kreinNullKernelE, Matrix.add_apply, Matrix.one_apply,
        Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply] <;>
      simp
  have hnotUnit : ¬ IsUnit (kreinKaplanskyZ kreinNullKernelE) := by
    rw [hz0]
    exact not_isUnit_zero
  have hP : kreinDiagP * kreinDiagP = kreinDiagP ∧ kreinStar kreinDiagP = kreinDiagP := by
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [kreinDiagP, Matrix.mul_apply, Fin.sum_univ_two]
    · rw [kreinDiagP, kreinStar_of]; simp
  have habs : kreinDiagP * kreinNullKernelE = kreinNullKernelE ∧
      kreinNullKernelE * kreinDiagP = kreinDiagP := by
    refine ⟨?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [kreinDiagP, kreinNullKernelE, Matrix.mul_apply, Fin.sum_univ_two]
  exact ⟨he2, hestar, hz0, hnotUnit, hP, habs⟩

/-- Null-range idempotent `1/2 * [[1, 1], [1, 1]]`: its range is isotropic, so no
`kreinStar`-projection shares its principal right ideal. -/
noncomputable def kreinNullRangeE : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(1 / 2 : ℝ), 1 / 2; 1 / 2, 1 / 2]

theorem krein_null_range_no_projection_exists :
    kreinNullRangeE * kreinNullRangeE = kreinNullRangeE ∧
    kreinStar kreinNullRangeE = 1 - kreinNullRangeE ∧
    ¬ ∃ P : Matrix (Fin 2) (Fin 2) ℝ,
      kreinStar P = P ∧ P * kreinNullRangeE = kreinNullRangeE ∧ kreinNullRangeE * P = P := by
  have he2 : kreinNullRangeE * kreinNullRangeE = kreinNullRangeE := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [kreinNullRangeE, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hestar : kreinStar kreinNullRangeE = 1 - kreinNullRangeE := by
    rw [kreinNullRangeE, kreinStar_of]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hnone : ¬ ∃ P : Matrix (Fin 2) (Fin 2) ℝ,
      kreinStar P = P ∧ P * kreinNullRangeE = kreinNullRangeE ∧ kreinNullRangeE * P = P := by
    rintro ⟨P, hPs, hPe, heP⟩
    have hcontra : P = P - kreinNullRangeE := by
      calc
        P = kreinStar P := hPs.symm
        _ = kreinStar (kreinNullRangeE * P) := by rw [heP]
        _ = kreinStar P * kreinStar kreinNullRangeE := kreinStar_mul _ _
        _ = P * (1 - kreinNullRangeE) := by rw [hPs, hestar]
        _ = P - P * kreinNullRangeE := by rw [mul_sub, mul_one]
        _ = P - kreinNullRangeE := by rw [hPe]
    have he0 : kreinNullRangeE = 0 := by
      calc
        kreinNullRangeE = P - (P - kreinNullRangeE) := by abel
        _ = P - P := by rw [← hcontra]
        _ = 0 := sub_self P
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) he0
    simp [kreinNullRangeE] at h00
  exact ⟨he2, hestar, hnone⟩

/-- At antipodal projections `1 - P` and `P`, Kato's bare intertwiner vanishes identically. -/
theorem katoW_antipodal {R : Type*} [Ring R] {P : R} (hP : P * P = P) :
    katoW (1 - P) P = 0 := by
  unfold katoW
  calc
    (1 - P) * P + (1 - (1 - P)) * (1 - P)
        = (P - P * P) + P * (1 - P) := by noncomm_ring
    _ = 0 := by noncomm_ring [hP]

/-- In any nontrivial C*-algebra, complementary projections `1 - P` and `P` sit at the
Hopf cut boundary `‖(1 - P) - P‖ = 1`. -/
theorem norm_antipodal_proj_sub {A : Type*} [CStarAlgebra A] [Nontrivial A]
    {P : A} (hP : IsStarProjection P) :
    ‖(1 - P) - P‖ = 1 := by
  set S : A := (1 - P) - P
  have hSsa : star S = S := by
    simp only [S, star_sub, star_one, hP.isSelfAdjoint.star_eq]
  have hS2 : S * S = 1 := by
    have hPid : P * P = P := hP.isIdempotentElem.eq
    calc
      ((1 - P) - P) * ((1 - P) - P)
          = 1 - 4 • P + 4 • (P * P) := by noncomm_ring
      _ = 1 := by rw [hPid]; abel
  have hmul : ‖S‖ * ‖S‖ = 1 := by
    calc
      ‖S‖ * ‖S‖ = ‖star S * S‖ := (CStarRing.norm_star_mul_self (x := S)).symm
      _ = ‖S * S‖ := by rw [hSsa]
      _ = ‖(1 : A)‖ := by rw [hS2]
      _ = 1 := CStarRing.norm_one
  nlinarith [norm_nonneg S]

private theorem isStarProjection_one_sub {R : Type*} [Ring R] [StarRing R]
    {P : R} (hP : IsStarProjection P) : IsStarProjection (1 - P) := by
  refine ⟨?_, ?_⟩
  · show (1 - P) * (1 - P) = 1 - P
    noncomm_ring [hP.isIdempotentElem.eq]
  · show IsSelfAdjoint (1 - P)
    rw [isSelfAdjoint_iff, star_sub, star_one, hP.isSelfAdjoint.star_eq]

/-- In contrast to `‖P + u‖ ^ 2 = 1 + ‖u‖ ^ 2` (`P + u u*`), placing `star u * u` in
the orthogonal corner `(1 - P) A (1 - P)` gives the block-maximum norm `max 1 (‖u‖ ^ 2)`. -/
theorem norm_orthogonal_corner_eq_max {A : Type*} [CStarAlgebra A]
    {P u : A} (hP : IsStarProjection P) (hP0 : P ≠ 0)
    (hu : u = P * u * (1 - P)) :
    ‖P + star u * u‖ = max 1 (‖u‖ ^ 2) := by
  let _ : Nontrivial A := ⟨⟨P, 0, hP0⟩⟩
  let _ := CStarAlgebra.spectralOrder A
  let _ := CStarAlgebra.spectralOrderedRing A
  have hPid : P * P = P := hP.isIdempotentElem.eq
  have hPs : star P = P := hP.isSelfAdjoint.star_eq
  have hQ : IsStarProjection (1 - P) := isStarProjection_one_sub hP
  have hQid : (1 - P) * (1 - P) = 1 - P := hQ.isIdempotentElem.eq
  have hQs : star (1 - P) = 1 - P := hQ.isSelfAdjoint.star_eq
  have hnorm_P : ‖P‖ = 1 := by
    have hmul : ‖P‖ * ‖P‖ = ‖P‖ := by
      calc
        ‖P‖ * ‖P‖ = ‖star P * P‖ := (CStarRing.norm_star_mul_self (x := P)).symm
        _ = ‖P * P‖ := by rw [hPs]
        _ = ‖P‖ := by rw [hPid]
    rcases eq_or_ne ‖P‖ 0 with h0 | hne
    · exact False.elim (hP0 (norm_eq_zero.mp h0))
    · exact mul_right_cancel₀ hne (by simpa [one_mul] using hmul)
  have hnorm_Q : ‖1 - P‖ ≤ 1 := IsStarProjection.norm_le (1 - P) hQ
  set b : A := star u * u
  have hb_nonneg : 0 ≤ b := star_mul_self_nonneg u
  have hnb : ‖b‖ = ‖u‖ ^ 2 := by
    rw [pow_two]
    exact CStarRing.norm_star_mul_self
  have hPu : P * u = u := by
    calc
      P * u = P * (P * u * (1 - P)) := congrArg (fun y => P * y) hu
      _ = (P * P) * u * (1 - P) := by noncomm_ring
      _ = P * u * (1 - P) := by rw [hPid]
      _ = u := hu.symm
  have huP : u * P = 0 := by
    have hqp : (1 - P) * P = 0 := by noncomm_ring [hPid]
    calc
      u * P = (P * u * (1 - P)) * P := congrArg (fun y => y * P) hu
      _ = P * u * ((1 - P) * P) := by noncomm_ring
      _ = 0 := by rw [hqp, mul_zero]
  have hPsu : P * star u = 0 := by
    have h := congrArg star huP
    simpa only [star_mul, hPs, star_zero] using h
  have hsuP : star u * P = star u := by
    have h := congrArg star hPu
    simpa only [star_mul, hPs] using h
  have hPb : P * b = 0 := by
    calc
      P * (star u * u) = (P * star u) * u := (mul_assoc _ _ _).symm
      _ = 0 := by rw [hPsu, zero_mul]
  have hbP : b * P = 0 := by
    calc
      (star u * u) * P = star u * (u * P) := mul_assoc _ _ _
      _ = 0 := by rw [huP, mul_zero]
  have hQb : (1 - P) * b = b := by
    calc
      (1 - P) * b = b - P * b := by noncomm_ring
      _ = b := by rw [hPb, sub_zero]
  have hbQ : b * (1 - P) = b := by
    calc
      b * (1 - P) = b - b * P := by noncomm_ring
      _ = b := by rw [hbP, sub_zero]
  have hlow1 : 1 ≤ ‖P + b‖ := by
    have hmul : P * (P + b) = P := by rw [mul_add, hPid, hPb, add_zero]
    calc
      1 = ‖P‖ := hnorm_P.symm
      _ = ‖P * (P + b)‖ := by rw [hmul]
      _ ≤ ‖P‖ * ‖P + b‖ := norm_mul_le _ _
      _ = ‖P + b‖ := by rw [hnorm_P, one_mul]
  have hlow2 : ‖u‖ ^ 2 ≤ ‖P + b‖ := by
    have hmul : (1 - P) * (P + b) = b := by
      have hqp : (1 - P) * P = 0 := by noncomm_ring [hPid]
      rw [mul_add, hqp, hQb, zero_add]
    calc
      ‖u‖ ^ 2 = ‖b‖ := hnb.symm
      _ = ‖(1 - P) * (P + b)‖ := by rw [hmul]
      _ ≤ ‖1 - P‖ * ‖P + b‖ := norm_mul_le _ _
      _ ≤ 1 * ‖P + b‖ := mul_le_mul_of_nonneg_right hnorm_Q (norm_nonneg _)
      _ = ‖P + b‖ := one_mul _
  have hlower : max 1 (‖u‖ ^ 2) ≤ ‖P + b‖ := max_le hlow1 hlow2
  set M : ℝ := max 1 ‖b‖
  have hM_nonneg : 0 ≤ M := le_trans zero_le_one (le_max_left 1 ‖b‖)
  have hP_nonneg : 0 ≤ P := by
    have h : star P * P = P := by rw [hPs, hPid]
    rw [← h]
    exact star_mul_self_nonneg P
  have hsum_nonneg : 0 ≤ P + b := add_nonneg hP_nonneg hb_nonneg
  have hmap_mono : ∀ {r s : ℝ}, r ≤ s → algebraMap ℝ A r ≤ algebraMap ℝ A s := by
    intro r s hrs
    rw [← sub_nonneg, ← map_sub]
    let t : A := algebraMap ℝ A (Real.sqrt (s - r))
    have ht : star t * t = algebraMap ℝ A (s - r) := by
      have hst : star t = t := by simp [t, Algebra.algebraMap_eq_smul_one]
      rw [hst]
      calc
        t * t = algebraMap ℝ A (Real.sqrt (s - r) * Real.sqrt (s - r)) := (map_mul _ _ _).symm
        _ = algebraMap ℝ A (s - r) := by rw [Real.mul_self_sqrt (sub_nonneg.mpr hrs)]
    rw [← ht]
    exact star_mul_self_nonneg t
  have h1_le_M : (1 : A) ≤ algebraMap ℝ A M := by
    have hle : (1 : ℝ) ≤ M := le_max_left 1 ‖b‖
    have := hmap_mono hle
    simpa only [map_one] using this
  have hP_le : P ≤ algebraMap ℝ A M * P := by
    have hconj := hP.isSelfAdjoint.conjugate_le_conjugate h1_le_M
    have hlhs : P * (1 : A) * P = P := by rw [mul_one, hPid]
    have hrhs : P * algebraMap ℝ A M * P = algebraMap ℝ A M * P := by
      rw [← Algebra.commutes M P, mul_assoc, hPid]
    simpa only [hlhs, hrhs] using hconj
  have hb_le_M : b ≤ algebraMap ℝ A M := by
    have hbn : b ≤ algebraMap ℝ A ‖b‖ :=
      (CStarAlgebra.norm_le_iff_le_algebraMap b (norm_nonneg b) hb_nonneg).mp le_rfl
    exact hbn.trans (hmap_mono (le_max_right 1 ‖b‖))
  have hb_le : b ≤ algebraMap ℝ A M * (1 - P) := by
    have hconj := hQ.isSelfAdjoint.conjugate_le_conjugate hb_le_M
    have hlhs : (1 - P) * b * (1 - P) = b := by rw [hQb, hbQ]
    have hrhs : (1 - P) * algebraMap ℝ A M * (1 - P) = algebraMap ℝ A M * (1 - P) := by
      rw [← Algebra.commutes M (1 - P), mul_assoc, hQid]
    simpa only [hlhs, hrhs] using hconj
  have hsum_le : P + b ≤ algebraMap ℝ A M := by
    calc
      P + b ≤ algebraMap ℝ A M * P + algebraMap ℝ A M * (1 - P) := add_le_add hP_le hb_le
      _ = algebraMap ℝ A M * (P + (1 - P)) := (mul_add _ _ _).symm
      _ = algebraMap ℝ A M := by rw [add_sub_cancel, mul_one]
  have hupper : ‖P + b‖ ≤ max 1 (‖u‖ ^ 2) := by
    have hle :=
      (CStarAlgebra.norm_le_iff_le_algebraMap (P + b) hM_nonneg hsum_nonneg).mpr hsum_le
    simpa only [M, hnb] using hle
  exact le_antisymm hupper hlower

/-- Exact norm gap `min 1 (‖u‖ ^ 2)` between `(P + u)(P + u)* = P + u u*` and
the orthogonal-corner diagonal `P + u* u`. -/
theorem norm_sq_oblique_fiber_sub_orthogonal_corner {A : Type*} [CStarAlgebra A]
    {P u : A} (hP : IsStarProjection P) (hP0 : P ≠ 0)
    (hu : u = P * u * (1 - P)) :
    ‖P + u‖ ^ 2 - ‖P + star u * u‖ = min 1 (‖u‖ ^ 2) := by
  rw [norm_sq_oblique_fiber hP hP0 hu, norm_orthogonal_corner_eq_max hP hP0 hu]
  rcases le_total 1 (‖u‖ ^ 2) with h | h <;> simp [h]

/-- Frobenius norm counterexample on `M₂(ℝ)`: for `P = 1` (rank 2) and `u = 0`,
`P` is a nonzero star projection yet `‖P + u‖ ^ 2 = 2 ≠ 1 + ‖u‖ ^ 2`. -/
theorem frobenius_norm_sq_oblique_fiber_counterexample :
    let _ := Matrix.frobeniusNormedRing (m := Fin 2) (α := ℝ)
    let P : Matrix (Fin 2) (Fin 2) ℝ := 1
    let u : Matrix (Fin 2) (Fin 2) ℝ := 0
    IsStarProjection P ∧ P ≠ 0 ∧ u = P * u * (1 - P) ∧
      ‖P + u‖ ^ 2 = 2 ∧ ‖P + u‖ ^ 2 ≠ 1 + ‖u‖ ^ 2 := by
  let _ := Matrix.frobeniusNormedRing (m := Fin 2) (α := ℝ)
  let P : Matrix (Fin 2) (Fin 2) ℝ := 1
  let u : Matrix (Fin 2) (Fin 2) ℝ := 0
  have hP : IsStarProjection P := ⟨mul_one 1, by simp [P, isSelfAdjoint_iff]⟩
  have hP0 : P ≠ 0 := one_ne_zero
  have hu : u = P * u * (1 - P) := by simp [u]
  have hnorm1 : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = Real.sqrt 2 := by
    have hnn := Matrix.frobenius_nnnorm_one (n := Fin 2) (α := ℝ)
    have hcoe := congrArg ((↑) : NNReal → ℝ) hnn
    simpa [Fintype.card_fin] using hcoe
  have hsq : ‖P + u‖ ^ 2 = 2 := by
    rw [show P + u = (1 : Matrix (Fin 2) (Fin 2) ℝ) by simp [P, u], hnorm1]
    norm_num
  have hne : ‖P + u‖ ^ 2 ≠ 1 + ‖u‖ ^ 2 := by
    have hu0 : ‖u‖ = 0 := norm_zero
    rw [hsq, hu0]
    norm_num
  exact ⟨hP, hP0, hu, hsq, hne⟩

/-- Non-commutativity witness in `M₂(ℤ)` (`E₀₀ * E₀₁ ≠ E₀₁ * E₀₀`). -/
theorem matrix_fin2_int_noncommute :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℤ, A * B ≠ B * A :=
  ⟨!![1, 0; 0, 0], !![0, 1; 0, 0], by decide⟩

/-- Non-commutativity witness in `M₂(ℝ)` (`E₀₀ * E₀₁ ≠ E₀₁ * E₀₀`). -/
theorem matrix_fin2_real_noncommute :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A := by
  refine ⟨!![(1 : ℝ), 0; 0, 0], !![(0 : ℝ), 1; 0, 0], ?_⟩
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h01

end SharpnessAndCounterexamples

end InfoGeometry.Canonical.KaplanskyKatoGrassmannianBridge
