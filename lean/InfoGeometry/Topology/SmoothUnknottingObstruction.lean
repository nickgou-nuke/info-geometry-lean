/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Tactic
set_option autoImplicit false

/-!
# Algebraic cores of the smooth two-knot obstruction

Source: the manuscript *A smoothly knotted two-sphere with infinite cyclic knot
group* (OpenAI, local LaTeX copy `K-introduction.tex`, `K-characters.tex`,
`K-consequences.tex`).  The declarations below formalize three algebraic steps
of the proposed obstruction.  They are deliberately stated as standalone
theorems; no geometric claim about smooth four-manifolds is encoded here.

## Formalized content

1. `sq_add_inv_ne_algebraMap` and `transcendental_sq_add_inv` (quartic
   obstruction).  If `u` is transcendental over a field `K`, then
   `(u + u⁻¹)²` is not a base-field scalar.  When `K` is algebraically closed
   (for example `ℂ`), `(u + u⁻¹)²` is in fact transcendental over `K`.  This
   matches the manuscript's assertion that `t_j = (u_j + u_j⁻¹)²` is
   transcendental over `ℂ`: a parallel pair of torus lifts evaluates to `t_j`,
   whereas a pair contained in a smooth ball is a complex multiple of the empty
   filling.  The multivariate algebraic independence of the `u_j` is not
   formalized.

2. `natDegree_eq_zero_of_mul_eq_C`, `exists_eq_C_of_mul_eq_C` and
   `figureEight_rigidity` (polynomial rigidity).  A product of two polynomials
   in a character parameter that equals a nonzero constant forces both factors
   to be constant.  Specialized to the manuscript's figure-eight relation
   `(p - 2) * (p + 1 - b²) = -1`, both trace coordinates `p` and `b` are
   constant.  The manuscript phrases this as: both factors are units in
   `Ω[v]`, hence constant.

3. `no_integral_common_core` (integral intersection obstruction).  If a class
   has intersection numbers `m` and `n` with the classes `A` and `B`, and the
   two lifted handle cores `2A + 3B` and `±(2A - 3B)` are each met once, the
   four resulting equations are inconsistent over `ℤ`.  The proof follows the
   manuscript: the sum and difference give `|4m|, |6n| ≤ 2`, so `m = n = 0`,
   which satisfies neither equation.

## Not formalized

The geometric and homological inputs are not available in this repository and
are not postulated:

* the four-dimensional surgery construction of the knot exterior `Y` and the
  identification of the candidate two-knot in the standard smooth `S⁴`;
* cyclic covers, the framed torus and its lifts;
* Khovanov skein lasagna modules, their localisation, and the construction of
  the evaluation `Φ_n` of Theorem 1.3;
* smooth four-manifolds, smooth isotopy, exotic `ℝ⁴`, and Sard's theorem step.

Accordingly this module verifies the algebraic skeleton of the argument, not
the manuscript's geometric conclusions.  No `sorry`, custom axiom, or
`native_decide` is used.
-/

namespace InfoGeometry.Topology.SmoothUnknottingObstruction

open Polynomial

/-! ## 1. The quartic obstruction -/

section Quartic

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- If `u` is transcendental over `K`, then `(u + u⁻¹)²` is not a scalar of
`K`.  Equivalently, no `t : K` satisfies `(u + u⁻¹)² = t`.

The relation `(u + u⁻¹)² = t` is equivalent, after multiplying by `u²`, to the
monic quartic `u⁴ + (2 - t) * u² + 1 = 0` employed in the manuscript. -/
theorem sq_add_inv_ne_algebraMap {u : F} (hu : Transcendental K u) (t : K) :
    (u + u⁻¹) ^ 2 ≠ algebraMap K F t := by
  intro h
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact hu isAlgebraic_zero
  -- Multiply the relation by `u ^ 2` and expand.
  have hquart :
      u ^ 4 + (algebraMap K F (2 : K) - algebraMap K F t) * u ^ 2 + 1 = 0 := by
    have hmul : ((u + u⁻¹) ^ 2 - algebraMap K F t) * u ^ 2 = 0 := by
      rw [h]
      ring
    have h2 : algebraMap K F (2 : K) = (2 : F) :=
      algebraMap.coe_natCast (R := K) (A := F) 2
    have hexp : ((u + u⁻¹) ^ 2 - algebraMap K F t) * u ^ 2 =
        u ^ 4 + (algebraMap K F (2 : K) - algebraMap K F t) * u ^ 2 + 1 := by
      rw [h2]
      field_simp
      ring
    exact hexp ▸ hmul
  -- Package the quartic as a polynomial relation over `K`.
  have hzero : aeval u (X ^ 4 + C (2 - t) * X ^ 2 + 1 : K[X]) = 0 := by
    simpa [map_sub] using hquart
  have hP : (X ^ 4 + C (2 - t) * X ^ 2 + 1 : K[X]) = 0 :=
    (transcendental_iff.mp hu) _ hzero
  -- The quartic is nonzero: its value at zero is one.
  have hq : (X ^ 4 + C (2 - t) * X ^ 2 + 1 : K[X]) ≠ 0 := by
    intro h0
    have hone : (1 : K) = 0 := by
      simpa using congrArg (fun p : K[X] => p.eval 0) h0
    exact one_ne_zero hone
  exact hq hP

/-- If `K` is algebraically closed and `u` is transcendental over `K`, then
`(u + u⁻¹)²` is transcendental over `K`.

If `(u + u⁻¹)²` were algebraic over `K`, the intermediate field it generates
would be algebraic over `K`, hence trivial because `K` is algebraically closed.
That would make `(u + u⁻¹)²` a `K`-scalar, contradicting
`sq_add_inv_ne_algebraMap`.  Specializing `K = ℂ` gives the manuscript's
assertion that `t_j = (u_j + u_j⁻¹)²` is transcendental over `ℂ`. -/
theorem transcendental_sq_add_inv {K F : Type*} [Field K] [Field F] [Algebra K F]
    [IsAlgClosed K] {u : F} (hu : Transcendental K u) :
    Transcendental K ((u + u⁻¹) ^ 2) := by
  intro hv
  let L : IntermediateField K F :=
    IntermediateField.adjoin K {((u + u⁻¹) ^ 2)}
  have hL : Algebra.IsAlgebraic K L :=
    IntermediateField.isAlgebraic_adjoin (fun x hx => by
      rw [Set.mem_singleton_iff] at hx
      subst hx
      exact hv.isIntegral)
  have hbot : L = ⊥ :=
    @IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic K F _ _ _ _ L hL
  have hmem : ((u + u⁻¹) ^ 2) ∈ L :=
    IntermediateField.mem_adjoin_simple_self K _
  rw [hbot, IntermediateField.mem_bot] at hmem
  obtain ⟨c, hc⟩ := hmem
  exact sq_add_inv_ne_algebraMap hu c hc.symm

/-- Complex specialization of `sq_add_inv_ne_algebraMap`: a transcendental
`u` over `ℂ` gives a torus evaluation `(u + u⁻¹)²` which is not a complex
number. -/
theorem sq_add_inv_not_complex {F : Type*} [Field F] [Algebra ℂ F] {u : F}
    (hu : Transcendental ℂ u) (c : ℂ) :
    (u + u⁻¹) ^ 2 ≠ algebraMap ℂ F c :=
  sq_add_inv_ne_algebraMap hu c

end Quartic

/-! ## 2. Polynomial rigidity -/

section Rigidity

variable {K : Type*} [Field K]

/-- A product of polynomials equal to a nonzero constant has both factors of
degree zero. -/
theorem natDegree_eq_zero_of_mul_eq_C {p q : K[X]} {c : K} (hc : c ≠ 0)
    (h : p * q = C c) : p.natDegree = 0 ∧ q.natDegree = 0 := by
  have hp : p ≠ 0 := by
    intro hp
    rw [hp, zero_mul] at h
    exact hc (by simpa using h.symm)
  have hq : q ≠ 0 := by
    intro hq
    rw [hq, mul_zero] at h
    exact hc (by simpa using h.symm)
  have hdeg : p.natDegree + q.natDegree = 0 := by
    have := congrArg natDegree h
    simpa [natDegree_mul hp hq] using this
  omega

/-- A product of polynomials equal to a nonzero constant has both factors
constant, with explicitly exhibited constants. -/
theorem exists_eq_C_of_mul_eq_C {p q : K[X]} {c : K} (hc : c ≠ 0)
    (h : p * q = C c) : ∃ a b : K, p = C a ∧ q = C b := by
  obtain ⟨hp, hq⟩ := natDegree_eq_zero_of_mul_eq_C hc h
  exact ⟨p.coeff 0, q.coeff 0, eq_C_of_natDegree_eq_zero hp,
    eq_C_of_natDegree_eq_zero hq⟩

/-- If a square of a polynomial has degree zero, so does the polynomial. -/
theorem natDegree_eq_zero_of_sq_natDegree_eq_zero {b : K[X]}
    (h : (b ^ 2).natDegree = 0) : b.natDegree = 0 := by
  rw [natDegree_pow] at h
  omega

/-- Rigidity of the figure-eight trace relation used in the manuscript.
If trace coordinates `p` and `b` satisfy
`(p - 2) * (p + 1 - b²) = -1` in a polynomial ring over a field, then both
coordinates are constant.

The manuscript derives this relation for a polynomial character family
through a chosen representation, then concludes that the family is constant.
The derivation of the relation from the figure-eight character variety is not
formalized here; the relation is an explicit hypothesis. -/
theorem figureEight_rigidity {p b : K[X]}
    (h : (p - C 2) * (p + C 1 - b ^ 2) = C (-1 : K)) :
    p.natDegree = 0 ∧ b.natDegree = 0 := by
  have hc : (-1 : K) ≠ 0 := by norm_num
  obtain ⟨a, d, hpd, hqd⟩ := exists_eq_C_of_mul_eq_C hc h
  -- The first factor is the constant `C a`, so `p = C (a + 2)`.
  have hp : p = C (a + 2) := by
    rw [← sub_add_cancel p (C 2), hpd]
    simp
  -- The second factor is the constant `C d`, so `b ^ 2` is a constant.
  have hb : (b ^ 2).natDegree = 0 := by
    rw [hp] at hqd
    have hq' : b ^ 2 = C (a + 2) + C 1 - C d := by
      linear_combination -hqd
    rw [hq']
    have h1 : (C (a + 2) + C 1 : K[X]).natDegree ≤ 0 := by
      simpa only [natDegree_C, max_self] using
        natDegree_add_le (C (a + 2)) (C 1 : K[X])
    have h2 : (C d : K[X]).natDegree ≤ 0 := by simp
    have hle : (C (a + 2) + C 1 - C d : K[X]).natDegree ≤ 0 :=
      (natDegree_sub_le _ _).trans (max_le h1 h2)
    omega
  exact ⟨by rw [hp]; simp, natDegree_eq_zero_of_sq_natDegree_eq_zero hb⟩

end Rigidity

/-! ## 3. The integral intersection obstruction -/

section CommonCore

/-- A common handle core meeting both lifted handle cores `2A + 3B` and
`2A - 3B` exactly once is impossible over `ℤ`.

Here `m` and `n` are the intersection numbers of the putative common core with
`A` and `B`; meeting `2A + 3B` once gives `2m + 3n = ±1`, and meeting
`2A - 3B` once gives `2m - 3n = ±1`. -/
theorem no_integral_common_core (m n : ℤ)
    (h₁ : 2 * m + 3 * n = 1 ∨ 2 * m + 3 * n = -1)
    (h₂ : 2 * m - 3 * n = 1 ∨ 2 * m - 3 * n = -1) : False := by
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;> omega

/-- The sign-parametric form of `no_integral_common_core`: no integer
intersection numbers solve both unimodularity equations, whatever the signs. -/
theorem common_core_intersections_eq_zero {m n ε₁ ε₂ : ℤ}
    (h₁ : ε₁ = 1 ∨ ε₁ = -1) (h₂ : ε₂ = 1 ∨ ε₂ = -1)
    (hm : 2 * m + 3 * n = ε₁) (hn : 2 * m - 3 * n = ε₂) : m = 0 ∧ n = 0 := by
  have hm' := hm
  have hn' := hn
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> omega

/-- The sum and difference bounds extracted from the two equations:
`4m` and `6n` both lie in `[-2, 2]`. -/
theorem common_core_sum_diff_bounds {m n ε₁ ε₂ : ℤ}
    (h₁ : ε₁ = 1 ∨ ε₁ = -1) (h₂ : ε₂ = 1 ∨ ε₂ = -1)
    (hm : 2 * m + 3 * n = ε₁) (hn : 2 * m - 3 * n = ε₂) :
    -2 ≤ 4 * m ∧ 4 * m ≤ 2 ∧ -2 ≤ 6 * n ∧ 6 * n ≤ 2 := by
  have hm' := hm
  have hn' := hn
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> omega

end CommonCore

end InfoGeometry.Topology.SmoothUnknottingObstruction
