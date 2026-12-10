/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Strong
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic
set_option autoImplicit false

/-!
# Finite entropic curvature and PDHG constraint bounds

This owner proves two finite, conditional facts useful for a later FMD
instantiation. Scalar negative entropy `x log x` is strongly convex on every
compact positive interval `[lo, hi]`, with modulus `1 / hi`. A family of `m+1`
real constraint functionals, each of operator norm at most one for the chosen
primal norm, has squared Euclidean output bounded by `(m+1) * ‖x‖²`; hence
`τ σ (m+1) < 1` is a sufficient strict quadratic step bound.

The functional norm premise is explicit. It is not inferred merely from the
spectral operator norm of a matrix projector: an FMD application must choose its
primal norm, include quadrature weights, and prove the resulting trace
functionals satisfy this premise. These scalar/abstract results do not prove
noncommutative matrix-entropy strong convexity, a concrete FMD PDHG algorithm,
or its convergence.
-/

namespace InfoGeometry.Optimization.FinitePDHGConstraintBound

/-- The scalar negative-entropy potential on positive inputs. -/
noncomputable def entropyPotential (x : ℝ) : ℝ := x * Real.log x

/-- The quadratic correction used to certify a lower curvature bound for
`entropyPotential` on an interval bounded above by `hi`. -/
noncomputable def shiftedEntropy (m x : ℝ) : ℝ := entropyPotential x - m / 2 * x ^ 2

theorem hasDerivAt_entropyPotential (x : ℝ) (hx : x ≠ 0) :
    HasDerivAt entropyPotential (Real.log x + 1) x := by
  change HasDerivAt (fun y : ℝ => y * Real.log y) (Real.log x + 1) x
  have hmul := (hasDerivAt_id x).mul (Real.hasDerivAt_log hx)
  have hderiv : 1 * Real.log x + x * x⁻¹ = Real.log x + 1 := by
    field_simp [hx]
  exact hmul.congr_deriv hderiv

theorem hasDerivAt_shiftedEntropy (m x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (shiftedEntropy m) (Real.log x + 1 - m * x) x := by
  have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
    have h := (hasDerivAt_id x).pow 2
    exact h.congr_deriv (by norm_num)
  have hquad : HasDerivAt (fun y : ℝ => m / 2 * y ^ 2) (m * x) x := by
    exact (hsq.const_mul (m / 2)).congr_deriv (by ring)
  have h := (hasDerivAt_entropyPotential x hx).sub hquad
  change HasDerivAt (entropyPotential - fun y : ℝ => m / 2 * y ^ 2)
    (Real.log x + 1 - m * x) x
  exact h.congr_deriv (by ring)

theorem hasDerivAt_shiftedEntropy_slope (m x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ => Real.log y + 1 - m * y) (x⁻¹ - m) x := by
  have hlog := Real.hasDerivAt_log hx
  have hconst : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 x := hasDerivAt_const x 1
  have hlin := (hasDerivAt_id x).const_mul m
  have hsum := hlog.add hconst
  have h := hsum.sub hlin
  change HasDerivAt
    ((Real.log + fun _ : ℝ => (1 : ℝ)) - fun y : ℝ => m * y)
    (x⁻¹ - m) x
  exact h.congr_deriv (by ring)

/-- On `[lo, hi]` with `0 < lo ≤ hi`, scalar negative entropy is strongly
convex with modulus `1 / hi`. This is a one-dimensional curvature result, not
an operator-valued von Neumann entropy theorem. -/
theorem entropyPotential_strongConvexOn_Icc {lo hi : ℝ}
    (hlo : 0 < lo) (hlohi : lo ≤ hi) :
    StrongConvexOn (Set.Icc lo hi) (1 / hi) entropyPotential := by
  have hhi : 0 < hi := lt_of_lt_of_le hlo hlohi
  rw [strongConvexOn_iff_convex]
  have hnorm :
      (fun x : ℝ => entropyPotential x - (1 / hi) / 2 * ‖x‖ ^ 2) =
        shiftedEntropy (1 / hi) := by
    funext x
    simp [shiftedEntropy, Real.norm_eq_abs, sq_abs]
  rw [hnorm]
  have hlog_cont : ContinuousOn Real.log (Set.Icc lo hi) :=
    Real.continuousOn_log.mono (by
      intro x hx
      exact ne_of_gt (lt_of_lt_of_le hlo hx.1))
  have hcont : ContinuousOn (shiftedEntropy (1 / hi)) (Set.Icc lo hi) := by
    change ContinuousOn
      (fun x : ℝ => x * Real.log x - (1 / hi) / 2 * x ^ 2) (Set.Icc lo hi)
    exact (continuousOn_id.mul hlog_cont).sub
      (continuousOn_const.mul (continuousOn_id.pow 2))
  refine convexOn_of_hasDerivWithinAt2_nonneg
      (D := Set.Icc lo hi) (f := shiftedEntropy (1 / hi))
      (f' := fun x => Real.log x + 1 - (1 / hi) * x)
      (f'' := fun x => x⁻¹ - 1 / hi)
      (convex_Icc lo hi) hcont ?_ ?_ ?_
  · intro x hx
    have hx' : lo < x ∧ x < hi := by
      simpa only [interior_Icc, Set.mem_Ioo] using hx
    exact (hasDerivAt_shiftedEntropy (1 / hi) x
      (ne_of_gt (lt_trans hlo hx'.1))).hasDerivWithinAt
  · intro x hx
    have hx' : lo < x ∧ x < hi := by
      simpa only [interior_Icc, Set.mem_Ioo] using hx
    exact (hasDerivAt_shiftedEntropy_slope (1 / hi) x
      (ne_of_gt (lt_trans hlo hx'.1))).hasDerivWithinAt
  · intro x hx
    have hx' : lo < x ∧ x < hi := by
      simpa only [interior_Icc, Set.mem_Ioo] using hx
    have hxpos : 0 < x := lt_trans hlo hx'.1
    have hinv : 1 / hi ≤ 1 / x := one_div_le_one_div_of_le hxpos (le_of_lt hx'.2)
    simpa [one_div] using sub_nonneg.mpr hinv

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Squared Euclidean output size of a finite family of real constraint
functionals, indexed by one baryon constraint and `m` additional constraints. -/
def finiteConstraintEnergy {m : ℕ}
    (K : Fin (m + 1) → X →L[ℝ] ℝ) (x : X) : ℝ :=
  ∑ i : Fin (m + 1), (K i x) ^ 2

/-- Coordinatewise operator-norm control gives the corresponding bound on the
squared finite constraint output. -/
theorem finiteConstraintEnergy_le {m : ℕ}
    (K : Fin (m + 1) → X →L[ℝ] ℝ)
    (hK : ∀ i, ‖K i‖ ≤ 1) (x : X) :
    finiteConstraintEnergy K x ≤ (m + 1 : ℝ) * ‖x‖ ^ 2 := by
  unfold finiteConstraintEnergy
  calc
    ∑ i : Fin (m + 1), (K i x) ^ 2 ≤
        ∑ _i : Fin (m + 1), ‖x‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro i hi
      have hrow : ‖K i x‖ ≤ ‖x‖ := by
        calc
          ‖K i x‖ ≤ ‖K i‖ * ‖x‖ := (K i).le_opNorm x
          _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right (hK i) (norm_nonneg x)
          _ = ‖x‖ := one_mul _
      have habs : |K i x| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using hrow
      have hprod : 0 ≤ (‖x‖ - |K i x|) * (‖x‖ + |K i x|) :=
        mul_nonneg (sub_nonneg.mpr habs)
          (add_nonneg (norm_nonneg x) (abs_nonneg (K i x)))
      nlinarith [sq_abs (K i x)]
    _ = (m + 1 : ℝ) * ‖x‖ ^ 2 := by simp

/-- A sufficient strict PDHG quadratic step bound under the explicit
coordinate-functional norm hypotheses. With one baryon functional plus `m`
other constraints, the easily checked condition is `τ * σ * (m + 1) < 1`.
This bounds the finite constraint map's squared output; it does not assert
convergence of an optimization algorithm. -/
theorem pdhg_step_size_sufficient {m : ℕ}
    (K : Fin (m + 1) → X →L[ℝ] ℝ)
    (hK : ∀ i, ‖K i‖ ≤ 1) (τ σ : ℝ)
    (hτ : 0 < τ) (hσ : 0 < σ)
    (hstep : τ * σ * (m + 1 : ℝ) < 1) (x : X) (hx : x ≠ 0) :
    τ * σ * finiteConstraintEnergy K x < ‖x‖ ^ 2 := by
  have henergy := finiteConstraintEnergy_le K hK x
  have hτσ : 0 ≤ τ * σ := mul_nonneg (le_of_lt hτ) (le_of_lt hσ)
  have hxnorm : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  calc
    τ * σ * finiteConstraintEnergy K x ≤
        (τ * σ * (m + 1 : ℝ)) * ‖x‖ ^ 2 := by
      calc
        τ * σ * finiteConstraintEnergy K x ≤
            τ * σ * ((m + 1 : ℝ) * ‖x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left henergy hτσ
        _ = (τ * σ * (m + 1 : ℝ)) * ‖x‖ ^ 2 := by ring
    _ < 1 * ‖x‖ ^ 2 := mul_lt_mul_of_pos_right hstep hxnorm
    _ = ‖x‖ ^ 2 := one_mul _

end InfoGeometry.Optimization.FinitePDHGConstraintBound
