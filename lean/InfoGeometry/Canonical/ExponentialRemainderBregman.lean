/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib

set_option autoImplicit false

namespace InfoGeometry.Canonical.ExponentialRemainderBregman

/-- The elementary scalar convexity remainder of the exponential,
`e^x - 1 - x >= 0`, the scalar inequality that lifts (by spectral
calculus) to positivity of Araki relative entropy. -/
theorem exp_sub_one_sub_self_nonneg (x : ℝ) :
    0 ≤ Real.exp x - 1 - x := by
  have h := Real.add_one_le_exp x
  linarith

/-- The nonnegative quadratic kernel `(e^x - 1 - x) / x^2 >= 0`, whose
symmetrization across eigenvalue ratios produces the BKM logarithmic mean. -/
theorem exp_remainder_kernel_nonneg (x : ℝ) :
    0 ≤ (Real.exp x - 1 - x) / x ^ 2 := by
  apply div_nonneg (exp_sub_one_sub_self_nonneg x) (sq_nonneg x)

/-- The scalar Bregman remainder of the exponential generator,
`e^y - e^x - e^x (y - x) >= 0`, is nonnegative by convexity of `exp`. This
scalar statement alone does not identify a trace remainder with Araki relative
entropy. -/
theorem exp_bregman_nonneg (x y : ℝ) :
    0 ≤ Real.exp y - Real.exp x - Real.exp x * (y - x) := by
  have h := exp_sub_one_sub_self_nonneg (y - x)
  have hexp : 0 ≤ Real.exp x := (Real.exp_pos x).le
  have heq : Real.exp y = Real.exp x * Real.exp (y - x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [heq]
  have hfactor :
      Real.exp x * Real.exp (y - x) - Real.exp x - Real.exp x * (y - x) =
        Real.exp x * (Real.exp (y - x) - 1 - (y - x)) := by
    ring
  rw [hfactor]
  exact mul_nonneg hexp h

/-- Vanishing of the remainder at first order: the Bregman remainder and its
gradient in `y` vanish at `y = x`, so the leading term is quadratic. -/
theorem exp_bregman_self (x : ℝ) :
    Real.exp x - Real.exp x - Real.exp x * (x - x) = 0 := by
  ring

/-- Classical relative entropy of two positive finite probability vectors. -/
noncomputable def finiteClassicalRelativeEntropy {ι : Type*} [Fintype ι]
    (p q : ι → ℝ) : ℝ :=
  ∑ i, p i * Real.log (p i / q i)

/-- The exponential-remainder expression for a positive finite probability
pair, written in logarithmic likelihood-ratio coordinates. -/
noncomputable def finiteClassicalExpRemainder {ι : Type*} [Fintype ι]
    (p q : ι → ℝ) : ℝ :=
  ∑ i, p i *
    (Real.exp (-Real.log (p i / q i)) - 1 + Real.log (p i / q i))

/-- Exact normalized finite-classical identity: the exponential remainder
sums to relative entropy because the probability masses have equal total mass. -/
theorem finiteClassicalRelativeEntropy_eq_expRemainder
    {ι : Type*} [Fintype ι] (p q : ι → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hp_sum : ∑ i, p i = 1) (hq_sum : ∑ i, q i = 1) :
    finiteClassicalRelativeEntropy p q = finiteClassicalExpRemainder p q := by
  unfold finiteClassicalRelativeEntropy finiteClassicalExpRemainder
  have hterm (i : ι) :
      p i * (Real.exp (-Real.log (p i / q i)) - 1 + Real.log (p i / q i)) =
        p i * Real.log (p i / q i) + (q i - p i) := by
    have hratio : 0 < p i / q i := div_pos (hp i) (hq i)
    have hpne : p i ≠ 0 := (hp i).ne'
    have hexp : Real.exp (-Real.log (p i / q i)) = q i / p i := by
      rw [Real.exp_neg, Real.exp_log hratio]
      field_simp
    rw [hexp]
    field_simp
    ring
  symm
  calc
    ∑ i, p i * (Real.exp (-Real.log (p i / q i)) - 1 + Real.log (p i / q i))
        = ∑ i, (p i * Real.log (p i / q i) + (q i - p i)) :=
          Finset.sum_congr rfl (fun i _ => hterm i)
    _ = (∑ i, p i * Real.log (p i / q i)) + ((∑ i, q i) - ∑ i, p i) := by
          simp [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    _ = ∑ i, p i * Real.log (p i / q i) := by rw [hq_sum, hp_sum]; ring

/-- Positivity of the finite classical relative entropy follows from its exact
exponential-remainder representation. This is a commuting finite-state result,
not a noncommutative or type-III Araki theorem. -/
theorem finiteClassicalRelativeEntropy_nonneg
    {ι : Type*} [Fintype ι] (p q : ι → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hp_sum : ∑ i, p i = 1) (hq_sum : ∑ i, q i = 1) :
    0 ≤ finiteClassicalRelativeEntropy p q := by
  rw [finiteClassicalRelativeEntropy_eq_expRemainder p q hp hq hp_sum hq_sum]
  unfold finiteClassicalExpRemainder
  apply Finset.sum_nonneg
  intro i hi
  have hscalar := exp_sub_one_sub_self_nonneg (-Real.log (p i / q i))
  have hp_nonneg : 0 ≤ p i := (hp i).le
  nlinarith

end InfoGeometry.Canonical.ExponentialRemainderBregman
