/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Analysis.LogOddsSimplexGeometry
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Logit density, the quadratic polynomial, and local chart identities

This file records elementary real identities attached to the coordinate
`s ↦ 4s(1-s)`, a local complex coordinate calculation at infinity, and the
one-dimensional Bernoulli Fisher pairing. It does not formalize Belyi's
theorem, dessins as embedded graphs, a logarithmic de Rham complex, modular
curves, Tate curves, or a connection with zeta zeros. The source of the real
logit and its derivative is the existing owner
`InfoGeometry.Analysis.LogOddsSimplexGeometry`.
-/

noncomputable section

namespace InfoGeometry.Canonical.BelyiLogitDessinBridge

open InfoGeometry.Analysis.LogOddsSimplexGeometry
open InfoGeometry.Canonical.AmariBinarySimplexBridge

/-- The degree-two polynomial `4s(1-s)` over the real numbers. -/
def quadraticBelyi (s : ℝ) : ℝ := 4 * (s * (1 - s))

/-- Its algebraic derivative coefficient. -/
def quadraticBelyiDeriv (s : ℝ) : ℝ := 4 * (1 - 2 * s)

theorem quadraticBelyi_at_zero : quadraticBelyi 0 = 0 := by
  simp [quadraticBelyi]

theorem quadraticBelyi_at_one : quadraticBelyi 1 = 0 := by
  simp [quadraticBelyi]

theorem quadraticBelyi_at_midpoint : quadraticBelyi (1 / 2) = 1 := by
  norm_num [quadraticBelyi]

/-- The distance in the target coordinate from `1` is a square centered at
the unique real critical point. -/
theorem quadraticBelyi_throat_identity (s : ℝ) :
    1 - quadraticBelyi s = 4 * (s - 1 / 2) ^ 2 := by
  unfold quadraticBelyi
  ring

theorem hasDerivAt_quadraticBelyi (s : ℝ) :
    HasDerivAt quadraticBelyi (quadraticBelyiDeriv s) s := by
  have hcomp0 := (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)
  have hcomp : HasDerivAt (fun x : ℝ => 1 - x) (-1) s := by
    convert hcomp0 using 1
    · funext x
      rfl
    · norm_num
  have hprod := (hasDerivAt_id s).mul hcomp
  convert hprod.const_mul 4 using 1
  · funext x
    change 4 * (x * (1 - x)) = _
    rfl
  · change 4 * (1 - 2 * s) = 4 * (1 * (1 - s) + s * -1)
    ring

/-- The real critical point of the quadratic polynomial is exactly `1/2`. -/
theorem quadraticBelyi_deriv_zero_iff (s : ℝ) :
    quadraticBelyiDeriv s = 0 ↔ s = 1 / 2 := by
  unfold quadraticBelyiDeriv
  constructor <;> intro h <;> linarith

/-- On the punctured interval, the pulled-back rational density is given by
the chain-rule expression. The extra factor `1/(1-2s)` is essential. -/
theorem quadraticBelyi_pullback_density (s : ℝ)
    (hs0 : s ≠ 0) (hs1 : s ≠ 1) (hshalf : s ≠ 1 / 2) :
    quadraticBelyiDeriv s /
        (quadraticBelyi s * (1 - quadraticBelyi s)) =
      1 / (s * (1 - s) * (1 - 2 * s)) := by
  have h1s : 1 - s ≠ 0 := by
    intro h
    apply hs1
    linarith
  have hmid : 1 - 2 * s ≠ 0 := by
    intro h
    apply hshalf
    linarith
  rw [quadraticBelyi_throat_identity]
  unfold quadraticBelyi quadraticBelyiDeriv
  field_simp [hs0, h1s, hmid]
  have hneg : 2 * s - 1 ≠ 0 := by
    intro h
    apply hmid
    linarith
  field_simp [hmid, hneg]
  <;> ring

/-- The pullback is not twice the original density: at `s=1/3` its factor is
three. This concrete value refutes the proposed doubling identity. -/
theorem quadraticBelyi_pullback_not_twice_density :
    (quadraticBelyiDeriv (1 / 3) /
      (quadraticBelyi (1 / 3) * (1 - quadraticBelyi (1 / 3)))) ≠
      2 * fisherMix (1 / 3) := by
  norm_num [quadraticBelyi, quadraticBelyiDeriv, fisherMix]

/-! ## The generic logarithmic pullback decomposition -/

variable {K : Type*} [Field K]

/-- Over any field, the pullback of the canonical three-punctured-sphere
density splits into its two simple logarithmic poles. This is pure rational
algebra; it constructs neither a Belyi map nor a logarithmic de Rham class. -/
theorem belyi_pullback_decomposition (β β' : K) (hβ0 : β ≠ 0) (hβ1 : β ≠ 1) :
    β' / (β * (1 - β)) = β' / β - β' / (β - 1) := by
  have hβ1' : β - 1 ≠ 0 := sub_ne_zero.mpr hβ1
  have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr (Ne.symm hβ1)
  have hProd : β * (1 - β) ≠ 0 := mul_ne_zero hβ0 h1β
  field_simp [hβ0, hβ1', h1β, hProd]
  ring

/-- Analytic companion: when a differentiable map lands in `(0,1)`, the
derivative of its logit equals the derivative numerator times the decomposed
density. Uses the existing `hasDerivAt_logit` of the log-odds owner. -/
theorem hasDerivAt_logit_comp {β : ℝ → ℝ} {β' x : ℝ}
    (hβ : HasDerivAt β β' x) (hx : β x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun y => Real.log (β y / (1 - β y)))
      (β' / (β x * (1 - β x))) x := by
  have hlog : HasDerivAt logit (1 / (β x * (1 - β x))) (β x) :=
    hasDerivAt_logit hx
  have hc : HasDerivAt (logit ∘ β) ((1 / (β x * (1 - β x))) * β') x :=
    HasDerivAt.comp x hlog hβ
  convert hc using 1
  · funext y
    simp [Function.comp_def, logit]
  · ring

/-- The logit density is positive on the real dessin interval. -/
theorem logit_density_positive {s : ℝ}
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) : 0 < fisherMix s :=
  fisherMix_pos hs

/-! ## The infinity chart and the one-dimensional Fisher pairing

The statements below concern the rational differential coefficient and the
Bernoulli metric in explicit coordinates.  They do not identify these objects
with dessins, modular curves, or IUT constructions.
-/

/-- Coefficient of the Belyi differential after changing to the local
coordinate `u = 1/s` at infinity. -/
def belyiInfinityCoefficient (u : ℂ) : ℂ := (1 - u)⁻¹

/-- In the chart `u = 1/s`, the pulled-back coefficient is `(1-u)⁻¹`.
The hypotheses ensure that the original affine formula is defined. -/
theorem belyi_infinity_chart_pullback (u : ℂ)
    (hu0 : u ≠ 0) (hu1 : u ≠ 1) :
    (-(u ^ 2)⁻¹) * ((u⁻¹) * (1 - u⁻¹))⁻¹ = belyiInfinityCoefficient u := by
  unfold belyiInfinityCoefficient
  field_simp [hu0, hu1]
  <;> ring

/-- The transformed coefficient is complex differentiable at the chart origin,
with value `1`; this is the local regularity statement at `s = ∞`. -/
theorem hasDerivAt_belyiInfinityCoefficient_at_zero :
    HasDerivAt belyiInfinityCoefficient 1 0 := by
  have hden : (1 : ℂ) - 0 ≠ 0 := by norm_num
  have h := ((hasDerivAt_const (0 : ℂ) (1 : ℂ)).sub
    (hasDerivAt_id (0 : ℂ))).inv hden
  convert h using 1
  · funext u
    simp [belyiInfinityCoefficient]
  · norm_num

/-- The local coefficient is nonzero and finite at the chart origin. -/
theorem belyi_infinity_chart_value : belyiInfinityCoefficient 0 = 1 := by
  simp [belyiInfinityCoefficient]

/-- In the affine chart near zero, the coefficient splits into its simple
principal part and a regular summand. This identity specifies the local
residue coefficient without assuming a global residue theorem. -/
theorem belyi_density_decomposition_at_zero (s : ℂ)
    (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    (s * (1 - s))⁻¹ = s⁻¹ + (1 - s)⁻¹ := by
  field_simp [hs0, (sub_ne_zero.mpr (Ne.symm hs1))]
  <;> ring

/-- In the local coordinate `v=s-1` at one, the coefficient has principal
part `-1/v` and regular summand `1/(1+v)`. -/
theorem belyi_density_decomposition_at_one (v : ℂ)
    (hv0 : v ≠ 0) (hv1 : v ≠ -1) :
    ((1 + v) * (1 - (1 + v)))⁻¹ = -v⁻¹ + (1 + v)⁻¹ := by
  have hden : 1 + v ≠ 0 := by
    intro h
    apply hv1
    linear_combination h
  field_simp [hv0, hden]
  <;> ring

/-- Evaluation of the logit differential on a tangent scalar. -/
def logitOneFormEval (s v : ℝ) : ℝ := deriv logit s * v

/-- The one-dimensional Bernoulli Fisher metric evaluated on two tangent
scalars. -/
def bernoulliFisherMetricEval (s v w : ℝ) : ℝ := fisherMix s * v * w

/-- The mixture-coordinate differential evaluated on a tangent scalar. -/
def mixtureOneFormEval (_s v : ℝ) : ℝ := v

/-- The Fisher bilinear form factors as the logit differential paired with the
mixture-coordinate differential.  This is an evaluation identity for the
one-dimensional Bernoulli model. -/
theorem fisher_metric_eval_eq_logit_mixture_pairing {s : ℝ}
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) (v w : ℝ) :
    bernoulliFisherMetricEval s v w =
      logitOneFormEval s v * mixtureOneFormEval s w := by
  unfold bernoulliFisherMetricEval logitOneFormEval mixtureOneFormEval
  rw [(hasDerivAt_logit hs).deriv]
  simp [fisherMix]

/-- The one-dimensional Fisher pairing is symmetric in its tangent inputs. -/
theorem bernoulliFisherMetricEval_comm {s v w : ℝ} :
    bernoulliFisherMetricEval s v w = bernoulliFisherMetricEval s w v := by
  simp [bernoulliFisherMetricEval, mul_comm, mul_left_comm]

/-- On the open probability interval, the Fisher quadratic form is strictly
positive on every nonzero tangent scalar. -/
theorem bernoulliFisherMetricEval_pos {s v : ℝ}
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hv : v ≠ 0) :
    0 < bernoulliFisherMetricEval s v v := by
  rw [show bernoulliFisherMetricEval s v v = fisherMix s * v ^ 2 by
    simp [bernoulliFisherMetricEval, pow_two, mul_assoc]]
  exact mul_pos (fisherMix_pos hs) (sq_pos_of_ne_zero hv)

end InfoGeometry.Canonical.BelyiLogitDessinBridge
