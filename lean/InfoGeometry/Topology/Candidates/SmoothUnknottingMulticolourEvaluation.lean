/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Topology.SmoothUnknottingObstruction
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

set_option autoImplicit false

/-!
# Algebraic independence of marked collar values

This file proves algebraic statements about the parallel-pair values from
algebraic independence of the parameters. It does not construct the
manuscript's skein-lasagna module or an evaluation map.
-/

namespace InfoGeometry.Topology.Candidates.SmoothUnknottingMulticolourEvaluation

variable {ι K : Type*}
  [Field K] [Algebra ℂ K]

/-- The value assigned in the manuscript to parallel pairs in finitely many
marked collars. -/
def collarPairProduct [Fintype ι] (u : ι → K) (m : ι → ℕ) : K :=
  ∏ i, (u i + (u i)⁻¹) ^ (2 * m i)

/-- The value of one parallel pair in a specified collar. -/
def collarPairValue (u : ι → K) (i : ι) : K :=
  (u i + (u i)⁻¹) ^ 2

/-- Algebraic independence makes the single-pair values of distinct collars
distinct. The proof clears the two reciprocal denominators and uses a
multivariate polynomial that evaluates to one at a suitable point. -/
theorem collarPairValue_ne_of_ne
    (u : ι → K) (hind : AlgebraicIndependent ℂ u) {i j : ι}
    (hij : i ≠ j) : collarPairValue u i ≠ collarPairValue u j := by
  classical
  intro hvalue
  let p : MvPolynomial ι ℂ :=
    (MvPolynomial.X i ^ 2 + 1) ^ 2 * MvPolynomial.X j ^ 2 -
      (MvPolynomial.X j ^ 2 + 1) ^ 2 * MvPolynomial.X i ^ 2
  have hp : p ≠ 0 := by
    intro hp0
    have heval := congrArg
      (MvPolynomial.eval (fun k : ι => if k = i then 0 else 1)) hp0
    have heq : j = i := by simpa [p] using heval
    exact hij heq.symm
  have hui : u i ≠ 0 := (hind.transcendental i).ne_zero
  have huj : u j ≠ 0 := (hind.transcendental j).ne_zero
  have hcross :
      ((u i + (u i)⁻¹) ^ 2) * (u i) ^ 2 * (u j) ^ 2 =
        ((u j + (u j)⁻¹) ^ 2) * (u i) ^ 2 * (u j) ^ 2 := by
    exact congrArg (fun x : K => x * (u i) ^ 2 * (u j) ^ 2) hvalue
  have hpolyEval : MvPolynomial.aeval u p = 0 := by
    field_simp [hui, huj] at hcross
    have hEq : ((u i) ^ 2 + 1) ^ 2 * (u j) ^ 2 =
        ((u j) ^ 2 + 1) ^ 2 * (u i) ^ 2 := by
      linear_combination hcross
    simpa [p] using (sub_eq_zero.mpr hEq)
  have hp0 := hind.eq_zero_of_aeval_eq_zero p hpolyEval
  exact hp hp0

/-- A nonempty collar multiplicity gives a value outside the base field. The
proof clears the reciprocal denominators and uses algebraic independence on a
multivariate polynomial whose constant term is one. -/
theorem collarPairProduct_ne_algebraMap
    [Fintype ι]
    (u : ι → K) (m : ι → ℕ)
    (hind : AlgebraicIndependent ℂ u)
    (hm : ∃ i, 0 < m i) (c : ℂ) :
    collarPairProduct u m ≠ algebraMap ℂ K c := by
  classical
  intro hvalue
  let p : MvPolynomial ι ℂ :=
    (∏ i, (MvPolynomial.X i ^ 2 + 1) ^ (2 * m i)) -
      MvPolynomial.C c * ∏ i, (MvPolynomial.X i) ^ (2 * m i)
  have hp : p ≠ 0 := by
    intro hp0
    have heval := congrArg (MvPolynomial.eval (fun _ : ι => 0)) hp0
    have hprod : ∏ i : ι, (0 : ℂ) ^ (2 * m i) = 0 := by
      obtain ⟨i, hi⟩ := hm
      rw [Finset.prod_eq_zero (Finset.mem_univ i)]
      exact zero_pow (by omega)
    simp [p, hprod] at heval
  have hcoord : ∀ i : ι,
      (u i + (u i)⁻¹) ^ (2 * m i) * (u i) ^ (2 * m i) =
        ((u i) ^ 2 + 1) ^ (2 * m i) := by
    intro i
    have hu : u i ≠ 0 := (hind.transcendental i).ne_zero
    have hbase : (u i + (u i)⁻¹) * u i = (u i) ^ 2 + 1 := by
      field_simp [hu]
    rw [← mul_pow, hbase]
  have hclear :
      (∏ i, ((u i) ^ 2 + 1) ^ (2 * m i)) =
        algebraMap ℂ K c * ∏ i, (u i) ^ (2 * m i) := by
    calc
      (∏ i, ((u i) ^ 2 + 1) ^ (2 * m i)) =
          ∏ i, ((u i + (u i)⁻¹) ^ (2 * m i) * (u i) ^ (2 * m i)) := by
            exact Finset.prod_congr rfl (fun i _ => (hcoord i).symm)
      _ = collarPairProduct u m * ∏ i, (u i) ^ (2 * m i) := by
            simpa [collarPairProduct] using
              (Finset.prod_mul_distrib (s := Finset.univ)
                (f := fun i => (u i + (u i)⁻¹) ^ (2 * m i))
                (g := fun i => (u i) ^ (2 * m i)))
      _ = algebraMap ℂ K c * ∏ i, (u i) ^ (2 * m i) := by rw [hvalue]
  have heval : MvPolynomial.aeval u p = 0 := by
    simp only [p, map_sub, map_prod, map_add, map_pow, MvPolynomial.aeval_X,
      map_one, MvPolynomial.aeval_C, map_mul]
    exact sub_eq_zero.mpr hclear
  have hp0 := hind.eq_zero_of_aeval_eq_zero p heval
  exact hp hp0

/-- Over the algebraically closed field `ℂ`, a nonempty multicolour
parallel-pair value is transcendental, since it is not a complex scalar. -/
theorem collarPairProduct_transcendental
    [Fintype ι]
    (u : ι → K) (m : ι → ℕ)
    (hind : AlgebraicIndependent ℂ u)
    (hm : ∃ i, 0 < m i) :
    Transcendental ℂ (collarPairProduct u m) := by
  classical
  intro halg
  let L : IntermediateField ℂ K := IntermediateField.adjoin ℂ {collarPairProduct u m}
  have hL : Algebra.IsAlgebraic ℂ L :=
    IntermediateField.isAlgebraic_adjoin (fun x hx => by
      rw [Set.mem_singleton_iff] at hx
      subst x
      exact halg.isIntegral)
  have hbot : L = ⊥ :=
    @IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic ℂ K _ _ _ _ L hL
  have hmem : collarPairProduct u m ∈ L :=
    IntermediateField.mem_adjoin_simple_self ℂ _
  rw [hbot, IntermediateField.mem_bot] at hmem
  obtain ⟨c, hc⟩ := hmem
  exact collarPairProduct_ne_algebraMap u m hind hm c hc.symm

end InfoGeometry.Topology.Candidates.SmoothUnknottingMulticolourEvaluation
