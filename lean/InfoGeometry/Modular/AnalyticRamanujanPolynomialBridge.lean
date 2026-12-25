/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.NumberTheory.ModularForms.RamanujanFormula
import InfoGeometry.PureMath.OperatorQuasiModularDerivations

set_option autoImplicit false

/-!
# Analytic evaluation of the Ramanujan polynomial derivation

This file relates the polynomial derivation on `ℂ[e₂,e₄,e₆]` to the actual
holomorphic Eisenstein series on the upper half-plane.  The evaluation map is
proved to intertwine the algebraic Ramanujan derivation with Mathlib's
normalized complex derivative.  No q-series or modular transformation law is
postulated here: the generator identities are Mathlib's Ramanujan formulas.
-/

noncomputable section

namespace InfoGeometry.Modular.AnalyticRamanujanPolynomialBridge

open UpperHalfPlane EisensteinSeries Derivative
open scoped ModularForm Manifold
open InfoGeometry.PureMath.OperatorQuasiModularDerivations

private def generatorValues (z : ℍ) : Fin 3 → ℂ :=
  Fin.cases (EisensteinSeries.E2 z)
    (Fin.cases (ModularForm.E₄ z) fun _ => ModularForm.E₆ z)

@[simp] private lemma generatorValues_zero (z : ℍ) :
    generatorValues z 0 = EisensteinSeries.E2 z := rfl

@[simp] private lemma generatorValues_one (z : ℍ) :
    generatorValues z 1 = ModularForm.E₄ z := rfl

@[simp] private lemma generatorValues_two (z : ℍ) :
    generatorValues z 2 = ModularForm.E₆ z := rfl

/-- Evaluate a polynomial in three formal generators at the genuine
Eisenstein series `E₂`, `E₄`, and `E₆`. -/
def evaluateAtEisenstein (p : QuasiModPoly ℂ) : ℍ → ℂ :=
  MvPolynomial.aeval (fun i : Fin 3 => fun z : ℍ => generatorValues z i) p

@[simp] private lemma evaluateAtEisenstein_C (a : ℂ) :
    evaluateAtEisenstein (MvPolynomial.C a) = fun _ : ℍ => a := by
  ext z
  simp [evaluateAtEisenstein]

@[simp] private lemma evaluateAtEisenstein_add (p q : QuasiModPoly ℂ) :
    evaluateAtEisenstein (p + q) = evaluateAtEisenstein p + evaluateAtEisenstein q := by
  simp [evaluateAtEisenstein]

@[simp] private lemma evaluateAtEisenstein_mul (p q : QuasiModPoly ℂ) :
    evaluateAtEisenstein (p * q) = evaluateAtEisenstein p * evaluateAtEisenstein q := by
  simp [evaluateAtEisenstein]

@[simp] private lemma evaluateAtEisenstein_sub (p q : QuasiModPoly ℂ) :
    evaluateAtEisenstein (p - q) = evaluateAtEisenstein p - evaluateAtEisenstein q := by
  simp [evaluateAtEisenstein]

@[simp] private lemma evaluateAtEisenstein_smul (c : ℂ) (p : QuasiModPoly ℂ) :
    evaluateAtEisenstein (c • p) = fun z => c * evaluateAtEisenstein p z := by
  ext z
  simp [evaluateAtEisenstein, Algebra.smul_def]

@[simp] private lemma evaluateAtEisenstein_X (i : Fin 3) :
    evaluateAtEisenstein (MvPolynomial.X i) = fun z => generatorValues z i := by
  simp [evaluateAtEisenstein]

private lemma generatorValues_mdifferentiable (i : Fin 3) :
    MDiff (fun z : ℍ => generatorValues z i) := by
  fin_cases i
  · simpa using E2_mdifferentiable
  · exact ModularForm.E₄.holo'
  · exact ModularForm.E₆.holo'

private lemma generatorValues_derivative (i : Fin 3) :
    D (fun z : ℍ => generatorValues z i) =
      evaluateAtEisenstein (ramanujanDeriv (MvPolynomial.X i)) := by
  fin_cases i
  · ext z
    have hx : MvPolynomial.X 0 = e2 (K := ℂ) := rfl
    change D EisensteinSeries.E2 z = evaluateAtEisenstein
      (ramanujanDeriv (MvPolynomial.X 0)) z
    rw [normalizedDerivOfComplex_E₂, hx, ramanujan_e2]
    simp [evaluateAtEisenstein, e2, e4]
  · ext z
    have hx : MvPolynomial.X 1 = e4 (K := ℂ) := rfl
    change D ModularForm.E₄ z = evaluateAtEisenstein
      (ramanujanDeriv (MvPolynomial.X 1)) z
    rw [normalizedDerivOfComplex_E₄, hx, ramanujan_e4]
    simp [evaluateAtEisenstein, e2, e4, e6]
  · ext z
    have hx : MvPolynomial.X 2 = e6 (K := ℂ) := rfl
    change D ModularForm.E₆ z = evaluateAtEisenstein
      (ramanujanDeriv (MvPolynomial.X 2)) z
    rw [normalizedDerivOfComplex_E₆, hx, ramanujan_e6]
    simp [evaluateAtEisenstein, e2, e4, e6]

/-- Every polynomial evaluation is holomorphic on the upper half-plane. -/
theorem evaluateAtEisenstein_mdifferentiable (p : QuasiModPoly ℂ) :
    MDiff (evaluateAtEisenstein p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
      simpa using (mdifferentiable_const : MDiff (fun _ : ℍ => a))
  | add p q hp hq =>
      simpa using hp.add hq
  | mul_X p i hp =>
      have hi := generatorValues_mdifferentiable i
      simpa using hp.mul hi

/-- The analytic realization of the polynomial Ramanujan derivation is the
normalized complex derivative of the evaluated polynomial. -/
theorem normalizedDerivative_evaluateAtEisenstein (p : QuasiModPoly ℂ) :
    D (evaluateAtEisenstein p) =
      evaluateAtEisenstein (ramanujanDeriv p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
      have hzero : ramanujanDeriv (MvPolynomial.C a) = 0 :=
        (ramanujanDeriv (K := ℂ)).map_algebraMap a
      rw [show evaluateAtEisenstein (MvPolynomial.C a) = (fun _ : ℍ => a) by
        simp, hzero]
      exact normalizedDerivOfComplex_const a
  | add p q hp hq =>
      rw [evaluateAtEisenstein_add]
      rw [normalizedDerivOfComplex_add _ _
        (evaluateAtEisenstein_mdifferentiable p)
        (evaluateAtEisenstein_mdifferentiable q), hp, hq]
      rw [(ramanujanDeriv (K := ℂ)).map_add]
      simp [evaluateAtEisenstein]
  | mul_X p i hp =>
      have hP := evaluateAtEisenstein_mdifferentiable p
      have hXi := generatorValues_mdifferentiable i
      have heval : evaluateAtEisenstein (p * MvPolynomial.X i) =
          evaluateAtEisenstein p * (fun z => generatorValues z i) := by
        rw [evaluateAtEisenstein_mul, evaluateAtEisenstein_X]
      rw [heval]
      rw [normalizedDerivOfComplex_mul _ _ hP hXi, hp,
        generatorValues_derivative i]
      rw [Derivation.leibniz]
      simp only [smul_eq_mul]
      rw [evaluateAtEisenstein_add, evaluateAtEisenstein_mul,
        evaluateAtEisenstein_mul, evaluateAtEisenstein_X]
      ext z
      simp only [Pi.add_apply, Pi.mul_apply]
      ring

/-- Evaluation transports the algebraic Serre correction to Mathlib's
analytic Serre derivative on the upper half-plane. -/
theorem evaluate_serreDeriv (k : ℂ) (p : QuasiModPoly ℂ) :
    evaluateAtEisenstein (serreDeriv k p) =
      Derivative.serreDerivative k (evaluateAtEisenstein p) := by
  unfold serreDeriv
  rw [evaluateAtEisenstein_sub, evaluateAtEisenstein_smul,
    evaluateAtEisenstein_mul]
  unfold Derivative.serreDerivative
  rw [normalizedDerivative_evaluateAtEisenstein]
  ext z
  simp [e2]
  ring

end InfoGeometry.Modular.AnalyticRamanujanPolynomialBridge

#print axioms InfoGeometry.Modular.AnalyticRamanujanPolynomialBridge.evaluateAtEisenstein_mdifferentiable
#print axioms InfoGeometry.Modular.AnalyticRamanujanPolynomialBridge.normalizedDerivative_evaluateAtEisenstein
#print axioms InfoGeometry.Modular.AnalyticRamanujanPolynomialBridge.evaluate_serreDeriv

end
