/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Physics.PrimeOperatorCurvatureJet
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Physics.MellinPrimeJetSynthesis
open InfoGeometry.Physics.PrimeOperatorCurvatureJet
open scoped BigOperators

/-- Centered additive Mellin exponential, with logarithmic length u. -/
def exponentialKernel (z : ℂ) (u : ℝ) : ℂ :=
  Complex.exp ((z - (1/2 : ℂ)) * (u : ℂ))

/-- Unnormalized derivatives of the finite exponential kernel. -/
def exponentialDerivative (z : ℂ) (u : ℝ) (j : ℕ) : ℂ :=
  (u : ℂ)^j * exponentialKernel z u

theorem kernel_hasDerivAt (z : ℂ) (u : ℝ) :
    HasDerivAt (fun w : ℂ => exponentialKernel w u)
      (exponentialDerivative z u 1) z := by
  have h := (((hasDerivAt_id z).sub_const (1/2 : ℂ)).mul_const (u : ℂ)).cexp
  simpa [exponentialKernel, exponentialDerivative, mul_comm] using h

/-- All orders are certified by a derivative recurrence. -/
theorem exponentialDerivative_succ (z : ℂ) (u : ℝ) (j : ℕ) :
    HasDerivAt (fun w : ℂ => exponentialDerivative w u j)
      (exponentialDerivative z u (j+1)) z := by
  have h := (kernel_hasDerivAt z u).const_mul ((u : ℂ)^j)
  simpa [exponentialDerivative, pow_succ, mul_assoc] using h

/-- Normalized Taylor coefficient of the entire exponential kernel.
The factorial is included, not applied a second time to jetSynthesis. -/
def exponentialCoefficient (z : ℂ) (u : ℝ) (j : ℕ) : ℂ :=
  (u : ℂ)^j / (j.factorial : ℂ) * exponentialKernel z u

theorem coefficient_zero (z : ℂ) (u : ℝ) :
    exponentialCoefficient z u 0 = exponentialKernel z u := by
  simp [exponentialCoefficient]

theorem kernel_reflection (z : ℂ) (u : ℝ) :
    exponentialKernel (1-z) u = exponentialKernel z (-u) := by
  unfold exponentialKernel
  congr 1
  push_cast
  ring

theorem coefficient_reflection (z : ℂ) (u : ℝ) (j : ℕ) :
    exponentialCoefficient (1-z) u j =
      (-1 : ℂ)^j * exponentialCoefficient z (-u) j := by
  simp only [exponentialCoefficient, kernel_reflection, Complex.ofReal_neg]
  have hneg : (-(u : ℂ)) ^ j = (-1 : ℂ) ^ j * (u : ℂ) ^ j := by
    rw [← mul_pow, neg_one_mul]
  have h : (-1 : ℂ) ^ j * (-1) ^ j = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  rw [hneg]
  calc
    _ = ((-1 : ℂ) ^ j * (-1) ^ j) *
        ((u : ℂ) ^ j / (j.factorial : ℂ) * exponentialKernel z (-u)) := by
      rw [h, one_mul]
    _ = _ := by ring

/-- Signed finite prime-power functional applied to an exponential jet.
The half-density and explicit-formula minus sign are inherited from the owner.
This is a particular finite exponential probe, not the global Weil formula. -/
def primeCoefficient (s : Finset (ℕ × ℕ)) (z : ℂ) (j : ℕ) : ℂ :=
  finitePrimeContribution s (fun u => exponentialCoefficient z u j)

theorem primeCoefficient_reflection (s : Finset (ℕ × ℕ)) (z : ℂ) (j : ℕ) :
    primeCoefficient s (1-z) j = (-1 : ℂ)^j * primeCoefficient s z j := by
  unfold primeCoefficient finitePrimeContribution
  rw [mul_neg, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro pm _
  simp only [primePowerShift, coefficient_reflection, neg_neg]
  ring

variable {n I : Type*} [Fintype n] [DecidableEq n] [Fintype I]

/-- Finite packet synthesis using actual finite Mellin exponential
coefficients and the existing curvature-jet owner. -/
def packetSynthesis (s : Finset (ℕ × ℕ)) (rho : I → ℂ)
    (Gamma Omega N Q : I → Matrix n n ℂ) (k : I → ℕ) :
    (I → ℂ) →ₗ[ℂ] Matrix n n ℂ where
  toFun v := ∑ i, v i • jetSynthesis (Gamma i) (Omega i) (N i) (Q i)
    (primeCoefficient s (rho i)) (k i)
  map_add' v w := by
    simp [add_smul, Finset.sum_add_distrib]
  map_smul' a v := by
    simp [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

theorem packet_cutoff_stable (s : Finset (ℕ × ℕ)) (rho : I → ℂ)
    (Gamma Omega N Q : I → Matrix n n ℂ) (k r : I → ℕ)
    (hn : ∀ i, (N i)^(k i)=0) :
    packetSynthesis s rho Gamma Omega N Q (fun i => k i + r i) =
      packetSynthesis s rho Gamma Omega N Q k := by
  apply LinearMap.ext
  intro v
  change (∑ i, v i • jetSynthesis (Gamma i) (Omega i) (N i) (Q i)
      (primeCoefficient s (rho i)) (k i+r i)) =
    ∑ i, v i • jetSynthesis (Gamma i) (Omega i) (N i) (Q i)
      (primeCoefficient s (rho i)) (k i)
  apply Finset.sum_congr rfl
  intro i _
  rw [jetSynthesis_stable _ _ _ _ _ _ (hn i) (r i)]

end InfoGeometry.Physics.MellinPrimeJetSynthesis
