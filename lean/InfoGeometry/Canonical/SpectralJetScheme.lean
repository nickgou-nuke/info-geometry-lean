/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.DrazinCyclicModule
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.RingTheory.AdjoinRoot

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Canonical.SpectralJetScheme
open Polynomial
open InfoGeometry.Canonical.DrazinCyclicModule
open AlgebraicGeometry

variable (K : Type*) [Field K]

def jetIdeal (r : ℕ) : Ideal (Polynomial K) :=
  Ideal.span {(X ^ r : Polynomial K)}

/-- Coordinate ring of the length-r thickening of the origin. -/
abbrev JetAlgebra (r : ℕ) := Polynomial K ⧸ jetIdeal K r

/-- An actual native Mathlib affine scheme, not merely a set of eigenvalues. -/
def jetScheme (r : ℕ) : Scheme := Spec (CommRingCat.of (JetAlgebra K r))

def jetCoordinate (r : ℕ) : JetAlgebra K r :=
  Ideal.Quotient.mk (jetIdeal K r) X

theorem coordinate_nilpotent (r : ℕ) : jetCoordinate K r ^ r = 0 := by
  rw [jetCoordinate, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  unfold jetIdeal
  exact Ideal.subset_span (by simp)

theorem coordinate_ne_zero (r : ℕ) (hr : 1 < r) : jetCoordinate K r ≠ 0 := by
  intro h
  have hh : (X : Polynomial K) ∈ jetIdeal K r := Ideal.Quotient.eq_zero_iff_mem.mp h
  have hd : (X ^ r : Polynomial K) ∣ X := Ideal.mem_span_singleton.mp hh
  have hc := X_pow_dvd_iff.mp hd 1 hr
  simp at hc

/-- The nonzero nilpotent certifies nonreducedness for length at least two. -/
theorem has_nonzero_nilpotent (r : ℕ) (hr : 1 < r) :
    ∃ x : JetAlgebra K r, x ≠ 0 ∧ IsNilpotent x :=
  ⟨jetCoordinate K r, coordinate_ne_zero K r hr, ⟨r, coordinate_nilpotent K r⟩⟩

theorem jetAlgebra_finrank (r : ℕ) : Module.finrank K (JetAlgebra K r) = r := by
  change Module.finrank K (AdjoinRoot (X ^ r : Polynomial K)) = r
  rw [(AdjoinRoot.powerBasis' (monic_X_pow r : (X ^ r : Polynomial K).Monic)).finrank]
  simp

/-- Actual affine scheme centered at a prescribed spectral point. -/
def shiftedJetScheme (lambda : K) (r : ℕ) : Scheme :=
  Spec (CommRingCat.of (Polynomial K ⧸ Ideal.span {((X - C lambda) ^ r : Polynomial K)}))

variable {K} {A : Type*} [Ring A] [Algebra K A]

theorem synthesis_ker_eq_jetIdeal (W N : A) (r : ℕ) (hr : ExactOrder W N r) :
    (synthesis (K := K) W N).ker = (jetIdeal K r).restrictScalars K := by
  ext p
  change synthesis W N p = 0 ↔ p ∈ jetIdeal K r
  rw [jetIdeal, Ideal.mem_span_singleton]
  exact annihilator_divisibility W N r hr p

/-- First isomorphism theorem with the actual polynomial quotient carrier.
This is a linear equivalence, not an algebra equivalence on the range. -/
def jetRealization (W N : A) (r : ℕ) (hr : ExactOrder W N r) :
    JetAlgebra K r ≃ₗ[K] LinearMap.range (synthesis (K := K) W N) :=
  ((Submodule.Quotient.restrictScalarsEquiv K (jetIdeal K r)).symm).trans
    ((Submodule.quotEquivOfEq _ _ (synthesis_ker_eq_jetIdeal W N r hr).symm).trans
      (synthesis W N).quotKerEquivRange)

theorem cyclicRange_finrank (W N : A) (r : ℕ) (hr : ExactOrder W N r) :
    Module.finrank K (LinearMap.range (synthesis (K := K) W N)) = r := by
  rw [← (jetRealization W N r hr).finrank_eq, jetAlgebra_finrank]

/-- Translation of spectral coordinates through the polynomial functional
calculus. A spectral point is a supplied scalar, not a zeta zero assertion. -/
theorem shifted_synthesis (W N : A) (lambda : K) (p : Polynomial K) :
    synthesis W (N + algebraMap K A lambda) p =
      synthesis W N (p.comp (X + C lambda)) := by
  simp only [synthesis_apply, aeval_comp, map_add, aeval_X, aeval_C]

theorem shifted_synthesis_zero_iff (W N : A) (lambda : K) (r : ℕ)
    (hr : ExactOrder W N r) (p : Polynomial K) :
    synthesis W (N + algebraMap K A lambda) p = 0 ↔
      (X ^ r : Polynomial K) ∣ p.comp (X + C lambda) := by
  rw [shifted_synthesis]
  exact annihilator_divisibility W N r hr _

/-- Fixed-dimensional subspace carrier (set-level Grassmannian points).
No representability or scheme-valued family theorem is smuggled in. -/
def GrassmannPoint (r : ℕ) := {P : Submodule K A // Module.finrank K P = r}

def grassmannPoint (W N : A) (r : ℕ) (hr : ExactOrder W N r) :
    GrassmannPoint (K := K) (A := A) r :=
  ⟨LinearMap.range (synthesis W N), cyclicRange_finrank W N r hr⟩

end InfoGeometry.Canonical.SpectralJetScheme
