/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.PrimeKleinCurvatureForms
import InfoGeometry.Canonical.PrimePairCurvatureExamples
import InfoGeometry.Canonical.KleinBerezinianVectorBundleCore

noncomputable section
namespace InfoGeometry.Canonical.ArithmeticKleinQuantizationDescent

open InfoGeometry.Canonical.PrimeExponentialHessian
open InfoGeometry.Canonical.PrimeKleinCurvatureForms
open InfoGeometry.Canonical.KleinIntegralLatticeQuantization
open InfoGeometry.Canonical.KleinPresentedGroup
open InfoGeometry.Canonical.KleinBerezinianCocycle
open InfoGeometry.Canonical.KleinPinMultiplierComparison
open InfoGeometry.Canonical.KleinGlobalBerezinianDescent
open InfoGeometry.Canonical.KleinBerezinianVectorBundleCore
open StrictFactor

/-- Actual initial prime cutoff, not a generic finite set with no arithmetic
interpretation. N≥3 guarantees the nondegeneracy witnesses 2 and 3. -/
def primeCutoff (N : ℕ) (hN : 3 ≤ N) : PrimeFamily where
  primes := (Finset.range (N+1)).filter Nat.Prime
  prime_mem p hp := (Finset.mem_filter.mp hp).2
  distinct := by
    refine ⟨2, ?_, 3, ?_, by decide⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by decide⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by decide⟩

/-- The locally differentiated dual potential agrees with the actual
Legendre–Fenchel supremum on the attainable expectation coordinates. -/
theorem fenchel_sup_eq (P : PrimeFamily) (t : ℝ) :
    sSup (Set.range (fun x : ℝ => x * P.mean t - P.potential x)) =
      P.dualPotential (P.mean t) := by
  rw [P.dual_at_mean]
  apply IsGreatest.csSup_eq
  refine ⟨⟨t, rfl⟩, ?_⟩
  rintro y ⟨x, rfl⟩
  exact P.fenchel_maximum t x

variable {X ι : Type*} [MulAction KleinGroup X]

/-- At specified integral lattice degrees, the graded arithmetic boundary
period matches the topology iff the binary obstruction can be removed.
A period matching hypothesis is required; it is not derived from
convexity of the prime potential. -/
theorem quantized_descent_iff [Nonempty X] (P Q : PrimeFamily)
    (lo hi width unit : ℝ) (hu : unit ≠ 0) (k l : ℤ)
    (E : ProjectiveFactor X (canonical (k : F₂)))
    (O : ProjectiveFactor X (canonical (l : F₂)))
    (hperiod : boundaryFlux P Q lo hi width = unit * ((torusPeriod k - torusPeriod l : ℤ) : ℝ)) :
    (∃ f : KleinGroup → F₂, ∀ g h x,
      corrected (berFactor E O) f g (h • x) * corrected (berFactor E O) f h x =
      corrected (berFactor E O) f (g * h) x) ↔
      ∃ n : ℤ, boundaryFlux P Q lo hi width = unit * (4 * (n : ℝ)) := by
  rw [ber_rephase_iff, canonical_defect, canonical_defect]
  exact (kleinClass_eq_iff _ _).symm.trans
    (quantized_boundary_compatibility P Q lo hi width unit hu k l hperiod)

/-- The degree equality needed by the previous actual vector bundle
constructor is deduced from lattice matching and fourfold cover period. -/
theorem matched_defect (P Q : PrimeFamily) (lo hi width unit : ℝ)
    (hu : unit ≠ 0) (k l : ℤ)
    (hperiod : boundaryFlux P Q lo hi width = unit * ((torusPeriod k - torusPeriod l : ℤ) : ℝ))
    (h4 : ∃ n : ℤ, boundaryFlux P Q lo hi width = unit * (4 * (n : ℝ))) :
    defect (canonical (k : F₂)) = defect (canonical (l : F₂)) := by
  rw [canonical_defect, canonical_defect]
  exact (kleinClass_eq_iff _ _).1
    ((quantized_boundary_compatibility P Q lo hi width unit hu k l hperiod).2 h4)

/-- Native topological bundle after the supplied arithmetic period and
geometric transition data meet the integral Klein compatibility test. -/
def quantizedBerezinianCore [TopologicalSpace X] (A : Atlas X ι)
    (P Q : PrimeFamily) (lo hi width unit : ℝ) (hu : unit ≠ 0) (k l : ℤ)
    (E : ProjectiveFactor X (canonical (k : F₂)))
    (O : ProjectiveFactor X (canonical (l : F₂)))
    (hperiod : boundaryFlux P Q lo hi width = unit * ((torusPeriod k - torusPeriod l : ℤ) : ℝ))
    (h4 : ∃ n : ℤ, boundaryFlux P Q lo hi width = unit * (4 * (n : ℝ)))
    (hdeck : ∀ (f : KleinGroup → ℝ) i j,
      ContinuousOn (fun x => f (A.deck i j x)) (A.baseSet i ∩ A.baseSet j))
    (hE : ∀ i j, ContinuousOn (fun x => E.factor (A.deck i j x) (A.lift i x))
      (A.baseSet i ∩ A.baseSet j))
    (hO : ∀ i j, ContinuousOn (fun x => O.factor (A.deck i j x) (A.lift i x))
      (A.baseSet i ∩ A.baseSet j)) :
    VectorBundleCore ℝ (BaseQuot (X := X)) ℝ ι :=
  A.globalBerezinianCore E O
    (matched_defect P Q lo hi width unit hu k l hperiod h4) hdeck hE hO

/-- Concrete nondegenerate arithmetic sectors for a finite benchmark. -/
def primes23 : PrimeFamily := PrimePairCurvatureExamples.pair 2 3 (by decide)
  (by decide) (by decide)

def primes25 : PrimeFamily := PrimePairCurvatureExamples.pair 2 5 (by decide)
  (by decide) (by decide)

/-- Positive graded curvature at the reflection center, exactly proved
from the strict ordering of the logarithmic prime gaps. -/
theorem benchmark_curvature_positive : 0 < berCurvature primes23 primes25 0 := by
  unfold berCurvature primes23 primes25
  rw [PrimePairCurvatureExamples.pair_curvature_zero, PrimePairCurvatureExamples.pair_curvature_zero]
  unfold PrimeFamily.statistic
  norm_num only [Nat.cast_ofNat]
  have h23 : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
  have h35 : Real.log 3 < Real.log 5 := Real.log_lt_log (by norm_num) (by norm_num)
  have hpos : 0 < (Real.log 5 - Real.log 2)^2 - (Real.log 3 - Real.log 2)^2 := by
    have hh := mul_pos (sub_pos.mpr h35)
      (show 0 < Real.log 5 + Real.log 3 - 2*Real.log 2 by linarith)
    nlinarith
  nlinarith

theorem benchmark_glide_twisted (x : Plane) :
    ∀ u v : Plane,
      curvatureForm primes23 primes25 (deckPoint a x) (deckTangent a u) (deckTangent a v) =
        (orientation a : ℝ) * curvatureForm primes23 primes25 x u v := by
  apply glide_twisted_of_even
  intro t
  unfold berCurvature primes23 primes25
  rw [PrimePairCurvatureExamples.pair_curvature_even,
    PrimePairCurvatureExamples.pair_curvature_even]

end InfoGeometry.Canonical.ArithmeticKleinQuantizationDescent
