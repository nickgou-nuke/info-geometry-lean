/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.LinearAlgebra.CliffordAlgebra.Grading
import InfoGeometry.Canonical.KleinNativeH2Classification

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Canonical.CliffordPinGradedAnomaly
open CliffordAlgebra
variable {M : Type*} [AddCommGroup M] [Module ℝ M]
variable (Q : QuadraticForm ℝ M)

/-- Native Clifford reflection lift relation for any real quadratic form. -/
theorem positive_lift_square (v : M) (h : Q v=1) :
    ι Q v * ι Q v = 1 := by rw [ι_sq_scalar,h,map_one]

theorem negative_lift_square (v : M) (h : Q v= -1) :
    ι Q v * ι Q v = -1 := by rw [ι_sq_scalar,h,map_neg,map_one]

/-- Product of two orthogonal unit lifts retains the signature sign. -/
theorem orthogonal_lift_square (a b : M) (h : Q.IsOrtho a b) :
    (ι Q a * ι Q b)^2 = -algebraMap ℝ (CliffordAlgebra Q) (Q a * Q b) := by
  rw [pow_two]
  calc
    (ι Q a * ι Q b) * (ι Q a * ι Q b) =
      (ι Q a * (ι Q b * ι Q a)) * ι Q b := by simp only [mul_assoc]
    _ = -(ι Q a * ι Q a * (ι Q b * ι Q b)) := by
      rw [ι_mul_ι_comm_of_isOrtho h.symm]
      simp only [mul_neg, neg_mul, mul_assoc]
    _ = _ := by rw [ι_sq_scalar,ι_sq_scalar,map_mul]

theorem lift_odd (a : M) : ι Q a ∈ evenOdd Q 1 :=
  ι_mem_evenOdd_one Q a

theorem lift_pair_even (a b : M) : ι Q a * ι Q b ∈ evenOdd Q 0 :=
  ι_mul_ι_mem_evenOdd_zero Q a b

open CategoryTheory groupCohomology
open InfoGeometry.Canonical.KleinBerezinianCocycle InfoGeometry.Canonical.KleinNativeH2Classification

/-- This anomaly models tensor powers of supplied binary multiplier classes,
not a claim that arbitrary Pin structures are classified by rank parity. -/
def gradedAnomaly (n m : ℕ) (c d : F₂) : H2 Coeff :=
  (n : F₂) • kleinClass c - (m : F₂) • kleinClass d

theorem graded_anomaly_iff (n m : ℕ) (c d : F₂) :
    gradedAnomaly n m c d = 0 ↔ (n : F₂)*c-(m : F₂)*d = 0 := by
  change (n : F₂) • cohomologyLinearEquiv c - (m : F₂) • cohomologyLinearEquiv d = 0 ↔ _
  rw [← map_smul, ← map_smul, ← map_sub, map_eq_zero_iff]
  rfl
  exact cohomologyLinearEquiv.injective

end InfoGeometry.Canonical.CliffordPinGradedAnomaly
