/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib
import InfoGeometry.Canonical.RealSolderingWeylKreinBridge
import InfoGeometry.OperatorAlgebra.PeirceSpine.CyclotomicGaloisNilpotentSylvesterSynthesis
import InfoGeometry.Exceptional.CyclotomicIntegerClock
import InfoGeometry.Canonical.Cyclotomic24MathlibBridge
set_option autoImplicit false

/-!
# Soldering transport for cyclotomic operator relations

The source and target here are the endomorphism rings of `FourSpace` and of
the real matrix carrier `Matrix (Fin 2) (Fin 2) ℝ`.  The vector-space soldering
map is not used as a multiplicative map: the transport is the established
algebra equivalence induced by conjugation.  The scalar statements below are
the direct commutative specializations of the same two operator polynomials.
-/

noncomputable section

namespace InfoGeometry.Canonical.RealSolderingCyclotomicCompatibility

open InfoGeometry.Canonical.RealSolderingWeylKreinBridge
open InfoGeometry.OperatorAlgebra.PeirceSpine.CyclotomicGaloisNilpotentSylvesterSynthesis

local notation "S" => Module.End ℝ
  InfoGeometry.Canonical.RealDoubledChiralKreinFrame.FourSpace
local notation "T" => Module.End ℝ (Matrix (Fin 2) (Fin 2) ℝ)

/-- The soldering linear equivalence `FourSpace ≃ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ`
induces an algebra equivalence of the endomorphism algebras. -/
noncomputable def fourSpaceEndAlgEquiv : S ≃ₐ[ℝ] T :=
  { LinearEquiv.conjRingEquiv fourSpaceEquivMat2Real with
    commutes' := by
      intro r
      ext x
      simp [LinearEquiv.conjRingEquiv, Algebra.algebraMap_eq_smul_one,
        LinearEquiv.apply_symm_apply] }

/-- The soldering-induced algebra equivalence transports the noncommutative
`Φ₁₂` polynomial exactly, including the scalar constant term. -/
theorem soldering_map_opPhi12 (x : S) :
    fourSpaceEndAlgEquiv (opPhi12 x) = opPhi12 (fourSpaceEndAlgEquiv x) := by
  simp [opPhi12, map_sub, map_add, map_pow]

/-- The soldering-induced algebra equivalence transports the noncommutative
`Φ₂₄` polynomial exactly. -/
theorem soldering_map_opPhi24 (x : S) :
    fourSpaceEndAlgEquiv (opPhi24 x) = opPhi24 (fourSpaceEndAlgEquiv x) := by
  simp [opPhi24, map_sub, map_add, map_pow]

/-- `Φ₁₂` vanishes on a source endomorphism iff it vanishes on its soldered
target endomorphism.  Both sides are genuine noncommutative endomorphism
relations. -/
theorem soldering_opPhi12_root_iff (x : S) :
    opPhi12 x = 0 ↔ opPhi12 (fourSpaceEndAlgEquiv x) = 0 := by
  rw [← soldering_map_opPhi12]
  exact (fourSpaceEndAlgEquiv.map_eq_zero_iff).symm

/-- `Φ₂₄` vanishes on a source endomorphism iff it vanishes on its soldered
target endomorphism. -/
theorem soldering_opPhi24_root_iff (x : S) :
    opPhi24 x = 0 ↔ opPhi24 (fourSpaceEndAlgEquiv x) = 0 := by
  rw [← soldering_map_opPhi24]
  exact (fourSpaceEndAlgEquiv.map_eq_zero_iff).symm

/-- Over any commutative ring, the scalar `Φ₁₂` expression is Mathlib's
canonical cyclotomic polynomial evaluated at that scalar. -/
theorem scalar_opPhi12_eq_cyclotomic_eval {R : Type*} [CommRing R] (r : R) :
    opPhi12 r = (Polynomial.cyclotomic 12 R).eval r := by
  rw [InfoGeometry.Exceptional.CyclotomicIntegerClock.cyclotomic_twelve R]
  simp [opPhi12]

/-- Over any commutative ring, the scalar `Φ₂₄` expression is Mathlib's
canonical cyclotomic polynomial evaluated at that scalar. -/
theorem scalar_opPhi24_eq_cyclotomic_eval {R : Type*} [CommRing R] (r : R) :
    opPhi24 r = (Polynomial.cyclotomic 24 R).eval r := by
  rw [InfoGeometry.Canonical.Cyclotomic24MathlibBridge.eval_cyclotomic24_eq_explicit]
  simp [opPhi24]

/-- The source and target scalar embeddings are respected by the soldering
algebra equivalence. -/
theorem soldering_map_scalar (r : ℝ) :
    fourSpaceEndAlgEquiv (algebraMap ℝ S r) = algebraMap ℝ T r := by
  exact fourSpaceEndAlgEquiv.commutes r

end InfoGeometry.Canonical.RealSolderingCyclotomicCompatibility

end
