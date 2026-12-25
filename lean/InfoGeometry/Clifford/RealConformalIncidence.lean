/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Clifford.RealConformalGeometry
import InfoGeometry.Twistor.RealTwistorIncidence
import InfoGeometry.Quantum.MatrixTensorRank

/-!
# Conformal null vectors act on the existing real incidence graph

The representation is the doubled regular spacetime Clifford module, with
coordinates `(ω, π)`. It has real dimension 32; its incidence kernels have
dimension 16. These are not asserted to be minimal twistor spinor modules.

The point matrix acts in the order `(π, ω)`. Changing to the repository's
`(ω, π)` convention gives `(Q(x)π - xω, xπ - ω)`. Its second row is the
negative of the incidence residual, and its first row then vanishes by the Clifford square
relation. No invertibility or nullity assumption is imposed on the event `x`.
-/

noncomputable section

namespace InfoGeometry.Clifford.RealConformalIncidence

open HestenesCl14 RealConformalGeometry
open InfoGeometry.Twistor.RealTwistorIncidence
open scoped Matrix

abbrev Carrier := Cl14 × Cl14

/-- Left multiplication by a spacetime vector on the regular Clifford module. -/
def solder (x : V14) : Cl14 →ₗ[ℝ] Cl14 := LinearMap.mulLeft ℝ (ι14 x)

@[simp] theorem solder_apply (x : V14) (π : Cl14) : solder x π = ι14 x * π := rfl

@[simp] theorem solder_sub (x y : V14) : solder (x - y) = solder x - solder y := by
  ext π
  simp [solder, map_sub, sub_mul]

@[simp] theorem solder_add (x y : V14) : solder (x + y) = solder x + solder y := by
  ext π
  simp [solder, map_add, add_mul]

/-- The native conformal Clifford action in the `(ω, π)` ordering. -/
def blockAction (a : Cl24) : Carrier →ₗ[ℝ] Carrier where
  toFun z :=
    (matrixEquiv a 1 1 * z.1 + matrixEquiv a 1 0 * z.2,
     matrixEquiv a 0 1 * z.1 + matrixEquiv a 0 0 * z.2)
  map_add' z w := by
    apply Prod.ext <;> simp [mul_add] <;> abel
  map_smul' c z := by
    apply Prod.ext <;> simp [smul_add]

theorem blockAction_one : blockAction 1 = LinearMap.id := by
  apply LinearMap.ext
  intro z
  apply Prod.ext <;> simp [blockAction]

/-- Multiplication of actual Clifford elements acts by composition. -/
theorem blockAction_mul (a b : Cl24) :
    blockAction (a * b) = (blockAction a).comp (blockAction b) := by
  apply LinearMap.ext
  intro z
  apply Prod.ext <;>
    simp [blockAction, map_mul, Matrix.mul_apply, Fin.sum_univ_two] <;>
    noncomm_ring

/-- Action of the null conformal representative of an arbitrary event. -/
def pointAction (x : V14) : Carrier →ₗ[ℝ] Carrier := blockAction (pointVector x)

theorem pointAction_apply (x : V14) (z : Carrier) :
    pointAction x z =
      (algebraMap ℝ Cl14 (Q14 x) * z.2 - ι14 x * z.1,
       ι14 x * z.2 - z.1) := by
  apply Prod.ext <;>
    simp [pointAction, blockAction, matrixEquiv_pointVector] <;> noncomm_ring

/-- The quadratic row is redundant exactly because `ι(x)^2=Q(x)`. -/
theorem pointAction_eq_zero_iff (x : V14) (z : Carrier) :
    pointAction x z = 0 ↔ z.1 = ι14 x * z.2 := by
  rw [pointAction_apply]
  constructor
  · intro h
    have hs := congrArg Prod.snd h
    exact (sub_eq_zero.mp hs).symm
  · intro h
    apply Prod.ext
    · change algebraMap ℝ Cl14 (Q14 x) * z.2 - ι14 x * z.1 = 0
      rw [h, ← mul_assoc, CliffordAlgebra.ι_sq_scalar]
      exact sub_self _
    · change ι14 x * z.2 - z.1 = 0
      rw [h, sub_self]

/-- The null Clifford representative acts by a square-zero endomorphism. -/
theorem pointAction_comp_self (x : V14) :
    (pointAction x).comp (pointAction x) = 0 := by
  change (blockAction (pointVector x)).comp (blockAction (pointVector x)) = 0
  rw [← blockAction_mul, pointVector_sq]
  apply LinearMap.ext
  intro z
  apply Prod.ext <;> simp [blockAction]

/-- The square-zero point action is exact on the doubled regular module. -/
theorem pointAction_range_eq_ker (x : V14) :
    LinearMap.range (pointAction x) = LinearMap.ker (pointAction x) := by
  apply le_antisymm
  · intro z hz
    obtain ⟨w, rfl⟩ := LinearMap.mem_range.mp hz
    rw [LinearMap.mem_ker]
    exact LinearMap.congr_fun (pointAction_comp_self x) w
  · intro z hz
    have h : z.1 = ι14 x * z.2 :=
      (pointAction_eq_zero_iff x z).mp (LinearMap.mem_ker.mp hz)
    refine LinearMap.mem_range.mpr ⟨(-z.2, 0), ?_⟩
    rw [pointAction_apply]
    apply Prod.ext
    · change algebraMap ℝ Cl14 (Q14 x) * 0 - ι14 x * (-z.2) = z.1
      simpa only [mul_zero, mul_neg, zero_sub, neg_neg] using h.symm
    · change ι14 x * 0 - -z.2 = z.2
      simp only [mul_zero, sub_neg_eq_add, zero_add]

/-- The conformal Clifford kernel is the repository's native real incidence submodule. -/
theorem pointAction_ker_eq_incidenceSpace (x : V14) :
    LinearMap.ker (pointAction x) = incidenceSpace (solder x) := by
  ext z
  simp only [LinearMap.mem_ker, pointAction_eq_zero_iff, mem_incidenceSpace,
    solder_apply]

theorem carrier_finrank : Module.finrank ℝ Carrier = 32 := by
  rw [Module.finrank_prod, HestenesEvenPauliEquiv.cliffordAlgebra14_finrank] <;> norm_num

/-- The kernel dimension refers to the regular module, not a minimal ideal. -/
theorem pointAction_ker_finrank (x : V14) :
    Module.finrank ℝ (LinearMap.ker (pointAction x)) = 16 := by
  rw [pointAction_ker_eq_incidenceSpace,
    ← (spinorEquivIncidence (solder x)).finrank_eq,
    HestenesEvenPauliEquiv.cliffordAlgebra14_finrank]

/-- A null conformal vector acts with nonzero rank on the doubled regular module. -/
theorem pointAction_range_finrank (x : V14) :
    Module.finrank ℝ (LinearMap.range (pointAction x)) = 16 := by
  have h := (pointAction x).finrank_range_add_finrank_ker
  rw [pointAction_ker_finrank, carrier_finrank] at h
  omega

/-- A finite tensor-product rank consequence, using the existing full tensor-map owner.
This does not assert a tensor spectral point or a Lorentzian mean-width law. -/
theorem pointAction_tensor_range_finrank (x y : V14) :
    Module.finrank ℝ
      (LinearMap.range (TensorProduct.map (pointAction x) (pointAction y))) = 256 := by
  rw [InfoGeometry.Quantum.MatrixTensorRank.finrank_range_tensorProductMap,
    pointAction_range_finrank, pointAction_range_finrank]

/-- A nonzero regular-module vector is annihilated exactly on the quadratic cone. -/
theorem exists_nonzero_solder_kernel_iff (v : V14) :
    (∃ π : Cl14, π ≠ 0 ∧ solder v π = 0) ↔ Q14 v = 0 := by
  constructor
  · rintro ⟨π, hπ, h⟩
    have hs : (Q14 v) • π = 0 := by
      calc
        (Q14 v) • π = algebraMap ℝ Cl14 (Q14 v) * π := Algebra.smul_def _ _
        _ = (ι14 v * ι14 v) * π := by rw [CliffordAlgebra.ι_sq_scalar]
        _ = ι14 v * (solder v π) := by rw [solder]; exact mul_assoc _ _ _
        _ = 0 := by rw [h, mul_zero]
    exact (smul_eq_zero.mp hs).resolve_right hπ
  · intro hv
    by_cases hι : ι14 v = 0
    · exact ⟨1, one_ne_zero, by simp [solder, hι]⟩
    · refine ⟨ι14 v, hι, ?_⟩
      simp [solder, CliffordAlgebra.ι_sq_scalar, hv]

/-- Common nonzero incidence is equivalent to Lorentzian null separation. -/
theorem common_incidence_iff_null_separation (x y : V14) :
    (∃ z : Carrier, z ≠ 0 ∧ pointAction x z = 0 ∧ pointAction y z = 0) ↔
      Q14 (x - y) = 0 := by
  have hg (x : V14) (z : Carrier) :
      pointAction x z = 0 ↔ z ∈ incidenceSpace (solder x) := by
    simp only [pointAction_eq_zero_iff, mem_incidenceSpace, solder_apply]
  simp_rw [hg]
  rw [shared_nonzero_twistor_iff, ← solder_sub, exists_nonzero_solder_kernel_iff]

/-- Existing real shear translation transports the actual conformal kernel. -/
theorem translation_pointAction_kernel (x a : V14) :
    (LinearMap.ker (pointAction x)).map
        (translation (solder a)).toLinearMap =
      LinearMap.ker (pointAction (x + a)) := by
  rw [pointAction_ker_eq_incidenceSpace, pointAction_ker_eq_incidenceSpace,
    translation_incidenceSpace, solder_add]

end InfoGeometry.Clifford.RealConformalIncidence
