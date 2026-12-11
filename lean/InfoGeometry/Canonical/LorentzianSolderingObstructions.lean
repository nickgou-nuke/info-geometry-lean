/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.OperatorAlgebra.MaurerCartanFrameTransport
import InfoGeometry.OperatorAlgebra.FreedGradedCalculus
import InfoGeometry.Canonical.EmergentSpacetimeSolderingBridge
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Candidate: the vector sector and the entire Peirce odd sector

This candidate keeps `SolderingOneForm` unchanged. The chiral Peirce odd
sector of a two-by-two matrix algebra over `M₂(ℂ)` has real dimension 16.
The paired Pauli vector sector has real dimension 4 and is a proper
submodule. Consequently a four-dimensional tangent lane cannot inhabit
the original whole-odd-sector soldering interface on this carrier.

The paired Pauli vector range constructed here is an algebraic vector
soldering. No faithful tangent derivation action, Spin-equivariance, or
manifold connection is supplied by a linear equivalence alone.

Source candidate only: no fresh Lean compilation has been performed.
-/

noncomputable section

namespace InfoGeometry.Canonical.LorentzianSolderingObstructions

open InfoGeometry.Algebra
open InfoGeometry.Algebra.SupermatrixKoszul
open InfoGeometry.OperatorAlgebra.PeirceSpine
open InfoGeometry.OperatorAlgebra.MaurerCartanFrameTransport
open InfoGeometry.OperatorAlgebra.FreedGradedCalculus
open InfoGeometry.Canonical.EmergentSpacetimeSolderingBridge

abbrev BlockMat2C := Matrix (Fin 2) (Fin 2) Mat2C

def chiralProjector : BlockMat2C := evenBlock 1 0

abbrev ChiralOdd := peirceOddSubmodule ℝ BlockMat2C chiralProjector

/-- Both off-diagonal matrix blocks vary independently in the full odd sector. -/
def chiralOddEquiv : (Mat2C × Mat2C) ≃ₗ[ℝ] ChiralOdd where
  toFun p := ⟨oddBlock p.1 p.2, by
    change oddGrade (evenBlock 1 0) (oddBlock p.1 p.2) = oddBlock p.1 p.2
    rw [oddGrade_standard]
    rfl⟩
  invFun m := (m.1 0 1, m.1 1 0)
  left_inv p := by
    rcases p with ⟨b, c⟩
    rfl
  right_inv m := by
    apply Subtype.ext
    change oddBlock (m.1 0 1) (m.1 1 0) = m.1
    have hm := m.2
    change oddGrade (evenBlock 1 0) m.1 = m.1 at hm
    rwa [oddGrade_standard] at hm
  map_add' p q := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [oddBlock]
  map_smul' r p := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [oddBlock]

theorem mat2C_real_finrank : Module.finrank ℝ Mat2C = 8 := by
  rw [Module.finrank_matrix, Complex.finrank_real_complex]
  norm_num

theorem chiralOdd_real_finrank : Module.finrank ℝ ChiralOdd = 16 := by
  calc
    Module.finrank ℝ ChiralOdd = Module.finrank ℝ (Mat2C × Mat2C) :=
      chiralOddEquiv.finrank_eq.symm
    _ = 16 := by rw [Module.finrank_prod, mat2C_real_finrank]

/-- The original soldering interface forces equality with the full odd dimension. -/
theorem soldering_finrank_eq
    {A : Type*} [Ring A] [Algebra ℝ A]
    {K : DerivationLieLane ℝ A} {P : A} {H : Subgroup Aˣ}
    (S : SolderingOneForm K P H) :
    Module.finrank ℝ K.L = Module.finrank ℝ (peirceOddSubmodule ℝ A P) :=
  S.frameEquiv.finrank_eq

theorem no_four_dimensional_full_odd_soldering
    (K : DerivationLieLane ℝ BlockMat2C)
    (hK : Module.finrank ℝ K.L = 4) (H : Subgroup BlockMat2Cˣ) :
    ¬ Nonempty (SolderingOneForm K chiralProjector H) := by
  rintro ⟨S⟩
  have h := soldering_finrank_eq S
  change Module.finrank ℝ K.L = Module.finrank ℝ ChiralOdd at h
  rw [hK, chiralOdd_real_finrank] at h
  norm_num at h

/-- Spatial reflection turns sigma into sigma-bar; it is a real linear involution. -/
def spatialFlipLinear : FourVector →ₗ[ℝ] FourVector where
  toFun v i := if i = 0 then v i else -v i
  map_add' v w := by
    ext i
    by_cases hi : i = 0 <;> simp [hi, add_comm]
  map_smul' r v := by
    ext i
    by_cases hi : i = 0 <;> simp [hi]

@[simp] theorem spatialFlipLinear_involutive (v : FourVector) :
    spatialFlipLinear (spatialFlipLinear v) = v := by
  ext i
  by_cases hi : i = 0 <;> simp [spatialFlipLinear, hi]

/-- The real four-vector image inside the chiral odd matrices. -/
def weylVectorLinear : FourVector →ₗ[ℝ] BlockMat2C where
  toFun v := oddBlock (pauliSolderingLinear v)
    (pauliSolderingLinear (spatialFlipLinear v))
  map_add' v w := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [oddBlock, map_add]
  map_smul' r v := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [oddBlock, map_smul]

theorem weylVectorLinear_injective : Function.Injective weylVectorLinear := by
  intro v w h
  apply pauliSolderingLinear_injective
  exact congrArg (fun M : BlockMat2C => M 0 1) h

theorem weylVectorLinear_odd (v : FourVector) :
    oddGrade chiralProjector (weylVectorLinear v) = weylVectorLinear v := by
  change oddGrade (evenBlock 1 0)
      (oddBlock (pauliSolderingLinear v)
        (pauliSolderingLinear (spatialFlipLinear v))) = _
  rw [oddGrade_standard]
  rfl

def weylVectorSubmodule : Submodule ℝ BlockMat2C :=
  LinearMap.range weylVectorLinear

def weylVectorEquiv : FourVector ≃ₗ[ℝ] weylVectorSubmodule :=
  LinearEquiv.ofBijective
    (LinearMap.codRestrict weylVectorSubmodule weylVectorLinear
      (fun v => ⟨v, rfl⟩))
    ⟨fun _ _ h => weylVectorLinear_injective (congrArg Subtype.val h),
      fun ⟨m, hm⟩ => let ⟨v, hv⟩ := hm; ⟨v, Subtype.ext hv⟩⟩

theorem weylVectorSubmodule_real_finrank :
    Module.finrank ℝ weylVectorSubmodule = 4 := by
  rw [← weylVectorEquiv.finrank_eq]
  simp [FourVector, InfoGeometry.Algebra.FiniteSpin.Vec4R]

theorem weylVectorSubmodule_le_chiralOdd :
    weylVectorSubmodule ≤ peirceOddSubmodule ℝ BlockMat2C chiralProjector := by
  rintro m ⟨v, rfl⟩
  exact weylVectorLinear_odd v

/-- The existing Lorentzian determinant is retained on the upper Pauli block. -/
theorem weylVector_upper_det (v : FourVector) :
    (weylVectorLinear v 0 1).det = (minkowskiQuadraticForm v : ℂ) :=
  det_pauliSoldering_eq_minkowski v

def upperIdentity : BlockMat2C := oddBlock (1 : Mat2C) 0

theorem upperIdentity_odd : oddGrade chiralProjector upperIdentity = upperIdentity := by
  change oddGrade (evenBlock 1 0) (oddBlock (1 : Mat2C) 0) = _
  rw [oddGrade_standard]
  rfl

/-- A concrete odd matrix outside the four-dimensional vector image. -/
theorem upperIdentity_not_in_vector_range : upperIdentity ∉ weylVectorSubmodule := by
  rintro ⟨v, hv⟩
  have hl : pauliSolderingLinear (spatialFlipLinear v) = 0 :=
    congrArg (fun M : BlockMat2C => M 1 0) hv
  have hf : spatialFlipLinear v = 0 :=
    pauliSolderingLinear_injective (hl.trans (map_zero pauliSolderingLinear).symm)
  have hv0 : v = 0 := by
    have h := congrArg spatialFlipLinear hf
    simpa using h
  have hu : pauliSolderingLinear v = 1 :=
    congrArg (fun M : BlockMat2C => M 0 1) hv
  rw [hv0, map_zero] at hu
  exact zero_ne_one hu

theorem weylVectorSubmodule_ne_chiralOdd :
    weylVectorSubmodule ≠ peirceOddSubmodule ℝ BlockMat2C chiralProjector := by
  intro h
  apply upperIdentity_not_in_vector_range
  rw [h]
  exact upperIdentity_odd

/-- R-linear algebra derivations kill coefficient scalars. Such a scalar cannot
model a nonconstant density field in a logarithmic derivative. -/
theorem derivationLane_coefficient_scalar_zero
    {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (K : DerivationLieLane R A) (x : K.L) (r : R) :
    K.operatorAction x (algebraMap R A r) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, action_one, smul_zero]

def timeVector : FourVector := ![1, 0, 0, 0]

@[simp] theorem pauliSoldering_time : pauliSolderingLinear timeVector = 1 := by
  change pauliSoldering timeVector = 1
  rw [pauliSoldering_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [timeVector]

/-- The scalar time generator disappears under the proposed Pauli inner action. -/
theorem pauli_time_inner_action_zero (M : Mat2C) :
    pauliSolderingLinear timeVector * M - M * pauliSolderingLinear timeVector = 0 := by
  rw [pauliSoldering_time, one_mul, mul_one, sub_self]

theorem pauli_inner_action_not_injective :
    ¬ Function.Injective
      (fun v : FourVector => fun M : Mat2C =>
        pauliSolderingLinear v * M - M * pauliSolderingLinear v) := by
  intro h
  have heq : timeVector = (0 : FourVector) := h (by
    funext M
    dsimp only
    rw [pauliSoldering_time, map_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_self])
  have hzero := congrArg (fun v : FourVector => v 0) heq
  norm_num [timeVector] at hzero

end InfoGeometry.Canonical.LorentzianSolderingObstructions
