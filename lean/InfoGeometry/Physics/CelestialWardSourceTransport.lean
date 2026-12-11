/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Physics.MaxwellSourceReduction
import InfoGeometry.Canonical.RealCelestialPunctureLorentz
import InfoGeometry.LinearAlgebra.PositiveRadicalQuotient
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv
set_option autoImplicit false

/-!
# Lorentz transport of the Maxwell Ward-source quotient

The existing real Lorentz metric and the signed Pauli/Pfaffian interval
agree on their common carrier `Fin 4 → ℝ`, in order `(t,x,y,z)`.
For momentum `q`, the Ward sources are the actual kernel of
`eta4.toBilin' q`. Ambient bilinear isometries restrict to source-space
isometries, transport the actual radical, and induce native quotient
isometries. Radical transport uses surjectivity, with no positivity premise.

The existing puncture matrices supply concrete ambient isometries. Their
ordered action carries `infinityRay` to `celestialLift 0 0`, then to
`celestialLift 1 0 = (2,2,0,0)`. Constructed quotient equivalences transfer
the existing Maxwell quotient's two transverse coordinates to these rays.
Nonzero momentum rescaling preserves the Ward space.
The two-dimensional conclusion is only for the three displayed null momenta;
no constant-rank off-shell family is asserted.

These are finite real statements at specified momenta. They do not identify
an on-shell longitudinal radical with a persistent off-shell gauge kernel,
construct a propagator or Laurent family, or identify radius with virtuality.
The input owners and exact scope are recorded in
`docs/verification/CELESTIAL_WARD_SOURCE_TRANSPORT_CONTRACT.md`.
-/

noncomputable section

namespace InfoGeometry.Physics.CelestialWardSourceTransport

open SolderingSpinConnectionBogoliubov MaxwellSourceReduction
open InfoGeometry.Canonical.RealPauliPfaffianKernel
open InfoGeometry.Canonical.RealCelestialPunctureLorentz
open InfoGeometry.LinearAlgebra.PositiveRadicalQuotient

/-- Equality with the signed interval, before squaring it in a determinant. -/
theorem eta4_self_eq_intervalSq (X : Fin 4 → ℝ) :
    eta4.toBilin' X X = intervalSq (X 0) (X 1) (X 2) (X 3) := by
  rw [eta4_toBilin'_apply]
  unfold intervalSq
  ring

/-- The Maxwell self-pairing is the existing signed real Pfaffian. -/
theorem eta4_self_eq_signedPfaffian (X : Fin 4 → ℝ) :
    eta4.toBilin' X X =
      matrixPfaffian4 (phasePauli (X 0) (X 1) (X 2) (X 3)) := by
  rw [phasePauli_pfaffian]
  exact eta4_self_eq_intervalSq X

/-- The actual Ward kernel at a specified real four-momentum. -/
def wardSpace (q : Fin 4 → ℝ) : Submodule ℝ (Fin 4 → ℝ) :=
  LinearMap.ker (eta4.toBilin' q)

@[simp] theorem mem_wardSpace (q J : Fin 4 → ℝ) :
    J ∈ wardSpace q ↔ eta4.toBilin' q J = 0 := Iff.rfl

/-- The restricted form is the same existing metric, on its Ward kernel. -/
def wardForm (q : Fin 4 → ℝ) : LinearMap.BilinForm ℝ (wardSpace q) :=
  eta4.toBilin'.restrict (wardSpace q)

theorem wardForm_isSymm (q : Fin 4 → ℝ) : LinearMap.IsSymm (wardForm q) := by
  refine ⟨fun J K => ?_⟩
  change eta4.toBilin' (J : Fin 4 → ℝ) (K : Fin 4 → ℝ) =
    eta4.toBilin' (K : Fin 4 → ℝ) (J : Fin 4 → ℝ)
  simp only [eta4_toBilin'_apply, mul_comm]

/-- Nonzero rescaling preserves a momentum's Ward kernel. -/
theorem wardSpace_smul (q : Fin 4 → ℝ) (r : ℝ) (hr : r ≠ 0) :
    wardSpace (r • q) = wardSpace q := by
  ext J
  simp only [mem_wardSpace, map_smul, LinearMap.smul_apply, smul_eq_mul,
    mul_eq_zero, hr, false_or]

/-- The zero-puncture momentum has opposite temporal and longitudinal entries. -/
@[simp] theorem mem_wardSpace_zero (J : Fin 4 → ℝ) :
    J ∈ wardSpace (celestialLift 0 0) ↔ J 0 = -J 3 := by
  have hpair : eta4.toBilin' (celestialLift 0 0) J = J 0 + J 3 := by
    norm_num [eta4_toBilin'_apply, celestialLift]
  rw [mem_wardSpace, hpair]
  constructor <;> intro h <;> linarith

/-- The factor two in the actual homogeneous one-puncture momentum is retained
before taking its Ward kernel. -/
@[simp] theorem mem_wardSpace_one (J : Fin 4 → ℝ) :
    J ∈ wardSpace (celestialLift 1 0) ↔ J 0 = J 1 := by
  have hpair : eta4.toBilin' (celestialLift 1 0) J = 2 * (J 0 - J 1) := by
    norm_num [eta4_toBilin'_apply, celestialLift]
    ring
  rw [mem_wardSpace, hpair, mul_eq_zero]
  norm_num [sub_eq_zero]

theorem celestialLift_one_eq_two_smul :
    celestialLift 1 0 = (2 : ℝ) • (![1, 1, 0, 0] : Fin 4 → ℝ) := by
  funext i
  fin_cases i <;> norm_num [celestialLift, Pi.smul_apply, smul_eq_mul]

/-- Equality of Ward spaces under the proved nonzero homogeneous normalization. -/
theorem wardSpace_one_eq_normalized :
    wardSpace (celestialLift 1 0) = wardSpace ![1, 1, 0, 0] := by
  rw [celestialLift_one_eq_two_smul]
  exact wardSpace_smul _ 2 (by norm_num)

section RadicalTransport

variable {V W : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W]
  {B : LinearMap.BilinForm ℝ V} {C : LinearMap.BilinForm ℝ W}

/-- Surjective form preservation transports the full radical, without a
positive-semidefinite hypothesis. -/
theorem isometry_radical_map (e : B.IsometryEquiv C) :
    (LinearMap.ker B).map e.toLinearEquiv.toLinearMap = LinearMap.ker C := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    apply LinearMap.mem_ker.mpr
    ext z
    obtain ⟨w, rfl⟩ := e.toLinearEquiv.surjective z
    change C (e x) (e w) = 0
    exact (e.map_app' x w).trans (LinearMap.congr_fun (LinearMap.mem_ker.mp hx) w)
  · intro hy
    obtain ⟨x, rfl⟩ := e.toLinearEquiv.surjective y
    exact ⟨x, radical_comap_le B C e.toLinearEquiv.toLinearMap e.map_app' hy, rfl⟩

/-- The native quotient equivalence induced by an actual bilinear isometry. -/
def radicalQuotientEquiv (e : B.IsometryEquiv C) :
    (V ⧸ LinearMap.ker B) ≃ₗ[ℝ] (W ⧸ LinearMap.ker C) :=
  Submodule.Quotient.equiv _ _ e.toLinearEquiv (isometry_radical_map e)

@[simp] theorem radicalQuotientEquiv_mk (e : B.IsometryEquiv C) (x : V) :
    radicalQuotientEquiv e (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (e x) := rfl

/-- The quotient equivalence preserves the existing owner's descended form. -/
def radicalQuotientIsometry (hB : LinearMap.IsSymm B) (hC : LinearMap.IsSymm C)
    (e : B.IsometryEquiv C) :
    (quotientForm B hB).IsometryEquiv (quotientForm C hC) where
  toLinearEquiv := radicalQuotientEquiv e
  map_app' x y :=
    quotientForm_mapQ B C hB hC e.toLinearEquiv.toLinearMap
      (Submodule.map_le_iff_le_comap.mp (isometry_radical_map e).le)
      e.map_app' x y

end RadicalTransport

/-- Transforming both momentum and source gives the transformed Ward kernel. -/
theorem wardSpace_map (e : eta4.toBilin'.IsometryEquiv eta4.toBilin')
    (q : Fin 4 → ℝ) :
    (wardSpace q).map e.toLinearEquiv.toLinearMap = wardSpace (e q) := by
  ext J
  constructor
  · rintro ⟨K, hK, rfl⟩
    change eta4.toBilin' q K = 0 at hK
    change eta4.toBilin' (e q) (e K) = 0
    exact (e.map_app' q K).trans hK
  · intro hJ
    obtain ⟨K, rfl⟩ := e.toLinearEquiv.surjective J
    refine ⟨K, ?_, rfl⟩
    change eta4.toBilin' q K = 0
    change eta4.toBilin' (e q) (e K) = 0 at hJ
    exact (e.map_app' q K).symm.trans hJ

/-- Restriction of the ambient Lorentz isometry to the actual Ward sources. -/
def wardSourceIsometry (e : eta4.toBilin'.IsometryEquiv eta4.toBilin')
    (q : Fin 4 → ℝ) :
    (wardForm q).IsometryEquiv (wardForm (e q)) where
  toLinearEquiv := e.toLinearEquiv.ofSubmodules _ _ (wardSpace_map e q)
  map_app' J K := e.map_app' (J : Fin 4 → ℝ) (K : Fin 4 → ℝ)

@[simp] theorem wardSourceIsometry_coe
    (e : eta4.toBilin'.IsometryEquiv eta4.toBilin')
    (q : Fin 4 → ℝ) (J : wardSpace q) :
    (wardSourceIsometry e q J : Fin 4 → ℝ) = e (J : Fin 4 → ℝ) := rfl

/-- The induced bijection of the native radicals. -/
def wardRadicalEquiv (e : eta4.toBilin'.IsometryEquiv eta4.toBilin')
    (q : Fin 4 → ℝ) :
    LinearMap.ker (wardForm q) ≃ₗ[ℝ] LinearMap.ker (wardForm (e q)) :=
  (wardSourceIsometry e q).toLinearEquiv.ofSubmodules _ _
    (isometry_radical_map (wardSourceIsometry e q))

/-- The native reduced source spaces, with their actual descended pairings,
are isometric under the induced map. -/
def wardQuotientIsometry (e : eta4.toBilin'.IsometryEquiv eta4.toBilin')
    (q : Fin 4 → ℝ) :
    (quotientForm (wardForm q) (wardForm_isSymm q)).IsometryEquiv
      (quotientForm (wardForm (e q)) (wardForm_isSymm (e q))) :=
  radicalQuotientIsometry (wardForm_isSymm q) (wardForm_isSymm (e q))
    (wardSourceIsometry e q)

/-- The quotient map is induced by the ambient action on representatives. -/
@[simp] theorem wardQuotientIsometry_mk
    (e : eta4.toBilin'.IsometryEquiv eta4.toBilin')
    (q : Fin 4 → ℝ) (J : wardSpace q) :
    wardQuotientIsometry e q (Submodule.Quotient.mk J) =
      Submodule.Quotient.mk (wardSourceIsometry e q J) := rfl

theorem inversion_preserves_pairing (X Y : Fin 4 → ℝ) :
    eta4.toBilin' (inversionLorentz.mulVec X) (inversionLorentz.mulVec Y) =
      eta4.toBilin' X Y := by
  simp [inversionLorentz_mulVec, eta4_toBilin'_apply]

theorem exchange_preserves_pairing (X Y : Fin 4 → ℝ) :
    eta4.toBilin' (exchangeLorentz.mulVec X) (exchangeLorentz.mulVec Y) =
      eta4.toBilin' X Y := by
  simp [exchangeLorentz_mulVec, eta4_toBilin'_apply]
  ring

/-- Native bilinear isometry built from the existing inversion matrix. -/
def inversionIsometry : eta4.toBilin'.IsometryEquiv eta4.toBilin' where
  toLinearEquiv := LinearEquiv.ofInvolutive inversionLorentz.mulVecLin (by
    intro X
    change inversionLorentz.mulVec (inversionLorentz.mulVec X) = X
    rw [Matrix.mulVec_mulVec, inversionLorentz_sq, Matrix.one_mulVec])
  map_app' := inversion_preserves_pairing

/-- Native bilinear isometry built from the existing exchange matrix. -/
def exchangeIsometry : eta4.toBilin'.IsometryEquiv eta4.toBilin' where
  toLinearEquiv := LinearEquiv.ofInvolutive exchangeLorentz.mulVecLin (by
    intro X
    change exchangeLorentz.mulVec (exchangeLorentz.mulVec X) = X
    rw [Matrix.mulVec_mulVec, exchangeLorentz_sq, Matrix.one_mulVec])
  map_app' := exchange_preserves_pairing

@[simp] theorem inversionIsometry_apply (X : Fin 4 → ℝ) :
    inversionIsometry X = inversionLorentz.mulVec X := rfl

@[simp] theorem exchangeIsometry_apply (X : Fin 4 → ℝ) :
    exchangeIsometry X = exchangeLorentz.mulVec X := rfl

/-- The north-pole Ward kernel is exactly the previously proved Maxwell space. -/
theorem wardSpace_infinity : wardSpace infinityRay = sourceSpace := by
  ext J
  simp [mem_wardSpace, mem_sourceSpace, eta4_toBilin'_apply, infinityRay, sub_eq_zero]

/-- Identification with the already-owned Maxwell restricted form. -/
def infinitySourceIsometry :
    (wardForm infinityRay).IsometryEquiv sourceForm where
  toLinearEquiv := LinearEquiv.ofEq _ _ wardSpace_infinity
  map_app' _ _ := rfl

/-- The north-pole quotient uses the existing transverse coordinate equivalence. -/
def infinityQuotientEquivTransverse :
    (wardSpace infinityRay ⧸ LinearMap.ker (wardForm infinityRay)) ≃ₗ[ℝ]
      (Fin 2 → ℝ) :=
  (radicalQuotientEquiv infinitySourceIsometry).trans quotientEquivTransverse

@[simp] theorem infinityQuotientEquivTransverse_mk (J : wardSpace infinityRay) :
    infinityQuotientEquivTransverse (Submodule.Quotient.mk J) =
      transverse (infinitySourceIsometry J) := by
  simp [infinityQuotientEquivTransverse]

/-- The zero-puncture quotient is transported from infinity by inversion. -/
def zeroQuotientEquivTransverse :
    (wardSpace (celestialLift 0 0) ⧸ LinearMap.ker (wardForm (celestialLift 0 0)))
      ≃ₗ[ℝ] (Fin 2 → ℝ) := by
  have e : (wardSpace infinityRay ⧸ LinearMap.ker (wardForm infinityRay)) ≃ₗ[ℝ]
      (wardSpace (celestialLift 0 0) ⧸
        LinearMap.ker (wardForm (celestialLift 0 0))) := by
    have hq : inversionIsometry infinityRay = celestialLift 0 0 :=
      inversionLorentz_infinity
    exact Eq.mp
      (congrArg (fun q : Fin 4 → ℝ =>
        (wardSpace infinityRay ⧸ LinearMap.ker (wardForm infinityRay)) ≃ₗ[ℝ]
          (wardSpace q ⧸ LinearMap.ker (wardForm q))) hq)
      (wardQuotientIsometry inversionIsometry infinityRay).toLinearEquiv
  exact e.symm.trans infinityQuotientEquivTransverse

/-- Infinity-to-one transport uses exchange after inversion and the genuine
homogeneous vector `celestialLift 1 0`, whose time coordinate is two. -/
def oneQuotientEquivTransverse :
    (wardSpace (celestialLift 1 0) ⧸ LinearMap.ker (wardForm (celestialLift 1 0)))
      ≃ₗ[ℝ] (Fin 2 → ℝ) := by
  have e : (wardSpace (celestialLift 0 0) ⧸
      LinearMap.ker (wardForm (celestialLift 0 0))) ≃ₗ[ℝ]
      (wardSpace (celestialLift 1 0) ⧸
        LinearMap.ker (wardForm (celestialLift 1 0))) := by
    have hq : exchangeIsometry (celestialLift 0 0) = celestialLift 1 0 :=
      exchangeLorentz_zero
    exact Eq.mp
      (congrArg (fun q : Fin 4 → ℝ =>
        (wardSpace (celestialLift 0 0) ⧸
          LinearMap.ker (wardForm (celestialLift 0 0))) ≃ₗ[ℝ]
            (wardSpace q ⧸ LinearMap.ker (wardForm q))) hq)
      (wardQuotientIsometry exchangeIsometry (celestialLift 0 0)).toLinearEquiv
  exact e.symm.trans zeroQuotientEquivTransverse

theorem infinity_quotient_finrank :
    Module.finrank ℝ (wardSpace infinityRay ⧸ LinearMap.ker (wardForm infinityRay)) =
      2 := by
  simpa using infinityQuotientEquivTransverse.finrank_eq

theorem zero_quotient_finrank :
    Module.finrank ℝ
      (wardSpace (celestialLift 0 0) ⧸ LinearMap.ker (wardForm (celestialLift 0 0))) =
      2 := by
  simpa using zeroQuotientEquivTransverse.finrank_eq

theorem one_quotient_finrank :
    Module.finrank ℝ
      (wardSpace (celestialLift 1 0) ⧸ LinearMap.ker (wardForm (celestialLift 1 0))) =
      2 := by
  simpa using oneQuotientEquivTransverse.finrank_eq

end InfoGeometry.Physics.CelestialWardSourceTransport
