/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Projection
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.Star.Unitary
import InfoGeometry.Algebraic.OperatorModularForms

/-!
# Operator Siegel Upper Half-Plane & Topological Unitary Homogeneous Spaces

Establishes the topological and `C*`-algebraic Erlangen geometry over any unital
`[CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]` (including infinite-dimensional
`B(H) = H →L[ℂ] H`):

1. **Operator Siegel Upper Half-Plane (`OperatorSiegelDomain A`):**
   `IsStrictPosIm Z := ∃ ε : ℝ, 0 < ε ∧ algebraMap ℝ A ε ≤ opIm Z`.
   Proves `isSelfAdjoint_opIm`, `norm_opIm_le`, and **norm-topology openness**
   (`isOpen_operatorSiegelDomain`).
2. **Positivity-Preserving `Sp₂(A)` Möbius Action (`isStrictPosIm_mobius`):**
   Using `CStarAlgebra.star_mul_le_algebraMap_norm_sq` and `opKernel_mobius_eq` /
   `im_mobius_eq`, proves that `Sp2.mobius g Z u` preserves `OperatorSiegelDomain A`
   with explicit quantitative lower bound `(ε / ‖(u : A)‖ ^ 2) • 1 ≤ opIm (g · Z)`.
3. **Topological Unitary Homogeneous Space `U(A) / U_P(A)`:**
   Constructs `unitaryStabilizer P : Subgroup (unitary A)`, the quotient
   `UnitaryHomogeneousSpace P`, and proves `continuous_unitaryOrbitMap`,
   `unitaryOrbitMap_injective`, and `unitaryOrbitMap_smul`.
-/

set_option autoImplicit false

namespace InfoGeometry.OperatorAlgebra.OperatorSiegelHomogeneousSpace

open scoped CStarAlgebra
open InfoGeometry.Algebraic.OperatorModularForms

section OperatorSiegelDomain

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Strict operator positivity of the imaginary part: `opIm Z ≥ ε • 1` for some `ε > 0`. -/
def IsStrictPosIm (Z : A) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ algebraMap ℝ A ε ≤ opIm Z

/-- The open operator Siegel upper half-plane `ℋ(A) = {Z ∈ A | ∃ ε > 0, ε • 1 ≤ Im Z}`. -/
def OperatorSiegelDomain (A : Type*) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :=
  {Z : A // IsStrictPosIm Z}

omit [PartialOrder A] [StarOrderedRing A] in
lemma opIm_sub (Z₁ Z₂ : A) : opIm (Z₁ - Z₂) = opIm Z₁ - opIm Z₂ := by
  unfold opIm opKernel
  rw [star_sub, show (Z₁ - Z₂) - (star Z₁ - star Z₂) = (Z₁ - star Z₁) - (Z₂ - star Z₂) by abel,
      smul_sub]

omit [PartialOrder A] [StarOrderedRing A] in
theorem isSelfAdjoint_opIm (Z : A) : IsSelfAdjoint (opIm Z) := by
  unfold IsSelfAdjoint opIm opKernel
  rw [star_smul, star_sub, star_star, Complex.star_def, map_neg, map_div₀, Complex.conj_I,
      map_ofNat]
  calc (-( -Complex.I / 2) : ℂ) • (star Z - Z)
      = (Complex.I / 2 : ℂ) • (-(Z - star Z)) := by
        congr 1
        · ring
        · abel
    _ = (-(Complex.I / 2 : ℂ)) • (Z - star Z) := by
        rw [smul_neg, neg_smul]

omit [PartialOrder A] [StarOrderedRing A] in
theorem norm_opIm_le (Z : A) : ‖opIm Z‖ ≤ ‖Z‖ := by
  unfold opIm opKernel
  rw [norm_smul]
  have hNormCoeff : ‖-(Complex.I / 2 : ℂ)‖ = (1 / 2 : ℝ) := by
    rw [norm_neg, norm_div, Complex.norm_I, Complex.norm_ofNat]
  rw [hNormCoeff]
  calc (1 / 2 : ℝ) * ‖Z - star Z‖
      ≤ (1 / 2 : ℝ) * (‖Z‖ + ‖star Z‖) := by
        gcongr
        exact norm_sub_le Z (star Z)
    _ = ‖Z‖ := by rw [norm_star]; ring

omit [PartialOrder A] [StarOrderedRing A] in
/-- Continuity of the polarized operator Bergman kernel `opKernel : A × A → A`. -/
theorem continuous_opKernel : Continuous (fun p : A × A => opKernel p.1 p.2) := by
  unfold opKernel
  exact (continuous_fst.sub continuous_snd.star).const_smul (-(Complex.I / 2 : ℂ))

omit [PartialOrder A] [StarOrderedRing A] in
/-- Continuity of the operator imaginary part `opIm : A → A`. -/
theorem continuous_opIm : Continuous (opIm (A := A)) :=
  continuous_opKernel.comp (continuous_id.prodMk continuous_id)

/-- **Openness Theorem:** `OperatorSiegelDomain A` is norm-open in any unital `CStarAlgebra A`. -/
theorem isOpen_operatorSiegelDomain : IsOpen {Z : A | IsStrictPosIm Z} := by
  rw [Metric.isOpen_iff]
  intro Z ⟨ε, hε, hPos⟩
  refine ⟨ε / 2, half_pos hε, fun Z' hDist => ?_⟩
  refine ⟨ε / 2, half_pos hε, ?_⟩
  have hNorm : ‖opIm (Z - Z')‖ < ε / 2 := by
    calc ‖opIm (Z - Z')‖ ≤ ‖Z - Z'‖ := norm_opIm_le (Z - Z')
      _ = dist Z' Z := by rw [dist_comm, dist_eq_norm]
      _ < ε / 2 := hDist
  have hSA : IsSelfAdjoint (opIm (Z - Z')) := isSelfAdjoint_opIm (Z - Z')
  have hLeNorm : opIm (Z - Z') ≤ algebraMap ℝ A ‖opIm (Z - Z')‖ :=
    hSA.le_algebraMap_norm_self
  have hLeEps : opIm (Z - Z') ≤ algebraMap ℝ A (ε / 2) := by
    refine hLeNorm.trans ?_
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    have hNonneg : (0 : ℝ) ≤ ε / 2 - ‖opIm (Z - Z')‖ := sub_nonneg.mpr hNorm.le
    have hDiff : (0 : A) ≤ (ε / 2 - ‖opIm (Z - Z')‖) • (1 : A) :=
      smul_nonneg hNonneg (zero_le_one : (0 : A) ≤ 1)
    rw [sub_smul, sub_nonneg] at hDiff
    exact hDiff
  have hEq : opIm Z' = opIm Z - opIm (Z - Z') := by
    rw [opIm_sub]; abel
  rw [hEq]
  have hSum : algebraMap ℝ A (ε / 2) + opIm (Z - Z') ≤ opIm Z := by
    calc algebraMap ℝ A (ε / 2) + opIm (Z - Z')
        ≤ algebraMap ℝ A (ε / 2) + algebraMap ℝ A (ε / 2) :=
          add_le_add_right hLeEps (algebraMap ℝ A (ε / 2))
      _ = algebraMap ℝ A ε := by rw [← map_add, add_halves]
      _ ≤ opIm Z := hPos
  exact le_sub_iff_add_le.mpr hSum

/-- **Positivity-Preserving `Sp₂(A)` Action on `ℋ(A)`:**
    If `Z ∈ ℋ(A)` and `j(g, Z) = u : Aˣ`, then `g · Z ∈ ℋ(A)`. -/
theorem isStrictPosIm_mobius (g : Sp2 A) (Z : A) (u : Aˣ)
    (hu : Sp2.j g Z = u) (hZ : IsStrictPosIm Z) :
    IsStrictPosIm (Sp2.mobius g Z u) := by
  by_cases hTriv : Subsingleton A
  · refine ⟨1, zero_lt_one, ?_⟩
    rw [Subsingleton.elim (algebraMap ℝ A 1) (opIm (Sp2.mobius g Z u))]
  · have : Nontrivial A := not_subsingleton_iff_nontrivial.mp hTriv
    obtain ⟨ε, hε, hPos⟩ := hZ
    have huNe : (u : A) ≠ 0 := Units.ne_zero u
    have hNormPos : 0 < ‖(u : A)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr huNe)
    have hStarMul : star (u : A) * (u : A) ≤ algebraMap ℝ A (‖(u : A)‖ ^ 2) := by
      simpa [sq] using CStarAlgebra.star_mul_le_algebraMap_norm_sq (u : A)
    have hConj1 := star_left_conjugate_le_conjugate hStarMul (↑u⁻¹ : A)
    have hL1 : star (↑u⁻¹ : A) * (star (u : A) * (u : A)) * (↑u⁻¹ : A) = 1 := by
      calc star (↑u⁻¹ : A) * (star (u : A) * (u : A)) * (↑u⁻¹ : A)
          = (star (↑u⁻¹ : A) * star (u : A)) * ((u : A) * (↑u⁻¹ : A)) := by noncomm_ring
        _ = 1 := by rw [← star_mul, Units.mul_inv, star_one, mul_one]
    have hR1 :
        star (↑u⁻¹ : A) * algebraMap ℝ A (‖(u : A)‖ ^ 2) * (↑u⁻¹ : A) =
          (‖(u : A)‖ ^ 2) • (star (↑u⁻¹ : A) * (↑u⁻¹ : A)) := by
      rw [Algebra.algebraMap_eq_smul_one, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one]
    rw [hL1, hR1] at hConj1
    have hInvSq :
        algebraMap ℝ A ((‖(u : A)‖ ^ 2)⁻¹) ≤ star (↑u⁻¹ : A) * (↑u⁻¹ : A) := by
      have hSmul := smul_le_smul_of_nonneg_left hConj1 (inv_pos.mpr hNormPos).le
      rw [smul_smul, inv_mul_cancel₀ hNormPos.ne', one_smul, Algebra.smul_def, mul_one] at hSmul
      exact hSmul
    have hConjZ := star_left_conjugate_le_conjugate hPos (↑u⁻¹ : A)
    have hEpsL :
        star (↑u⁻¹ : A) * algebraMap ℝ A ε * (↑u⁻¹ : A) =
          ε • (star (↑u⁻¹ : A) * (↑u⁻¹ : A)) := by
      rw [Algebra.algebraMap_eq_smul_one, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one]
    rw [hEpsL, ← im_mobius_eq g Z u hu] at hConjZ
    refine ⟨ε / ‖(u : A)‖ ^ 2, div_pos hε hNormPos, ?_⟩
    calc algebraMap ℝ A (ε / ‖(u : A)‖ ^ 2)
        = ε • algebraMap ℝ A ((‖(u : A)‖ ^ 2)⁻¹) := by
          rw [div_eq_mul_inv, map_mul, ← Algebra.smul_def]
      _ ≤ ε • (star (↑u⁻¹ : A) * (↑u⁻¹ : A)) :=
          smul_le_smul_of_nonneg_left hInvSq hε.le
      _ ≤ opIm (Sp2.mobius g Z u) := hConjZ

/-- The invertible-denominator Siegel locus `{Z : A | IsStrictPosIm Z ∧ IsUnit (Sp2.j g Z)}`
    for `g : Sp2 A`. -/
def siegelInvertibleLocus (g : Sp2 A) : Set A :=
  {Z : A | IsStrictPosIm Z ∧ IsUnit (Sp2.j g Z)}

/-- In any unital `CStarAlgebra A`, the invertible-denominator Siegel locus is norm-open. -/
theorem isOpen_siegelInvertibleLocus (g : Sp2 A) :
    IsOpen (siegelInvertibleLocus g) := by
  have hjCont : Continuous (fun Z : A => Sp2.j g Z) := by
    unfold Sp2.j
    exact (continuous_const.mul continuous_id).add continuous_const
  exact isOpen_operatorSiegelDomain.inter ((Units.isOpen (R := A)).preimage hjCont)

omit [PartialOrder A] [StarOrderedRing A] in
/-- Functional Möbius action `(g.a * Z + g.b) * Ring.inverse (Sp2.j g Z)`. -/
noncomputable def sp2MobiusFun (g : Sp2 A) (Z : A) : A :=
  (g.a * Z + g.b) * Ring.inverse (Sp2.j g Z)

omit [PartialOrder A] [StarOrderedRing A] in
/-- On invertible denominators `Sp2.j g Z = u`, `sp2MobiusFun` agrees with `Sp2.mobius`. -/
theorem sp2MobiusFun_eq_mobius (g : Sp2 A) (Z : A) (u : Aˣ) (hu : Sp2.j g Z = u) :
    sp2MobiusFun g Z = Sp2.mobius g Z u := by
  unfold sp2MobiusFun Sp2.mobius
  rw [hu, Ring.inverse_unit]

omit [PartialOrder A] [StarOrderedRing A] in
/-- `sp2MobiusFun g` is continuous at every `Z` where `Sp2.j g Z` is a unit. -/
theorem continuousAt_sp2MobiusFun (g : Sp2 A) {Z : A}
    (hZ : IsUnit (Sp2.j g Z)) :
    ContinuousAt (sp2MobiusFun g) Z := by
  unfold sp2MobiusFun
  have hNum : ContinuousAt (fun W : A => g.a * W + g.b) Z :=
    ((continuous_const.mul continuous_id).add continuous_const).continuousAt
  have hjCont : ContinuousAt (Sp2.j g) Z :=
    ((continuous_const.mul continuous_id).add continuous_const).continuousAt
  have hInv : ContinuousAt (fun W : A => Ring.inverse (Sp2.j g W)) Z := by
    have hAt : ContinuousAt Ring.inverse (Sp2.j g Z) := by
      simpa using NormedRing.inverse_continuousAt hZ.unit
    exact hAt.comp hjCont
  exact hNum.mul hInv

omit [StarOrderedRing A] in
/-- `sp2MobiusFun g` is continuous on the open invertible-denominator Siegel locus. -/
theorem continuousOn_sp2MobiusFun (g : Sp2 A) :
    ContinuousOn (sp2MobiusFun g) (siegelInvertibleLocus g) := by
  intro Z hZ
  exact (continuousAt_sp2MobiusFun g hZ.2).continuousWithinAt

omit [StarOrderedRing A] in
/-- For any section `u` of `Sp2.j g Z` on `siegelInvertibleLocus g`, the Möbius map
    `Z ↦ Sp2.mobius g Z (u Z)` is continuous on `siegelInvertibleLocus g`. -/
theorem continuous_sp2Mobius_on_locus (g : Sp2 A)
    (u : ∀ Z ∈ siegelInvertibleLocus g, Aˣ)
    (hu : ∀ Z (hZ : Z ∈ siegelInvertibleLocus g), Sp2.j g Z = u Z hZ) :
    Continuous (fun Z : siegelInvertibleLocus g => Sp2.mobius g Z.1 (u Z.1 Z.2)) := by
  have hEq :
      (fun Z : siegelInvertibleLocus g => Sp2.mobius g Z.1 (u Z.1 Z.2)) =
        (siegelInvertibleLocus g).domRestrict (sp2MobiusFun g) := by
    funext Z
    exact (sp2MobiusFun_eq_mobius g Z.1 (u Z.1 Z.2) (hu Z.1 Z.2)).symm
  rw [hEq, ← continuousOn_iff_continuous_domRestrict]
  exact continuousOn_sp2MobiusFun g

/-- `sp2MobiusFun g` preserves `OperatorSiegelDomain A` on `siegelInvertibleLocus g`. -/
theorem sp2MobiusFun_mem_operatorSiegelDomain (g : Sp2 A) {Z : A}
    (hZ : Z ∈ siegelInvertibleLocus g) :
    IsStrictPosIm (sp2MobiusFun g Z) := by
  rw [sp2MobiusFun_eq_mobius g Z hZ.2.unit rfl]
  exact isStrictPosIm_mobius g Z hZ.2.unit rfl hZ.1

end OperatorSiegelDomain

section UnitaryHomogeneousSpace

variable {A : Type*} [CStarAlgebra A]

/-- The centralizer subgroup of `P` inside the unitary group `unitary A`. -/
def unitaryStabilizer (P : A) : Subgroup (unitary A) where
  carrier := {U : unitary A | (U : A) * P = P * (U : A)}
  mul_mem' {U V} hU hV := by
    change (U : A) * (V : A) * P = P * ((U : A) * (V : A))
    calc (U : A) * (V : A) * P = (U : A) * ((V : A) * P) := by noncomm_ring
      _ = (U : A) * (P * (V : A)) := by rw [hV]
      _ = ((U : A) * P) * (V : A) := by noncomm_ring
      _ = P * ((U : A) * (V : A)) := by rw [hU]; noncomm_ring
  one_mem' := by simp
  inv_mem' {U} hU := by
    change ((U⁻¹ : unitary A) : A) * P = P * ((U⁻¹ : unitary A) : A)
    have hUstar : star (U : A) * (U : A) = 1 := Unitary.coe_star_mul_self U
    have hUstarR : (U : A) * star (U : A) = 1 := Unitary.coe_mul_star_self U
    have hInv : ((U⁻¹ : unitary A) : A) = star (U : A) := rfl
    rw [hInv]
    calc star (U : A) * P = star (U : A) * P * ((U : A) * star (U : A)) := by
          rw [hUstarR, mul_one]
      _ = star (U : A) * (P * (U : A)) * star (U : A) := by noncomm_ring
      _ = (star (U : A) * (U : A)) * P * star (U : A) := by rw [← hU]; noncomm_ring
      _ = P * star (U : A) := by rw [hUstar, one_mul]

/-- The topological homogeneous space `U(A) / U_P(A)`. -/
abbrev UnitaryHomogeneousSpace (P : A) := (unitary A) ⧸ unitaryStabilizer P

/-- Well-defined orbit map `[U] ↦ U P U*` from `U(A) / U_P(A)` into `A`. -/
def unitaryOrbitMap (P : A) : UnitaryHomogeneousSpace P → A :=
  Quotient.lift (fun U : unitary A => (U : A) * P * star (U : A)) fun U V hUV => by
    have hStab : ((U⁻¹ * V : unitary A) : A) * P = P * ((U⁻¹ * V : unitary A) : A) :=
      QuotientGroup.leftRel_apply.mp hUV
    have hV : ((U⁻¹ * V : unitary A) : A) = star (U : A) * (V : A) := rfl
    rw [hV] at hStab
    have hUstar : (U : A) * star (U : A) = 1 := Unitary.coe_mul_star_self U
    have hVstar : (V : A) * star (V : A) = 1 := Unitary.coe_mul_star_self V
    calc (U : A) * P * star (U : A)
        = (U : A) * P * star (U : A) * ((V : A) * star (V : A)) := by
          rw [hVstar, mul_one]
      _ = (U : A) * (P * (star (U : A) * (V : A))) * star (V : A) := by noncomm_ring
      _ = (U : A) * ((star (U : A) * (V : A)) * P) * star (V : A) := by rw [← hStab]
      _ = ((U : A) * star (U : A)) * (V : A) * P * star (V : A) := by noncomm_ring
      _ = (V : A) * P * star (V : A) := by rw [hUstar, one_mul]

/-- The orbit map `U(A) / U_P(A) → A` is continuous in the quotient and norm topologies. -/
theorem continuous_unitaryOrbitMap (P : A) : Continuous (unitaryOrbitMap P) := by
  unfold unitaryOrbitMap
  apply Continuous.quotient_lift
  exact (continuous_subtype_val.mul continuous_const).mul continuous_subtype_val.star

/-- The orbit map `U(A) / U_P(A) → A` is injective. -/
theorem unitaryOrbitMap_injective (P : A) : Function.Injective (unitaryOrbitMap P) := by
  intro x y hxy
  induction x using Quotient.inductionOn' with | h U =>
  induction y using Quotient.inductionOn' with | h V =>
  apply Quotient.sound'
  rw [QuotientGroup.leftRel_apply]
  change ((U⁻¹ * V : unitary A) : A) * P = P * ((U⁻¹ * V : unitary A) : A)
  have hUV : ((U⁻¹ * V : unitary A) : A) = star (U : A) * (V : A) := rfl
  rw [hUV]
  have hEq : (U : A) * P * star (U : A) = (V : A) * P * star (V : A) := hxy
  have hUstar : star (U : A) * (U : A) = 1 := Unitary.coe_star_mul_self U
  have hVstar : star (V : A) * (V : A) = 1 := Unitary.coe_star_mul_self V
  calc star (U : A) * (V : A) * P
      = star (U : A) * ((V : A) * P * (star (V : A) * (V : A))) := by
        rw [hVstar, mul_one]; noncomm_ring
    _ = star (U : A) * ((V : A) * P * star (V : A)) * (V : A) := by noncomm_ring
    _ = star (U : A) * ((U : A) * P * star (U : A)) * (V : A) := by rw [← hEq]
    _ = (star (U : A) * (U : A)) * P * (star (U : A) * (V : A)) := by noncomm_ring
    _ = P * (star (U : A) * (V : A)) := by rw [hUstar, one_mul]

/-- `U(A)`-equivariance of the orbit map `[U] ↦ U P U*`. -/
theorem unitaryOrbitMap_smul (P : A) (W : unitary A) (x : UnitaryHomogeneousSpace P) :
    unitaryOrbitMap P (W • x) = (W : A) * unitaryOrbitMap P x * star (W : A) := by
  induction x using Quotient.inductionOn' with | h U =>
  change ((W : A) * (U : A)) * P * star ((W : A) * (U : A)) =
    (W : A) * ((U : A) * P * star (U : A)) * star (W : A)
  rw [star_mul]
  noncomm_ring

/-- `unitary A` is a topological group in the subspace topology inherited from `A`. -/
theorem isTopologicalGroup_unitary : IsTopologicalGroup (unitary A) :=
  inferInstance

/-- `unitary A` is norm-closed in `A`. -/
theorem isClosed_unitary_set : IsClosed (unitary A : Set A) :=
  isClosed_unitary

/-- Continuous left action of the topological unitary group `unitary A` on `UnitaryHomogeneousSpace P`. -/
theorem continuousSMul_unitaryHomogeneousSpace (P : A) :
    ContinuousSMul (unitary A) (UnitaryHomogeneousSpace P) :=
  inferInstance

/-- The stabilizer `unitaryStabilizer P` is closed in `unitary A`. -/
theorem isClosed_unitaryStabilizer (P : A) :
    IsClosed (unitaryStabilizer P : Set (unitary A)) := by
  let f : unitary A → A := fun U => (U : A) * P - P * (U : A)
  have hfCont : Continuous f :=
    (continuous_subtype_val.mul continuous_const).sub
      (continuous_const.mul continuous_subtype_val)
  have hPre : (unitaryStabilizer P : Set (unitary A)) = f ⁻¹' {0} := by
    ext U
    simp [f, unitaryStabilizer, sub_eq_zero]
  rw [hPre]
  exact isClosed_singleton.preimage hfCont

/-- The homogeneous quotient `U(A) / U_P(A)` is a `T₁` topological space. -/
theorem t1Space_unitaryHomogeneousSpace (P : A) :
    T1Space (UnitaryHomogeneousSpace P) :=
  QuotientGroup.t1Space_iff.mpr (isClosed_unitaryStabilizer P)

end UnitaryHomogeneousSpace

section HilbertSpaceSpecializations

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The quadratic form of the operator imaginary part is the imaginary part
of the usual complex quadratic form. The operator adjoint is retained in this
identity; no normality or commutativity assumption on `Z` is needed. -/
theorem inner_opIm_re_eq_inner_im (Z : H →L[ℂ] H) (x : H) :
    (inner ℂ x (opIm Z x)).re = (inner ℂ x (Z x)).im := by
  have hadj : inner ℂ x ((star Z) x) = star (inner ℂ x (Z x)) := by
    rw [ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
    exact (inner_conj_symm (Z x) x).symm
  unfold opIm opKernel
  rw [smul_apply, inner_smul_right,
    sub_apply, inner_sub_right, hadj]
  rw [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
  norm_num
  ring

/-- In the Hilbert-space representation, a strict operator Siegel lower bound
implies strict positivity of every nonzero imaginary quadratic form. -/
theorem inner_im_pos_of_isStrictPosIm (Z : H →L[ℂ] H) (hZ : IsStrictPosIm Z)
    {x : H} (hx : x ≠ 0) : 0 < (inner ℂ x (Z x)).im := by
  obtain ⟨ε, hε, hbound⟩ := hZ
  have hnonneg : (0 : H →L[ℂ] H) ≤ opIm Z - algebraMap ℝ (H →L[ℂ] H) ε :=
    sub_nonneg.mpr hbound
  have hpositive : (opIm Z - algebraMap ℝ (H →L[ℂ] H) ε).IsPositive :=
    ContinuousLinearMap.nonneg_iff_isPositive.mp hnonneg
  have hquad := hpositive.re_inner_nonneg_right x
  have hscalar : algebraMap ℝ (H →L[ℂ] H) ε = ε • (1 : H →L[ℂ] H) :=
    Algebra.algebraMap_eq_smul_one ε
  have hscalarApply : (algebraMap ℝ (H →L[ℂ] H) ε) x = (ε : ℂ) • x := by
    rw [hscalar]
    simp
  have hscalarQuad :
      (inner ℂ x ((algebraMap ℝ (H →L[ℂ] H) ε) x)).re = ε * ‖x‖ ^ 2 := by
    rw [hscalarApply, inner_smul_right, inner_self_eq_norm_sq_to_K]
    have hnormre : ((‖x‖ : ℂ) ^ 2).re = ‖x‖ ^ 2 := by
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero]
    exact congrArg (fun t : ℝ => ε * t) hnormre
  change 0 ≤ (inner ℂ x ((opIm Z - algebraMap ℝ (H →L[ℂ] H) ε) x)).re at hquad
  rw [sub_apply, inner_sub_right, Complex.sub_re,
    hscalarQuad] at hquad
  have him := inner_opIm_re_eq_inner_im Z x
  rw [him] at hquad
  have hxnorm : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  exact lt_of_lt_of_le (mul_pos hε hxnorm) (le_of_sub_nonneg hquad)

/-- Every operator in the strict operator Siegel domain is injective. This
follows from the uniform positive lower bound on its imaginary part and holds
without a normality assumption. -/
theorem injective_of_isStrictPosIm (Z : H →L[ℂ] H) (hZ : IsStrictPosIm Z) :
    Function.Injective Z := by
  intro x y hxy
  by_contra hne
  have hx : x - y ≠ 0 := sub_ne_zero.mpr hne
  have hker : Z (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  have hpositive := inner_im_pos_of_isStrictPosIm Z hZ hx
  rw [hker] at hpositive
  simp at hpositive

/-- Explicit `B(H) = H →L[ℂ] H` specialization: the operator Siegel upper half-plane
    `{Z : H →L[ℂ] H | IsStrictPosIm Z}` is norm-open. -/
theorem opSiegelDomain_B_isOpen :
    IsOpen {Z : H →L[ℂ] H | IsStrictPosIm Z} :=
  isOpen_operatorSiegelDomain

/-- Explicit `B(H) = H →L[ℂ] H` specialization: `Sp₂(B(H))` preserves the operator
    Siegel domain `ℋ(B(H))`. -/
theorem sp2_B_preserves_operatorSiegelDomain (g : Sp2 (H →L[ℂ] H)) (Z : H →L[ℂ] H)
    (u : (H →L[ℂ] H)ˣ) (hu : Sp2.j g Z = u) (hZ : IsStrictPosIm Z) :
    IsStrictPosIm (Sp2.mobius g Z u) :=
  isStrictPosIm_mobius g Z u hu hZ

/-- Explicit `B(H) = H →L[ℂ] H` specialization: the invertible-denominator Siegel locus
    is norm-open and `sp2MobiusFun g` is continuous on it. -/
theorem sp2_B_mobius_continuousOn (g : Sp2 (H →L[ℂ] H)) :
    IsOpen (siegelInvertibleLocus g) ∧ ContinuousOn (sp2MobiusFun g) (siegelInvertibleLocus g) :=
  ⟨isOpen_siegelInvertibleLocus g, continuousOn_sp2MobiusFun g⟩

/-- Explicit `B(H) = H →L[ℂ] H` specialization: the orbit map `U(B(H)) / U_P(B(H)) → B(H)`
    is continuous in the quotient and operator-norm topologies. -/
theorem unitaryHomogeneousSpace_B_continuous (P : H →L[ℂ] H) :
    Continuous (unitaryOrbitMap P) :=
  continuous_unitaryOrbitMap P

/-- Explicit `B(H) = H →L[ℂ] H` specialization: `U(B(H))` is a topological group acting
    continuously on `U(B(H)) / U_P(B(H))`, which is `T₁`. -/
theorem unitaryHomogeneousSpace_B_topologicalAction (P : H →L[ℂ] H) :
    IsTopologicalGroup (unitary (H →L[ℂ] H)) ∧
    ContinuousSMul (unitary (H →L[ℂ] H)) (UnitaryHomogeneousSpace P) ∧
    T1Space (UnitaryHomogeneousSpace P) :=
  ⟨isTopologicalGroup_unitary, continuousSMul_unitaryHomogeneousSpace P,
    t1Space_unitaryHomogeneousSpace P⟩

end HilbertSpaceSpecializations

#print axioms isSelfAdjoint_opIm
#print axioms norm_opIm_le
#print axioms continuous_opKernel
#print axioms continuous_opIm
#print axioms isOpen_operatorSiegelDomain
#print axioms isStrictPosIm_mobius
#print axioms isOpen_siegelInvertibleLocus
#print axioms continuousAt_sp2MobiusFun
#print axioms continuousOn_sp2MobiusFun
#print axioms continuous_sp2Mobius_on_locus
#print axioms sp2MobiusFun_mem_operatorSiegelDomain
#print axioms continuous_unitaryOrbitMap
#print axioms unitaryOrbitMap_injective
#print axioms unitaryOrbitMap_smul
#print axioms isTopologicalGroup_unitary
#print axioms isClosed_unitary_set
#print axioms continuousSMul_unitaryHomogeneousSpace
#print axioms isClosed_unitaryStabilizer
#print axioms t1Space_unitaryHomogeneousSpace
#print axioms opSiegelDomain_B_isOpen
#print axioms sp2_B_preserves_operatorSiegelDomain
#print axioms sp2_B_mobius_continuousOn
#print axioms unitaryHomogeneousSpace_B_continuous
#print axioms unitaryHomogeneousSpace_B_topologicalAction

end InfoGeometry.OperatorAlgebra.OperatorSiegelHomogeneousSpace
