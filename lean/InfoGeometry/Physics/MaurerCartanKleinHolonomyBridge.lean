/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.KleinEquivariantMaurerCartan
import InfoGeometry.Canonical.KleinGlobalBerezinianDescent
import InfoGeometry.Canonical.KleinBerezinianVectorBundleCore
import InfoGeometry.Canonical.KleinBerezinianCocycle
import InfoGeometry.Canonical.KleinPinProjectiveLift
import InfoGeometry.Canonical.KleinPinMultiplierComparison
import InfoGeometry.Canonical.KleinNativeH2Classification
import InfoGeometry.Canonical.KleinIntegralLatticeQuantization
import InfoGeometry.Canonical.KleinNativeTwistedIntegralCohomology
import InfoGeometry.Physics.EntropyDeRhamBerryHolonomyBridge
import InfoGeometry.Physics.MaurerCartanDeterminantTower

/-!
# Maurer–Cartan Klein Holonomy Bridge

Connects the noncommutative `KleinEquivariantMaurerCartan` forms, `ProjectiveLift`
multipliers, native `H²(KleinGroup, F₂)` and twisted `H²(KleinGroup, ℤ)`
classifications, global Berezinian `VectorBundleCore` descent, and the
associative determinant-curvature tower in `EntropyDeRhamBerryHolonomyBridge`
and `MaurerCartanDeterminantTower`.
-/

set_option autoImplicit false
noncomputable section

namespace InfoGeometry.Physics.MaurerCartanKleinHolonomyBridge

open CategoryTheory groupCohomology
open InfoGeometry.Canonical.KleinPresentedGroup
open InfoGeometry.Canonical.KleinBerezinianCocycle
open InfoGeometry.Canonical.KleinEquivariantMaurerCartan
open InfoGeometry.Canonical.KleinPinMultiplierComparison
open InfoGeometry.Canonical.KleinPinProjectiveLift
open InfoGeometry.Canonical.KleinNativeH2Classification
open InfoGeometry.Canonical.KleinGlobalBerezinianDescent
open InfoGeometry.Canonical.KleinBerezinianVectorBundleCore
open InfoGeometry.Canonical.KleinIntegralLatticeQuantization
open InfoGeometry.Canonical.KleinNativeTwistedIntegralCohomology
open InfoGeometry.Geometry.AssociativeGaugeConnection
open InfoGeometry.Physics.EntropyDeRhamBerryHolonomyBridge
open InfoGeometry.Physics.MaurerCartanDeterminantTower

section MaurerCartanAndAssociativeGauge

variable {A : Type*} [Ring A] [Algebra ℝ A]

/-- The Leibniz derivation predicate on `KleinEquivariantMaurerCartan` coincides
definitionally with `AssociativeGaugeConnection.IsLeibniz`. -/
theorem kleinLeibniz_iff_isLeibniz (D : A →ₗ[ℝ] A) :
    Leibniz D ↔ IsLeibniz D := Iff.rfl

/-- `KleinEquivariantMaurerCartan.theta D u` equals the zero-connection
right-frame gauge potential `gaugePotential D 0 u⁻¹`. -/
theorem kleinTheta_eq_framePotential (D : A →ₗ[ℝ] A) (hD : Leibniz D) (u : Aˣ) :
    theta D u = gaugePotential D 0 u⁻¹ := by
  have h := frame_potential D hD (0 : A) u
  simp only [mul_zero, zero_mul, zero_add] at h
  exact h.symm

/-- `KleinEquivariantMaurerCartan.covariant D u` equals the adjoint covariant
derivative with connection coefficient `theta D u`, and intertwines `transport`. -/
theorem klein_covariant_eq_adjointCovariant (D : A →ₗ[ℝ] A) (hD : Leibniz D)
    (u : Aˣ) (x : A) :
    covariant D u x = adjointCovariantDerivative D (theta D u) x ∧
      adjointCovariantDerivative D (theta D u) (transport u x) = transport u (D x) := by
  have heq : ∀ y, covariant D u y = adjointCovariantDerivative D (theta D u) y := by
    intro y
    simp only [covariant, adjointCovariantDerivative_apply, add_sub_assoc]
  refine ⟨heq x, ?_⟩
  rw [← heq (transport u x)]
  exact covariant_transport D hD u x

/-- For commuting Leibniz derivations `D, E`, both the Maurer–Cartan curvature
and the associative gauge curvature of `(theta D u, theta E u)` vanish. -/
theorem klein_theta_flat_both (D E : A →ₗ[ℝ] A)
    (hD : Leibniz D) (hE : Leibniz E) (hDE : ∀ x, D (E x) = E (D x)) (u : Aˣ) :
    InfoGeometry.Canonical.KleinEquivariantMaurerCartan.curvature D E u = 0 ∧
      InfoGeometry.Geometry.AssociativeGaugeConnection.curvature D E (theta D u) (theta E u) = 0 :=
  ⟨maurerCartan_flat D E hD hE u, frame_flat D E hD hE hDE u⟩

end MaurerCartanAndAssociativeGauge

section ProjectiveLiftAndDeterminantConnection

variable {n : Type*} [Fintype n] [DecidableEq n]

private abbrev Mat (n : Type*) := Matrix n n ℂ

/-- A matrix projective lift with constant central binary signs satisfies the
projective Maurer–Cartan product law in any real-linear derivation direction. -/
theorem matrixProjectiveLift_theta_product
    (D : Mat n →ₗ[ℝ] Mat n) (hD : Leibniz D)
    (P : ProjectiveLift (Mat n)ˣ)
    (hconst : ∀ t, D ↑(P.z t) = 0) (g h : KleinGroup) :
    theta D (P.U (g * h)) =
      transport (P.U h) (theta D (P.U g)) + theta D (P.U h) :=
  projective_theta D hD P.U P.z P.c hconst P.mul_rule g h

/-- On the determinant line bundle, a central projective sign `scalarSign t`
leaves the logarithmic determinant connection invariant and obeys the projective
product sum rule on `P.U (g * h)` for `P.z = scalarSign` (since `(±1)⁻¹ = ±1`). -/
theorem kleinProjective_determinantConnection_cocycle
    (P : ProjectiveLift (Mat n)ˣ)
    (hz : P.z = scalarSign)
    (Γ dUg dUh : Mat n) (g h : KleinGroup) :
    let zgh : Mat n := ↑(P.z (P.c g h))
    let Ug : Mat n := ↑(P.U g)
    let Uh : Mat n := ↑(P.U h)
    let Ugh : Mat n := ↑(P.U (g * h))
    determinantConnection
        (gaugeConnection Ugh Γ (zgh * (dUg * Uh + Ug * dUh))) =
      determinantConnection Γ + logDetForm Ug dUg + logDetForm Uh dUh := by
  intro zgh Ug Uh Ugh
  have hmul : zgh * Ugh = Ug * Uh := by
    have hrule := congrArg (fun u : (Mat n)ˣ => (u : Mat n)) (P.mul_rule g h)
    exact hrule.symm
  have hU_unit : IsUnit Ugh.det := (Matrix.isUnit_iff_isUnit_det Ugh).mp (P.U (g * h)).isUnit
  have hUg_unit : IsUnit Ug.det := (Matrix.isUnit_iff_isUnit_det Ug).mp (P.U g).isUnit
  have hUh_unit : IsUnit Uh.det := (Matrix.isUnit_iff_isUnit_det Uh).mp (P.U h).isUnit
  have hz_eq : zgh = ↑(scalarSign (A := Mat n) (P.c g h)) := by
    simp only [zgh, hz]
  have hz_inv : zgh⁻¹ = zgh := by
    rw [hz_eq]
    by_cases hc : P.c g h = 0
    · simp [scalarSign, hc]
    · have hneg : ((-1 : Mat n)⁻¹) = (-1 : Mat n) :=
        Matrix.inv_eq_right_inv (show (-1 : Mat n) * (-1 : Mat n) = 1 by simp)
      simp [scalarSign, hc, hneg]
  have hform : logDetForm Ugh (zgh * (dUg * Uh + Ug * dUh)) =
      logDetForm Ug dUg + logDetForm Uh dUh := by
    rw [← logDetForm_mul Ug Uh dUg dUh hUg_unit hUh_unit, ← hmul]
    unfold logDetForm
    rw [Matrix.mul_inv_rev, Matrix.mul_assoc, hz_inv]
  rw [determinantConnection_gauge Ugh Γ _ hU_unit, hform, add_assoc]

/-- Native `H²(KleinGroup, F₂)` classification of a projective lift together
with cyclic trace invariance of associative curvature powers under the
projective frame `P.U g` (whose central binary signs commute out). -/
theorem klein_relator_h2_and_curvature_trace
    (P : ProjectiveLift (Mat n)ˣ) (d : F₂)
    (hrel : P.U a * P.U b * (P.U a)⁻¹ * P.U b = P.z d)
    (D E : Module.End ℂ (Mat n)) (hD : IsLeibniz D) (hE : IsLeibniz E)
    (hDE : ∀ x, D (E x) = E (D x))
    (A₀ B₀ : Mat n) (g : KleinGroup) (k : ℕ) :
    H2π Coeff (nativeCocycle P.multiplier) = cohomologyLinearEquiv d ∧
      Matrix.trace
          ((InfoGeometry.Geometry.AssociativeGaugeConnection.curvature D E
            ((↑(P.U g)⁻¹ : Mat n) * A₀ * (P.U g : Mat n) +
              (↑(P.U g)⁻¹ : Mat n) * D (P.U g : Mat n))
            ((↑(P.U g)⁻¹ : Mat n) * B₀ * (P.U g : Mat n) +
              (↑(P.U g)⁻¹ : Mat n) * E (P.U g : Mat n))) ^ k) =
        Matrix.trace ((InfoGeometry.Geometry.AssociativeGaugeConnection.curvature D E A₀ B₀) ^ k) ∧
      Matrix.trace
          (InfoGeometry.Geometry.AssociativeGaugeConnection.curvature D E
            ((↑(P.U g)⁻¹ : Mat n) * A₀ * (P.U g : Mat n) +
              (↑(P.U g)⁻¹ : Mat n) * D (P.U g : Mat n))
            ((↑(P.U g)⁻¹ : Mat n) * B₀ * (P.U g : Mat n) +
              (↑(P.U g)⁻¹ : Mat n) * E (P.U g : Mat n))) =
        determinantCurvatureComponent (Matrix.trace (D B₀)) (Matrix.trace (E A₀)) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [cohomologyLinearEquiv, classLinear] using P.pin_comparison d hrel
  · exact trace_curvature_power_frame D E hD hE hDE
      (Matrix.traceLinearMap n ℂ ℂ) Matrix.trace_mul_comm A₀ B₀ (P.U g) k
  · exact determinant_curvature_frame D E hD hE hDE A₀ B₀ (P.U g)

/-- Every native 2-cocycle `x : cocycles₂ Coeff` determines a unique binary
defect via `normalize`, matching `cohomologyLinearEquiv` and `kleinClass_surjective`. -/
theorem cocycle_normalize_linear_class (x : cocycles₂ Coeff) :
    ∃! d : F₂, cohomologyLinearEquiv d = H2π Coeff x := by
  refine ⟨defect (normalize x), ?_, ?_⟩
  · change kleinClass (defect (normalize x)) = H2π Coeff x
    rw [← comparison_class (normalize x), ← normalize_class x]
  · intro d hd
    have hd' : kleinClass d = H2π Coeff x := hd
    have hx : kleinClass (defect (normalize x)) = H2π Coeff x := by
      rw [← comparison_class (normalize x), ← normalize_class x]
    exact (kleinClass_eq_iff d (defect (normalize x))).mp (hd'.trans hx.symm)

end ProjectiveLiftAndDeterminantConnection

section BerezinianDescentAndTwistedIntegralLattice

variable {X ι : Type*} [MulAction KleinGroup X]

/-- Integral cohomology equality in `H2 OrientationCoefficients` implies
mod-2 parity equality, lattice period equality, vanishing `berAnomaly`,
binary rephasing to a `StrictFactor`, topological `globalBerezinianCore` descent,
and preservation of `sections` by `descendedMaurerCartan`. -/
theorem integralClass_strict_berezinian_descent_bridge
    [Nonempty X] [TopologicalSpace X] (A : Atlas X ι)
    {k l : ℤ}
    (E : ProjectiveFactor X (canonical (k : F₂)))
    (O : ProjectiveFactor X (canonical (l : F₂)))
    (hdeck : ∀ (f : KleinGroup → ℝ) i j,
      ContinuousOn (fun x => f (A.deck i j x)) (A.baseSet i ∩ A.baseSet j))
    (hE : ∀ i j, ContinuousOn (fun x => E.factor (A.deck i j x) (A.lift i x))
      (A.baseSet i ∩ A.baseSet j))
    (hO : ∀ i j, ContinuousOn (fun x => O.factor (A.deck i j x) (A.lift i x))
      (A.baseSet i ∩ A.baseSet j))
    (hint : integralClass k = integralClass l) :
    (k = l) ∧
      (torusPeriod k = torusPeriod l) ∧
      (∀ g h : KleinGroup, berAnomaly (k : F₂) (l : F₂) g h = 1) ∧
      (∃ f : KleinGroup → F₂, ∀ g h x,
        corrected (berFactor E O) f g (h • x) * corrected (berFactor E O) f h x =
          corrected (berFactor E O) f (g * h) x) ∧
      Nonempty (VectorBundleCore ℝ (StrictFactor.BaseQuot (X := X)) ℝ ι) := by
  have hkl : k = l := (integralClass_eq_iff k l).mp hint
  have hper : torusPeriod k = torusPeriod l := by rw [hkl]
  have hmod : kleinClass (k : F₂) = kleinClass (l : F₂) := by
    rw [quantized_parity, hper, sub_self]
    norm_num
  have hber : ∀ g h : KleinGroup, berAnomaly (k : F₂) (l : F₂) g h = 1 :=
    (berAnomaly_cancel_iff (k : F₂) (l : F₂)).mpr hmod
  have hdef : defect (canonical (k : F₂)) = defect (canonical (l : F₂)) := by
    rw [canonical_defect, canonical_defect]
    exact (kleinClass_eq_iff (k : F₂) (l : F₂)).mp hmod
  have hreph : ∃ f : KleinGroup → F₂, ∀ g h x,
      corrected (berFactor E O) f g (h • x) * corrected (berFactor E O) f h x =
        corrected (berFactor E O) f (g * h) x :=
    (ber_rephase_iff E O).mpr hdef
  exact ⟨hkl, hper, hber, hreph,
    ⟨A.globalBerezinianCore E O hdef hdeck hE hO⟩⟩

/-- Strict refinement gap: degrees `k = 0` and `l = 2` agree in mod-2
Berezinian cohomology (`berAnomaly = 1`, `kleinClass 0 = kleinClass 2`,
so `berFactor` rephases to a `StrictFactor`), yet remain strictly distinct
in orientation-twisted integral cohomology (`integralClass 0 ≠ integralClass 2`)
and have distinct `torusPeriod`s (`0` vs `4`). -/
theorem mod2_cancellation_with_distinct_integralClass :
    (∀ g h : KleinGroup, berAnomaly (0 : F₂) ((2 : ℤ) : F₂) g h = 1) ∧
      kleinClass (0 : F₂) = kleinClass ((2 : ℤ) : F₂) ∧
      torusPeriod 0 = 0 ∧
      torusPeriod 2 = 4 ∧
      integralClass 0 ≠ integralClass 2 := by
  have h2 : ((2 : ℤ) : F₂) = (0 : F₂) := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g h
    rw [h2]
    exact (berAnomaly_cancel_iff 0 0).mpr rfl g h
  · rw [h2]
  · simp [torusPeriod_eq]
  · simp [torusPeriod_eq]
  · intro h
    have h02 : (0 : ℤ) = 2 := (integralClass_eq_iff 0 2).mp h
    omega

/-- Given any `StrictFactor X` (such as `strictBerezinian`), a pure-gauge
frame `u : (X → ℝ)ˣ` induces a descended Maurer–Cartan line connection
preserving global sections `T.sections`. -/
theorem strictFactor_descended_maurerCartan_preserves
    (T : StrictFactor X) (D : (X → ℝ) →ₗ[ℝ] (X → ℝ)) (hD : Leibniz D)
    (u : (X → ℝ)ˣ) (hpull : ∀ g s, D (StrictFactor.pull g s) = StrictFactor.pull g (D s))
    (hframe : ∀ g x, T.factor g x * (↑u : X → ℝ) (g • x) = (↑u : X → ℝ) x)
    (s : X → ℝ) (hs : s ∈ T.sections) :
    (T.descendedMaurerCartan D hD u hpull hframe ⟨s, hs⟩).1 =
      D s + theta D u * s := rfl

end BerezinianDescentAndTwistedIntegralLattice

end InfoGeometry.Physics.MaurerCartanKleinHolonomyBridge
