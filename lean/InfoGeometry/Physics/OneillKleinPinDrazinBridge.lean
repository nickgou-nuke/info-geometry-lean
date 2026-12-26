/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.EquivariantOneillBerezinian
import InfoGeometry.Canonical.SouriauBKMPeirceReduction
import InfoGeometry.Canonical.SouriauLegendreMomentum
import InfoGeometry.Physics.ChiralCyclicSpectralSchemeBridge

/-!
# O'Neill Klein Pin Drazin Bridge

Connects Drazin stable/radical decompositions with O'Neill-Peirce curvature reduction,
Klein cohomology Pin classes, and Souriau centered BKM Legendre graphs.
-/

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Physics.OneillKleinPinDrazinBridge
open InfoGeometry.Canonical
open SynthesisProjectorCurvature DrazinCyclicModule SpectralJetScheme
open CyclicEquivariantBerezinian DrazinPeirceSpectralResolvent
open InfoGeometry.Physics.ChiralCyclicSpectralSchemeBridge
open InfoGeometry.Physics.ChiralHodgeDrazinBerezinianLocalIndex
open KleinPresentedGroup KleinGlobalBerezinianDescent KleinPinProjectiveLift
open KleinPinMultiplierComparison KleinBerezinianCocycle KleinPinSpectralEquivariance
open CategoryTheory groupCohomology
open KuboMoriBogoliubov

variable {E : Type*} [LieRing E] [Module ℝ E] [LieAlgebra ℝ E]

/-- Stable Drazin splitting equals the observable horizontal splitting only
under an explicit compatibility assumption. -/
theorem drazin_oneill
    {B : LinearMap.BilinForm ℝ E}
    {C : CoarseGrainedOrbitFibration.OrthogonalCoarseGraining B}
    (R : OneillMetricReduction.Reduction B C)
    (H : Module.End ℝ E) (D : DrazinWitness H) (hP : C.P=D.stable)
    (x y : E) (hx : C.P x=x) (hy : C.P y=y) :
    B (R.horizontalCurvature x y y) x =
      B (R.fullCurvature x y y) x+
        3*B (projectorCurvature D.stable (R.D x) (R.D y) y) x := by
  have h := OneillPeirceCurvature.oneill_peirce_reduction_correspondence R x y hx hy
  unfold OneillPeirceCurvature.grassmannCurvature at h
  rw [hP] at h
  exact h

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Complementary Peirce seed on the actual Drazin generalized kernel. -/
def radicalSeed (H : Matrix n n ℝ) (D : DrazinWitness H)
    (a b : Matrix n n ℝ) : Matrix n n ℝ :=
  projectorCurvature D.radical a b

theorem radical_observable_length (H : Matrix n n ℝ) (D : DrazinWitness H)
    (a b : Matrix n n ℝ) :
    ∃ r ≤ D.index+1,
      ExactOrder (radicalSeed H D a b) (H*D.radical) r ∧
      Module.finrank ℝ (LinearMap.range (synthesis (K := ℝ)
        (radicalSeed H D a b) (H*D.radical)))=r := by
  have hn : (H*D.radical)^(D.index+1)=0 := by
    rw [D.radical_commutes.mul_pow,D.radical_pow_succ,pow_succ',
      mul_assoc,D.power_radical_zero,mul_zero]
  obtain ⟨r,hr,he⟩ := exactOrder_exists (radicalSeed H D a b) (H*D.radical)
    (D.index+1) (by rw [hn,mul_zero])
  exact ⟨r,hr,he,cyclicRange_finrank _ _ _ he⟩

/-- Existing Klein cohomology owner, specialized to the observable cyclic
length. This follows only for actual lifts of the two graded sectors. -/
theorem radical_pin_class (H : Matrix n n ℝ) (D : DrazinWitness H)
    (a b : Matrix n n ℝ) (r : ℕ)
    (hr : ExactOrder (radicalSeed H D a b) (H*D.radical) r)
    (U : ProjectiveLift (Matrix (Fin (evenRank r)) (Fin (evenRank r)) ℝ)ˣ)
    (V : ProjectiveLift (Matrix (Fin (oddRank r)) (Fin (oddRank r)) ℝ)ˣ)
    (h : defect U.multiplier=defect V.multiplier) :
    Module.finrank ℝ (LinearMap.range (synthesis (K := ℝ)
      (radicalSeed H D a b) (H*D.radical)))=r ∧
    H2π Coeff (nativeCocycle (subtract (dimensionMultiplier (evenRank r) U.multiplier)
       (dimensionMultiplier (oddRank r) V.multiplier))) =
       kleinClass ((r : F₂)*defect U.multiplier) :=
  ⟨cyclicRange_finrank _ _ _ hr, cyclic_pin_class r U V h⟩

/-- Actual Souriau cotangent graph theorem with centered BKM response
as the Hessian candidate. Isotropy is algebraic; analytic Hessian
identification needs the partition-function derivative theorem. -/
theorem souriau_centered_legendre_graph (rho : FaithfulDensityState n)
    (u v : Matrix n n ℝ) :
    SouriauLegendreMomentum.symplectic
      (u,SouriauBKMPeirceReduction.susceptibility rho u)
      (v,SouriauBKMPeirceReduction.susceptibility rho v)=0 ∧
    SouriauLegendreMomentum.neutralMetric
      (u,SouriauBKMPeirceReduction.susceptibility rho u)
      (v,SouriauBKMPeirceReduction.susceptibility rho v)=
      2*SouriauBKMPeirceReduction.susceptibility rho u v := by
  apply SouriauLegendreMomentum.legendre_graph
  intro x y
  rw [SouriauBKMPeirceReduction.susceptibility_identity,
    SouriauBKMPeirceReduction.susceptibility_identity]
  have h : rho.bkmBilinForm x y=rho.bkmBilinForm y x := rho.bkm_metric_symmetry x y
  rw [h,mul_comm]

/-- Non-commutativity witness on `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem oneillKleinPin_matrix2_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := fun i j => if i = 0 ∧ j = 1 then 1 else 0
  let B : Matrix (Fin 2) (Fin 2) ℝ := fun i j => if i = 1 ∧ j = 0 then 1 else 0
  refine ⟨A, B, ?_⟩
  intro h
  have h00 : (A * B) 0 0 = (B * A) 0 0 := congr_fun (congr_fun h 0) 0
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two] at h00
  simp [A, B] at h00

end InfoGeometry.Physics.OneillKleinPinDrazinBridge
