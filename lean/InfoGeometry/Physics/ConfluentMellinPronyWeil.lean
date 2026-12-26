/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.ConfluentHankelGeometry
import InfoGeometry.Canonical.HermitianBKMSynthesis
import InfoGeometry.Canonical.ArithmeticExplicitFormulaNormalization

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Physics.ConfluentMellinPronyWeil
open InfoGeometry.Canonical
open ConfluentSpectralFunctional ConfluentHankelGeometry
open SynthesisFaithfulnessCriterion HermitianBKMSynthesis KuboMoriBogoliubov

variable {I n : Type*} [Fintype I] [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℂ

def reflect (sigma : I → I) : (I → ℂ) →ₗ[ℂ] (I → ℂ) where
  toFun v i := v (sigma i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem reflect_invol (sigma : I → I) (hs : Function.Involutive sigma)
    (v : I → ℂ) : reflect sigma (reflect sigma v)=v := by
  funext i
  exact congrArg v (hs i)

/-- The previous faithfulness bridge now applies to combined, rather than
order-resolved, observations. At least one seed on every odd pair must survive. -/
theorem combined_transverse (F : ConfluentSpectralFunctional.Packet ℂ Mat I)
    (hn : ∀ i,F.node i≠0) (sigma : I → I) (hs : Function.Involutive sigma)
    (hv : ∀ i, sigma i≠i→F.seed i≠0 ∨ F.seed (sigma i)≠0) :
    FamilyTransverse (sample F) (reflect sigma) := by
  intro v hz
  classical
  have hk := (exact_sample_kernel F hn (v-reflect sigma v)).mp hz
  funext i
  change v i-v (sigma i)=0
  by_cases hi : sigma i=i
  · rw [hi,sub_self]
  · rcases hv i hi with h | h
    · exact (smul_eq_zero.mp (hk i)).resolve_right h
    · have he := (smul_eq_zero.mp (hk (sigma i))).resolve_right h
      change v (sigma i)-v (sigma (sigma i))=0 at he
      rw [hs i] at he
      exact sub_eq_zero.mpr (sub_eq_zero.mp he).symm

theorem combined_bkm_positivity_iff (rho : FaithfulDensityState n)
    (F : ConfluentSpectralFunctional.Packet ℂ Mat I) (hn : ∀ i,F.node i≠0)
    (sigma : I → I) (hs : Function.Involutive sigma)
    (hv : ∀ i,sigma i≠i→F.seed i≠0∨F.seed (sigma i)≠0) :
    (∀ m v,0≤twisted (realBKM rho) (sample F m) (reflect sigma) v) ↔
      reflect sigma=LinearMap.id :=
  family_twisted_nonneg_iff (fun _ : Fin F.length => realBKM rho)
    (fun _ => realBKM_zero rho) (fun _ => realBKM_neg_right rho)
    (fun _ => realBKM_pos rho) (sample F) (reflect sigma)
    (reflect_invol sigma hs) (combined_transverse F hn sigma hs hv)

/-- This is the conditional global bridge, not an arithmetic explicit-formula
proof. CRT and Prony discharge the finite transversality input. -/
theorem combined_weil_reflection {Test : Type*} (rho : FaithfulDensityState n)
    (F : ConfluentSpectralFunctional.Packet ℂ Mat I) (hn : ∀ i,F.node i≠0)
    (sigma : I → I) (hs : Function.Involutive sigma)
    (hv : ∀ i,sigma i≠i→F.seed i≠0∨F.seed (sigma i)≠0)
    (Weil : Test → ℝ)
    (E : ArithmeticExplicitFormulaNormalization.OddTestRealization
      (reflect sigma) (sample F) (fun _ => realBKM rho) Weil)
    (hw : ∀ g,0≤Weil g) : reflect sigma=LinearMap.id :=
  ArithmeticExplicitFormulaNormalization.weil_positivity_implies_reflection_id
    (reflect sigma) (reflect_invol sigma hs) (sample F) (fun _ => realBKM rho)
    Weil E (fun _ => realBKM_neg_right rho) (fun _ => realBKM_pos rho)
    (combined_transverse F hn sigma hs hv) hw

end InfoGeometry.Physics.ConfluentMellinPronyWeil
