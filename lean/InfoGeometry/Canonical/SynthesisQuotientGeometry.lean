/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.SpectralJetScheme
import InfoGeometry.Canonical.KuboMoriBogoliubovPositiveForm
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.BilinearForm.Properties

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Canonical.SynthesisQuotientGeometry
open InfoGeometry.Canonical.DrazinCyclicModule
open InfoGeometry.Canonical.SpectralJetScheme
open KuboMoriBogoliubov

section Abstract
variable {V E : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup E] [Module ℝ E]

/-- Pullback of a faithful susceptibility along a possibly noninjective
synthesis operator. -/
def pullback (B : LinearMap.BilinForm ℝ E) (S : V →ₗ[ℝ] E) :
    LinearMap.BilinForm ℝ V := B.compl₁₂ S S

@[simp] theorem pullback_apply (B : LinearMap.BilinForm ℝ E) (S : V →ₗ[ℝ] E) (v w : V) :
    pullback B S v w = B (S v) (S w) := rfl

theorem quadratic_zero_iff (B : LinearMap.BilinForm ℝ E)
    (hp : ∀ x, x ≠ 0 → 0 < B x x) (S : V →ₗ[ℝ] E) (v : V) :
    pullback B S v v = 0 ↔ S v = 0 := by
  rw [pullback_apply]
  constructor
  · intro h
    by_contra hn
    exact (ne_of_gt (hp _ hn)) h
  · intro h
    simp [h]

theorem pullback_ker_eq (B : LinearMap.BilinForm ℝ E)
    (hp : ∀ x, x ≠ 0 → 0 < B x x) (S : V →ₗ[ℝ] E) :
    (pullback B S).ker = S.ker := by
  ext v
  constructor
  · intro h
    have hh : pullback B S v = 0 := h
    have hz := congrArg (fun f : V →ₗ[ℝ] ℝ => f v) hh
    exact (quadratic_zero_iff B hp S v).mp hz
  · intro h
    have hs : S v = 0 := h
    change pullback B S v = 0
    ext w
    simp [hs]

/-- Metric on the actual coimage quotient, transported by the first
isomorphism theorem to the image. -/
def quotientInclusion (S : V →ₗ[ℝ] E) : (V ⧸ S.ker) →ₗ[ℝ] E :=
  S.ker.liftQ S le_rfl

theorem quotientInclusion_injective (S : V →ₗ[ℝ] E) :
    Function.Injective (quotientInclusion S) := by
  intro a b hab
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective S.ker a
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective S.ker b
  change S x = S y at hab
  have hh : x - y ∈ S.ker := by
    change S (x - y) = 0
    rw [map_sub, hab, sub_self]
  have hz : S.ker.mkQ (x - y) = 0 := by
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
    exact hh
  rw [map_sub, sub_eq_zero] at hz
  exact hz

def quotientMetric (B : LinearMap.BilinForm ℝ E) (S : V →ₗ[ℝ] E) :
    LinearMap.BilinForm ℝ (V ⧸ S.ker) := pullback B (quotientInclusion S)

theorem quotientMetric_pos (B : LinearMap.BilinForm ℝ E)
    (hp : ∀ x, x ≠ 0 → 0 < B x x) (S : V →ₗ[ℝ] E)
    (v : V ⧸ S.ker) (hv : v ≠ 0) : 0 < quotientMetric B S v v := by
  apply hp
  intro h
  apply hv
  exact quotientInclusion_injective S (h.trans (map_zero _).symm)

theorem quotientMetric_mk (B : LinearMap.BilinForm ℝ E) (S : V →ₗ[ℝ] E)
    (v w : V) :
    quotientMetric B S (S.ker.mkQ v) (S.ker.mkQ w) = pullback B S v w := rfl

/-- A symmetry of features descends to the observable quotient. -/
theorem kernel_invariant (S : V →ₗ[ℝ] E) (T : V →ₗ[ℝ] V) (U : E →ₗ[ℝ] E)
    (h : ∀ v, S (T v) = U (S v)) (v : V) (hv : v ∈ S.ker) : T v ∈ S.ker := by
  change S (T v) = 0
  rw [h, show S v = 0 from hv, map_zero]

theorem pullback_equivariant (B : LinearMap.BilinForm ℝ E)
    (S : V →ₗ[ℝ] E) (T : V →ₗ[ℝ] V) (U : E →ₗ[ℝ] E)
    (h : ∀ v, S (T v) = U (S v)) (hu : ∀ x y, B (U x) (U y) = B x y)
    (v w : V) : pullback B S (T v) (T w) = pullback B S v w := by
  simp only [pullback_apply, h, hu]

end Abstract

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The actual native BKM owner, rather than a new scalar response. -/
def cyclicBKM (rho : FaithfulDensityState n) (W N : Matrix n n ℝ) :
    LinearMap.BilinForm ℝ (Polynomial ℝ) :=
  pullback rho.bkmBilinForm (synthesis W N)

theorem cyclicBKM_kernel (rho : FaithfulDensityState n) (W N : Matrix n n ℝ)
    (r : ℕ) (hr : ExactOrder W N r) :
    (cyclicBKM rho W N).ker = (jetIdeal ℝ r).restrictScalars ℝ := by
  rw [cyclicBKM, pullback_ker_eq _ rho.bkmBilinForm_pos,
    synthesis_ker_eq_jetIdeal W N r hr]

def jetInclusion (W N : Matrix n n ℝ) (r : ℕ) (hr : ExactOrder W N r) :
    JetAlgebra ℝ r →ₗ[ℝ] Matrix n n ℝ :=
  (LinearMap.range (synthesis W N)).subtype.comp (jetRealization W N r hr).toLinearMap

def jetBKM (rho : FaithfulDensityState n) (W N : Matrix n n ℝ) (r : ℕ)
    (hr : ExactOrder W N r) : LinearMap.BilinForm ℝ (JetAlgebra ℝ r) :=
  pullback rho.bkmBilinForm (jetInclusion W N r hr)

theorem jetBKM_pos (rho : FaithfulDensityState n) (W N : Matrix n n ℝ) (r : ℕ)
    (hr : ExactOrder W N r) (v : JetAlgebra ℝ r) (hv : v ≠ 0) :
    0 < jetBKM rho W N r hr v v := by
  apply rho.bkmBilinForm_pos
  intro h
  apply hv
  apply (jetRealization W N r hr).injective
  rw [map_zero]
  apply Subtype.ext
  exact h

end InfoGeometry.Canonical.SynthesisQuotientGeometry
