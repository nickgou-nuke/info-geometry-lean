/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Canonical.PrimeGibbsInfiniteLimit
import InfoGeometry.Canonical.GaloisGibbsBerezinian
import Mathlib.Algebra.BigOperators.Finsupp.Basic

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Canonical.VirtualSpectralMeasure
open scoped BigOperators _root_.Topology
open Filter Matrix GradedSpectralResolvent

abbrev Spectrum := ℝ →₀ ℤ

/-- The native free abelian group of signed spectral multiplicities. -/
def pairing (f : ℝ → ℝ) : Spectrum →+ ℝ :=
  Finsupp.liftAddHom fun a => {
    toFun := fun m => (m : ℝ)*f a
    map_zero' := by simp
    map_add' := by intro x y; push_cast; ring }

theorem pairing_sum (f : ℝ → ℝ) (w : Spectrum) :
    pairing f w = ∑ a ∈ w.support, (w a : ℝ)*f a := rfl

@[simp] theorem pairing_single (f : ℝ → ℝ) (a : ℝ) (m : ℤ) :
    pairing f (Finsupp.single a m) = (m : ℝ)*f a := by
  simp [pairing, Finsupp.sum_single_index]

def multiplicity {ι : Type*} [Fintype ι] (e : ι → ℝ) : Spectrum :=
  ∑ i, Finsupp.single (e i) 1

def virtualSpectrum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι → ℝ) (o : κ → ℝ) : Spectrum := multiplicity e - multiplicity o

theorem pairing_multiplicity {ι : Type*} [Fintype ι] (e : ι → ℝ) (f : ℝ → ℝ) :
    pairing f (multiplicity e) = ∑ i, f (e i) := by
  simp [multiplicity, map_sum]

theorem pairing_virtual {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι → ℝ) (o : κ → ℝ) (f : ℝ → ℝ) :
    pairing f (virtualSpectrum e o) = (∑ i, f (e i))-(∑ j, f (o j)) := by
  simp [virtualSpectrum, pairing_multiplicity]

theorem grade_swap_measure {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι → ℝ) (o : κ → ℝ) :
    virtualSpectrum o e = -virtualSpectrum e o := by
  unfold virtualSpectrum
  abel

theorem matching_modes_cancel {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ]
    (e : ι → ℝ) (o : κ → ℝ) (u : τ → ℝ) :
    virtualSpectrum (Sum.elim e u) (Sum.elim o u) = virtualSpectrum e o := by
  simp only [virtualSpectrum, multiplicity, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  abel

theorem multiplicity_permutation {ι : Type*} [Fintype ι] (e : ι → ℝ) (p : Equiv.Perm ι) :
    multiplicity (e ∘ p) = multiplicity e := by
  exact Equiv.sum_comp p (fun i => Finsupp.single (e i) (1 : ℤ))

def pointTest (a x : ℝ) : ℝ := if x=a then 1 else 0

theorem pairing_point (w : Spectrum) (a : ℝ) : pairing (pointTest a) w = (w a : ℝ) := by
  rw [pairing_sum]
  by_cases ha : a ∈ w.support
  · rw [Finset.sum_eq_single a]
    · simp [pointTest]
    · intro b _ h; simp [pointTest, h]
    · exact fun h => (h ha).elim
  · have hh : w a = 0 := Finsupp.notMem_support_iff.mp ha
    rw [hh, Int.cast_zero]
    apply Finset.sum_eq_zero
    intro b hb
    have h : b ≠ a := fun h => ha (h ▸ hb)
    simp [pointTest,h]

theorem pairing_complete (w v : Spectrum) :
    (∀ f : ℝ → ℝ, pairing f w = pairing f v) ↔ w=v := by
  constructor
  · intro h
    ext a
    have hh := h (pointTest a)
    rw [pairing_point, pairing_point] at hh
    exact_mod_cast hh
  · intro h; subst v; simp

def gradedResolvent (w : Spectrum) (z : ℝ) : ℝ := pairing (fun a => (z-a)⁻¹) w

theorem resolvent_residue (w : Spectrum) (a : ℝ) :
    Tendsto (fun z : ℝ => (z-a)*gradedResolvent w z)
      (𝓝[≠] a) (𝓝 (w a : ℝ)) := by
  have he : ∀ b : ℝ, Tendsto (fun z : ℝ => (w b : ℝ)*((z-a)*(z-b)⁻¹))
      (𝓝[≠] a) (𝓝 (if b=a then (w b : ℝ) else 0)) := by
    intro b
    by_cases h : b=a
    · subst b
      rw [if_pos rfl]
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hz' : z ≠ a := hz
      simp [sub_ne_zero.mpr hz']
    · rw [if_neg h]
      have hcont : ContinuousAt (fun z : ℝ => (w b : ℝ)*((z-a)*(z-b)⁻¹)) a := by
        exact continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).mul
          ((continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr (Ne.symm h))))
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hs := tendsto_finsetSum w.support (fun b _ => he b)
  have htarget : (∑ b ∈ w.support, if b=a then (w b : ℝ) else 0) = (w a : ℝ) := by
    rw [← pairing_point w a, pairing_sum]
    apply Finset.sum_congr rfl
    intro b _
    by_cases h : b=a <;> simp [pointTest,h]
  rw [htarget] at hs
  convert hs using 1
  funext z
  rw [gradedResolvent, pairing_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem resolvent_complete (w v : Spectrum)
    (h : ∀ z : ℝ, gradedResolvent w z = gradedResolvent v z) : w=v := by
  ext a
  have hw := resolvent_residue w a
  have hv := resolvent_residue v a
  simp_rw [h] at hw
  exact_mod_cast tendsto_nhds_unique hw hv

/-- The equality need only hold off the union of the two pole sets. -/
theorem resolvent_complete_on_regular_set (w v : Spectrum)
    (h : ∀ z : ℝ, z ∉ w.support ∪ v.support → gradedResolvent w z = gradedResolvent v z) :
    w=v := by
  ext a
  have he : ∀ᶠ z : ℝ in 𝓝[≠] a, ∀ b ∈ w.support ∪ v.support, z ≠ b := by
    rw [Filter.eventually_all_finset]
    intro b _
    by_cases hab : a=b
    · subst b
      exact self_mem_nhdsWithin
    · exact eventually_ne_nhdsWithin hab
  have hr : (fun z : ℝ => (z-a)*gradedResolvent w z) =ᶠ[𝓝[≠] a]
      fun z => (z-a)*gradedResolvent v z := by
    filter_upwards [he] with z hz
    rw [h z (fun hz' => hz z hz' rfl)]
  have hw := (resolvent_residue w a).congr' hr
  exact_mod_cast tendsto_nhds_unique hw (resolvent_residue v a)

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def diagonalCertificate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : ι → ℝ) (z : ℝ) (h : ∀ i, z ≠ e i) :
    InverseCertificate (pencil (diagonal e) z) where
  inverse := diagonal (fun i => (z-e i)⁻¹)
  left := by
    have hp : pencil (diagonal e) z = diagonal (fun i => z-e i) := by
      ext i j
      by_cases hij : i=j <;> simp [pencil, Matrix.one_apply, Matrix.diagonal_apply,hij]
    rw [hp, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext i; exact inv_mul_cancel₀ (sub_ne_zero.mpr (h i))
  right := by
    have hp : pencil (diagonal e) z = diagonal (fun i => z-e i) := by
      ext i j
      by_cases hij : i=j <;> simp [pencil, Matrix.one_apply, Matrix.diagonal_apply,hij]
    rw [hp, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext i; exact mul_inv_cancel₀ (sub_ne_zero.mpr (h i))

theorem diagonal_berezinian_logarithmic_derivative (e : ι → ℝ) (o : κ → ℝ) (z : ℝ)
    (he : ∀ i, z ≠ e i) (ho : ∀ j, z ≠ o j) :
    deriv (spectralBerezinian (diagonal e) (diagonal o)) z /
      spectralBerezinian (diagonal e) (diagonal o) z = gradedResolvent (virtualSpectrum e o) z := by
  rw [spectral_log_derivative _ _ z (diagonalCertificate e z he) (diagonalCertificate o z ho)]
  simp [supertrace, diagonalCertificate, gradedResolvent, pairing_virtual]

end InfoGeometry.Canonical.VirtualSpectralMeasure
