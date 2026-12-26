/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Canonical.EquivariantPolarizedPositivity
import InfoGeometry.Canonical.KleinPinSpectralEquivariance

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Canonical.KleinVirtualSpectrumDescent
open VirtualSpectralMeasure
open InfoGeometry.Canonical.KleinPresentedGroup
open InfoGeometry.Canonical.KleinBerezinianCocycle
open InfoGeometry.Canonical.KleinPinMultiplierComparison
open InfoGeometry.Canonical.KleinPinProjectiveLift
open InfoGeometry.Canonical.KleinPinSpectralEquivariance
open InfoGeometry.Canonical.KleinGlobalBerezinianDescent
open CategoryTheory groupCohomology
open scoped BigOperators

/-- Rank is the integer pushforward of the virtual spectrum to a point. -/
def virtualRank : Spectrum →+ ℤ := Finsupp.liftAddHom fun _ => AddMonoidHom.id ℤ

theorem virtualRank_multiplicity {ι : Type*} [Fintype ι] (e : ι → ℝ) :
    virtualRank (VirtualSpectralMeasure.multiplicity e) = (Fintype.card ι : ℤ) := by
  simp [virtualRank,VirtualSpectralMeasure.multiplicity,map_sum]

theorem virtual_rank {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι → ℝ) (o : κ → ℝ) :
    virtualRank (virtualSpectrum e o) = (Fintype.card ι : ℤ)-(Fintype.card κ : ℤ) := by
  rw [virtualSpectrum,map_sub,virtualRank_multiplicity,virtualRank_multiplicity]

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

private lemma scalar_f2_sub_mul (a b : ℕ) (c : F₂) :
    (a : F₂) * c - (b : F₂) * c = (((a : ℤ) - (b : ℤ) : ℤ) : F₂) * c := by
  push_cast
  ring

/-- Same projective defect in the two grades: the obstruction depends only
on the mod-two virtual rank, not on the eigenvalues. -/
theorem common_pin_defect_virtual_rank
    (e : ι → ℝ) (o : κ → ℝ)
    (E : ProjectiveLift (Matrix ι ι ℝ)ˣ) (O : ProjectiveLift (Matrix κ κ ℝ)ˣ)
    (h : defect E.multiplier = defect O.multiplier) :
    H2π Coeff (nativeCocycle
      (subtract (dimensionMultiplier (Fintype.card ι) E.multiplier)
        (dimensionMultiplier (Fintype.card κ) O.multiplier))) =
      kleinClass ((virtualRank (virtualSpectrum e o) : F₂) * defect E.multiplier) := by
  rw [matrix_ber_pin_class, ← h, virtual_rank]
  congr 1
  exact scalar_f2_sub_mul (Fintype.card ι) (Fintype.card κ) (defect E.multiplier)

/-- Representation-labelled spectral atoms retain conjugacy characters,
which the integer virtual rank cannot encode. -/
def frobeniusTwinedSpectrum {G J : Type*} [Group G] [Fintype J] {d : ℕ}
    (ρ : G →* (Matrix (Fin d) (Fin d) ℂ)ˣ) (e : J → ℝ)
    (σ : J → G) (m : J → ℕ) : ℝ →₀ ℂ :=
  ∑ j, Finsupp.single (e j) (GaloisPrimeEcho.artinFrobeniusEchoTrace ρ (σ j) (m j))

theorem twined_spectrum_conjugacy {G J : Type*} [Group G] [Fintype J] {d : ℕ}
    (ρ : G →* (Matrix (Fin d) (Fin d) ℂ)ˣ) (e : J → ℝ)
    (σ γ : J → G) (m : J → ℕ) :
    frobeniusTwinedSpectrum ρ e (fun j => γ j*σ j*(γ j)⁻¹) m =
      frobeniusTwinedSpectrum ρ e σ m := by
  unfold frobeniusTwinedSpectrum
  apply Finset.sum_congr rfl
  intro j _
  rw [GaloisPrimeEcho.artinFrobeniusEchoTrace_conj_invariant]

theorem twined_spectrum_identity {G J : Type*} [Group G] [Fintype J] {d : ℕ}
    (ρ : G →* (Matrix (Fin d) (Fin d) ℂ)ˣ) (e : J → ℝ) (m : J → ℕ) :
    frobeniusTwinedSpectrum ρ e (fun _ => 1) m =
      ∑ j, Finsupp.single (e j) (d : ℂ) := by
  unfold frobeniusTwinedSpectrum
  apply Finset.sum_congr rfl
  intro j _
  simp [GaloisPrimeEcho.artinFrobeniusEchoTrace, Matrix.trace_one]

variable {X : Type*} [MulAction KleinGroup X]

/-- The actual orbit quotient retains virtual multiplicities if the action
permutes eigenvalues within each grade. No freeness is assumed. -/
def descendedVirtualSpectrum (e : X → ι → ℝ) (o : X → κ → ℝ)
    (U : KleinGroup → Equiv.Perm ι) (V : KleinGroup → Equiv.Perm κ)
    (he : ∀ g x, e (g • x) = e x ∘ U g)
    (ho : ∀ g x, o (g • x) = o x ∘ V g) :
    StrictFactor.BaseQuot (X := X) → Spectrum :=
  Quotient.lift (fun x => virtualSpectrum (e x) (o x)) (by
    intro x y h
    obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp h
    rw [← hg, he, ho, virtualSpectrum, multiplicity_permutation, multiplicity_permutation]
    rfl)

theorem descended_virtual_resolvent (e : X → ι → ℝ) (o : X → κ → ℝ)
    (U : KleinGroup → Equiv.Perm ι) (V : KleinGroup → Equiv.Perm κ)
    (he : ∀ g x, e (g • x) = e x ∘ U g)
    (ho : ∀ g x, o (g • x) = o x ∘ V g) (x : X) (z : ℝ) :
    gradedResolvent (descendedVirtualSpectrum e o U V he ho (Quotient.mk _ x)) z =
      gradedResolvent (virtualSpectrum (e x) (o x)) z := rfl

end InfoGeometry.Canonical.KleinVirtualSpectrumDescent
