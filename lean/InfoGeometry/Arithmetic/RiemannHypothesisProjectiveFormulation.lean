import InfoGeometry.Arithmetic.RiemannZetaEquivalences
import InfoGeometry.Algebra.FiniteSpinAlgebra
import InfoGeometry.Canonical.CayleyCriticalLineCircleBridge

noncomputable section

namespace InfoGeometry.Arithmetic.RiemannHypothesisProjectiveFormulation

open Complex
open InfoGeometry.Canonical.CayleyCriticalLineCircleBridge

/--
A Riemann-zeta zero in the open critical strip.

This definition selects exactly the zero locus relevant to the projective
critical-line formulation below; no RH assertion is built into it.
-/
def IsNontrivialZero (s : ℂ) : Prop :=
  riemannZeta s = 0 ∧ 0 < s.re ∧ s.re < 1

/-- The nontrivial zero locus in the open critical strip. -/
def nontrivialZeroSet : Set ℂ :=
  {s | IsNontrivialZero s}

/--
Critical-line formulation of RH on the selected nontrivial zero locus.
-/
def RiemannHypothesisCriticalLine : Prop :=
  ∀ s ∈ nontrivialZeroSet, OnCriticalLine s

/--
Projective/Cayley formulation: every selected zeta zero is sent to the
distinguished unit circle.
-/
def RiemannHypothesisProjectiveCircle : Prop :=
  ∀ s ∈ nontrivialZeroSet,
    OnLeeYangCircle (cayleyToFugacity s)

/-! The set-theoretic forms below are the native `Set.image` and predicate
formulations of the same Cayley equivalence. -/

def cayleyImage (A : Set ℂ) : Set ℂ :=
  cayleyToFugacity '' A

def unitCircleSet : Set ℂ :=
  {z | OnLeeYangCircle z}

theorem subset_cayley_unitCircle_iff_subset_criticalLine (A : Set ℂ) :
    (A ⊆ {s | OnCriticalLine s}) ↔
      (cayleyImage A ⊆ {z | OnLeeYangCircle z}) := by
  constructor
  · intro h z hz
    rcases hz with ⟨s, hs, rfl⟩
    exact cayleyToFugacity_mem_unitCircle_of_criticalLine s (h hs)
  · intro h s hs
    exact (criticalLine_iff_cayley_unitCircle s).mpr (h ⟨s, hs, rfl⟩)

theorem cayleyImage_subset_unitCircle_iff (A : Set ℂ) :
    cayleyImage A ⊆ {z | OnLeeYangCircle z} ↔
      A ⊆ {s | OnCriticalLine s} := by
  exact (subset_cayley_unitCircle_iff_subset_criticalLine A).symm

theorem cayleyImage_subset_unitCircleSet_iff (A : Set ℂ) :
    cayleyImage A ⊆ unitCircleSet ↔
      A ⊆ {s | OnCriticalLine s} := by
  exact cayleyImage_subset_unitCircle_iff A

/--
The critical-line and projective-circle formulations of RH on the selected
nontrivial zero locus `nontrivialZeroSet` are exactly equivalent under the
Cayley/Möbius coordinate chart.
-/
theorem riemannHypothesisCriticalLine_iff_projectiveCircle :
    RiemannHypothesisCriticalLine ↔
      RiemannHypothesisProjectiveCircle := by
  simpa [RiemannHypothesisCriticalLine, RiemannHypothesisProjectiveCircle] using
    (subset_cayley_unitCircle_iff_subset_criticalLine nontrivialZeroSet).symm

/-- Functional-equation inversion symmetry on the Cayley fugacity coordinate:
away from `s = 0, 1`, replacing `s` by `1 - s` inverts `cayleyToFugacity s`. -/
theorem cayleyToFugacity_one_sub {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    cayleyToFugacity (1 - s) = (cayleyToFugacity s)⁻¹ := by
  have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  unfold cayleyToFugacity
  rw [inv_div]
  simp [sub_sub_cancel]

/-- Away from `s = 1`, the left half-plane `Re(s) < 1/2` maps strictly inside
the open unit disk under `cayleyToFugacity`. -/
theorem cayleyToFugacity_normSq_lt_one_iff (s : ℂ) (hs : s ≠ 1) :
    Complex.normSq (cayleyToFugacity s) < 1 ↔ s.re < (1 / 2 : ℝ) := by
  have hdiff := cayleyToFugacity_normSq_sub_one s hs
  have hden : 0 < Complex.normSq (1 - s) := by
    rw [Complex.normSq_pos]
    exact sub_ne_zero.mpr hs.symm
  constructor
  · intro hlt
    have hneg : (2 * s.re - 1) / Complex.normSq (1 - s) < 0 := by
      rw [← hdiff]
      linarith
    have hnum : 2 * s.re - 1 < 0 := (div_neg_iff.mp hneg).elim
      (fun ⟨_, hbad⟩ => absurd hden (not_lt.mpr hbad.le))
      (fun ⟨hlt', _⟩ => hlt')
    linarith
  · intro hre
    have hneg : (2 * s.re - 1) / Complex.normSq (1 - s) < 0 :=
      div_neg_of_neg_of_pos (by linarith) hden
    rw [← hdiff] at hneg
    linarith

/--
The image of the nontrivial zero locus under the Cayley coordinate chart.
-/
def cayleyNontrivialZeroSet : Set ℂ :=
  cayleyImage nontrivialZeroSet

/-- Equivalence between right-half-strip zero freeness (`Re(s) ≤ 1/2` on
`nontrivialZeroSet`) and unit-disk containment (`|z| ≤ 1`) of `cayleyNontrivialZeroSet`. -/
theorem riemannHypothesis_rightHalfStrip_iff_projectiveClosedDisk :
    (∀ s ∈ nontrivialZeroSet, s.re ≤ (1 / 2 : ℝ)) ↔
      (∀ z ∈ cayleyNontrivialZeroSet, Complex.normSq z ≤ 1) := by
  constructor
  · rintro h z ⟨s, hs, rfl⟩
    have hs1 : s ≠ 1 := fun h1 => by rw [h1] at hs; exact absurd hs.2.2 (by norm_num)
    rw [← not_lt]
    intro hgt
    have hre := (cayleyToFugacity_normSq_gt_one_iff s hs1).mp hgt
    linarith [h s hs]
  · intro h s hs
    have hs1 : s ≠ 1 := fun h1 => by rw [h1] at hs; exact absurd hs.2.2 (by norm_num)
    rw [← not_lt]
    intro hre
    have hgt := (cayleyToFugacity_normSq_gt_one_iff s hs1).mpr hre
    have hle := h (cayleyToFugacity s) ⟨s, hs, rfl⟩
    linarith

/--
Exact set-theoretic formulation of the projective geometry.
RH holds if and only if the entire Cayley image of the nontrivial zero locus
is contained within the Lee-Yang invariant circle.
-/
theorem riemannHypothesisCriticalLine_iff_cayleyImageSubset :
    RiemannHypothesisCriticalLine ↔
      cayleyNontrivialZeroSet ⊆ { z | OnLeeYangCircle z } := by
  exact
    (cayleyImage_subset_unitCircle_iff nontrivialZeroSet).symm

theorem riemannHypothesisCriticalLine_iff_cayleyZeroImage_subset_unitCircle :
    RiemannHypothesisCriticalLine ↔
      cayleyNontrivialZeroSet ⊆ unitCircleSet := by
  exact
    (cayleyImage_subset_unitCircleSet_iff nontrivialZeroSet).symm

end InfoGeometry.Arithmetic.RiemannHypothesisProjectiveFormulation
