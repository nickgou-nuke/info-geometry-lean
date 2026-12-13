/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.CausalFermion.FiniteOperatorClass
import InfoGeometry.CausalFermion.FiniteAlgebraicSpectrumCompactness
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Topology.Sequences

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.CausalFermion

open Filter Topology

variable {d n : ℕ}

/-- Any root enumeration of a Hermitian matrix contains exactly the same
number of roots with positive real part as the matrix has positive inertia.
The enumeration retains algebraic multiplicity. -/
theorem algebraicSpectrum_enumeration_positiveCount_eq_inertia
    (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian)
    (r : Fin d → ℂ)
    (hr : (Finset.univ : Finset (Fin d)).val.map r = algebraicSpectrum A) :
    (Finset.univ.filter fun i : Fin d => 0 < (r i).re).card =
      positiveInertia A hA := by
  classical
  have hroots :
      (Finset.univ : Finset (Fin d)).val.map r =
        (Finset.univ : Finset (Fin d)).val.map
          (fun i => (hA.eigenvalues i : ℂ)) := by
    rw [hr, algebraicSpectrum, hA.roots_charpoly_eq_eigenvalues]
    simp
  have hcount := congrArg
    (fun s : Multiset ℂ => (s.filter fun z => 0 < z.re).card) hroots
  have hcountM := hcount
  simp only [Multiset.filter_map, Multiset.card_map] at hcountM
  have hleft : Fintype.card {i : Fin d // 0 < (r i).re} =
      ((Finset.univ : Finset (Fin d)).val.filter fun i => 0 < (r i).re).card := by
    rw [Fintype.card_subtype, ← Finset.card_val]
    simp
  have hright : Fintype.card {i : Fin d // 0 < hA.eigenvalues i} =
      ((Finset.univ : Finset (Fin d)).val.filter fun i =>
        0 < hA.eigenvalues i).card := by
    rw [Fintype.card_subtype, ← Finset.card_val]
    simp
  have hcount' : Fintype.card {i : Fin d // 0 < (r i).re} =
      Fintype.card {i : Fin d // 0 < hA.eigenvalues i} :=
    hleft.trans (hcountM.trans hright.symm)
  simpa [positiveInertia, Fintype.card_subtype] using hcount'

/-- The corresponding multiplicity-preserving count identity for negative
real parts of roots. -/
theorem algebraicSpectrum_enumeration_negativeCount_eq_inertia
    (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian)
    (r : Fin d → ℂ)
    (hr : (Finset.univ : Finset (Fin d)).val.map r = algebraicSpectrum A) :
    Fintype.card {i : Fin d // (r i).re < 0} = negativeInertia A hA := by
  classical
  have hroots :
      (Finset.univ : Finset (Fin d)).val.map r =
        (Finset.univ : Finset (Fin d)).val.map
          (fun i => (hA.eigenvalues i : ℂ)) := by
    rw [hr, algebraicSpectrum, hA.roots_charpoly_eq_eigenvalues]
    simp
  have hcount := congrArg
    (fun s : Multiset ℂ => (s.filter fun z => z.re < 0).card) hroots
  have hcountM := hcount
  simp only [Multiset.filter_map, Multiset.card_map] at hcountM
  have hleft : Fintype.card {i : Fin d // (r i).re < 0} =
      ((Finset.univ : Finset (Fin d)).val.filter fun i => (r i).re < 0).card := by
    rw [Fintype.card_subtype, ← Finset.card_val]
    simp
  have hright : Fintype.card {i : Fin d // hA.eigenvalues i < 0} =
      ((Finset.univ : Finset (Fin d)).val.filter fun i =>
        hA.eigenvalues i < 0).card := by
    rw [Fintype.card_subtype, ← Finset.card_val]
    simp
  have hcount' : Fintype.card {i : Fin d // (r i).re < 0} =
      Fintype.card {i : Fin d // hA.eigenvalues i < 0} :=
    hleft.trans (hcountM.trans hright.symm)
  simpa [negativeInertia, Fintype.card_subtype] using hcount'

/-- Positive inertia is lower semicontinuous along convergent sequences of
admissible Hermitian matrices: every strictly positive limiting root remains
positive along an eventual subsequence. Root tuples retain algebraic
multiplicities, which is essential when roots coincide. -/
theorem positiveInertia_le_of_tendsto_admissible
    (u : ℕ → Matrix (Fin d) (Fin d) ℂ) (A : Matrix (Fin d) (Fin d) ℂ)
    (hu : Tendsto u atTop (𝓝 A))
    (huadm : ∀ k, admissibleOperator n (u k))
    (hA : A.IsHermitian) :
    positiveInertia A hA ≤ n := by
  classical
  obtain ⟨r, φ, hφ, hlim, hroots⟩ :=
    exists_subsequence_limit_enumerating_algebraicSpectrum u A hu
  let roots (k : ℕ) : Fin d → ℂ := Classical.choose
    (exists_algebraicSpectrum_enumeration (u k))
  have hroots' (k : ℕ) :
      (Finset.univ : Finset (Fin d)).val.map (roots k) = algebraicSpectrum (u k) :=
    Classical.choose_spec (exists_algebraicSpectrum_enumeration (u k))
  let S : Finset (Fin d) := Finset.univ.filter fun i => 0 < (r i).re
  have hScard : S.card = positiveInertia A hA := by
    simpa [S] using
      algebraicSpectrum_enumeration_positiveCount_eq_inertia A hA r hroots
  by_contra hnot
  have hlarge : n < S.card := by
    rw [hScard]
    omega
  have hevent : ∀ᶠ k in atTop, ∀ i ∈ S, 0 < (roots (φ k) i).re := by
    rw [Filter.eventually_all_finset]
    intro i hi
    have hri : 0 < (r i).re := (Finset.mem_filter.mp hi).2
    have hcoord : Tendsto (fun k => (roots (φ k) i).re) atTop (𝓝 ((r i).re)) := by
      exact (Complex.continuous_re.tendsto (r i)).comp <|
        (continuous_apply i).tendsto r |>.comp hlim
    exact hcoord.eventually ((isOpen_Ioi (a := (0 : ℝ))).mem_nhds hri)
  obtain ⟨k, hk⟩ := hevent.exists
  obtain ⟨hUk, hposk, hnegk⟩ := huadm (φ k)
  have hcountk :
      (Finset.univ.filter fun i : Fin d => 0 < (roots (φ k) i).re).card =
        positiveInertia (u (φ k)) hUk :=
    algebraicSpectrum_enumeration_positiveCount_eq_inertia (u (φ k)) hUk
      (roots (φ k)) (hroots' (φ k))
  have hSsubset : S ⊆
      Finset.univ.filter fun i : Fin d => 0 < (roots (φ k) i).re := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hk i hi
  have hSle : S.card ≤ n := by
    calc
      S.card ≤ (Finset.univ.filter fun i : Fin d =>
          0 < (roots (φ k) i).re).card := Finset.card_le_card hSsubset
      _ = positiveInertia (u (φ k)) hUk := hcountk
      _ ≤ n := hposk
  omega

/-- Negative inertia is lower semicontinuous along convergent sequences of
admissible Hermitian matrices, proved by the same multiplicity-preserving root
extraction. -/
theorem negativeInertia_le_of_tendsto_admissible
    (u : ℕ → Matrix (Fin d) (Fin d) ℂ) (A : Matrix (Fin d) (Fin d) ℂ)
    (hu : Tendsto u atTop (𝓝 A))
    (huadm : ∀ k, admissibleOperator n (u k))
    (hA : A.IsHermitian) :
    negativeInertia A hA ≤ n := by
  classical
  obtain ⟨r, φ, hφ, hlim, hroots⟩ :=
    exists_subsequence_limit_enumerating_algebraicSpectrum u A hu
  let roots (k : ℕ) : Fin d → ℂ := Classical.choose
    (exists_algebraicSpectrum_enumeration (u k))
  have hroots' (k : ℕ) :
      (Finset.univ : Finset (Fin d)).val.map (roots k) = algebraicSpectrum (u k) :=
    Classical.choose_spec (exists_algebraicSpectrum_enumeration (u k))
  let S : Finset (Fin d) := Finset.univ.filter fun i => (r i).re < 0
  have hScard : S.card = negativeInertia A hA := by
    simpa [S, Fintype.card_subtype] using
      algebraicSpectrum_enumeration_negativeCount_eq_inertia A hA r hroots
  by_contra hnot
  have hlarge : n < S.card := by
    rw [hScard]
    omega
  have hevent : ∀ᶠ k in atTop, ∀ i ∈ S, (roots (φ k) i).re < 0 := by
    rw [Filter.eventually_all_finset]
    intro i hi
    have hri : (r i).re < 0 := (Finset.mem_filter.mp hi).2
    have hcoord : Tendsto (fun k => (roots (φ k) i).re) atTop (𝓝 ((r i).re)) := by
      exact (Complex.continuous_re.tendsto (r i)).comp <|
        (continuous_apply i).tendsto r |>.comp hlim
    exact hcoord.eventually (isOpen_Iio.mem_nhds hri)
  obtain ⟨k, hk⟩ := hevent.exists
  obtain ⟨hUk, hposk, hnegk⟩ := huadm (φ k)
  have hcountk :
      Fintype.card {i : Fin d // (roots (φ k) i).re < 0} =
        negativeInertia (u (φ k)) hUk :=
    algebraicSpectrum_enumeration_negativeCount_eq_inertia (u (φ k)) hUk
      (roots (φ k)) (hroots' (φ k))
  have hSsubset : S ⊆
      Finset.univ.filter fun i : Fin d => (roots (φ k) i).re < 0 := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hk i hi
  have hSle : S.card ≤ n := by
    calc
      S.card ≤ (Finset.univ.filter fun i : Fin d =>
          (roots (φ k) i).re < 0).card := Finset.card_le_card hSsubset
      _ = negativeInertia (u (φ k)) hUk := by
        simpa [Fintype.card_subtype] using hcountk
      _ ≤ n := hnegk
  omega

private theorem isClosed_hermitianMatrices :
    IsClosed {A : Matrix (Fin d) (Fin d) ℂ | A.IsHermitian} := by
  change IsClosed {A : Matrix (Fin d) (Fin d) ℂ | Matrix.conjTranspose A = A}
  exact isClosed_eq (continuous_id.matrix_conjTranspose) continuous_id

/-- The finite-dimensional CFS admissibility predicate is closed in its
complex matrix carrier. Hermiticity is closed, and the positive/negative
inertia upper bounds follow from lower semicontinuity via multiplicity-
preserving continuity of the
characteristic-root multiset. -/
theorem isClosed_admissibleOperator_set :
    IsClosed {A : Matrix (Fin d) (Fin d) ℂ | admissibleOperator n A} := by
  classical
  have hseq : SequentialSpace (Matrix (Fin d) (Fin d) ℂ) := by
    change SequentialSpace (Fin d → Fin d → ℂ)
    infer_instance
  rw [← @isSeqClosed_iff_isClosed (Matrix (Fin d) (Fin d) ℂ)
    inferInstance hseq]
  intro u A hu hlim
  have huadm : ∀ k, admissibleOperator n (u k) := fun k => hu k
  have hAherm : A.IsHermitian := by
    apply isClosed_hermitianMatrices.mem_of_tendsto hlim
    exact Filter.Eventually.of_forall fun k => (huadm k).choose
  refine ⟨hAherm,
    positiveInertia_le_of_tendsto_admissible u A hlim huadm hAherm,
    negativeInertia_le_of_tendsto_admissible u A hlim huadm hAherm⟩

end InfoGeometry.CausalFermion
