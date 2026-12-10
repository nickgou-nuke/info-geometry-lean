/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.Normed.Field.Approximation
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Data.Multiset.Fintype
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Topology.Instances.Matrix

set_option autoImplicit false

noncomputable section

/-!
# Algebraic spectral data for finite complex matrices

For a complex matrix on a `d`-dimensional carrier, the roots of its
characteristic polynomial form a multiset of cardinality `d`; repeated roots
are retained. This is the native Mathlib source of finite algebraic spectral
data. It does not by itself prove a CFS-specific inertia bound or identify an
operator on an infinite-dimensional Hilbert space. The generic variance below
normalizes by the full matrix dimension `d`; it is not the CFS functional,
whose input is a `2n`-entry list with a separate `κ` term.
-/

namespace InfoGeometry.CausalFermion

variable {d : ℕ}

/-- Characteristic roots, counted with algebraic multiplicity. -/
def algebraicSpectrum (A : Matrix (Fin d) (Fin d) ℂ) : Multiset ℂ :=
  A.charpoly.roots

/-- Moduli of characteristic roots, retaining algebraic multiplicity. -/
def algebraicSpectrumModuli (A : Matrix (Fin d) (Fin d) ℂ) : Multiset ℝ :=
  (algebraicSpectrum A).map fun z => ‖z‖

theorem algebraicSpectrum_card (A : Matrix (Fin d) (Fin d) ℂ) :
    (algebraicSpectrum A).card = d := by
  have hs : A.charpoly.Splits := IsAlgClosed.splits _
  have hc : A.charpoly.roots.card = A.charpoly.natDegree :=
    Polynomial.splits_iff_card_roots.mp hs
  rw [Matrix.charpoly_natDegree_eq_dim] at hc
  simpa [algebraicSpectrum] using hc

theorem algebraicRootOccurrences_card (A : Matrix (Fin d) (Fin d) ℂ) :
    Fintype.card (algebraicSpectrum A) = d := by
  rw [Multiset.card_coe, algebraicSpectrum_card]

/-- Every characteristic-root multiset can be enumerated by a `Fin d` tuple,
with repetitions retained. The enumeration is chosen noncomputably and no
continuity of that choice is asserted. This gives the finite tuple carrier
needed for a later compactness argument on root multisets. -/
theorem exists_algebraicSpectrum_enumeration
    (A : Matrix (Fin d) (Fin d) ℂ) :
    ∃ r : Fin d → ℂ,
      ((Finset.univ : Finset (Fin d)).val.map r) = algebraicSpectrum A := by
  classical
  have hc : Fintype.card (Fin d) = Fintype.card (algebraicSpectrum A) := by
    rw [Fintype.card_fin, algebraicRootOccurrences_card]
  let e : Fin d ≃ algebraicSpectrum A := Fintype.equivOfCardEq hc
  let f : algebraicSpectrum A → ℂ := fun x => x.1
  refine ⟨fun i => f (e i), ?_⟩
  calc
    (Finset.univ : Finset (Fin d)).val.map (fun i => f (e i)) =
        ((Finset.univ : Finset (Fin d)).val.map e).map f := by
            exact (Multiset.map_map f e (Finset.univ : Finset (Fin d)).val).symm
    _ = (Finset.univ : Finset (algebraicSpectrum A)).val.map f := by
      rw [Multiset.map_univ_val_equiv]
    _ = algebraicSpectrum A := by
      simp [f]

/-- The monic characteristic polynomial factors over any multiplicity-aware
`Fin d` enumeration of its roots. -/
theorem charpoly_eq_prod_of_algebraicSpectrum_enumeration
    (A : Matrix (Fin d) (Fin d) ℂ) (r : Fin d → ℂ)
    (hr : (Finset.univ : Finset (Fin d)).val.map r = algebraicSpectrum A) :
    A.charpoly =
      (((Finset.univ : Finset (Fin d)).val.map r).map
        (fun z => Polynomial.X - Polynomial.C z)).prod := by
  have hr' : (Finset.univ : Finset (Fin d)).val.map r = A.charpoly.roots := by
    simpa [algebraicSpectrum] using hr
  rw [Polynomial.Splits.eq_prod_roots_of_monic (IsAlgClosed.splits _)
    A.charpoly_monic, ← hr']

/-- Generic root-modulus variance of a complex matrix, with characteristic-root
multiplicity retained and normalization by the full matrix dimension. This is
not the CFS Lagrangian unless a separate theorem identifies `d = 2n` and
supplies the CFS `κ` correction. -/
noncomputable def matrixRootModulusVariance
    (A : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  (1 / (2 * ((algebraicSpectrum A).card : ℝ))) *
    Multiset.sum ((algebraicSpectrum A).map fun z =>
      Multiset.sum ((algebraicSpectrum A).map fun w => (‖z‖ - ‖w‖) ^ 2))

/-- Sum of the moduli of all characteristic roots, counted with algebraic
multiplicity. This is the first spectral moment used by the finite κ-corrected
closed-chain action. -/
noncomputable def matrixRootModulusSum
    (A : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  Multiset.sum (algebraicSpectrumModuli A)

/-- The sum of the moduli of the characteristic roots dominates the modulus
of the trace. The trace is the sum of the roots with algebraic multiplicity,
so this is the triangle inequality on the native root multiset. -/
theorem norm_trace_le_matrixRootModulusSum
    (A : Matrix (Fin d) (Fin d) ℂ) :
    ‖Matrix.trace A‖ ≤ matrixRootModulusSum A := by
  rw [Matrix.trace_eq_sum_roots_charpoly]
  exact norm_multiset_sum_le A.charpoly.roots

/-- Root-modulus sums are nonnegative. -/
theorem matrixRootModulusSum_nonneg
    (A : Matrix (Fin d) (Fin d) ℂ) :
    0 ≤ matrixRootModulusSum A := by
  unfold matrixRootModulusSum algebraicSpectrumModuli algebraicSpectrum
  exact Multiset.sum_nonneg fun r hr => by
    rcases Multiset.mem_map.mp hr with ⟨z, hz, rfl⟩
    exact norm_nonneg z

/-- Sum of squared moduli of all characteristic roots, counted with
algebraic multiplicity. -/
noncomputable def matrixRootModulusSquareSum
    (A : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  Multiset.sum ((algebraicSpectrum A).map fun z => ‖z‖ ^ 2)

/-- The same pairwise-modulus variance evaluated on an ordered finite root
tuple. The expression is continuous in the tuple entries and symmetric under
permutation; an enumeration theorem connects it to the multiset definition.
At `d = 0` it is the zero extension induced by Lean's totalized division. -/
def rootTupleModulusVariance (r : Fin d → ℂ) : ℝ :=
  (1 / (2 * (d : ℝ))) *
    ∑ z : Fin d, ∑ w : Fin d, (‖r z‖ - ‖r w‖) ^ 2

/-- First root-modulus moment on an ordered root tuple. -/
def rootTupleModulusSum (r : Fin d → ℂ) : ℝ :=
  ∑ z : Fin d, ‖r z‖

/-- Second root-modulus moment on an ordered root tuple. -/
def rootTupleModulusSquareSum (r : Fin d → ℂ) : ℝ :=
  ∑ z : Fin d, ‖r z‖ ^ 2

theorem continuous_rootTupleModulusSum :
    Continuous (rootTupleModulusSum (d := d)) := by
  unfold rootTupleModulusSum
  fun_prop

theorem continuous_rootTupleModulusSquareSum :
    Continuous (rootTupleModulusSquareSum (d := d)) := by
  unfold rootTupleModulusSquareSum
  fun_prop

theorem continuous_rootTupleModulusVariance :
    Continuous (rootTupleModulusVariance (d := d)) := by
  unfold rootTupleModulusVariance
  fun_prop

/-- Any multiplicity-preserving enumeration computes the multiset root
variance. Thus the scalar value is independent of the chosen ordering. -/
theorem matrixRootModulusVariance_eq_rootTupleModulusVariance
    (A : Matrix (Fin d) (Fin d) ℂ) (r : Fin d → ℂ)
    (hr : (Finset.univ : Finset (Fin d)).val.map r = algebraicSpectrum A) :
    matrixRootModulusVariance A = rootTupleModulusVariance r := by
  classical
  have hsum :
      Multiset.sum ((algebraicSpectrum A).map fun z =>
        Multiset.sum ((algebraicSpectrum A).map fun w => (‖z‖ - ‖w‖) ^ 2)) =
      ∑ z : Fin d, ∑ w : Fin d, (‖r z‖ - ‖r w‖) ^ 2 := by
    rw [← hr]
    simp [Fin.sum_ofFn]
  unfold matrixRootModulusVariance rootTupleModulusVariance
  rw [algebraicSpectrum_card A, hsum]

/-- Any multiplicity-preserving enumeration computes the total modulus of the
algebraic root multiset. -/
theorem matrixRootModulusSum_eq_rootTupleModulusSum
    (A : Matrix (Fin d) (Fin d) ℂ) (r : Fin d → ℂ)
    (hr : (Finset.univ : Finset (Fin d)).val.map r = algebraicSpectrum A) :
    matrixRootModulusSum A = rootTupleModulusSum r := by
  classical
  unfold matrixRootModulusSum algebraicSpectrumModuli rootTupleModulusSum
  rw [← hr]
  simp [Fin.sum_ofFn]

/-- A multiplicity-preserving enumeration computes the second root-modulus
moment. -/
theorem matrixRootModulusSquareSum_eq_rootTupleModulusSquareSum
    (A : Matrix (Fin d) (Fin d) ℂ) (r : Fin d → ℂ)
    (hr : (Finset.univ : Finset (Fin d)).val.map r = algebraicSpectrum A) :
    matrixRootModulusSquareSum A = rootTupleModulusSquareSum r := by
  classical
  unfold matrixRootModulusSquareSum rootTupleModulusSquareSum
  rw [← hr]
  simp [Fin.sum_ofFn]

/-- The pairwise-square variance of a nonempty finite real tuple is its
second moment minus the squared first moment divided by the tuple length. -/
theorem rootTupleModulusVariance_eq_moments (r : Fin d → ℂ) (hd : 0 < d) :
    rootTupleModulusVariance r =
      rootTupleModulusSquareSum r -
        (rootTupleModulusSum r) ^ 2 / (d : ℝ) := by
  let f : Fin d → ℝ := fun i => ‖r i‖
  have hdouble :
      (∑ i : Fin d, ∑ j : Fin d, (f i - f j) ^ 2) =
        2 * (d : ℝ) * (∑ i : Fin d, f i ^ 2) -
          2 * (∑ i : Fin d, f i) ^ 2 := by
    have h1 : (∑ i : Fin d, ∑ j : Fin d, f i ^ 2) =
        (d : ℝ) * (∑ i : Fin d, f i ^ 2) := by
      simp [Finset.mul_sum]
    have h2 : (∑ i : Fin d, ∑ j : Fin d, f j ^ 2) =
        (d : ℝ) * (∑ j : Fin d, f j ^ 2) := by
      rw [Finset.sum_comm]
      simp [Finset.mul_sum]
    have h3 : (∑ i : Fin d, ∑ j : Fin d, f i * f j) =
        (∑ i : Fin d, f i) ^ 2 := by
      calc
        (∑ i : Fin d, ∑ j : Fin d, f i * f j) =
            (∑ i : Fin d, f i) * (∑ j : Fin d, f j) :=
          (Fintype.sum_mul_sum f f).symm
        _ = (∑ i : Fin d, f i) ^ 2 := by ring
    calc
      (∑ i : Fin d, ∑ j : Fin d, (f i - f j) ^ 2) =
          ∑ i : Fin d, ∑ j : Fin d,
            (f i ^ 2 + f j ^ 2 - 2 * (f i * f j)) := by
              apply Finset.sum_congr rfl
              intro i hi
              apply Finset.sum_congr rfl
              intro j hj
              ring
      _ = (∑ i : Fin d, ∑ j : Fin d, f i ^ 2) +
            (∑ i : Fin d, ∑ j : Fin d, f j ^ 2) -
            2 * (∑ i : Fin d, ∑ j : Fin d, f i * f j) := by
              simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
                Finset.mul_sum]
      _ = 2 * (d : ℝ) * (∑ i : Fin d, f i ^ 2) -
            2 * (∑ i : Fin d, f i) ^ 2 := by
              rw [h1, h2, h3]
              ring
  have hdR : (d : ℝ) ≠ 0 := (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd))
  unfold rootTupleModulusVariance rootTupleModulusSquareSum
    rootTupleModulusSum
  dsimp [f] at hdouble ⊢
  rw [hdouble]
  field_simp [hdR]

/-- For a positive-dimensional matrix carrier, the algebraic root variance
equals the second moment minus the squared first moment divided by the carrier
dimension. -/
theorem matrixRootModulusVariance_eq_moments
    (A : Matrix (Fin d) (Fin d) ℂ) (hd : 0 < d) :
    matrixRootModulusVariance A =
      matrixRootModulusSquareSum A -
        (matrixRootModulusSum A) ^ 2 / (d : ℝ) := by
  classical
  obtain ⟨r, hr⟩ := exists_algebraicSpectrum_enumeration A
  rw [matrixRootModulusVariance_eq_rootTupleModulusVariance A r hr,
    matrixRootModulusSquareSum_eq_rootTupleModulusSquareSum A r hr,
    matrixRootModulusSum_eq_rootTupleModulusSum A r hr]
  exact rootTupleModulusVariance_eq_moments r hd

/-- Root-tuple variance is independent of which enumeration of the same root
multiset is chosen. This gives the permutation-invariance needed to use tuple
compactness without choosing a continuous global ordering. -/
theorem rootTupleModulusVariance_eq_of_same_multiset
    (A : Matrix (Fin d) (Fin d) ℂ) (r s : Fin d → ℂ)
    (hr : (Finset.univ : Finset (Fin d)).val.map r = algebraicSpectrum A)
    (hs : (Finset.univ : Finset (Fin d)).val.map s = algebraicSpectrum A) :
    rootTupleModulusVariance r = rootTupleModulusVariance s := by
  rw [← matrixRootModulusVariance_eq_rootTupleModulusVariance A r hr,
    matrixRootModulusVariance_eq_rootTupleModulusVariance A s hs]

theorem matrixRootModulusVariance_nonneg
    (A : Matrix (Fin d) (Fin d) ℂ) (hd : 0 < d) :
    0 ≤ matrixRootModulusVariance A := by
  unfold matrixRootModulusVariance
  have hcard' : (0 : ℝ) < ((algebraicSpectrum A).card : ℝ) := by
    rw [algebraicSpectrum_card]
    exact Nat.cast_pos.mpr hd
  have hden : (0 : ℝ) < 2 * ((algebraicSpectrum A).card : ℝ) :=
    mul_pos (by norm_num) hcard'
  have hsum_inner (z : ℂ) :
      0 ≤ Multiset.sum ((algebraicSpectrum A).map fun w => (‖z‖ - ‖w‖) ^ 2) := by
    apply Multiset.sum_nonneg
    intro x hx
    rcases Multiset.mem_map.mp hx with ⟨w, hw, rfl⟩
    exact sq_nonneg _
  have hsum :
      0 ≤ Multiset.sum ((algebraicSpectrum A).map fun z =>
        Multiset.sum ((algebraicSpectrum A).map fun w => (‖z‖ - ‖w‖) ^ 2)) := by
    apply Multiset.sum_nonneg
    intro x hx
    rcases Multiset.mem_map.mp hx with ⟨z, hz, rfl⟩
    exact hsum_inner z
  apply mul_nonneg (div_nonneg (by norm_num) hden.le) hsum

theorem algebraicSpectrumModuli_card (A : Matrix (Fin d) (Fin d) ℂ) :
    (algebraicSpectrumModuli A).card = d := by
  simp [algebraicSpectrumModuli, algebraicSpectrum_card]

/-- A uniform bound on the coefficients below the monic leading term gives a
uniform bound on every characteristic root. This is the Cauchy estimate used
to place multiplicity-preserving root tuples in a compact product. -/
theorem algebraicSpectrum_norm_lt_of_charpoly_coeff_bound
    (A : Matrix (Fin d) (Fin d) ℂ) {z : ℂ}
    (hz : z ∈ algebraicSpectrum A) (M : NNReal)
    (hcoeff : ∀ i : ℕ, i < d → ‖A.charpoly.coeff i‖₊ ≤ M) :
    ‖z‖₊ < M + 1 := by
  have hroot : A.charpoly.IsRoot z := by
    exact Polynomial.isRoot_of_mem_roots (by simpa [algebraicSpectrum] using hz)
  have hbound := hroot.norm_lt_cauchyBound A.charpoly_monic.ne_zero
  rw [Polynomial.cauchyBound, Matrix.charpoly_natDegree_eq_dim,
    A.charpoly_monic.leadingCoeff] at hbound
  have hsup : Finset.sup (Finset.range d) (fun i => ‖A.charpoly.coeff i‖₊) ≤ M :=
    Finset.sup_le_iff.mpr fun i hi => hcoeff i (Finset.mem_range.mp hi)
  exact lt_of_lt_of_le hbound (by simpa using add_le_add_right hsup 1)

/-- Each fixed coefficient of the characteristic polynomial is a continuous
function of the matrix entries. Mathlib's principal-minor formula makes this
coefficient a finite polynomial in those entries. This is coefficient-level
spectral regularity; continuity of the unordered root multiset still needs a
separate theorem. -/
theorem continuous_charpoly_coeff (k : ℕ) :
    Continuous (fun A : Matrix (Fin d) (Fin d) ℂ => A.charpoly.coeff k) := by
  classical
  by_cases hk : k ≤ d
  · let j := d - k
    have hj : j ≤ d := by dsimp [j]; exact Nat.sub_le _ _
    have hjCard : j ≤ Fintype.card (Fin d) := by simpa using hj
    have hjk : d - j = k := by dsimp [j]; exact Nat.sub_sub_self hk
    have hcoeff (A : Matrix (Fin d) (Fin d) ℂ) :
        A.charpoly.coeff k =
          (-1 : ℂ) ^ j * ∑ s ∈ Finset.univ.powersetCard j,
            (A.submatrix (Subtype.val : s → Fin d)
              (Subtype.val : s → Fin d)).det := by
      simpa [hjk] using (Matrix.charpoly_coeff_eq_sum_minors A j hjCard)
    have hrepr :
        (fun A : Matrix (Fin d) (Fin d) ℂ => A.charpoly.coeff k) =
          fun A => (-1 : ℂ) ^ j * ∑ s ∈ Finset.univ.powersetCard j,
            (A.submatrix (Subtype.val : s → Fin d)
              (Subtype.val : s → Fin d)).det := by
      funext A
      exact hcoeff A
    rw [hrepr]
    fun_prop
  · have hkd : d < k := Nat.lt_of_not_ge hk
    have hzero :
        (fun A : Matrix (Fin d) (Fin d) ℂ => A.charpoly.coeff k) =
          fun _ => 0 := by
      funext A
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by
        simpa [Matrix.charpoly_natDegree_eq_dim] using hkd)
    rw [hzero]
    exact continuous_const

/-- A root of a finite complex matrix's characteristic polynomial remains
close to some root after a coefficient-small perturbation of the matrix.
The coefficient bound is the explicit hypothesis; the estimate is Mathlib's
quantitative continuity-of-roots theorem specialized to monic characteristic
polynomials of equal dimension. This is one-sided root proximity and does not
yet match multiplicities between the two root multisets. -/
theorem exists_charpoly_root_near_of_coefficients
    (A B : Matrix (Fin d) (Fin d) ℂ) {z : ℂ}
    (hz : A.charpoly.eval z = 0) {ε : ℝ} (hε : 0 < ε)
    (hcoeff : ∀ i : ℕ,
      ‖B.charpoly.coeff i - A.charpoly.coeff i‖ < ε) :
    ∃ w ∈ B.charpoly.roots,
      ‖z - w‖ < ((d + 1) * ε) ^ (d : ℝ)⁻¹ * max ‖z‖ 1 := by
  have hdeg : B.charpoly.natDegree = A.charpoly.natDegree := by simp
  obtain ⟨w, hw, hnear⟩ :=
    Polynomial.exists_roots_norm_sub_lt_of_norm_coeff_sub_lt hε hz
      A.charpoly_monic B.charpoly_monic hdeg hcoeff (IsAlgClosed.splits _)
  refine ⟨w, hw, ?_⟩
  simpa [Matrix.charpoly_natDegree_eq_dim] using hnear

end InfoGeometry.CausalFermion
