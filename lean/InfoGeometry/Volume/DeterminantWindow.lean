/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# Finite determinant windows

Finite algebra underlying the spectral-cut patching in D. S. Freed,
*On determinant line bundles* (1987), §1. The index set labels eigenvalues
with multiplicity. No spectral theorem or zeta continuation is assumed or
constructed here. The positive weights model nonzero eigenvalues only.
-/

namespace InfoGeometry.Volume.DeterminantWindow

variable {ι : Type*} [DecidableEq ι]

/-- Product of the weights in a finite spectral window. -/
def mass (w : ι → ℝ) (s : Finset ι) : ℝ := ∏ i ∈ s, w i

/-- The transition factor when a cut grows from s to t. -/
def transition (w : ι → ℝ) (s t : Finset ι) : ℝ := mass w (t \ s)

omit [DecidableEq ι] in
theorem mass_pos (w : ι → ℝ) (hw : ∀ i, 0 < w i) (s : Finset ι) :
    0 < mass w s := by
  exact Finset.prod_pos fun i _ => hw i

theorem mass_split (w : ι → ℝ) {s t : Finset ι} (h : s ⊆ t) :
    mass w t = mass w s * transition w s t := by
  unfold transition mass
  rw [← Finset.prod_sdiff h]
  ac_rfl

theorem transition_comp (w : ι → ℝ) {r s t : Finset ι}
    (hrs : r ⊆ s) (hst : s ⊆ t) (hw : ∀ i, 0 < w i) :
    transition w r t = transition w r s * transition w s t := by
  have h₁ := mass_split w hrs
  have h₂ := mass_split w hst
  have h₃ := mass_split w (hrs.trans hst)
  have hn : mass w r ≠ 0 := ne_of_gt (mass_pos w hw r)
  apply (mul_left_cancel₀ hn)
  calc
    mass w r * transition w r t = mass w t := h₃.symm
    _ = mass w r * (transition w r s * transition w s t) := by
      rw [h₂, h₁, mul_assoc]

omit [DecidableEq ι] in
/-- Logarithmic coordinates on the positive transition factors. -/
theorem log_mass (w : ι → ℝ) (hw : ∀ i, 0 < w i) (s : Finset ι) :
    Real.log (mass w s) = ∑ i ∈ s, Real.log (w i) := by
  exact Real.log_prod fun i _ => ne_of_gt (hw i)

theorem log_transition_comp (w : ι → ℝ) {r s t : Finset ι}
    (hrs : r ⊆ s) (hst : s ⊆ t) (hw : ∀ i, 0 < w i) :
    Real.log (transition w r t) =
      Real.log (transition w r s) + Real.log (transition w s t) := by
  rw [transition_comp w hrs hst hw]
  exact Real.log_mul
    (ne_of_gt (mass_pos w hw _)) (ne_of_gt (mass_pos w hw _))

/-- The complement product plays the role of the finite regularization factor. -/
def tailMass (w : ι → ℝ) (u s : Finset ι) : ℝ := mass w (u \ s)

theorem tailMass_split (w : ι → ℝ) {s t u : Finset ι}
    (hst : s ⊆ t) (htu : t ⊆ u) :
    tailMass w u s = transition w s t * tailMass w u t := by
  have he : u \ s = (t \ s) ∪ (u \ t) := by
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_union]
    by_cases hi : i ∈ t
    · have hu := htu hi
      tauto
    · have hs : i ∉ s := fun hs => hi (hst hs)
      tauto
  have hd : Disjoint (t \ s) (u \ t) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_sdiff.mp hi).1
  unfold tailMass transition mass
  rw [he, Finset.prod_union hd]

/-- Corrected local metric coefficients agree on nested cuts. -/
theorem correctedMetric_agrees (w : ι → ℝ) {s t u : Finset ι}
    (hst : s ⊆ t) (htu : t ⊆ u) {gs gt : ℝ}
    (hg : gt = gs * transition w s t) :
    gs * tailMass w u s = gt * tailMass w u t := by
  rw [tailMass_split w hst htu, hg, mul_assoc]

/-- The square-root transition law for positive metric factors. -/
theorem squareRoot_transition (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    {r s t : Finset ι} (hrs : r ⊆ s) (hst : s ⊆ t) :
    Real.sqrt (transition w r t) =
      Real.sqrt (transition w r s) * Real.sqrt (transition w s t) := by
  rw [transition_comp w hrs hst hw]
  exact Real.sqrt_mul (le_of_lt (mass_pos w hw _)) _

/-- Determinants of the two diagonal blocks multiply under triangular
extension, the finite matrix counterpart of adding an invertible window. -/
theorem determinant_extension {R m n : Type*} [CommRing R]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (a : Matrix m m R) (b : Matrix m n R) (d : Matrix n n R) :
    (Matrix.fromBlocks a b 0 d).det = a.det * d.det := by
  exact Matrix.det_fromBlocks_zero₂₁ a b d

/-- A real Gram determinant loses the sign of the original determinant. -/
theorem gram_determinant {n : Type*} [Fintype n] [DecidableEq n]
    (a : Matrix n n ℝ) :
    (a.transpose * a).det = a.det ^ 2 := by
  rw [Matrix.det_mul, Matrix.det_transpose, pow_two]

/-- Finite analogue of the spectral zeta function, with multiplicities. -/
noncomputable def finiteZeta (w : ι → ℝ) (s : Finset ι) (z : ℝ) : ℝ :=
  ∑ i ∈ s, Real.exp ((-z) * Real.log (w i))

omit [DecidableEq ι] in
theorem finiteZeta_deriv_zero (w : ι → ℝ) (s : Finset ι) :
    HasDerivAt (finiteZeta w s) (-(∑ i ∈ s, Real.log (w i))) 0 := by
  have h (i : ι) :
      HasDerivAt (fun z : ℝ => Real.exp ((-z) * Real.log (w i)))
        (-(Real.log (w i))) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).neg.mul_const (Real.log (w i))).exp)
  have hs := HasDerivAt.sum (u := s) (fun i _ => h i)
  convert hs using 1
  · ext z
    simp [finiteZeta]
  · simp only [Finset.sum_neg_distrib]

omit [DecidableEq ι] in
/-- The finite zeta determinant agrees with the ordinary positive product. -/
theorem finiteZeta_det (w : ι → ℝ) (hw : ∀ i, 0 < w i) (s : Finset ι) :
    Real.exp (-(deriv (finiteZeta w s) 0)) = mass w s := by
  rw [(finiteZeta_deriv_zero w s).deriv, neg_neg]
  rw [← log_mass w hw s, Real.exp_log (mass_pos w hw s)]

/-- The sum of discrete changes along a path telescopes. This holds in any
additive commutative group, including a quotient phase group. -/
theorem sum_path_change {G : Type*} [AddCommGroup G]
    (n : ℕ) (f : Fin (n + 1) → G) :
    (∑ i : Fin n, (f i.succ - f i.castSucc)) = f (Fin.last n) - f 0 := by
  rw [Finset.sum_sub_distrib]
  have h₁ := Fin.sum_univ_succ f
  have h₂ := Fin.sum_univ_castSucc f
  -- Both sums are obtained by removing one endpoint from the full sum.
  rw [h₂] at h₁
  apply sub_eq_sub_iff_add_eq_add.mpr
  simpa only [add_comm, add_left_comm, add_assoc] using h₁.symm

/-- Adding an exact discrete change to edge data leaves the total on a
closed path unchanged. -/
theorem closed_path_gauge {G : Type*} [AddCommGroup G]
    (n : ℕ) (edge : Fin n → G) (f : Fin (n + 1) → G)
    (h : f (Fin.last n) = f 0) :
    (∑ i : Fin n, (edge i + (f i.succ - f i.castSucc))) = ∑ i, edge i := by
  rw [Finset.sum_add_distrib, sum_path_change, h, sub_self, add_zero]

omit [DecidableEq ι] in
/-- The positive square root of the finite zeta determinant. This is a
metric factor and makes no choice of a signed or complex Pfaffian. -/
theorem finiteZeta_half (w : ι → ℝ) (hw : ∀ i, 0 < w i) (s : Finset ι) :
    Real.exp (-(deriv (finiteZeta w s) 0) / 2) = Real.sqrt (mass w s) := by
  rw [Real.exp_half, finiteZeta_det w hw s]

omit [DecidableEq ι] in
/-- The Gram determinant determines only the absolute value of a real
matrix determinant. -/
theorem gram_determinant_sqrt {n : Type*} [Fintype n] [DecidableEq n]
    (a : Matrix n n ℝ) :
    Real.sqrt ((a.transpose * a).det) = |a.det| := by
  rw [gram_determinant, Real.sqrt_sq_eq_abs]

end InfoGeometry.Volume.DeterminantWindow
