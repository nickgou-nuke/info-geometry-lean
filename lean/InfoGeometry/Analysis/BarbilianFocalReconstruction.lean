/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Barbilian–Apollonius–Aitchison Finite Focal Reconstruction and Möbius Equivariance

This module formalizes the mathematical deductions connecting Dan Barbilian's
distance-ratio geometry (1935), Apollonian circle loci, Aitchison's
compositional geometry, and Hilbert's projective metric:

1. **Finite compositional & Hilbert–Barbilian geometry**: scale-invariant
   `closure`, Aitchison `perturb`, centered log-ratio `clr`, `hilbertDist`, and
   `aitchisonDistSq`, proving that Aitchison perturbation acts additively in
   `clr` and isometrically on both `hilbertDist` and `aitchisonDistSq`.
2. **Finite focal compositions**: `focalComp F z = closure (fun i => ‖z - F i‖)`
   satisfies `hilbertDist (focalComp F z) (focalComp F w) = hilbertDist (focalDist F z) (focalDist F w)`.
3. **Barbilian 4-focus reconstruction & 3-focus obstruction**:
   * `focalComp F z = focalComp F w` implies `z = w` whenever `F` neither lies on
     a common line (`OnCommonLine F`) nor on a common circle (`OnCommonCircle F`);
   * the four foci `![0, 1, Complex.I, 2]` separate all points of `ℂ \ range F`;
   * the three noncollinear foci `![0, 1, Complex.I]` fail injectivity at the
     circumcircle-inversion pair `(-1/2 + I/2, I/2)`.
4. **Möbius equivariance**: simultaneous fractional linear transformation
   `M(z) = (a z + b) / (c z + d)` (`ad - bc ≠ 0`) shifts `focalComp F z` by the
   `z`-independent Aitchison perturbation `closure (fun i => ‖c * F i + d‖⁻¹)`,
   hence preserves both `hilbertDist` and `aitchisonDistSq`.
-/

namespace InfoGeometry.Analysis.BarbilianFocalReconstruction

section FiniteCompositions

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Scale-invariant Aitchison closure (simplex normalization). -/
noncomputable def closure (x : ι → ℝ) : ι → ℝ := fun i => x i / ∑ j, x j

/-- Aitchison perturbation: closed componentwise product. -/
noncomputable def perturb (x y : ι → ℝ) : ι → ℝ := closure (fun i => x i * y i)

/-- Centered log-ratio coordinates `clr(x)ᵢ = log(xᵢ) - (1/n) ∑ⱼ log(xⱼ)`. -/
noncomputable def clr (x : ι → ℝ) : ι → ℝ :=
  fun i => Real.log (x i) - (∑ j, Real.log (x j)) / (Fintype.card ι : ℝ)

/-- Hilbert projective distance `maxᵢ log(xᵢ/yᵢ) - minᵢ log(xᵢ/yᵢ)`. -/
noncomputable def hilbertDist (x y : ι → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => Real.log (x i / y i)) -
    Finset.univ.inf' Finset.univ_nonempty (fun i => Real.log (x i / y i))

/-- Squared Aitchison (CLR Euclidean) distance. -/
noncomputable def aitchisonDistSq (x y : ι → ℝ) : ℝ :=
  ∑ i, (clr x i - clr y i) ^ 2

theorem sum_pos_of_pos {x : ι → ℝ} (hx : ∀ i, 0 < x i) : 0 < ∑ j, x j :=
  Finset.sum_pos (fun i _ => hx i) Finset.univ_nonempty

theorem closure_pos {x : ι → ℝ} (hx : ∀ i, 0 < x i) (i : ι) : 0 < closure x i :=
  div_pos (hx i) (sum_pos_of_pos hx)

theorem sum_closure {x : ι → ℝ} (hx : ∀ i, 0 < x i) : ∑ i, closure x i = 1 := by
  dsimp [closure]
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, mul_inv_cancel₀ (sum_pos_of_pos hx).ne']

omit [Nonempty ι] in
theorem closure_smul_pos {c : ℝ} (hc : 0 < c) {x : ι → ℝ} :
    closure (fun i => c * x i) = closure x := by
  ext i
  dsimp [closure]
  rw [← Finset.mul_sum, mul_div_mul_left _ _ hc.ne']

theorem perturb_pos {x y : ι → ℝ} (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (i : ι) :
    0 < perturb x y i :=
  closure_pos (fun j => mul_pos (hx j) (hy j)) i

theorem perturb_closure_left {x y : ι → ℝ} (hx : ∀ i, 0 < x i) :
    perturb (closure x) y = perturb x y := by
  dsimp [perturb, closure]
  have hs : 0 < (∑ j, x j)⁻¹ := inv_pos.mpr (sum_pos_of_pos hx)
  have hfun : (fun i => x i / (∑ j, x j) * y i) =
      (fun i => (∑ j, x j)⁻¹ * (x i * y i)) := by
    ext i
    rw [div_eq_mul_inv]
    ring
  rw [hfun, closure_smul_pos hs]

theorem perturb_closure_right {x y : ι → ℝ} (hy : ∀ i, 0 < y i) :
    perturb x (closure y) = perturb x y := by
  dsimp [perturb, closure]
  have hs : 0 < (∑ j, y j)⁻¹ := inv_pos.mpr (sum_pos_of_pos hy)
  have hfun : (fun i => x i * (y i / ∑ j, y j)) =
      (fun i => (∑ j, y j)⁻¹ * (x i * y i)) := by
    ext i
    rw [div_eq_mul_inv]
    ring
  rw [hfun, closure_smul_pos hs]

theorem clr_smul_pos {c : ℝ} (hc : 0 < c) {x : ι → ℝ} (hx : ∀ i, 0 < x i) :
    clr (fun i => c * x i) = clr x := by
  ext i
  dsimp [clr]
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hlog : ∀ j, Real.log (c * x j) = Real.log c + Real.log (x j) :=
    fun j => Real.log_mul hc.ne' (hx j).ne'
  simp_rw [hlog, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hcard]
  ring

theorem clr_closure {x : ι → ℝ} (hx : ∀ i, 0 < x i) : clr (closure x) = clr x := by
  have hs : 0 < (∑ j, x j)⁻¹ := inv_pos.mpr (sum_pos_of_pos hx)
  have hfun : closure x = fun i => (∑ j, x j)⁻¹ * x i := by
    ext i
    dsimp [closure]
    rw [div_eq_mul_inv, mul_comm]
  rw [hfun, clr_smul_pos hs hx]

theorem clr_perturb {x y : ι → ℝ} (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (i : ι) :
    clr (perturb x y) i = clr x i + clr y i := by
  have hxy : ∀ j, 0 < x j * y j := fun j => mul_pos (hx j) (hy j)
  dsimp [perturb]
  rw [clr_closure hxy]
  dsimp [clr]
  have hlog : ∀ j, Real.log (x j * y j) = Real.log (x j) + Real.log (y j) :=
    fun j => Real.log_mul (hx j).ne' (hy j).ne'
  simp_rw [hlog, Finset.sum_add_distrib]
  ring

private theorem sup'_const_add (k : ℝ) (f : ι → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty (fun i => k + f i) =
      k + Finset.univ.sup' Finset.univ_nonempty f := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun i hi => ?_
    exact add_le_add_right (Finset.le_sup' f hi) k
  · have hle : Finset.univ.sup' Finset.univ_nonempty f ≤
        Finset.univ.sup' Finset.univ_nonempty (fun i => k + f i) - k := by
      refine Finset.sup'_le _ _ fun i hi => ?_
      exact le_sub_iff_add_le'.mpr (Finset.le_sup' (fun j => k + f j) hi)
    linarith

private theorem inf'_const_add (k : ℝ) (f : ι → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty (fun i => k + f i) =
      k + Finset.univ.inf' Finset.univ_nonempty f := by
  apply le_antisymm
  · have hle : Finset.univ.inf' Finset.univ_nonempty (fun i => k + f i) - k ≤
        Finset.univ.inf' Finset.univ_nonempty f := by
      refine Finset.le_inf' _ _ fun i hi => ?_
      exact sub_le_iff_le_add'.mpr (Finset.inf'_le (fun j => k + f j) hi)
    linarith
  · refine Finset.le_inf' _ _ fun i hi => ?_
    exact add_le_add_right (Finset.inf'_le f hi) k

theorem hilbertDist_smul_pos_left {c : ℝ} (hc : 0 < c) {x y : ι → ℝ}
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) :
    hilbertDist (fun i => c * x i) y = hilbertDist x y := by
  dsimp [hilbertDist]
  have hfn : (fun i => Real.log (c * x i / y i)) =
      (fun i => Real.log c + Real.log (x i / y i)) := by
    ext i
    rw [mul_div_assoc, Real.log_mul hc.ne' (div_pos (hx i) (hy i)).ne']
  rw [hfn, sup'_const_add, inf'_const_add]
  ring

theorem hilbertDist_smul_pos_right {c : ℝ} (hc : 0 < c) {x y : ι → ℝ}
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) :
    hilbertDist x (fun i => c * y i) = hilbertDist x y := by
  dsimp [hilbertDist]
  have hc' : 0 < c⁻¹ := inv_pos.mpr hc
  have hfn : (fun i => Real.log (x i / (c * y i))) =
      (fun i => Real.log c⁻¹ + Real.log (x i / y i)) := by
    ext i
    have heq : x i / (c * y i) = c⁻¹ * (x i / y i) := by
      field_simp [hc.ne', (hy i).ne']
    rw [heq, Real.log_mul hc'.ne' (div_pos (hx i) (hy i)).ne']
  rw [hfn, sup'_const_add, inf'_const_add]
  ring

theorem hilbertDist_closure {x y : ι → ℝ}
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) :
    hilbertDist (closure x) (closure y) = hilbertDist x y := by
  have hsx : 0 < (∑ j, x j)⁻¹ := inv_pos.mpr (sum_pos_of_pos hx)
  have hsy : 0 < (∑ j, y j)⁻¹ := inv_pos.mpr (sum_pos_of_pos hy)
  have hcx : closure x = fun i => (∑ j, x j)⁻¹ * x i := by
    ext i; dsimp [closure]; rw [div_eq_mul_inv, mul_comm]
  have hcy : closure y = fun i => (∑ j, y j)⁻¹ * y i := by
    ext i; dsimp [closure]; rw [div_eq_mul_inv, mul_comm]
  rw [hcx, hcy, hilbertDist_smul_pos_left hsx hx (fun i => mul_pos hsy (hy i)),
    hilbertDist_smul_pos_right hsy hx hy]

theorem hilbertDist_mul_right {x y u : ι → ℝ} (hu : ∀ i, 0 < u i) :
    hilbertDist (fun i => x i * u i) (fun i => y i * u i) = hilbertDist x y := by
  dsimp [hilbertDist]
  have hfn : (fun i => Real.log ((x i * u i) / (y i * u i))) =
      (fun i => Real.log (x i / y i)) := by
    ext i
    rw [mul_div_mul_right _ _ (hu i).ne']
  rw [hfn]

theorem hilbertDist_perturb_right {x y u : ι → ℝ}
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hu : ∀ i, 0 < u i) :
    hilbertDist (perturb x u) (perturb y u) = hilbertDist x y := by
  dsimp [perturb]
  rw [hilbertDist_closure (fun i => mul_pos (hx i) (hu i))
    (fun i => mul_pos (hy i) (hu i)), hilbertDist_mul_right hu]

theorem aitchisonDistSq_perturb_right {x y u : ι → ℝ}
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hu : ∀ i, 0 < u i) :
    aitchisonDistSq (perturb x u) (perturb y u) = aitchisonDistSq x y := by
  dsimp [aitchisonDistSq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [clr_perturb hx hu i, clr_perturb hy hu i]
  ring_nf

/-! ### 2. Finite focal compositions and Hilbert–Barbilian identity -/

/-- Vector of Euclidean distances from `z : ℂ` to the finite focus family `F`. -/
noncomputable def focalDist (F : ι → ℂ) (z : ℂ) : ι → ℝ := fun i => ‖z - F i‖

/-- Normalized focal composition `D_F(z) = C((‖z - Fᵢ‖)ᵢ)`. -/
noncomputable def focalComp (F : ι → ℂ) (z : ℂ) : ι → ℝ := closure (focalDist F z)

omit [Fintype ι] [Nonempty ι] in
theorem focalDist_pos {F : ι → ℂ} {z : ℂ} (hz : ∀ i, z ≠ F i) (i : ι) :
    0 < focalDist F z i :=
  norm_pos_iff.mpr (sub_ne_zero.mpr (hz i))

/-- Hilbert–Barbilian identity for finite focal compositions. -/
theorem hilbertDist_focalComp (F : ι → ℂ) {z w : ℂ}
    (hz : ∀ i, z ≠ F i) (hw : ∀ i, w ≠ F i) :
    hilbertDist (focalComp F z) (focalComp F w) =
      hilbertDist (focalDist F z) (focalDist F w) :=
  hilbertDist_closure (focalDist_pos hz) (focalDist_pos hw)

/-! ### 3. Barbilian 4-focus reconstruction theorem and 3-focus obstruction -/

theorem focalComp_eq_iff_exists_pos_ratio {F : ι → ℂ} {z w : ℂ}
    (hz : ∀ i, z ≠ F i) (hw : ∀ i, w ≠ F i) :
    focalComp F z = focalComp F w ↔
      ∃ lam > 0, ∀ i, ‖z - F i‖ = lam * ‖w - F i‖ := by
  constructor
  · intro heq
    have hsz : 0 < ∑ j, ‖z - F j‖ := sum_pos_of_pos (focalDist_pos hz)
    have hsw : 0 < ∑ j, ‖w - F j‖ := sum_pos_of_pos (focalDist_pos hw)
    refine ⟨(∑ j, ‖z - F j‖) / (∑ j, ‖w - F j‖), div_pos hsz hsw, fun i => ?_⟩
    have hi := congrFun heq i
    dsimp [focalComp, closure, focalDist] at hi
    calc
      ‖z - F i‖ = (‖z - F i‖ / ∑ j, ‖z - F j‖) * ∑ j, ‖z - F j‖ := by
        field_simp [hsz.ne']
      _ = (‖w - F i‖ / ∑ j, ‖w - F j‖) * ∑ j, ‖z - F j‖ := by rw [hi]
      _ = ((∑ j, ‖z - F j‖) / ∑ j, ‖w - F j‖) * ‖w - F i‖ := by
        field_simp [hsw.ne']
  · rintro ⟨lam, hlam, hratio⟩
    have hfun : focalDist F z = fun i => lam * focalDist F w i := by
      ext i; exact hratio i
    dsimp [focalComp]
    rw [hfun, closure_smul_pos hlam]

/-- Predicate that all foci `F i` lie on a common real affine line. -/
def OnCommonLine (F : ι → ℂ) : Prop :=
  ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ i, a * (F i).re + b * (F i).im + c = 0

/-- Predicate that all foci `F i` lie on a common Euclidean circle of positive radius. -/
def OnCommonCircle (F : ι → ℂ) : Prop :=
  ∃ c : ℂ, ∃ R > 0, ∀ i, ‖F i - c‖ = R

private theorem sq_norm_sub_eq (u v : ℂ) :
    ‖u - v‖ ^ 2 = (u.re - v.re) ^ 2 + (u.im - v.im) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im]
  ring

omit [Fintype ι] [Nonempty ι] in
private theorem locus_dichotomy_of_ratio {F : ι → ℂ} {z w : ℂ} (hzw : z ≠ w)
    {lam : ℝ} (hlam : 0 < lam) (hratio : ∀ i, ‖z - F i‖ = lam * ‖w - F i‖) :
    OnCommonLine F ∨ OnCommonCircle F := by
  have hsq : ∀ i,
      (z.re - (F i).re) ^ 2 + (z.im - (F i).im) ^ 2 =
        lam ^ 2 * ((w.re - (F i).re) ^ 2 + (w.im - (F i).im) ^ 2) := by
    intro i
    have h := congrArg (fun t : ℝ => t ^ 2) (hratio i)
    rw [sq_norm_sub_eq, mul_pow, sq_norm_sub_eq] at h
    exact h
  by_cases h1 : lam = 1
  · left
    refine ⟨2 * (z.re - w.re), 2 * (z.im - w.im),
      (w.re ^ 2 + w.im ^ 2) - (z.re ^ 2 + z.im ^ 2), ?_, ?_⟩
    · by_contra hzero
      push Not at hzero
      apply hzw
      apply Complex.ext <;> linarith [hzero.1, hzero.2]
    · intro i
      have hi := hsq i
      rw [h1] at hi
      linarith
  · right
    have hd_ne : 1 - lam ^ 2 ≠ 0 := by
      have hfac : 1 - lam ^ 2 = (1 - lam) * (1 + lam) := by ring
      rw [hfac]
      exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm h1)) (by linarith)
    set d : ℝ := 1 - lam ^ 2
    set c : ℂ := ⟨(z.re - lam ^ 2 * w.re) / d, (z.im - lam ^ 2 * w.im) / d⟩
    set R : ℝ := lam * ‖z - w‖ / |d|
    have hnorm_zw : 0 < ‖z - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzw)
    have hR_pos : 0 < R := div_pos (mul_pos hlam hnorm_zw) (abs_pos.mpr hd_ne)
    refine ⟨c, R, hR_pos, fun i => ?_⟩
    have hR_sq : ‖F i - c‖ ^ 2 = R ^ 2 := by
      have hpoly :
          d ^ 2 * ‖F i - c‖ ^ 2 - lam ^ 2 * ‖z - w‖ ^ 2 =
            d * (((z.re - (F i).re) ^ 2 + (z.im - (F i).im) ^ 2) -
              lam ^ 2 * ((w.re - (F i).re) ^ 2 + (w.im - (F i).im) ^ 2)) := by
        rw [sq_norm_sub_eq (F i) c, sq_norm_sub_eq z w]
        have hcre : d * c.re = z.re - lam ^ 2 * w.re := by
          dsimp [c]; field_simp [hd_ne]
        have hcim : d * c.im = z.im - lam ^ 2 * w.im := by
          dsimp [c]; field_simp [hd_ne]
        have hsq_re : d ^ 2 * ((F i).re - c.re) ^ 2 =
            (d * (F i).re - (z.re - lam ^ 2 * w.re)) ^ 2 := by
          calc
            d ^ 2 * ((F i).re - c.re) ^ 2 = (d * (F i).re - d * c.re) ^ 2 := by ring
            _ = (d * (F i).re - (z.re - lam ^ 2 * w.re)) ^ 2 := by rw [hcre]
        have hsq_im : d ^ 2 * ((F i).im - c.im) ^ 2 =
            (d * (F i).im - (z.im - lam ^ 2 * w.im)) ^ 2 := by
          calc
            d ^ 2 * ((F i).im - c.im) ^ 2 = (d * (F i).im - d * c.im) ^ 2 := by ring
            _ = (d * (F i).im - (z.im - lam ^ 2 * w.im)) ^ 2 := by rw [hcim]
        rw [mul_add, hsq_re, hsq_im]
        dsimp [d]
        ring
      have hzero : d ^ 2 * ‖F i - c‖ ^ 2 - lam ^ 2 * ‖z - w‖ ^ 2 = 0 := by
        rw [hpoly, hsq i, sub_self, mul_zero]
      have hR_eq : R ^ 2 = (lam ^ 2 * ‖z - w‖ ^ 2) / d ^ 2 := by
        dsimp [R]
        rw [div_pow, mul_pow, sq_abs]
      rw [hR_eq]
      have hd2 : d ^ 2 ≠ 0 := pow_ne_zero 2 hd_ne
      field_simp [hd2]
      linarith
    have h1_nonneg : 0 ≤ ‖F i - c‖ := norm_nonneg _
    nlinarith [sq_nonneg (‖F i - c‖ - R), hR_sq, hR_pos, h1_nonneg]

/-- **Barbilian–Apollonius Reconstruction Theorem**: if the foci `F` neither
lie on a common line nor on a common circle, then `focalComp F` is injective
on `ℂ \ range F`. -/
theorem focalComp_injective_of_not_line_not_circle {F : ι → ℂ}
    (hLine : ¬ OnCommonLine F) (hCircle : ¬ OnCommonCircle F)
    {z w : ℂ} (hz : ∀ i, z ≠ F i) (hw : ∀ i, w ≠ F i)
    (heq : focalComp F z = focalComp F w) : z = w := by
  by_contra hzw
  obtain ⟨lam, hlam, hratio⟩ := (focalComp_eq_iff_exists_pos_ratio hz hw).mp heq
  rcases locus_dichotomy_of_ratio hzw hlam hratio with hL | hC
  · exact hLine hL
  · exact hCircle hC

/-- Explicit four-point focal configuration `{0, 1, i, 2}`. -/
def fourFoci : Fin 4 → ℂ := ![0, 1, Complex.I, 2]

theorem not_onCommonLine_fourFoci : ¬ OnCommonLine fourFoci := by
  rintro ⟨a, b, c, hab, hF⟩
  have h0 := hF 0
  have h1 := hF 1
  have h2 := hF 2
  simp [fourFoci] at h0 h1 h2
  rcases hab with ha | hb
  · apply ha; linarith
  · apply hb; linarith

theorem not_onCommonCircle_fourFoci : ¬ OnCommonCircle fourFoci := by
  rintro ⟨c, R, _, hF⟩
  have h0 : ‖fourFoci 0 - c‖ ^ 2 = R ^ 2 := by rw [hF 0]
  have h1 : ‖fourFoci 1 - c‖ ^ 2 = R ^ 2 := by rw [hF 1]
  have h3 : ‖fourFoci 3 - c‖ ^ 2 = R ^ 2 := by rw [hF 3]
  rw [sq_norm_sub_eq] at h0 h1 h3
  simp [fourFoci] at h0 h1 h3
  linarith

/-- Four foci `{0, 1, i, 2}` injectively reconstruct any non-focal point `z ∈ ℂ`. -/
theorem focalComp_fourFoci_injective {z w : ℂ}
    (hz : ∀ i, z ≠ fourFoci i) (hw : ∀ i, w ≠ fourFoci i)
    (heq : focalComp fourFoci z = focalComp fourFoci w) : z = w :=
  focalComp_injective_of_not_line_not_circle
    not_onCommonLine_fourFoci not_onCommonCircle_fourFoci hz hw heq

/-- Explicit three-point noncollinear configuration `{0, 1, i}`. -/
def threeFoci : Fin 3 → ℂ := ![0, 1, Complex.I]

/-- Three noncollinear foci fail injectivity: circumcircle inversion pairs
`z = -1/2 + I/2` and `w = I/2` yield identical normalized compositions. -/
theorem threeFoci_not_injective :
    let z : ℂ := (-1 / 2 : ℝ) + (1 / 2 : ℝ) * Complex.I
    let w : ℂ := (1 / 2 : ℝ) * Complex.I
    z ≠ w ∧ (∀ i, z ≠ threeFoci i) ∧ (∀ i, w ≠ threeFoci i) ∧
      focalComp threeFoci z = focalComp threeFoci w := by
  intro z w
  have hzw : z ≠ w := by
    intro h
    have hre := congrArg Complex.re h
    simp [z, w] at hre
  have hz : ∀ i, z ≠ threeFoci i := by
    intro i h
    fin_cases i
    · have hre := congrArg Complex.re h; simp [z, threeFoci] at hre
    · have hre := congrArg Complex.re h; simp [z, threeFoci] at hre; norm_num at hre
    · have him := congrArg Complex.im h; simp [z, threeFoci] at him
  have hw : ∀ i, w ≠ threeFoci i := by
    intro i h
    fin_cases i
    · have him := congrArg Complex.im h; simp [w, threeFoci] at him
    · have hre := congrArg Complex.re h; simp [w, threeFoci] at hre
    · have him := congrArg Complex.im h; simp [w, threeFoci] at him
  refine ⟨hzw, hz, hw, (focalComp_eq_iff_exists_pos_ratio hz hw).mpr ?_⟩
  refine ⟨Real.sqrt 2, Real.sqrt_pos.mpr (by norm_num), fun i => ?_⟩
  have hsq : ‖z - threeFoci i‖ ^ 2 = (Real.sqrt 2 * ‖w - threeFoci i‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), sq_norm_sub_eq, sq_norm_sub_eq]
    fin_cases i <;> simp [z, w, threeFoci] <;> norm_num
  have h1 : 0 ≤ ‖z - threeFoci i‖ := norm_nonneg _
  have h2 : 0 ≤ Real.sqrt 2 * ‖w - threeFoci i‖ :=
    mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg _)
  nlinarith [sq_nonneg (‖z - threeFoci i‖ - Real.sqrt 2 * ‖w - threeFoci i‖), hsq]

/-! ### 4. Möbius equivariance as Aitchison perturbation -/

/-- Fractional linear (Möbius) transformation `(a z + b) / (c z + d)`. -/
noncomputable def mobius (a b c d z : ℂ) : ℂ := (a * z + b) / (c * z + d)

theorem mobius_sub {a b c d z w : ℂ}
    (hz : c * z + d ≠ 0) (hw : c * w + d ≠ 0) :
    mobius a b c d z - mobius a b c d w =
      (a * d - b * c) * (z - w) / ((c * z + d) * (c * w + d)) := by
  dsimp [mobius]
  rw [div_sub_div _ _ hz hw]
  congr 1
  ring

theorem norm_mobius_sub {a b c d z w : ℂ}
    (hz : c * z + d ≠ 0) (hw : c * w + d ≠ 0) :
    ‖mobius a b c d z - mobius a b c d w‖ =
      (‖a * d - b * c‖ / ‖c * z + d‖) * (‖z - w‖ / ‖c * w + d‖) := by
  rw [mobius_sub hz hw, norm_div, norm_mul, norm_mul]
  have hnz : ‖c * z + d‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hnw : ‖c * w + d‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  field_simp [hnz, hnw]

/-- Simultaneous Möbius transformation of `z` and the foci `F` shifts `focalComp F z`
by the `z`-independent Aitchison perturbation `closure (fun i => ‖c * F i + d‖⁻¹)`. -/
theorem focalComp_mobius (a b c d : ℂ) (hdet : a * d - b * c ≠ 0)
    (F : ι → ℂ) (z : ℂ)
    (hz_den : c * z + d ≠ 0) (hF_den : ∀ i, c * F i + d ≠ 0) :
    focalComp (fun i => mobius a b c d (F i)) (mobius a b c d z) =
      perturb (focalComp F z) (closure (fun i => ‖c * F i + d‖⁻¹)) := by
  have hk_pos : 0 < ‖a * d - b * c‖ / ‖c * z + d‖ :=
    div_pos (norm_pos_iff.mpr hdet) (norm_pos_iff.mpr hz_den)
  have hdist : focalDist (fun i => mobius a b c d (F i)) (mobius a b c d z) =
      fun i => (‖a * d - b * c‖ / ‖c * z + d‖) * (focalDist F z i * ‖c * F i + d‖⁻¹) := by
    ext i
    dsimp [focalDist]
    simp_rw [norm_mobius_sub hz_den (hF_den i), div_eq_mul_inv]
  dsimp [focalComp]
  rw [hdist, closure_smul_pos hk_pos]
  have hf_pos : ∀ i, 0 < ‖c * F i + d‖⁻¹ :=
    fun i => inv_pos.mpr (norm_pos_iff.mpr (hF_den i))
  by_cases hz : ∀ i, z ≠ F i
  · rw [perturb_closure_left (focalDist_pos hz), perturb_closure_right hf_pos]
    rfl
  · push Not at hz
    rcases hz with ⟨i₀, rfl⟩
    -- Even if `z = F i₀`, `focalComp F (F i₀)` has positive total sum unless `z = F i` for all `i`.
    -- Actually `closure_smul_pos` on `perturb` directly works if `∑ ‖z - F j‖ > 0` OR `F` is constant; wait:
    -- when `∀ i, F i = F i₀`, `0 / 0 = 0` on both sides!
    have hcard_one_or_pos :
        (∀ i, F i = F i₀) ∨ (∃ j, F i₀ ≠ F j) := by
      by_cases hall : ∀ i, F i = F i₀
      · exact Or.inl hall
      · push Not at hall
        exact Or.inr (let ⟨j, hj⟩ := hall; ⟨j, hj.symm⟩)
    rcases hcard_one_or_pos with hconst | ⟨j, hj⟩
    · have hz0 : ∀ i, focalDist F (F i₀) i = 0 := fun i => by
        dsimp [focalDist]; rw [hconst i, sub_self, norm_zero]
      have hl : (fun i => focalDist F (F i₀) i * ‖c * F i + d‖⁻¹) = fun _ => 0 := by
        ext i; rw [hz0 i, zero_mul]
      have hr : (fun i => closure (focalDist F (F i₀)) i *
          closure (fun k => ‖c * F k + d‖⁻¹) i) = fun _ => 0 := by
        ext i; dsimp [closure]; rw [hz0 i, zero_div, zero_mul]
      dsimp [perturb]
      rw [hl, hr]
    · have hsum_pos : 0 < ∑ k, focalDist F (F i₀) k := by
        refine lt_of_lt_of_le (norm_pos_iff.mpr (sub_ne_zero.mpr hj)) ?_
        dsimp [focalDist]
        exact Finset.single_le_sum (fun k _ => norm_nonneg (F i₀ - F k)) (Finset.mem_univ j)
      have hden_pos : 0 < ∑ k, ‖c * F k + d‖⁻¹ := sum_pos_of_pos hf_pos
      have hl1 : (fun i => closure (focalDist F (F i₀)) i * ‖c * F i + d‖⁻¹) =
          fun i => (∑ k, focalDist F (F i₀) k)⁻¹ * (focalDist F (F i₀) i * ‖c * F i + d‖⁻¹) := by
        ext i; dsimp [closure]; rw [div_eq_mul_inv]; ring
      have hl2 : (fun i => closure (focalDist F (F i₀)) i *
            closure (fun k => ‖c * F k + d‖⁻¹) i) =
          fun i => (∑ k, ‖c * F k + d‖⁻¹)⁻¹ *
            (closure (focalDist F (F i₀)) i * ‖c * F i + d‖⁻¹) := by
        ext i; dsimp [closure]; rw [div_eq_mul_inv]; ring
      dsimp [perturb]
      rw [hl2, closure_smul_pos (inv_pos.mpr hden_pos), hl1,
        closure_smul_pos (inv_pos.mpr hsum_pos)]

/-- Möbius equivariance preserves pulled-back Hilbert–Barbilian distance. -/
theorem hilbertDist_focalComp_mobius (a b c d : ℂ) (hdet : a * d - b * c ≠ 0)
    (F : ι → ℂ) {z w : ℂ}
    (hz : ∀ i, z ≠ F i) (hw : ∀ i, w ≠ F i)
    (hz_den : c * z + d ≠ 0) (hw_den : c * w + d ≠ 0)
    (hF_den : ∀ i, c * F i + d ≠ 0) :
    hilbertDist
        (focalComp (fun i => mobius a b c d (F i)) (mobius a b c d z))
        (focalComp (fun i => mobius a b c d (F i)) (mobius a b c d w)) =
      hilbertDist (focalComp F z) (focalComp F w) := by
  rw [focalComp_mobius a b c d hdet F z hz_den hF_den,
    focalComp_mobius a b c d hdet F w hw_den hF_den]
  have hf_pos : ∀ i, 0 < ‖c * F i + d‖⁻¹ :=
    fun i => inv_pos.mpr (norm_pos_iff.mpr (hF_den i))
  exact hilbertDist_perturb_right
    (fun i => closure_pos (focalDist_pos hz) i)
    (fun i => closure_pos (focalDist_pos hw) i)
    (fun i => closure_pos hf_pos i)

/-- Möbius equivariance preserves pulled-back squared Aitchison distance. -/
theorem aitchisonDistSq_focalComp_mobius (a b c d : ℂ) (hdet : a * d - b * c ≠ 0)
    (F : ι → ℂ) {z w : ℂ}
    (hz : ∀ i, z ≠ F i) (hw : ∀ i, w ≠ F i)
    (hz_den : c * z + d ≠ 0) (hw_den : c * w + d ≠ 0)
    (hF_den : ∀ i, c * F i + d ≠ 0) :
    aitchisonDistSq
        (focalComp (fun i => mobius a b c d (F i)) (mobius a b c d z))
        (focalComp (fun i => mobius a b c d (F i)) (mobius a b c d w)) =
      aitchisonDistSq (focalComp F z) (focalComp F w) := by
  rw [focalComp_mobius a b c d hdet F z hz_den hF_den,
    focalComp_mobius a b c d hdet F w hw_den hF_den]
  have hf_pos : ∀ i, 0 < ‖c * F i + d‖⁻¹ :=
    fun i => inv_pos.mpr (norm_pos_iff.mpr (hF_den i))
  exact aitchisonDistSq_perturb_right
    (fun i => closure_pos (focalDist_pos hz) i)
    (fun i => closure_pos (focalDist_pos hw) i)
    (fun i => closure_pos hf_pos i)

end FiniteCompositions

end InfoGeometry.Analysis.BarbilianFocalReconstruction
