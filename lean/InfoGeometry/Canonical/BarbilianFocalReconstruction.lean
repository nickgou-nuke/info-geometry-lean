/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dan Barbilian's Ratio Distance, Four-Focus Reconstruction, and Möbius Equivariance

Formalizes Priority Adapters 1, 2, and 3 of the Barbilian–Apollonius–Aitchison
literature programme:
1. Finite focal distances `focalDist F z i := ‖z - F i‖`, scale normalization
   (Aitchison closure `closure`), Aitchison perturbation, and Hilbert projective
   distance `hilbertDist` on positive vectors.
2. Exact Barbilian–Hilbert scale-cancellation identity:
   `hilbertDist (closure (focalDist F z)) (closure (focalDist F w)) = sup log - inf log`.
3. Collinearity / concyclicity dichotomy for `closure (focalDist F z) = closure (focalDist F w)`
   with `z ≠ w`: either all foci lie on a common line (`λ = 1`) or on a common circle (`λ ≠ 1`).
4. Explicit four-focus reconstruction theorem (`F₄ = ![0, 1, Complex.I, 2]`): `F₄` lies on
   no common line and no common circle, hence `z ↦ closure (focalDist F₄ z)` is injective
   on `ℂ \ {0, 1, i, 2}`.
5. Möbius equivariance: simultaneous Möbius action `M(z) = (a z + b) / (c z + d)` on
   both moving points and foci acts on focal closures by Aitchison perturbation by
   `closure (fun i => ‖c * F i + d‖⁻¹)`, preserving pulled-back Hilbert distances.
-/

noncomputable section

namespace InfoGeometry.Canonical.BarbilianFocalReconstruction

open scoped BigOperators

section ProjectiveCompositional

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Scale normalization (Aitchison closure) of a positive vector `x : ι → ℝ`. -/
def closure (x : ι → ℝ) (i : ι) : ℝ :=
  x i / ∑ j, x j

theorem closure_pos {x : ι → ℝ} (hx : ∀ i, 0 < x i) (i : ι) :
    0 < closure x i := by
  exact div_pos (hx i) (Finset.sum_pos (fun j _ => hx j) Finset.univ_nonempty)

omit [Nonempty ι] in
theorem closure_scale_invariant {α : ℝ} (hα : 0 < α) (x : ι → ℝ) :
    closure (fun i => α * x i) = closure x := by
  funext i
  dsimp only [closure]
  rw [← Finset.mul_sum, mul_div_mul_left _ _ hα.ne']

/-- Aitchison perturbation `x ⊕ y = closure (fun i => x i * y i)`. -/
def perturbation (x y : ι → ℝ) : ι → ℝ :=
  closure fun i => x i * y i

/-- Hilbert projective distance (full-log convention) on finite positive vectors. -/
def hilbertDist (x y : ι → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => Real.log (x i / y i)) -
    Finset.univ.inf' Finset.univ_nonempty (fun i => Real.log (x i / y i))

theorem hilbertDist_scale_left {α : ℝ} (hα : 0 < α) {x y : ι → ℝ}
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) :
    hilbertDist (fun i => α * x i) y = hilbertDist x y := by
  have hlog : (fun i => Real.log (α * x i / y i)) =
      fun i => Real.log α + Real.log (x i / y i) := by
    funext i
    rw [mul_div_assoc, Real.log_mul hα.ne' (div_pos (hx i) (hy i)).ne']
  dsimp only [hilbertDist]
  rw [hlog]
  have hsup : Finset.univ.sup' Finset.univ_nonempty (fun i => Real.log α + Real.log (x i / y i)) =
      Real.log α + Finset.univ.sup' Finset.univ_nonempty (fun i => Real.log (x i / y i)) := by
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun i hi => ?_
      exact add_le_add_right (Finset.le_sup' (fun j => Real.log (x j / y j)) hi) _
    · obtain ⟨i₀, hi₀, heq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun j => Real.log (x j / y j))
      rw [heq]
      exact Finset.le_sup' (fun i => Real.log α + Real.log (x i / y i)) hi₀
  have hinf : Finset.univ.inf' Finset.univ_nonempty (fun i => Real.log α + Real.log (x i / y i)) =
      Real.log α + Finset.univ.inf' Finset.univ_nonempty (fun i => Real.log (x i / y i)) := by
    apply le_antisymm
    · obtain ⟨i₀, hi₀, heq⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (fun j => Real.log (x j / y j))
      rw [heq]
      exact Finset.inf'_le (fun i => Real.log α + Real.log (x i / y i)) hi₀
    · refine Finset.le_inf' _ _ fun i hi => ?_
      exact add_le_add_right (Finset.inf'_le (fun j => Real.log (x j / y j)) hi) _
  rw [hsup, hinf]
  ring

theorem hilbertDist_scale_right {β : ℝ} (hβ : 0 < β) {x y : ι → ℝ}
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) :
    hilbertDist x (fun i => β * y i) = hilbertDist x y := by
  have hlog : (fun i => Real.log (x i / (β * y i))) =
      fun i => -Real.log β + Real.log (x i / y i) := by
    funext i
    rw [div_mul_eq_div_div_swap, Real.log_div (div_pos (hx i) (hy i)).ne' hβ.ne']
    ring
  dsimp only [hilbertDist]
  rw [hlog]
  have hsup : Finset.univ.sup' Finset.univ_nonempty (fun i => -Real.log β + Real.log (x i / y i)) =
      -Real.log β + Finset.univ.sup' Finset.univ_nonempty (fun i => Real.log (x i / y i)) := by
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun i hi => ?_
      exact add_le_add_right (Finset.le_sup' (fun j => Real.log (x j / y j)) hi) _
    · obtain ⟨i₀, hi₀, heq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun j => Real.log (x j / y j))
      rw [heq]
      exact Finset.le_sup' (fun i => -Real.log β + Real.log (x i / y i)) hi₀
  have hinf : Finset.univ.inf' Finset.univ_nonempty (fun i => -Real.log β + Real.log (x i / y i)) =
      -Real.log β + Finset.univ.inf' Finset.univ_nonempty (fun i => Real.log (x i / y i)) := by
    apply le_antisymm
    · obtain ⟨i₀, hi₀, heq⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (fun j => Real.log (x j / y j))
      rw [heq]
      exact Finset.inf'_le (fun i => -Real.log β + Real.log (x i / y i)) hi₀
    · refine Finset.le_inf' _ _ fun i hi => ?_
      exact add_le_add_right (Finset.inf'_le (fun j => Real.log (x j / y j)) hi) _
  rw [hsup, hinf]
  ring

theorem hilbertDist_closure {x y : ι → ℝ} (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) :
    hilbertDist (closure x) (closure y) = hilbertDist x y := by
  have hsx : 0 < (∑ j, x j)⁻¹ := inv_pos.mpr (Finset.sum_pos (fun j _ => hx j) Finset.univ_nonempty)
  have hsy : 0 < (∑ j, y j)⁻¹ := inv_pos.mpr (Finset.sum_pos (fun j _ => hy j) Finset.univ_nonempty)
  have hcx : closure x = fun i => (∑ j, x j)⁻¹ * x i := by
    funext i; simp only [closure, div_eq_inv_mul]
  have hcy : closure y = fun i => (∑ j, y j)⁻¹ * y i := by
    funext i; simp only [closure, div_eq_inv_mul]
  rw [hcx, hcy, hilbertDist_scale_left hsx hx (fun i => mul_pos hsy (hy i)),
    hilbertDist_scale_right hsy hx hy]

/-- Shifting both vectors by a fixed Aitchison perturbation preserves `hilbertDist`. -/
theorem hilbertDist_perturbation {x y p : ι → ℝ} (hx : ∀ i, 0 < x i)
    (hy : ∀ i, 0 < y i) (hp : ∀ i, 0 < p i) :
    hilbertDist (perturbation x p) (perturbation y p) = hilbertDist x y := by
  rw [perturbation, perturbation, hilbertDist_closure (fun i => mul_pos (hx i) (hp i))
    (fun i => mul_pos (hy i) (hp i))]
  have hdiv : (fun i => Real.log ((x i * p i) / (y i * p i))) =
      fun i => Real.log (x i / y i) := by
    funext i
    rw [mul_div_mul_right _ _ (hp i).ne']
  dsimp only [hilbertDist]
  rw [hdiv]

end ProjectiveCompositional

section FocalGeometry

/-- Raw Euclidean distance vector from `z : ℂ` to a finite family of planar foci `F`. -/
def focalDist {ι : Type*} (F : ι → ℂ) (z : ℂ) (i : ι) : ℝ :=
  ‖z - F i‖

/-- Normalized focal composition `D_F(z) = closure (fun i => ‖z - F i‖)`. -/
def focalClosure {ι : Type*} [Fintype ι] (F : ι → ℂ) (z : ℂ) : ι → ℝ :=
  closure (focalDist F z)

theorem focalDist_pos {ι : Type*} (F : ι → ℂ) {z : ℂ} (hz : ∀ i, z ≠ F i) (i : ι) :
    0 < focalDist F z i :=
  norm_pos_iff.mpr (sub_ne_zero.mpr (hz i))

/-- Barbilian–Hilbert identity: the Hilbert projective distance between two focal
compositions equals `log(max_i |z - F_i|/|w - F_i|) - log(min_i |z - F_i|/|w - F_i|)`. -/
theorem hilbertDist_focalClosure {ι : Type*} [Fintype ι] [Nonempty ι] (F : ι → ℂ)
    {z w : ℂ} (hz : ∀ i, z ≠ F i) (hw : ∀ i, w ≠ F i) :
    hilbertDist (focalClosure F z) (focalClosure F w) =
      Finset.univ.sup' Finset.univ_nonempty (fun i => Real.log (‖z - F i‖ / ‖w - F i‖)) -
        Finset.univ.inf' Finset.univ_nonempty (fun i => Real.log (‖z - F i‖ / ‖w - F i‖)) :=
  hilbertDist_closure (focalDist_pos F hz) (focalDist_pos F hw)

/-- Real planar inner product `u.re * v.re + u.im * v.im`. -/
def reDot (u v : ℂ) : ℝ := u.re * v.re + u.im * v.im

theorem sq_norm_sub (z a : ℂ) :
    ‖z - a‖ ^ 2 = ‖z‖ ^ 2 - 2 * reDot z a + ‖a‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, reDot]
  ring

/-- Collinearity / concyclicity dichotomy: if two distinct points `z ≠ w` outside
the focal set `F` produce identical focal closures, then either all foci lie on a
common affine line or all foci lie on a common circle of positive radius. -/
theorem focalClosure_eq_dichotomy {ι : Type*} [Fintype ι] (F : ι → ℂ) {z w : ℂ}
    (hz : ∀ i, z ≠ F i) (hw : ∀ i, w ≠ F i) (hzw : z ≠ w)
    (heq : focalClosure F z = focalClosure F w) :
    (∃ (n : ℂ) (k : ℝ), n ≠ 0 ∧ ∀ i, reDot n (F i) = k) ∨
      (∃ (c : ℂ) (R : ℝ), 0 < R ∧ ∀ i, ‖F i - c‖ = R) := by
  let lam : ℝ := (∑ j, focalDist F z j) / (∑ j, focalDist F w j)
  have hdist : ∀ i, ‖z - F i‖ = lam * ‖w - F i‖ := by
    intro i
    have hi := congrFun heq i
    dsimp only [focalClosure, closure] at hi
    change ‖z - F i‖ / ∑ j, focalDist F z j = ‖w - F i‖ / ∑ j, focalDist F w j at hi
    have hsw : (∑ j, focalDist F w j) ≠ 0 := by
      have : Nonempty ι := ⟨i⟩
      exact (Finset.sum_pos (fun j _ => focalDist_pos F hw j) Finset.univ_nonempty).ne'
    have hsz : (∑ j, focalDist F z j) ≠ 0 := by
      have : Nonempty ι := ⟨i⟩
      exact (Finset.sum_pos (fun j _ => focalDist_pos F hz j) Finset.univ_nonempty).ne'
    dsimp only [lam]
    rw [div_eq_div_iff hsz hsw] at hi
    field_simp [hsw]
    linarith
  by_cases h1 : lam = 1
  · left
    refine ⟨2 * (z - w), ‖z‖ ^ 2 - ‖w‖ ^ 2, mul_ne_zero two_ne_zero (sub_ne_zero.mpr hzw), ?_⟩
    intro i
    have hsq : ‖z - F i‖ ^ 2 = ‖w - F i‖ ^ 2 := by rw [hdist i, h1, one_mul]
    rw [sq_norm_sub z (F i), sq_norm_sub w (F i)] at hsq
    simp only [reDot, Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
      Complex.sub_re, Complex.sub_im, zero_mul, sub_zero, add_zero] at hsq ⊢
    linarith
  · by_cases hne : Nonempty ι
    · right
      have hlam_pos : 0 < lam := by
        by_contra hle
        push Not at hle
        obtain ⟨i⟩ := hne
        have hpos : 0 < ‖z - F i‖ := focalDist_pos F hz i
        have : ‖z - F i‖ ≤ 0 := by
          rw [hdist i]
          exact mul_nonpos_of_nonpos_of_nonneg hle (norm_nonneg _)
        linarith
      have hden_ne : (1 - lam ^ 2 : ℝ) ≠ 0 := by
        intro h0
        have hsq : lam ^ 2 = 1 := by linarith
        have : (lam - 1) * (lam + 1) = 0 := by linarith
        rcases mul_eq_zero.mp this with hsub | hadd
        · exact h1 (sub_eq_zero.mp hsub)
        · linarith
      let c : ℂ := ((1 - lam ^ 2 : ℝ)⁻¹ : ℂ) * (z - ((lam ^ 2 : ℝ) : ℂ) * w)
      let R : ℝ := lam * ‖z - w‖ / |1 - lam ^ 2|
      have hR : 0 < R := div_pos (mul_pos hlam_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hzw)))
        (abs_pos.mpr hden_ne)
      refine ⟨c, R, hR, fun i => ?_⟩
      have hsq_eq : ‖F i - c‖ ^ 2 = R ^ 2 := by
        have hzi : Complex.normSq (z - F i) - lam ^ 2 * Complex.normSq (w - F i) = 0 := by
          rw [← Complex.sq_norm, ← Complex.sq_norm, hdist i, mul_pow, sub_self]
        have habs : |1 - lam ^ 2| ^ 2 = (1 - lam ^ 2) ^ 2 := sq_abs _
        simp only [R, div_pow, mul_pow, habs, Complex.sq_norm]
        apply mul_left_cancel₀ (pow_ne_zero 2 hden_ne)
        have hc_clear : ((1 - lam ^ 2 : ℝ) : ℂ) * (F i - c) =
            ((1 - lam ^ 2 : ℝ) : ℂ) * F i - (z - ((lam ^ 2 : ℝ) : ℂ) * w) := by
          dsimp only [c]
          rw [mul_sub, ← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
            mul_inv_cancel₀ hden_ne, Complex.ofReal_one, one_mul]
        have hre := congrArg Complex.re hc_clear
        have him := congrArg Complex.im hc_clear
        simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero] at hre him
        have hnorm_c : (1 - lam ^ 2) ^ 2 * Complex.normSq (F i - c) =
            ((1 - lam ^ 2) * (F i).re - (z.re - lam ^ 2 * w.re)) ^ 2 +
            ((1 - lam ^ 2) * (F i).im - (z.im - lam ^ 2 * w.im)) ^ 2 := by
          rw [Complex.normSq_apply, ← sq, ← sq]
          calc
            (1 - lam ^ 2) ^ 2 * ((F i - c).re ^ 2 + (F i - c).im ^ 2)
                = ((1 - lam ^ 2) * (F i - c).re) ^ 2 + ((1 - lam ^ 2) * (F i - c).im) ^ 2 := by
                    ring
            _ = ((1 - lam ^ 2) * ((F i).re - c.re)) ^ 2 + ((1 - lam ^ 2) * ((F i).im - c.im)) ^ 2 := by
                    simp only [Complex.sub_re, Complex.sub_im]
            _ = _ := by rw [hre, him]
        have hdiff : (1 - lam ^ 2) ^ 2 * Complex.normSq (F i - c) -
            lam ^ 2 * Complex.normSq (z - w) =
            (1 - lam ^ 2) * (Complex.normSq (z - F i) - lam ^ 2 * Complex.normSq (w - F i)) := by
          rw [hnorm_c]
          simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
          ring
        rw [hzi, mul_zero, sub_eq_zero] at hdiff
        calc
          (1 - lam ^ 2) ^ 2 * Complex.normSq (F i - c)
              = lam ^ 2 * Complex.normSq (z - w) := hdiff
          _ = (1 - lam ^ 2) ^ 2 * (lam ^ 2 * Complex.normSq (z - w) / (1 - lam ^ 2) ^ 2) := by
              field_simp [hden_ne]
      exact (sq_eq_sq₀ (norm_nonneg _) hR.le).mp hsq_eq
    · left
      exact ⟨1, 0, one_ne_zero, fun i => False.elim (hne ⟨i⟩)⟩

/-- If no affine line and no positive-radius circle contains all foci of `F`,
then the focal composition map `z ↦ focalClosure F z` is injective away from `F`. -/
theorem focalClosure_injective_of_no_line_no_circle {ι : Type*} [Fintype ι] [Nonempty ι]
    (F : ι → ℂ)
    (hnoLine : ¬ ∃ (n : ℂ) (k : ℝ), n ≠ 0 ∧ ∀ i, reDot n (F i) = k)
    (hnoCirc : ¬ ∃ (c : ℂ) (R : ℝ), 0 < R ∧ ∀ i, ‖F i - c‖ = R)
    {z w : ℂ} (hz : ∀ i, z ≠ F i) (hw : ∀ i, w ≠ F i)
    (heq : focalClosure F z = focalClosure F w) : z = w := by
  by_contra hzw
  rcases focalClosure_eq_dichotomy F hz hw hzw heq with hL | hC
  · exact hnoLine hL
  · exact hnoCirc hC

/-- Explicit four-focus configuration `F₄ = [0, 1, i, 2]`. -/
def F₄ : Fin 4 → ℂ := ![0, 1, Complex.I, 2]

theorem F₄_no_line : ¬ ∃ (n : ℂ) (k : ℝ), n ≠ 0 ∧ ∀ i, reDot n (F₄ i) = k := by
  rintro ⟨n, k, hn, hall⟩
  have h0 : reDot n 0 = k := hall 0
  have h1 : reDot n 1 = k := hall 1
  have h2 : reDot n Complex.I = k := hall 2
  simp only [reDot, Complex.zero_re, Complex.zero_im, Complex.one_re, Complex.one_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add] at h0 h1 h2
  apply hn
  apply Complex.ext <;> simp only [Complex.zero_re, Complex.zero_im] <;> linarith

theorem F₄_no_circle : ¬ ∃ (c : ℂ) (R : ℝ), 0 < R ∧ ∀ i, ‖F₄ i - c‖ = R := by
  rintro ⟨c, R, _, hall⟩
  have h0 : ‖(0 : ℂ) - c‖ ^ 2 = R ^ 2 := by simpa [F₄] using congrArg (· ^ 2) (hall 0)
  have h1 : ‖(1 : ℂ) - c‖ ^ 2 = R ^ 2 := by simpa [F₄] using congrArg (· ^ 2) (hall 1)
  have h3 : ‖(2 : ℂ) - c‖ ^ 2 = R ^ 2 := by simpa [F₄] using congrArg (· ^ 2) (hall 3)
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.zero_re, Complex.zero_im, Complex.one_re, Complex.one_im, Complex.re_ofNat,
    Complex.im_ofNat] at h0 h1 h3
  ring_nf at h0 h1 h3
  linarith

/-- Four-focus reconstruction theorem: normalized distances to `{0, 1, i, 2}` uniquely
determine every point `z ∈ ℂ \ {0, 1, i, 2}`. -/
theorem focalClosure_F₄_injective {z w : ℂ} (hz : ∀ i, z ≠ F₄ i) (hw : ∀ i, w ≠ F₄ i)
    (heq : focalClosure F₄ z = focalClosure F₄ w) : z = w :=
  focalClosure_injective_of_no_line_no_circle F₄ F₄_no_line F₄_no_circle hz hw heq

end FocalGeometry

section MobiusEquivariance

/-- Fractional linear (Möbius) transformation `z ↦ (a z + b) / (c z + d)`. -/
def mobius (a b c d z : ℂ) : ℂ :=
  (a * z + b) / (c * z + d)

theorem norm_mobius_sub {a b c d z f : ℂ} (hz : c * z + d ≠ 0) (hf : c * f + d ≠ 0) :
    ‖mobius a b c d z - mobius a b c d f‖ =
      (‖a * d - b * c‖ / ‖c * z + d‖) * (‖z - f‖ / ‖c * f + d‖) := by
  have hid : mobius a b c d z - mobius a b c d f =
      ((a * d - b * c) / (c * z + d)) * ((z - f) / (c * f + d)) := by
    dsimp only [mobius]
    rw [div_sub_div _ _ hz hf, div_mul_div_comm]
    congr 1
    ring
  rw [hid, norm_mul, norm_div, norm_div]

/-- Adding `hzF : ∀ i, z ≠ F i` guarantees positive denominators, so Möbius
transformations act on focal closures by a fixed Aitchison perturbation
`closure (fun i => ‖c * F i + d‖⁻¹)` independent of `z`. -/
theorem focalClosure_mobius {ι : Type*} [Fintype ι] [Nonempty ι]
    (a b c d : ℂ) (hdet : a * d - b * c ≠ 0) (F : ι → ℂ)
    {z : ℂ} (hz : c * z + d ≠ 0) (hF : ∀ i, c * F i + d ≠ 0)
    (hzF : ∀ i, z ≠ F i) :
    focalClosure (fun i => mobius a b c d (F i)) (mobius a b c d z) =
      perturbation (focalClosure F z) (closure fun i => ‖c * F i + d‖⁻¹) := by
  have hdist : focalDist (fun i => mobius a b c d (F i)) (mobius a b c d z) =
      fun i => (‖a * d - b * c‖ / ‖c * z + d‖) *
        (focalDist F z i * ‖c * F i + d‖⁻¹) := by
    funext i
    dsimp only [focalDist]
    rw [norm_mobius_sub hz (hF i), div_eq_mul_inv, div_eq_mul_inv]
  have hα : 0 < ‖a * d - b * c‖ / ‖c * z + d‖ :=
    div_pos (norm_pos_iff.mpr hdet) (norm_pos_iff.mpr hz)
  have hsf_pos : 0 < ∑ j, focalDist F z j :=
    Finset.sum_pos (fun j _ => focalDist_pos F hzF j) Finset.univ_nonempty
  have hsd_pos : 0 < ∑ j, ‖c * F j + d‖⁻¹ :=
    Finset.sum_pos (fun j _ => inv_pos.mpr (norm_pos_iff.mpr (hF j))) Finset.univ_nonempty
  have hscale_pos : 0 < (∑ j, focalDist F z j)⁻¹ * (∑ j, ‖c * F j + d‖⁻¹)⁻¹ :=
    mul_pos (inv_pos.mpr hsf_pos) (inv_pos.mpr hsd_pos)
  dsimp only [focalClosure, perturbation]
  rw [hdist, closure_scale_invariant hα]
  have hprod : (fun i => closure (focalDist F z) i * closure (fun j => ‖c * F j + d‖⁻¹) i) =
      fun i => ((∑ j, focalDist F z j)⁻¹ * (∑ j, ‖c * F j + d‖⁻¹)⁻¹) *
        (focalDist F z i * ‖c * F i + d‖⁻¹) := by
    funext i
    dsimp only [closure]
    ring
  rw [hprod, closure_scale_invariant hscale_pos]

/-- Pulled-back Hilbert projective distance is invariant under simultaneous Möbius maps. -/
theorem hilbertDist_focalClosure_mobius {ι : Type*} [Fintype ι] [Nonempty ι]
    (a b c d : ℂ) (hdet : a * d - b * c ≠ 0) (F : ι → ℂ)
    {z w : ℂ} (hz : c * z + d ≠ 0) (hw : c * w + d ≠ 0)
    (hF : ∀ i, c * F i + d ≠ 0) (hzF : ∀ i, z ≠ F i) (hwF : ∀ i, w ≠ F i) :
    hilbertDist
        (focalClosure (fun i => mobius a b c d (F i)) (mobius a b c d z))
        (focalClosure (fun i => mobius a b c d (F i)) (mobius a b c d w)) =
      hilbertDist (focalClosure F z) (focalClosure F w) := by
  rw [focalClosure_mobius a b c d hdet F hz hF hzF,
    focalClosure_mobius a b c d hdet F hw hF hwF]
  exact hilbertDist_perturbation
    (fun i => closure_pos (focalDist_pos F hzF) i)
    (fun i => closure_pos (focalDist_pos F hwF) i)
    (fun i => closure_pos (fun j => inv_pos.mpr (norm_pos_iff.mpr (hF j))) i)

end MobiusEquivariance

end InfoGeometry.Canonical.BarbilianFocalReconstruction
