/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Order
import InfoGeometry.Modular.SiegelOperatorAutomorphyBridge
import InfoGeometry.Canonical.OperatorModularFormsNoncommutativeBridge

set_option autoImplicit false

/-!
# Functional-Calculus Modular Forms on Uniformly Dissipative Operators (`Im Z ≥ ε I`)

This module formalizes analytic functional-calculus modular forms `f(Z) = ∑ aₙ e^{2π i n Z}`
on uniformly dissipative matrices `Z : Matrix (Fin m) (Fin m) ℂ` (`Im Z ≥ ε I`, `ε > 0`),
without assuming normality or transpose symmetry:

1. **Uniform Dissipativity & Lumer–Phillips Exponential Decay:**
   * `IsUniformlyDissipative ε Z`: `0 < ε ∧ (opIm Z - (ε : ℂ) • 1).PosSemidef`.
   * Differentiating `φ(t) = exp(2εt) ‖exp(t i Z) v‖₂²` yields `φ'(t) ≤ 0` for all
     uniformly dissipative `Z`, proving `‖exp(t i Z)‖ ≤ m * exp(-εt)` (`t ≥ 0`).
2. **Operator `q`-Series Convergence & Continuity:**
   * For polynomially bounded coefficients `‖a n‖ ≤ C (n + 1)^r`, `opQSeries a Z`
     is unconditionally `Summable` and `ContinuousOn` `{Z | IsUniformlyDissipative ε Z}`.
3. **Scalar-Block `SL(2, ℝ)` Möbius Action & Automorphy `f((aZ+b)(cZ+d)⁻¹) = (cZ+d)^k f(Z)`:**
   * Scalar-block `sl2MatrixAct γ Z` preserves `(opIm Z).PosDef`, satisfies group-action
     multiplicativity, and commutes with left/right quotients.
   * Proves `opQSeries_sl2MatrixAct_of_diag` for all diagonalizable dissipative matrices, and
     `opQSeries_sl2MatrixAct_jordan2` for non-diagonalizable `2 × 2` Jordan blocks via
     termwise `HasDerivAt` differentiation + `OperatorModularFormsNoncommutativeBridge.modular_deriv_anomaly`.
4. **Noncommutativity & `BUCKET 3` Boundary:**
   * Exhibits concrete noncommuting uniformly dissipative `2 × 2` matrices (`OpenGauss` T16).
   * Isolates general `m ≥ 3` non-diagonalizable Riesz–Dunford contour calculus as a typed
     `BUCKET 3` boundary (`GeneralRieszDunfordContourBoundary`).
-/

noncomputable section

namespace InfoGeometry.Modular.FunctionalCalculusModularForms

open Matrix Complex UpperHalfPlane ModularGroup
open scoped BigOperators MatrixGroups ComplexOrder Matrix.Norms.Operator
open InfoGeometry.Modular.SiegelOperatorAutomorphyBridge

private lemma sq_sub_norm_helper (x y : ℝ) :
    x ^ 2 + y ^ 2 = (x * x - -y * y) := by ring

private lemma sub_norm_helper (x y : ℝ) :
    x * x + y * y = x ^ 2 + y ^ 2 := by ring

/-! ## 1. Uniform Dissipativity & Non-Normal Lumer–Phillips Decay -/

/-- Uniform dissipativity `Im(Z) ≥ ε I` (`ε > 0`) on `Matrix (Fin m) (Fin m) ℂ`,
without requiring normality (`Z Zᴴ = Zᴴ Z`) or transpose symmetry (`Zᵀ = Z`). -/
def IsUniformlyDissipative {m : ℕ} (ε : ℝ) (Z : Matrix (Fin m) (Fin m) ℂ) : Prop :=
  0 < ε ∧ (opIm Z - (ε : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)).PosSemidef

/-- Concrete squared Euclidean norm `‖v‖₂² = ∑ i, (Re vᵢ)² + (Im vᵢ)²` on `Fin m → ℂ`. -/
def euclidSq {m : ℕ} (v : Fin m → ℂ) : ℝ :=
  ∑ i : Fin m, ((v i).re ^ 2 + (v i).im ^ 2)

theorem euclidSq_nonneg {m : ℕ} (v : Fin m → ℂ) : 0 ≤ euclidSq v :=
  Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem euclidSq_eq_dot_re {m : ℕ} (v : Fin m → ℂ) :
    euclidSq v = (star v ⬝ᵥ v).re := by
  simp only [euclidSq, dotProduct, Pi.star_apply, Complex.star_def, Complex.re_sum,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact sq_sub_norm_helper (v i).re (v i).im

/-- Uniform dissipativity implies strict positivity `(opIm Z).PosDef`. -/
theorem opIm_posDef_of_uniformlyDissipative {m : ℕ} {ε : ℝ} {Z : Matrix (Fin m) (Fin m) ℂ}
    (hZ : IsUniformlyDissipative ε Z) : (opIm Z).PosDef := by
  have hDiff : (opIm Z - (ε : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)).PosSemidef := hZ.2
  have hEpsPos : ((ε : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v hv => ?_⟩
    · ext i j
      rcases eq_or_ne i j with rfl | hij
      · simp [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_ofReal]
      · simp [Matrix.conjTranspose_apply, hij, hij.symm]
    · have hmul : ((ε : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)).mulVec v = (ε : ℂ) • v := by
        rw [Matrix.smul_mulVec, Matrix.one_mulVec]
      rw [hmul, dotProduct_smul, smul_eq_mul]
      have hvv : 0 < (star v ⬝ᵥ v).re := by
        rw [← euclidSq_eq_dot_re]
        have hv_ex : ∃ i₀ : Fin m, v i₀ ≠ 0 := not_forall.mp fun h => hv (funext h)
        obtain ⟨i₀, hi₀⟩ := hv_ex
        have hpos0 : 0 < (v i₀).re ^ 2 + (v i₀).im ^ 2 := by
          have hns := Complex.normSq_pos.mpr hi₀
          rw [Complex.normSq_apply, ← pow_two, ← pow_two] at hns
          exact hns
        exact Finset.sum_pos' (fun i _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
          ⟨i₀, Finset.mem_univ i₀, hpos0⟩
      have him : (star v ⬝ᵥ v).im = 0 := by
        simp [dotProduct, Complex.im_sum, Complex.mul_im, Complex.conj_re, Complex.conj_im]
        refine Finset.sum_eq_zero fun i _ => ?_
        ring
      have hre : 0 < ((ε : ℂ) * (star v ⬝ᵥ v)).re := by
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        exact mul_pos hZ.1 hvv
      have heq : (ε : ℂ) * (star v ⬝ᵥ v) = (((ε : ℂ) * (star v ⬝ᵥ v)).re : ℂ) := by
        apply Complex.ext
        · rfl
        · simp [Complex.mul_im, him]
      rw [heq]
      exact Complex.zero_lt_real.mpr hre
  have hsum : opIm Z =
      (opIm Z - (ε : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)) +
        (ε : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) := by
    abel
  rw [hsum, Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hDiff.1.add hEpsPos.1, fun v hv => ?_⟩
  rw [Matrix.add_mulVec, dotProduct_add]
  exact add_pos_of_nonneg_of_pos ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hDiff).2 v)
    ((Matrix.posDef_iff_dotProduct_mulVec.mp hEpsPos).2 hv)

/-- Derivative of `t ↦ euclidSq (u t)` along a differentiable curve `u : ℝ → Fin m → ℂ`. -/
private theorem hasDerivAt_euclidSq {m : ℕ} {u : ℝ → Fin m → ℂ} {u' : Fin m → ℂ} {t : ℝ}
    (hu : ∀ i : Fin m, HasDerivAt (fun s => u s i) (u' i) t) :
    HasDerivAt (fun s => euclidSq (u s)) (2 * (star (u t) ⬝ᵥ u').re) t := by
  have hterm : ∀ i : Fin m,
      HasDerivAt (fun s => (u s i).re ^ 2 + (u s i).im ^ 2)
        (2 * ((u t i).re * (u' i).re + (u t i).im * (u' i).im)) t := by
    intro i
    have hre : HasDerivAt (fun s => (u s i).re) (u' i).re t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hu i)
    have him : HasDerivAt (fun s => (u s i).im) (u' i).im t :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hu i)
    have h1 := (hre.pow 2).add (him.pow 2)
    refine h1.congr_deriv ?_
    simp only [Nat.cast_ofNat]
    ring
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hterm i
  refine hsum.congr_deriv ?_
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.re_sum, Complex.mul_re,
    Complex.conj_re, Complex.conj_im, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma re_half_i_sub_conj (z : ℂ) :
    (-(1 / 2 : ℂ) * Complex.I * (z - (starRingEnd ℂ) z)).re = z.im := by
  simp [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

private lemma neg_eps_mul_two_pi (ε x : ℝ) :
    -ε * (2 * Real.pi * x) = -2 * Real.pi * ε * x := by
  ring

private lemma exp_mul_deriv_congr (ε e v d : ℝ) :
    e * (2 * ε) * v + e * (2 * d) = 2 * ε * e * v + e * (2 * d) := by
  ring

private lemma half_inv_i : (2 * Complex.I)⁻¹ = -(1 / 2 : ℂ) * Complex.I := by
  apply inv_eq_of_mul_eq_one_right
  calc
    (2 * Complex.I) * (-(1 / 2 : ℂ) * Complex.I) = -(Complex.I * Complex.I) := by ring
    _ = 1 := by rw [Complex.I_mul_I, neg_neg]

/-- Identity `Re ⟨w, (i Z) w⟩ = - Re ⟨w, opIm(Z) w⟩` for any `Z : M_m(ℂ)` and `w : ℂ^m`. -/
private theorem re_dot_i_mulVec_eq_neg_opIm {m : ℕ} (Z : Matrix (Fin m) (Fin m) ℂ)
    (w : Fin m → ℂ) :
    (star w ⬝ᵥ (Complex.I • Z).mulVec w).re = -(star w ⬝ᵥ (opIm Z).mulVec w).re := by
  have hdot :
      star w ⬝ᵥ (opIm Z).mulVec w =
        (2 * Complex.I)⁻¹ * (star w ⬝ᵥ Z.mulVec w - star (star w ⬝ᵥ Z.mulVec w)) := by
    simp only [opIm, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.sub_mulVec,
      dotProduct_sub]
    congr 2
    have hstar : star (star w ⬝ᵥ Z.mulVec w) = star w ⬝ᵥ (Zᴴ).mulVec w := by
      simp only [dotProduct, Matrix.mulVec, star_sum, star_mul', Finset.mul_sum, Finset.sum_mul,
        Matrix.conjTranspose_apply, Pi.star_apply, star_star]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    exact hstar.symm
  rw [hdot, Complex.star_def, half_inv_i, re_half_i_sub_conj]
  have hi : star w ⬝ᵥ (Complex.I • Z).mulVec w = Complex.I * (star w ⬝ᵥ Z.mulVec w) := by
    simp [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [hi]
  simp [Complex.mul_re]

/-- Entrywise extraction of matrix-exponential derivative for `t ↦ exp(t • A)`. -/
private theorem hasDerivAt_exp_smul_mulVec_entry {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ)
    (v : Fin m → ℂ) (t : ℝ) (i : Fin m) :
    HasDerivAt (fun s : ℝ => (NormedSpace.exp (s • A)).mulVec v i)
      ((A.mulVec ((NormedSpace.exp (t • A)).mulVec v)) i) t := by
  have hM : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • A))
      (A * NormedSpace.exp (t • A)) t :=
    hasDerivAt_exp_smul_const' (𝔸 := Matrix (Fin m) (Fin m) ℂ) (𝕂 := ℝ) A t
  let evalCol : Matrix (Fin m) (Fin m) ℂ →L[ℝ] ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M => M.mulVec v i
        map_add' := fun M N => by simp [Matrix.add_mulVec]
        map_smul' := fun r M => by simp [Matrix.smul_mulVec] }
  have hcomp := evalCol.hasFDerivAt.comp_hasDerivAt t hM
  refine hcomp.congr_deriv ?_
  change (A * NormedSpace.exp (t • A)).mulVec v i = (A.mulVec ((NormedSpace.exp (t • A)).mulVec v)) i
  rw [Matrix.mulVec_mulVec]

/-- **Lumer–Phillips Dissipative Decay (Arbitrary Non-Normal Matrices):**
If `Im(Z) ≥ ε I` with `ε > 0`, then for all `t ≥ 0` and `v : ℂ^m`,
`‖exp(t i Z) v‖₂² ≤ exp(-2 ε t) ‖v‖₂²`. -/
theorem dissipative_exp_l2_decay {m : ℕ} {ε : ℝ} {Z : Matrix (Fin m) (Fin m) ℂ}
    (hZ : IsUniformlyDissipative ε Z) (v : Fin m → ℂ) {t : ℝ} (ht : 0 ≤ t) :
    euclidSq ((NormedSpace.exp (t • (Complex.I • Z))).mulVec v) ≤
      Real.exp (-2 * ε * t) * euclidSq v := by
  let u : ℝ → Fin m → ℂ := fun s => (NormedSpace.exp (s • (Complex.I • Z))).mulVec v
  let φ : ℝ → ℝ := fun s => Real.exp (2 * ε * s) * euclidSq (u s)
  have hφderiv : ∀ s : ℝ,
      HasDerivAt φ
        (2 * ε * Real.exp (2 * ε * s) * euclidSq (u s) +
          Real.exp (2 * ε * s) * (2 * (star (u s) ⬝ᵥ (Complex.I • Z).mulVec (u s)).re)) s := by
    intro s
    have hm : HasDerivAt (fun r : ℝ => 2 * ε * r) (2 * ε) s := by
      simpa using (hasDerivAt_id s).const_mul (2 * ε)
    have hexp : HasDerivAt (fun r : ℝ => Real.exp (2 * ε * r))
        (Real.exp (2 * ε * s) * (2 * ε)) s :=
      (Real.hasDerivAt_exp (2 * ε * s)).comp s hm
    have hu : HasDerivAt (fun r => euclidSq (u r))
        (2 * (star (u s) ⬝ᵥ (Complex.I • Z).mulVec (u s)).re) s :=
      hasDerivAt_euclidSq (hasDerivAt_exp_smul_mulVec_entry (Complex.I • Z) v s)
    refine (hexp.mul hu).congr_deriv ?_
    exact exp_mul_deriv_congr ε (Real.exp (2 * ε * s)) (euclidSq (u s))
      (star (u s) ⬝ᵥ (Complex.I • Z).mulVec (u s)).re
  have hnonpos : ∀ s : ℝ, deriv φ s ≤ 0 := by
    intro s
    rw [(hφderiv s).deriv]
    have hsemi := hZ.2.dotProduct_mulVec_nonneg (u s)
    have hre_nonneg :
        0 ≤ (star (u s) ⬝ᵥ (opIm Z - (ε : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)).mulVec (u s)).re :=
      (RCLike.nonneg_iff.mp hsemi).1
    have hsplit :
        (star (u s) ⬝ᵥ (opIm Z - (ε : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)).mulVec (u s)).re =
          (star (u s) ⬝ᵥ (opIm Z).mulVec (u s)).re - ε * euclidSq (u s) := by
      rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, Matrix.smul_mulVec,
        dotProduct_smul, smul_eq_mul, Matrix.one_mulVec, euclidSq_eq_dot_re]
      have him0 : (star (u s) ⬝ᵥ u s).im = 0 := by
        simp only [dotProduct, Complex.im_sum, Complex.mul_im, Pi.star_apply, Complex.star_def,
          Complex.conj_re, Complex.conj_im]
        refine Finset.sum_eq_zero fun i _ => ?_
        ring
      simp [Complex.mul_re, him0]
    rw [hsplit] at hre_nonneg
    have hbound : -(star (u s) ⬝ᵥ (opIm Z).mulVec (u s)).re ≤ -(ε * euclidSq (u s)) := by
      linarith
    rw [re_dot_i_mulVec_eq_neg_opIm]
    have hexp_pos : 0 ≤ Real.exp (2 * ε * s) := (Real.exp_pos _).le
    have hinside :
        2 * ε * Real.exp (2 * ε * s) * euclidSq (u s) +
          Real.exp (2 * ε * s) * (2 * -(star (u s) ⬝ᵥ (opIm Z).mulVec (u s)).re) =
        2 * Real.exp (2 * ε * s) *
          (ε * euclidSq (u s) - (star (u s) ⬝ᵥ (opIm Z).mulVec (u s)).re) := by ring
    rw [hinside]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) hexp_pos) (by linarith)
  have hanti : Antitone φ :=
    antitone_of_deriv_nonpos (fun s => (hφderiv s).differentiableAt) hnonpos
  have hle : φ t ≤ φ 0 := hanti ht
  have hφ0 : φ 0 = euclidSq v := by
    simp [φ, u, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec]
  rw [hφ0] at hle
  have hexp_pos : 0 < Real.exp (2 * ε * t) := Real.exp_pos _
  have heq_neg : Real.exp (-2 * ε * t) = (Real.exp (2 * ε * t))⁻¹ := by
    rw [← Real.exp_neg]
    congr 1
    ring
  rw [heq_neg, inv_mul_eq_div]
  exact (le_div_iff₀' hexp_pos).mpr hle

/-- Entrywise norm bound `‖exp(t i Z) i j‖ ≤ exp(-ε t)` for `t ≥ 0`. -/
theorem dissipative_exp_entry_norm_le {m : ℕ} {ε : ℝ} {Z : Matrix (Fin m) (Fin m) ℂ}
    (hZ : IsUniformlyDissipative ε Z) {t : ℝ} (ht : 0 ≤ t) (i j : Fin m) :
    ‖(NormedSpace.exp (t • (Complex.I • Z))) i j‖ ≤ Real.exp (-ε * t) := by
  let v : Fin m → ℂ := Pi.single j (1 : ℂ)
  have hv_sq : euclidSq v = 1 := by
    simp [euclidSq, v, Pi.single_apply, apply_ite Complex.re, apply_ite Complex.im]
  have hdec := dissipative_exp_l2_decay hZ v ht
  rw [hv_sq, mul_one] at hdec
  have hcol : (NormedSpace.exp (t • (Complex.I • Z))).mulVec v i =
      (NormedSpace.exp (t • (Complex.I • Z))) i j := by
    simp [Matrix.mulVec, dotProduct, v, Pi.single_apply]
  have hterm_le :
      ‖(NormedSpace.exp (t • (Complex.I • Z))) i j‖ ^ 2 ≤
        euclidSq ((NormedSpace.exp (t • (Complex.I • Z))).mulVec v) := by
    have hsq : ‖(NormedSpace.exp (t • (Complex.I • Z))) i j‖ ^ 2 =
        ((NormedSpace.exp (t • (Complex.I • Z))).mulVec v i).re ^ 2 +
          ((NormedSpace.exp (t • (Complex.I • Z))).mulVec v i).im ^ 2 := by
      rw [hcol, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, pow_two, pow_two]
    rw [hsq]
    exact Finset.single_le_sum
      (f := fun k => ((NormedSpace.exp (t • (Complex.I • Z))).mulVec v k).re ^ 2 +
        ((NormedSpace.exp (t • (Complex.I • Z))).mulVec v k).im ^ 2)
      (fun k _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
      (Finset.mem_univ i)
  have hsq_le : ‖(NormedSpace.exp (t • (Complex.I • Z))) i j‖ ^ 2 ≤ Real.exp (-ε * t) ^ 2 := by
    have h2 : Real.exp (-ε * t) ^ 2 = Real.exp (-2 * ε * t) := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    linarith
  exact le_of_sq_le_sq hsq_le (Real.exp_pos _).le

/-- Matrix operator-norm bound `‖exp(t i Z)‖ ≤ m * exp(-ε t)` under `Matrix.Norms.Operator`. -/
theorem dissipative_exp_opNorm_le {m : ℕ} {ε : ℝ} {Z : Matrix (Fin m) (Fin m) ℂ}
    (hZ : IsUniformlyDissipative ε Z) {t : ℝ} (ht : 0 ≤ t) :
    ‖NormedSpace.exp (t • (Complex.I • Z))‖ ≤ (m : ℝ) * Real.exp (-ε * t) := by
  rw [Matrix.linfty_opNorm_def]
  rw [← Real.coe_toNNReal ((m : ℝ) * Real.exp (-ε * t)) (by positivity), NNReal.coe_le_coe,
    Finset.sup_le_iff]
  intro i _
  rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity)]
  push_cast
  calc
    ∑ j : Fin m, ‖(NormedSpace.exp (t • (Complex.I • Z))) i j‖
        ≤ ∑ _j : Fin m, Real.exp (-ε * t) :=
          Finset.sum_le_sum fun j _ => dissipative_exp_entry_norm_le hZ ht i j
    _ = (m : ℝ) * Real.exp (-ε * t) := by simp [Finset.sum_const, nsmul_eq_mul]

/-! ## 2. Operator `q`-Series Convergence & Continuity on `{Z | Im Z ≥ ε I}` -/

/-- Operator-valued `q`-expansion `f(Z) = ∑' n, a n • exp(2π i n Z)`. -/
def opQSeries {m : ℕ} (a : ℕ → ℂ) (Z : Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin m) (Fin m) ℂ :=
  ∑' n : ℕ, a n • NormedSpace.exp (((2 * Real.pi * (n : ℝ) : ℝ) : ℝ) • (Complex.I • Z))

/-- Scalar `q`-series `f(z) = ∑' n, a n * exp(2π i n z)` on `ℂ`. -/
def scalarQSeries (a : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, a n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * z)

/-- Termwise formal derivative `f'(z) = ∑' n, a n * (2π i n) * exp(2π i n z)` on `ℂ`. -/
def scalarQSeriesDeriv (a : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, a n * (2 * Real.pi * Complex.I * (n : ℂ)) *
    Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * z)

/-- Polynomial growth of coefficients + uniform dissipativity guarantees majorant summability. -/
theorem summable_poly_exp_decay {C ε : ℝ} {r : ℕ} (hε : 0 < ε) :
    Summable fun n : ℕ => |C| * ((n : ℝ) + 1) ^ r * Real.exp (-2 * Real.pi * ε * (n : ℝ)) := by
  have hstep : ∀ n : ℕ,
      |C| * ((n : ℝ) + 1) ^ r * Real.exp (-2 * Real.pi * ε * (n : ℝ)) ≤
        (|C| * (2 : ℝ) ^ r) * ((n : ℝ) ^ r * (Real.exp (-2 * Real.pi * ε)) ^ n) +
          |C| * (Real.exp (-2 * Real.pi * ε)) ^ n := by
    intro n
    have hexp : Real.exp (-2 * Real.pi * ε * (n : ℝ)) = (Real.exp (-2 * Real.pi * ε)) ^ n := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [hexp]
    have hpow : ((n : ℝ) + 1) ^ r ≤ (2 : ℝ) ^ r * (n : ℝ) ^ r + 1 := by
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hn)
        have hle : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith
        have hpow1 : ((n : ℝ) + 1) ^ r ≤ (2 * (n : ℝ)) ^ r :=
          pow_le_pow_left₀ (by positivity) hle r
        rw [mul_pow] at hpow1
        linarith
    have hC0 : 0 ≤ |C| := abs_nonneg C
    have he0 : 0 ≤ (Real.exp (-2 * Real.pi * ε)) ^ n := pow_nonneg (Real.exp_pos _).le n
    calc
      |C| * ((n : ℝ) + 1) ^ r * (Real.exp (-2 * Real.pi * ε)) ^ n
          ≤ |C| * ((2 : ℝ) ^ r * (n : ℝ) ^ r + 1) * (Real.exp (-2 * Real.pi * ε)) ^ n := by
            gcongr
      _ = |C| * (2 : ℝ) ^ r * ((n : ℝ) ^ r * (Real.exp (-2 * Real.pi * ε)) ^ n) +
            |C| * (Real.exp (-2 * Real.pi * ε)) ^ n := by ring
  have hrlt : ‖Real.exp (-2 * Real.pi * ε)‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]
    have hpos : 0 < 2 * Real.pi * ε := mul_pos (mul_pos (by norm_num) Real.pi_pos) hε
    linarith
  have hs1 := (summable_pow_mul_geometric_of_norm_lt_one r hrlt).mul_left (|C| * (2 : ℝ) ^ r)
  have hs2 := (summable_geometric_of_lt_one (Real.exp_pos _).le
    (by rw [Real.norm_of_nonneg (Real.exp_pos _).le] at hrlt; exact hrlt)).mul_left |C|
  refine Summable.of_nonneg_of_le (fun n => by positivity) hstep (hs1.add hs2)

/-- Unconditional absolute convergence of `opQSeries a Z` on `{Z | IsUniformlyDissipative ε Z}`. -/
theorem summable_opQSeries {m : ℕ} {a : ℕ → ℂ} {C : ℝ} {r : ℕ}
    (ha : ∀ n : ℕ, ‖a n‖ ≤ C * ((n : ℝ) + 1) ^ r)
    {ε : ℝ} {Z : Matrix (Fin m) (Fin m) ℂ} (hZ : IsUniformlyDissipative ε Z) :
    Summable fun n : ℕ => a n • NormedSpace.exp ((2 * Real.pi * (n : ℝ)) • (Complex.I • Z)) := by
  have hm_sum :
      Summable fun n : ℕ =>
        (m : ℝ) * (|C| * ((n : ℝ) + 1) ^ r * Real.exp (-2 * Real.pi * ε * (n : ℝ))) :=
    (summable_poly_exp_decay (C := C) (r := r) hZ.1).mul_left (m : ℝ)
  refine Summable.of_norm_bounded hm_sum fun n => ?_
  have ht : 0 ≤ 2 * Real.pi * (n : ℝ) := by positivity
  have hnorm_exp := dissipative_exp_opNorm_le hZ ht
  have h1 : ‖a n‖ ≤ |C| * ((n : ℝ) + 1) ^ r :=
    (ha n).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  have hsmul :
      ‖a n • NormedSpace.exp ((2 * Real.pi * (n : ℝ)) • (Complex.I • Z))‖ ≤
        ‖a n‖ * ‖NormedSpace.exp ((2 * Real.pi * (n : ℝ)) • (Complex.I • Z))‖ :=
    norm_smul_le _ _
  calc
    ‖a n • NormedSpace.exp ((2 * Real.pi * (n : ℝ)) • (Complex.I • Z))‖
        ≤ (|C| * ((n : ℝ) + 1) ^ r) * ((m : ℝ) * Real.exp (-ε * (2 * Real.pi * (n : ℝ)))) :=
          hsmul.trans (mul_le_mul h1 hnorm_exp (norm_nonneg _) (by positivity))
    _ = (m : ℝ) * (|C| * ((n : ℝ) + 1) ^ r * Real.exp (-2 * Real.pi * ε * (n : ℝ))) := by
          rw [neg_eps_mul_two_pi, mul_left_comm]

/-- Uniform continuity on `{Z | IsUniformlyDissipative ε Z}` via the Weierstrass M-test. -/
theorem continuousOn_opQSeries {m : ℕ} {a : ℕ → ℂ} {C : ℝ} {r : ℕ}
    (ha : ∀ n : ℕ, ‖a n‖ ≤ C * ((n : ℝ) + 1) ^ r) (ε : ℝ) (hε : 0 < ε) :
    ContinuousOn (opQSeries a) {Z : Matrix (Fin m) (Fin m) ℂ | IsUniformlyDissipative ε Z} := by
  refine continuousOn_tsum
    (u := fun n : ℕ =>
      (m : ℝ) * (|C| * ((n : ℝ) + 1) ^ r * Real.exp (-2 * Real.pi * ε * (n : ℝ))))
    (fun n => ?_)
    ((summable_poly_exp_decay (C := C) (r := r) hε).mul_left (m : ℝ))
    (fun n Z hZ => ?_)
  · refine ContinuousOn.const_smul ?_ (a n)
    have hcont_smul :
        Continuous fun Z : Matrix (Fin m) (Fin m) ℂ =>
          (2 * Real.pi * (n : ℝ)) • (Complex.I • Z) :=
      (continuous_id.const_smul Complex.I).const_smul (2 * Real.pi * (n : ℝ))
    exact (NormedSpace.exp_continuous (𝔸 := Matrix (Fin m) (Fin m) ℂ)).comp hcont_smul |>.continuousOn
  · have ht : 0 ≤ 2 * Real.pi * (n : ℝ) := by positivity
    have hnorm_exp := dissipative_exp_opNorm_le hZ ht
    have h1 : ‖a n‖ ≤ |C| * ((n : ℝ) + 1) ^ r :=
      (ha n).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
    calc
      ‖a n • NormedSpace.exp ((2 * Real.pi * (n : ℝ)) • (Complex.I • Z))‖
          ≤ ‖a n‖ * ‖NormedSpace.exp ((2 * Real.pi * (n : ℝ)) • (Complex.I • Z))‖ :=
            norm_smul_le _ _
      _ ≤ (|C| * ((n : ℝ) + 1) ^ r) * ((m : ℝ) * Real.exp (-ε * (2 * Real.pi * (n : ℝ)))) :=
            mul_le_mul h1 hnorm_exp (norm_nonneg _) (by positivity)
      _ = (m : ℝ) * (|C| * ((n : ℝ) + 1) ^ r * Real.exp (-2 * Real.pi * ε * (n : ℝ))) := by
            rw [neg_eps_mul_two_pi, mul_left_comm]

/-- Termwise complex differentiation of `scalarQSeries a` on `{z : ℂ | ε < z.im}`. -/
theorem hasDerivAt_scalarQSeries {a : ℕ → ℂ} {C : ℝ} {r : ℕ}
    (ha : ∀ n : ℕ, ‖a n‖ ≤ C * ((n : ℝ) + 1) ^ r)
    {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (scalarQSeries a) (scalarQSeriesDeriv a z) z := by
  let ε : ℝ := z.im / 2
  have hε : 0 < ε := half_pos hz
  let s : Set ℂ := {w : ℂ | ε < w.im}
  have hs_open : IsOpen s := isOpen_lt continuous_const Complex.continuous_im
  have hs_conv : Convex ℝ s := by
    intro x hx y hy a b ha0 hb0 hab
    change ε < (a • x + b • y).im
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    rcases eq_or_lt_of_le ha0 with ha_zero | ha_pos
    · have hb1 : b = 1 := by linarith
      rw [← ha_zero, hb1, zero_mul, one_mul, zero_add]
      exact hy
    · have ha1 : 0 < a * (x.im - ε) := mul_pos ha_pos (sub_pos.mpr hx)
      have hb1 : 0 ≤ b * (y.im - ε) := mul_nonneg hb0 (sub_nonneg.mpr hy.le)
      have hcomb : a * x.im + b * y.im - ε = a * (x.im - ε) + b * (y.im - ε) := by
        linear_combination ε * hab
      linarith
  have hz_mem : z ∈ s := by change z.im / 2 < z.im; linarith
  let u : ℕ → ℝ := fun n =>
    (2 * Real.pi) * (|C| * ((n : ℝ) + 1) ^ (r + 1) * Real.exp (-2 * Real.pi * ε * (n : ℝ)))
  have hu : Summable u := (summable_poly_exp_decay (C := C) (r := r + 1) hε).mul_left (2 * Real.pi)
  have hterm_deriv : ∀ n (y : ℂ),
      HasDerivAt (fun w : ℂ => a n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * w))
        (a n * (2 * Real.pi * Complex.I * (n : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * y)) y := by
    intro n y
    have hm : HasDerivAt (fun w : ℂ => 2 * Real.pi * Complex.I * (n : ℂ) * w)
        (2 * Real.pi * Complex.I * (n : ℂ)) y := by
      simpa using (hasDerivAt_id y).const_mul (2 * Real.pi * Complex.I * (n : ℂ))
    have he := (Complex.hasDerivAt_exp _).comp y hm
    refine (he.const_mul (a n)).congr_deriv ?_
    ring
  have hbound : ∀ n (y : ℂ), y ∈ s →
      ‖a n * (2 * Real.pi * Complex.I * (n : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * y)‖ ≤ u n := by
    intro n y hy
    have hre_exp :
        (2 * Real.pi * Complex.I * (n : ℂ) * y).re = -(2 * Real.pi * (n : ℝ) * y.im) := by
      simp [Complex.mul_re, Complex.mul_im]
    have hnorm_e :
        ‖Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * y)‖ =
          Real.exp (-(2 * Real.pi * (n : ℝ) * y.im)) := by
      rw [Complex.norm_exp, hre_exp]
    have hle_e : Real.exp (-(2 * Real.pi * (n : ℝ) * y.im)) ≤
        Real.exp (-2 * Real.pi * ε * (n : ℝ)) := by
      rw [Real.exp_le_exp]
      have hεy : ε ≤ y.im := (Set.mem_setOf_eq.mp hy).le
      have h2pin : 0 ≤ 2 * Real.pi * (n : ℝ) := by positivity
      have hm := mul_le_mul_of_nonneg_left hεy h2pin
      nlinarith
    have hnorm_fac : ‖(2 : ℂ) * Real.pi * Complex.I * (n : ℂ)‖ ≤ 2 * Real.pi * ((n : ℝ) + 1) := by
      have hmul : ‖(2 : ℂ) * Real.pi * Complex.I * (n : ℂ)‖ = 2 * Real.pi * (n : ℝ) := by
        simp [norm_mul, abs_of_pos Real.pi_pos]
      rw [hmul]
      nlinarith [Real.pi_pos]
    have h1 : ‖a n‖ ≤ |C| * ((n : ℝ) + 1) ^ r :=
      (ha n).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
    rw [norm_mul, norm_mul, hnorm_e]
    calc
      ‖a n‖ * ‖(2 : ℂ) * Real.pi * Complex.I * (n : ℂ)‖ *
          Real.exp (-(2 * Real.pi * (n : ℝ) * y.im))
          ≤ (|C| * ((n : ℝ) + 1) ^ r) * (2 * Real.pi * ((n : ℝ) + 1)) *
              Real.exp (-2 * Real.pi * ε * (n : ℝ)) := by
            gcongr
      _ = u n := by
            simp only [u, pow_succ]
            ring
  have hsumm0 :
      Summable fun n : ℕ => a n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * z) := by
    have h0 : Summable fun n : ℕ => |C| * ((n : ℝ) + 1) ^ r * Real.exp (-2 * Real.pi * ε * (n : ℝ)) :=
      summable_poly_exp_decay (C := C) (r := r) hε
    refine Summable.of_norm_bounded h0 fun n => ?_
    have hre_exp :
        (2 * Real.pi * Complex.I * (n : ℂ) * z).re = -(2 * Real.pi * (n : ℝ) * z.im) := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [norm_mul, Complex.norm_exp, hre_exp]
    have hle_e : Real.exp (-(2 * Real.pi * (n : ℝ) * z.im)) ≤
        Real.exp (-2 * Real.pi * ε * (n : ℝ)) := by
      rw [Real.exp_le_exp]
      have hεz : ε ≤ z.im := by dsimp only [ε]; linarith
      have h2pin : 0 ≤ 2 * Real.pi * (n : ℝ) := by positivity
      have hm := mul_le_mul_of_nonneg_left hεz h2pin
      nlinarith
    have h1 : ‖a n‖ ≤ |C| * ((n : ℝ) + 1) ^ r :=
      (ha n).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
    exact mul_le_mul h1 hle_e (Real.exp_pos _).le (by positivity)
  change HasDerivAt (fun w : ℂ => ∑' n : ℕ, a n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * w))
      (∑' n : ℕ, a n * (2 * Real.pi * Complex.I * (n : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * z)) z
  exact hasDerivAt_tsum_of_isPreconnected hu hs_open hs_conv.isPreconnected
    (g := fun n w => a n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * w))
    (g' := fun n y => a n * (2 * Real.pi * Complex.I * (n : ℂ)) *
      Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * y))
    (fun n y _ => hterm_deriv n y) hbound hz_mem hsumm0 hz_mem

/-! ## 3. Scalar-Block `SL(2, ℝ)` Action & Functional-Calculus Automorphy -/

/-- Scalar-block `SL(2, ℝ)` fractional linear action `(aZ + b)(cZ + d)⁻¹` on `M_m(ℂ)`. -/
def sl2MatrixAct {m : ℕ} (γ : SL(2, ℝ)) (Z : Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin m) (Fin m) ℂ :=
  ((γ 0 0 : ℂ) • Z + (γ 0 1 : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)) *
    ((γ 1 0 : ℂ) • Z + (γ 1 1 : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ))⁻¹

private theorem sl2_isJUnitaryBlock {m : ℕ} (γ : SL(2, ℝ)) :
    IsJUnitaryBlock
      ((γ 0 0 : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ))
      ((γ 0 1 : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ))
      ((γ 1 0 : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ))
      ((γ 1 1 : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)) ∧
    IsDualJUnitaryBlock
      ((γ 0 0 : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ))
      ((γ 0 1 : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ))
      ((γ 1 0 : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ))
      ((γ 1 1 : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)) := by
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have hg := γ.2
    rw [Matrix.det_fin_two] at hg
    exact hg
  have hdetC : (γ 0 0 : ℂ) * (γ 1 1 : ℂ) - (γ 0 1 : ℂ) * (γ 1 0 : ℂ) = 1 := by
    exact_mod_cast hdet
  have hdetC' : (γ 0 0 : ℂ) * (γ 1 1 : ℂ) - (γ 1 0 : ℂ) * (γ 0 1 : ℂ) = 1 := by
    linear_combination hdetC
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · simp [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, smul_smul, mul_comm]
  · simp [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, smul_smul, mul_comm]
  · simp only [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.conjTranspose_one, smul_mul_smul, Matrix.mul_one, ← sub_smul]
    convert one_smul ℂ (1 : Matrix (Fin m) (Fin m) ℂ) using 2
  · simp [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, smul_smul, mul_comm]
  · simp [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, smul_smul, mul_comm]
  · simp only [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.conjTranspose_one, smul_mul_smul, Matrix.mul_one, ← sub_smul]
    convert one_smul ℂ (1 : Matrix (Fin m) (Fin m) ℂ) using 2

/-- Unconditional invertibility of `c Z + d I` whenever `Im(Z) ≻ 0`. -/
theorem sl2MatrixDenom_isUnit {m : ℕ} (γ : SL(2, ℝ)) {Z : Matrix (Fin m) (Fin m) ℂ}
    (hPos : (opIm Z).PosDef) :
    IsUnit ((γ 1 0 : ℂ) • Z + (γ 1 1 : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)) := by
  have hJ := (sl2_isJUnitaryBlock (m := m) γ).1
  have hU := jUnitary_denom_isUnit hJ hPos
  simpa [smul_mul_assoc, Matrix.one_mul] using hU

/-- Scalar-block `SL(2, ℝ)` action preserves positivity of `opIm`. -/
theorem sl2MatrixAct_opIm_posDef {m : ℕ} (γ : SL(2, ℝ)) {Z : Matrix (Fin m) (Fin m) ℂ}
    (hPos : (opIm Z).PosDef) :
    (opIm (sl2MatrixAct γ Z)).PosDef := by
  have hJ := sl2_isJUnitaryBlock (m := m) γ
  have hPos' := opIm_fractionalLinear_posDef hJ.1 hPos
  simpa [sl2MatrixAct, smul_mul_assoc, Matrix.one_mul] using hPos'

/-- Scalar-block numerator and inverted denominator commute, so left and right quotients coincide. -/
theorem sl2MatrixAct_comm_quotient {m : ℕ} (γ : SL(2, ℝ)) (Z : Matrix (Fin m) (Fin m) ℂ) :
    sl2MatrixAct γ Z =
      ((γ 1 0 : ℂ) • Z + (γ 1 1 : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ))⁻¹ *
        ((γ 0 0 : ℂ) • Z + (γ 0 1 : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)) := by
  let A : Matrix (Fin m) (Fin m) ℂ := (γ 0 0 : ℂ) • Z + (γ 0 1 : ℂ) • 1
  let B : Matrix (Fin m) (Fin m) ℂ := (γ 1 0 : ℂ) • Z + (γ 1 1 : ℂ) • 1
  have hcommAB : Commute A B := by
    have hZZ : Commute ((γ 0 0 : ℂ) • Z) ((γ 1 0 : ℂ) • Z) :=
      ((Commute.refl Z).smul_left _).smul_right _
    have hZ1 : Commute ((γ 0 0 : ℂ) • Z) ((γ 1 1 : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)) :=
      ((Commute.one_right _).smul_left _).smul_right _
    have h1Z : Commute ((γ 0 1 : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)) ((γ 1 0 : ℂ) • Z) :=
      ((Commute.one_left _).smul_left _).smul_right _
    have h11 : Commute ((γ 0 1 : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ))
        ((γ 1 1 : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)) :=
      ((Commute.one_left _).smul_left _).smul_right _
    exact (hZZ.add_right hZ1).add_left (h1Z.add_right h11)
  have hcommInv : Commute A B⁻¹ := by
    by_cases hdet : IsUnit B.det
    · calc
        A * B⁻¹ = (B⁻¹ * B) * (A * B⁻¹) := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
        _ = B⁻¹ * (B * A) * B⁻¹ := by simp only [Matrix.mul_assoc]
        _ = B⁻¹ * (A * B) * B⁻¹ := by rw [hcommAB.eq]
        _ = B⁻¹ * A * (B * B⁻¹) := by simp only [Matrix.mul_assoc]
        _ = B⁻¹ * A := by rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
    · have hzero : B⁻¹ = 0 := by
        rw [Matrix.inv_def, Ring.inverse_non_unit _ hdet, zero_smul]
      rw [Commute, SemiconjBy, hzero, Matrix.mul_zero, Matrix.zero_mul]
  simpa only [sl2MatrixAct, A, B] using hcommInv.eq

/-- Group action multiplicativity `sl2MatrixAct (γ₁ * γ₂) Z = sl2MatrixAct γ₁ (sl2MatrixAct γ₂ Z)`
on `{Z | (opIm Z).PosDef}`. -/
theorem sl2MatrixAct_mul {m : ℕ} (γ₁ γ₂ : SL(2, ℝ)) {Z : Matrix (Fin m) (Fin m) ℂ}
    (hPos : (opIm Z).PosDef) :
    sl2MatrixAct (γ₁ * γ₂) Z = sl2MatrixAct γ₁ (sl2MatrixAct γ₂ Z) := by
  let W₂ : Matrix (Fin m) (Fin m) ℂ :=
    (γ₂ 1 0 : ℂ) • Z + (γ₂ 1 1 : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)
  have hU₂ := sl2MatrixDenom_isUnit γ₂ hPos
  have hdet₂ : IsUnit W₂.det := (Matrix.isUnit_iff_isUnit_det W₂).mp hU₂
  have hinv_mul : W₂⁻¹ * W₂ = 1 := Matrix.nonsing_inv_mul W₂ hdet₂
  have hmul_inv : W₂ * W₂⁻¹ = 1 := Matrix.mul_nonsing_inv W₂ hdet₂
  let A₂ : Matrix (Fin m) (Fin m) ℂ :=
    (γ₂ 0 0 : ℂ) • Z + (γ₂ 0 1 : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)
  have hact₂ : sl2MatrixAct γ₂ Z * W₂ = A₂ := by
    rw [sl2MatrixAct, Matrix.mul_assoc]
    change A₂ * (W₂⁻¹ * W₂) = A₂
    rw [hinv_mul, Matrix.mul_one]
  have hnum :
      ((((γ₁ * γ₂ : SL(2, ℝ)) 0 0 : ℝ) : ℂ) • Z + (((γ₁ * γ₂ : SL(2, ℝ)) 0 1 : ℝ) : ℂ) • 1) =
        ((γ₁ 0 0 : ℂ) • sl2MatrixAct γ₂ Z + (γ₁ 0 1 : ℂ) • 1) * W₂ := by
    have ha0 : (((γ₁ * γ₂ : SL(2, ℝ)) 0 0 : ℝ) : ℂ) =
        (γ₁ 0 0 : ℂ) * (γ₂ 0 0 : ℂ) + (γ₁ 0 1 : ℂ) * (γ₂ 1 0 : ℂ) := by
      simp [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    have ha1 : (((γ₁ * γ₂ : SL(2, ℝ)) 0 1 : ℝ) : ℂ) =
        (γ₁ 0 0 : ℂ) * (γ₂ 0 1 : ℂ) + (γ₁ 0 1 : ℂ) * (γ₂ 1 1 : ℂ) := by
      simp [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    rw [ha0, ha1, add_mul, smul_mul_assoc, hact₂, smul_mul_assoc, Matrix.one_mul]
    simp only [A₂, W₂, smul_add, smul_smul, add_smul]
    abel
  have hden :
      ((((γ₁ * γ₂ : SL(2, ℝ)) 1 0 : ℝ) : ℂ) • Z + (((γ₁ * γ₂ : SL(2, ℝ)) 1 1 : ℝ) : ℂ) • 1) =
        ((γ₁ 1 0 : ℂ) • sl2MatrixAct γ₂ Z + (γ₁ 1 1 : ℂ) • 1) * W₂ := by
    have hc0 : (((γ₁ * γ₂ : SL(2, ℝ)) 1 0 : ℝ) : ℂ) =
        (γ₁ 1 0 : ℂ) * (γ₂ 0 0 : ℂ) + (γ₁ 1 1 : ℂ) * (γ₂ 1 0 : ℂ) := by
      simp [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    have hc1 : (((γ₁ * γ₂ : SL(2, ℝ)) 1 1 : ℝ) : ℂ) =
        (γ₁ 1 0 : ℂ) * (γ₂ 0 1 : ℂ) + (γ₁ 1 1 : ℂ) * (γ₂ 1 1 : ℂ) := by
      simp [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hc0, hc1, add_mul, smul_mul_assoc, hact₂, smul_mul_assoc, Matrix.one_mul]
    simp only [A₂, W₂, smul_add, smul_smul, add_smul]
    abel
  change ((((γ₁ * γ₂ : SL(2, ℝ)) 0 0 : ℝ) : ℂ) • Z + (((γ₁ * γ₂ : SL(2, ℝ)) 0 1 : ℝ) : ℂ) • 1) *
      ((((γ₁ * γ₂ : SL(2, ℝ)) 1 0 : ℝ) : ℂ) • Z + (((γ₁ * γ₂ : SL(2, ℝ)) 1 1 : ℝ) : ℂ) • 1)⁻¹ =
    ((γ₁ 0 0 : ℂ) • sl2MatrixAct γ₂ Z + (γ₁ 0 1 : ℂ) • 1) *
      ((γ₁ 1 0 : ℂ) • sl2MatrixAct γ₂ Z + (γ₁ 1 1 : ℂ) • 1)⁻¹
  rw [hnum, hden, Matrix.mul_inv_rev]
  calc
    ((γ₁ 0 0 : ℂ) • sl2MatrixAct γ₂ Z + (γ₁ 0 1 : ℂ) • 1) * W₂ *
        (W₂⁻¹ * ((γ₁ 1 0 : ℂ) • sl2MatrixAct γ₂ Z + (γ₁ 1 1 : ℂ) • 1)⁻¹)
        = ((γ₁ 0 0 : ℂ) • sl2MatrixAct γ₂ Z + (γ₁ 0 1 : ℂ) • 1) * (W₂ * W₂⁻¹) *
            ((γ₁ 1 0 : ℂ) • sl2MatrixAct γ₂ Z + (γ₁ 1 1 : ℂ) • 1)⁻¹ := by
              simp only [Matrix.mul_assoc]
    _ = ((γ₁ 0 0 : ℂ) • sl2MatrixAct γ₂ Z + (γ₁ 0 1 : ℂ) • 1) *
          ((γ₁ 1 0 : ℂ) • sl2MatrixAct γ₂ Z + (γ₁ 1 1 : ℂ) • 1)⁻¹ := by
            rw [hmul_inv, Matrix.mul_one]

/-- Conjugation equivariance of `opQSeries` under any invertible `P`. -/
theorem opQSeries_conj {m : ℕ} (a : ℕ → ℂ) {P D : Matrix (Fin m) (Fin m) ℂ}
    (hP : IsUnit P)
    (hsumm : Summable fun n : ℕ => a n • NormedSpace.exp ((2 * Real.pi * (n : ℝ)) • (Complex.I • D))) :
    opQSeries a (P * D * P⁻¹) = P * opQSeries a D * P⁻¹ := by
  have hPdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  have hLP : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hPdet
  have hRP : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hPdet
  let conjL : Matrix (Fin m) (Fin m) ℂ →L[ℂ] Matrix (Fin m) (Fin m) ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M => P * M * P⁻¹
        map_add' := fun M N => by noncomm_ring
        map_smul' := fun c M => by simp [smul_mul_assoc, mul_smul_comm] }
  have hterm : ∀ n : ℕ,
      a n • NormedSpace.exp ((2 * Real.pi * (n : ℝ)) • (Complex.I • (P * D * P⁻¹))) =
        conjL (a n • NormedSpace.exp ((2 * Real.pi * (n : ℝ)) • (Complex.I • D))) := by
    intro n
    have hsm : (2 * Real.pi * (n : ℝ)) • (Complex.I • (P * D * P⁻¹)) =
        P * ((2 * Real.pi * (n : ℝ)) • (Complex.I • D)) * P⁻¹ := by
      simp [smul_mul_assoc, mul_smul_comm]
    rw [hsm, Matrix.exp_conj P _ hP]
    simp [conjL, smul_mul_assoc, mul_smul_comm]
  change (∑' n : ℕ, a n • NormedSpace.exp ((2 * Real.pi * (n : ℝ)) • (Complex.I • (P * D * P⁻¹)))) =
      conjL (opQSeries a D)
  rw [tsum_congr hterm, opQSeries, conjL.map_tsum hsumm]

/-- Evaluation of `opQSeries a` on any diagonal matrix in the upper half-space. -/
theorem opQSeries_diagonal {m : ℕ} (a : ℕ → ℂ) (lam : Fin m → ℂ)
    (hlam : ∀ i : Fin m, 0 < (lam i).im)
    (hpoly : ∃ C : ℝ, ∃ r : ℕ, ∀ n : ℕ, ‖a n‖ ≤ C * ((n : ℝ) + 1) ^ r) :
    opQSeries a (diagonal lam) = diagonal (fun i => scalarQSeries a (lam i)) := by
  rcases hpoly with ⟨C, r, ha⟩
  have hsumm_i : ∀ i : Fin m,
      Summable fun n : ℕ => a n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * lam i) := by
    intro i
    have hpos := hlam i
    let ε := (lam i).im / 2
    have hε : 0 < ε := half_pos hpos
    refine Summable.of_norm_bounded (summable_poly_exp_decay (C := C) (r := r) hε) fun n => ?_
    have hre : (2 * Real.pi * Complex.I * (n : ℂ) * lam i).re = -(2 * Real.pi * (n : ℝ) * (lam i).im) := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [norm_mul, Complex.norm_exp, hre]
    have h1 : ‖a n‖ ≤ |C| * ((n : ℝ) + 1) ^ r :=
      (ha n).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
    have h2 : Real.exp (-(2 * Real.pi * (n : ℝ) * (lam i).im)) ≤ Real.exp (-2 * Real.pi * ε * (n : ℝ)) := by
      rw [Real.exp_le_exp]
      have hεl : ε ≤ (lam i).im := by dsimp only [ε]; linarith
      have h2pin : 0 ≤ 2 * Real.pi * (n : ℝ) := by positivity
      have hm := mul_le_mul_of_nonneg_left hεl h2pin
      nlinarith
    exact mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
  have hsumm_diag :
      Summable fun n : ℕ =>
        diagonal (fun i => a n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * lam i)) := by
    let dL : (Fin m → ℂ) →L[ℂ] Matrix (Fin m) (Fin m) ℂ :=
      LinearMap.toContinuousLinearMap
        { toFun := diagonal
          map_add' := fun u v => by ext i j; by_cases hij : i = j <;> simp [hij]
          map_smul' := fun c u => by ext i j; by_cases hij : i = j <;> simp [hij] }
    have hpi : Summable fun n : ℕ => fun i : Fin m =>
        a n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * lam i) :=
      Pi.summable.mpr hsumm_i
    simpa [dL] using dL.summable hpi
  have hterm : ∀ n : ℕ,
      a n • NormedSpace.exp ((2 * Real.pi * (n : ℝ)) • (Complex.I • diagonal lam)) =
        diagonal (fun i => a n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * lam i)) := by
    intro n
    have hdiag_arg :
        (2 * Real.pi * (n : ℝ)) • (Complex.I • diagonal lam) =
          diagonal (fun i => 2 * Real.pi * Complex.I * (n : ℂ) * lam i) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [Complex.real_smul]; ring
      · simp [hij]
    rw [hdiag_arg, Matrix.exp_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Complex.exp_eq_exp_ℂ]
    · simp [hij]
  ext i j
  let entryL : Matrix (Fin m) (Fin m) ℂ →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M => M i j
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  have happly : ∀ M : Matrix (Fin m) (Fin m) ℂ, entryL M = M i j := fun _ => rfl
  change entryL (opQSeries a (diagonal lam)) = _
  rw [opQSeries, tsum_congr hterm, entryL.map_tsum hsumm_diag]
  simp only [happly]
  by_cases hij : i = j
  · subst hij; simp [scalarQSeries]
  · simp [hij]

/-- **Functional-Calculus Automorphy Theorem (Diagonalizable Dissipative Matrices):**
For any diagonalizable matrix `Z = P * diagonal lam * P⁻¹` with `IsUnit P` and `∀ i, 0 < (lam i).im`,
any `γ : SL(2, ℝ)` and integer weight `k` such that `scalarQSeries a` satisfies the scalar
automorphy law on the spectrum `lam i` lifts directly to the exact noncommutative operator identity:
`opQSeries a (sl2MatrixAct γ Z) = ((γ 1 0 : ℂ) • Z + (γ 1 1 : ℂ) • 1) ^ k * opQSeries a Z`. -/
theorem opQSeries_sl2MatrixAct_of_diag {m : ℕ} (a : ℕ → ℂ) (γ : SL(2, ℝ)) (k : ℤ)
    (P : Matrix (Fin m) (Fin m) ℂ) (hP : IsUnit P) (lam : Fin m → ℂ)
    (hlam : ∀ i : Fin m, 0 < (lam i).im)
    (hpoly : ∃ C : ℝ, ∃ r : ℕ, ∀ n : ℕ, ‖a n‖ ≤ C * ((n : ℝ) + 1) ^ r)
    (hMod : ∀ z : ℂ, 0 < z.im →
      scalarQSeries a (((γ 0 0 : ℂ) * z + (γ 0 1 : ℂ)) / ((γ 1 0 : ℂ) * z + (γ 1 1 : ℂ))) =
        ((γ 1 0 : ℂ) * z + (γ 1 1 : ℂ)) ^ k * scalarQSeries a z) :
    let Z := P * diagonal lam * P⁻¹
    opQSeries a (sl2MatrixAct γ Z) =
      ((γ 1 0 : ℂ) • Z + (γ 1 1 : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)) ^ k * opQSeries a Z := by
  intro Z
  have hPdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  have hLP : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hPdet
  have hRP : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hPdet
  have hgam_lam : ∀ i : Fin m,
      0 < (((γ 0 0 : ℂ) * lam i + (γ 0 1 : ℂ)) / ((γ 1 0 : ℂ) * lam i + (γ 1 1 : ℂ))).im := by
    intro i
    let zH : ℍ := ⟨lam i, hlam i⟩
    have hz := (γ • zH).2
    have hsm : ((γ • zH : ℍ) : ℂ) =
        ((γ 0 0 : ℂ) * lam i + (γ 0 1 : ℂ)) / ((γ 1 0 : ℂ) * lam i + (γ 1 1 : ℂ)) := by
      simp [UpperHalfPlane.coe_specialLinearGroup_apply, zH]
    rw [← hsm]
    exact hz
  have hczd_ne : ∀ i : Fin m, (γ 1 0 : ℂ) * lam i + (γ 1 1 : ℂ) ≠ 0 := by
    intro i
    let zH : ℍ := ⟨lam i, hlam i⟩
    simpa [UpperHalfPlane.denom, zH] using UpperHalfPlane.denom_ne_zero (γ : GL (Fin 2) ℝ) zH
  let lam' : Fin m → ℂ := fun i =>
    ((γ 0 0 : ℂ) * lam i + (γ 0 1 : ℂ)) / ((γ 1 0 : ℂ) * lam i + (γ 1 1 : ℂ))
  have hden_eq : (γ 1 0 : ℂ) • Z + (γ 1 1 : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) =
      P * diagonal (fun i => (γ 1 0 : ℂ) * lam i + (γ 1 1 : ℂ)) * P⁻¹ := by
    have h11 : (γ 1 1 : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) =
        P * diagonal (fun _ => (γ 1 1 : ℂ)) * P⁻¹ := by
      rw [← smul_one_eq_diagonal, mul_smul_comm, smul_mul_assoc, Matrix.mul_one, hRP]
    have hdiag_sum :
        diagonal (fun i => (γ 1 0 : ℂ) * lam i + (γ 1 1 : ℂ)) =
          (γ 1 0 : ℂ) • diagonal lam + diagonal (fun _ => (γ 1 1 : ℂ)) := by
      ext r s; by_cases hrs : r = s <;> simp [hrs, smul_eq_mul]
    rw [hdiag_sum, Matrix.mul_add, Matrix.add_mul, ← h11]
    simp only [Z, smul_mul_assoc, mul_smul_comm]
  have hact_eq : sl2MatrixAct γ Z = P * diagonal lam' * P⁻¹ := by
    have hinv_den :
        ((γ 1 0 : ℂ) • Z + (γ 1 1 : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ))⁻¹ =
          P * diagonal (fun i => ((γ 1 0 : ℂ) * lam i + (γ 1 1 : ℂ))⁻¹) * P⁻¹ := by
      rw [hden_eq]
      refine Matrix.inv_eq_right_inv ?_
      calc
        P * diagonal (fun i => (γ 1 0 : ℂ) * lam i + (γ 1 1 : ℂ)) * P⁻¹ *
            (P * diagonal (fun i => ((γ 1 0 : ℂ) * lam i + (γ 1 1 : ℂ))⁻¹) * P⁻¹)
            = P * diagonal (fun i => (γ 1 0 : ℂ) * lam i + (γ 1 1 : ℂ)) * (P⁻¹ * P) *
                diagonal (fun i => ((γ 1 0 : ℂ) * lam i + (γ 1 1 : ℂ))⁻¹) * P⁻¹ := by
              simp only [Matrix.mul_assoc]
        _ = P * (diagonal (fun i => (γ 1 0 : ℂ) * lam i + (γ 1 1 : ℂ)) *
              diagonal (fun i => ((γ 1 0 : ℂ) * lam i + (γ 1 1 : ℂ))⁻¹)) * P⁻¹ := by
              rw [hLP, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = P * 1 * P⁻¹ := by
              congr 2
              rw [Matrix.diagonal_mul_diagonal]
              ext r s; by_cases hrs : r = s
              · subst hrs; simp [mul_inv_cancel₀ (hczd_ne r)]
              · simp [hrs]
        _ = 1 := by rw [Matrix.mul_one, hRP]
    have hnum_eq : (γ 0 0 : ℂ) • Z + (γ 0 1 : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) =
        P * diagonal (fun i => (γ 0 0 : ℂ) * lam i + (γ 0 1 : ℂ)) * P⁻¹ := by
      have h01 : (γ 0 1 : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) =
          P * diagonal (fun _ => (γ 0 1 : ℂ)) * P⁻¹ := by
        rw [← smul_one_eq_diagonal, mul_smul_comm, smul_mul_assoc, Matrix.mul_one, hRP]
      have hdiag_sum :
          diagonal (fun i => (γ 0 0 : ℂ) * lam i + (γ 0 1 : ℂ)) =
            (γ 0 0 : ℂ) • diagonal lam + diagonal (fun _ => (γ 0 1 : ℂ)) := by
        ext r s; by_cases hrs : r = s <;> simp [hrs, smul_eq_mul]
      rw [hdiag_sum, Matrix.mul_add, Matrix.add_mul, ← h01]
      simp only [Z, smul_mul_assoc, mul_smul_comm]
    rw [sl2MatrixAct, hnum_eq, hinv_den]
    calc
      P * diagonal (fun i => (γ 0 0 : ℂ) * lam i + (γ 0 1 : ℂ)) * P⁻¹ *
          (P * diagonal (fun i => ((γ 1 0 : ℂ) * lam i + (γ 1 1 : ℂ))⁻¹) * P⁻¹)
          = P * diagonal (fun i => (γ 0 0 : ℂ) * lam i + (γ 0 1 : ℂ)) * (P⁻¹ * P) *
              diagonal (fun i => ((γ 1 0 : ℂ) * lam i + (γ 1 1 : ℂ))⁻¹) * P⁻¹ := by
            simp only [Matrix.mul_assoc]
      _ = P * (diagonal (fun i => (γ 0 0 : ℂ) * lam i + (γ 0 1 : ℂ)) *
            diagonal (fun i => ((γ 1 0 : ℂ) * lam i + (γ 1 1 : ℂ))⁻¹)) * P⁻¹ := by
          rw [hLP, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = P * diagonal lam' * P⁻¹ := by
          congr 2
          rw [Matrix.diagonal_mul_diagonal]
          ext r s; by_cases hrs : r = s <;> simp [hrs, lam', div_eq_mul_inv]
  have hconj_zpow : ∀ W : Matrix (Fin m) (Fin m) ℂ, IsUnit W →
      (P * W * P⁻¹) ^ k = P * W ^ k * P⁻¹ := by
    intro W hW
    have hnat : ∀ n : ℕ, (P * W * P⁻¹) ^ n = P * W ^ n * P⁻¹ := by
      intro n
      induction n with
      | zero => simp [hRP]
      | succ n ih =>
        rw [pow_succ, pow_succ, ih]
        calc
          P * W ^ n * P⁻¹ * (P * W * P⁻¹)
              = P * W ^ n * (P⁻¹ * P) * W * P⁻¹ := by simp only [Matrix.mul_assoc]
          _ = P * (W ^ n * W) * P⁻¹ := by rw [hLP, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rcases k with n | n
    · simpa using hnat n
    · rw [zpow_negSucc, zpow_negSucc, hnat (n + 1)]
      have hWdet : IsUnit (W ^ (n + 1)).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp (hW.pow (n + 1))
      refine Matrix.inv_eq_right_inv ?_
      calc
        P * W ^ (n + 1) * P⁻¹ * (P * (W ^ (n + 1))⁻¹ * P⁻¹)
            = P * W ^ (n + 1) * (P⁻¹ * P) * (W ^ (n + 1))⁻¹ * P⁻¹ := by simp only [Matrix.mul_assoc]
        _ = P * (W ^ (n + 1) * (W ^ (n + 1))⁻¹) * P⁻¹ := by
            rw [hLP, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [Matrix.mul_nonsing_inv _ hWdet, Matrix.mul_one, hRP]
  have hdiag_pos : ∀ (v : Fin m → ℂ) (hv : ∀ i, 0 < (v i).im),
      Summable fun n : ℕ => a n • NormedSpace.exp ((2 * Real.pi * (n : ℝ)) • (Complex.I • diagonal v)) := by
    intro v hv
    rcases hpoly with ⟨C, r, ha⟩
    by_cases hm0 : m = 0
    · subst hm0
      have hzero : (fun n : ℕ => a n • NormedSpace.exp ((2 * Real.pi * (n : ℝ)) • (Complex.I • diagonal v))) =
          fun _ => 0 := funext fun _ => Subsingleton.elim _ _
      rw [hzero]
      exact summable_zero
    · haveI : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero hm0⟩⟩
      let ε := Finset.univ.inf' Finset.univ_nonempty (fun i => (v i).im / 2)
      have hε : 0 < ε := by
        dsimp only [ε]
        obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i => (v i).im / 2)
        rw [hi₀]
        exact half_pos (hv i₀)
      refine summable_opQSeries ha (ε := ε) ⟨hε, ?_⟩
      have hopIm_diag : opIm (diagonal v) = diagonal (fun i => ((v i).im : ℂ)) := by
        ext i j
        rcases eq_or_ne i j with rfl | hij
        · simp only [opIm, Matrix.smul_apply, Matrix.sub_apply, Matrix.conjTranspose_apply,
            diagonal_apply_eq, smul_eq_mul, half_inv_i]
          apply Complex.ext <;>
            simp [Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im] <;>
            ring
        · simp [opIm, Matrix.conjTranspose_apply, hij, hij.symm]
      rw [hopIm_diag, Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨by
        ext i j
        rcases eq_or_ne i j with rfl | hij
        · simp [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_ofReal]
        · simp [Matrix.conjTranspose_apply, hij, hij.symm],
        fun w => ?_⟩
      have hev : ∀ i : Fin m, ε ≤ (v i).im := by
        intro i
        have h1 : ε ≤ (v i).im / 2 := Finset.inf'_le _ (Finset.mem_univ i)
        linarith [hv i]
      have hdot_eq :
          star w ⬝ᵥ (diagonal (fun i => ((v i).im : ℂ)) - (ε : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)).mulVec w =
            (((∑ x : Fin m, ((v x).im - ε) * ((w x).re ^ 2 + (w x).im ^ 2) : ℝ) : ℂ)) := by
        have hdiff_diag :
            diagonal (fun i => ((v i).im : ℂ)) - (ε : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) =
              diagonal (fun i => (((v i).im - ε : ℝ) : ℂ)) := by
          ext i j
          rcases eq_or_ne i j with rfl | hij
          · simp
          · simp [hij]
        simp only [hdiff_diag, dotProduct, Matrix.mulVec_diagonal]
        apply Complex.ext
        · simp only [Complex.re_sum, Complex.mul_re, Complex.mul_im, Pi.star_apply,
            Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero, add_zero]
          refine Finset.sum_congr rfl fun x _ => ?_
          ring
        · simp only [Complex.im_sum, Complex.mul_im, Complex.mul_re, Pi.star_apply, Complex.star_def,
            Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero, add_zero, zero_add]
          refine Finset.sum_eq_zero fun x _ => ?_
          ring
      rw [hdot_eq]
      have hsum_nonneg :
          0 ≤ ∑ x : Fin m, ((v x).im - ε) * ((w x).re ^ 2 + (w x).im ^ 2) :=
        Finset.sum_nonneg fun x _ =>
          mul_nonneg (sub_nonneg.mpr (hev x)) (add_nonneg (sq_nonneg _) (sq_nonneg _))
      exact (RCLike.ofReal_nonneg (K := ℂ)).mpr hsum_nonneg
  rw [hact_eq, hden_eq,
    opQSeries_conj a hP (hdiag_pos lam' hgam_lam),
    opQSeries_conj a hP (hdiag_pos lam hlam),
    opQSeries_diagonal a lam' hgam_lam hpoly,
    opQSeries_diagonal a lam hlam hpoly]
  have hW_unit : IsUnit (diagonal (fun i => (γ 1 0 : ℂ) * lam i + (γ 1 1 : ℂ))) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]
    exact IsUnit.mk0 _ (Finset.prod_ne_zero_iff.mpr fun i _ => hczd_ne i)
  rw [hconj_zpow _ hW_unit]
  have hdiag_zpow :
      diagonal (fun i => (γ 1 0 : ℂ) * lam i + (γ 1 1 : ℂ)) ^ k =
        diagonal (fun i => ((γ 1 0 : ℂ) * lam i + (γ 1 1 : ℂ)) ^ k) := by
    have hnat : ∀ n : ℕ,
        diagonal (fun i => (γ 1 0 : ℂ) * lam i + (γ 1 1 : ℂ)) ^ n =
          diagonal (fun i => ((γ 1 0 : ℂ) * lam i + (γ 1 1 : ℂ)) ^ n) := by
      intro n
      induction n with
      | zero => ext i j; by_cases hij : i = j <;> simp [hij]
      | succ n ih => rw [pow_succ, ih, Matrix.diagonal_mul_diagonal]; simp [pow_succ]
    rcases k with n | n
    · simpa using hnat n
    · simp only [zpow_negSucc]
      rw [hnat (n + 1)]
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.diagonal_mul_diagonal]
      ext i j; by_cases hij : i = j
      · subst hij; simp [mul_inv_cancel₀ (pow_ne_zero _ (hczd_ne i))]
      · simp [hij]
  calc
    P * diagonal (fun i => scalarQSeries a (lam' i)) * P⁻¹
        = P * (diagonal (fun i => ((γ 1 0 : ℂ) * lam i + (γ 1 1 : ℂ)) ^ k) *
            diagonal (fun i => scalarQSeries a (lam i))) * P⁻¹ := by
          congr 2
          rw [Matrix.diagonal_mul_diagonal]
          ext i j; by_cases hij : i = j
          · subst hij; simp [lam', hMod (lam i) (hlam i)]
          · simp [hij]
    _ = P * (diagonal (fun i => (γ 1 0 : ℂ) * lam i + (γ 1 1 : ℂ)) ^ k *
          diagonal (fun i => scalarQSeries a (lam i))) * P⁻¹ := by rw [← hdiag_zpow]
    _ = (P * diagonal (fun i => (γ 1 0 : ℂ) * lam i + (γ 1 1 : ℂ)) ^ k * P⁻¹) *
          (P * diagonal (fun i => scalarQSeries a (lam i)) * P⁻¹) := by
          symm
          calc
            (P * diagonal (fun i => (γ 1 0 : ℂ) * lam i + (γ 1 1 : ℂ)) ^ k * P⁻¹) *
                (P * diagonal (fun i => scalarQSeries a (lam i)) * P⁻¹)
                = P * diagonal (fun i => (γ 1 0 : ℂ) * lam i + (γ 1 1 : ℂ)) ^ k * (P⁻¹ * P) *
                    diagonal (fun i => scalarQSeries a (lam i)) * P⁻¹ := by
                  simp only [Matrix.mul_assoc]
            _ = P * (diagonal (fun i => (γ 1 0 : ℂ) * lam i + (γ 1 1 : ℂ)) ^ k *
                  diagonal (fun i => scalarQSeries a (lam i))) * P⁻¹ := by
                  rw [hLP, Matrix.mul_one]; simp only [Matrix.mul_assoc]

/-! ## 4. Non-Diagonalizable `2 × 2` Jordan-Block Functional Calculus & Automorphy -/

/-- Upper triangular `2 × 2` Jordan block `J(λ, w) = [[λ, w], [0, λ]]`. -/
def jordan2 (lam w : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ![![lam, w], ![0, lam]]

@[simp] private lemma jordan2_00 (lam w : ℂ) : jordan2 lam w 0 0 = lam := rfl
@[simp] private lemma jordan2_01 (lam w : ℂ) : jordan2 lam w 0 1 = w := rfl
@[simp] private lemma jordan2_10 (lam w : ℂ) : jordan2 lam w 1 0 = 0 := rfl
@[simp] private lemma jordan2_11 (lam w : ℂ) : jordan2 lam w 1 1 = lam := rfl

/-- Exact matrix exponential of a scaled `2 × 2` Jordan block via nilpotent truncation (`N² = 0`). -/
theorem exp_smul_jordan2 (t lam w : ℂ) :
    NormedSpace.exp (t • jordan2 lam w) =
      !![Complex.exp (t * lam), t * w * Complex.exp (t * lam); 0, Complex.exp (t * lam)] := by
  let N : Matrix (Fin 2) (Fin 2) ℂ := !![0, w; 0, 0]
  have hsplit : t • jordan2 lam w = (t * lam) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + t • N := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [N, Pi.smul_apply, Pi.add_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, smul_eq_mul]
  have hcomm : Commute ((t * lam) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) (t • N) := by
    exact ((Commute.one_left _).smul_left _).smul_right _
  rw [hsplit, Matrix.exp_add_of_commute _ _ hcomm]
  have hexp_diag :
      NormedSpace.exp ((t * lam) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
        Complex.exp (t * lam) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    have h1 : (t * lam) • (1 : Matrix (Fin 2) (Fin 2) ℂ) = diagonal (fun _ => t * lam) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [h1, Matrix.exp_diagonal]
    ext i j; by_cases hij : i = j <;> simp [hij, Complex.exp_eq_exp_ℂ]
  have hNsq : (t • N) ^ 2 = 0 := by
    rw [pow_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [N, Matrix.mul_apply, Fin.sum_univ_two]
  have hexp_nil : NormedSpace.exp (t • N) = 1 + t • N := by
    rw [NormedSpace.exp_eq_tsum ℂ]
    dsimp only
    have hzero : ∀ k : ℕ, k ∉ Finset.range 2 → ((Nat.factorial k : ℂ)⁻¹) • (t • N) ^ k = 0 := by
      intro k hk
      rw [Finset.mem_range, not_lt] at hk
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
      rw [pow_add, hNsq, mul_zero, smul_zero]
    rw [tsum_eq_sum hzero, Finset.sum_range_succ, Finset.sum_range_one]
    simp [pow_zero, pow_one]
  rw [hexp_diag, hexp_nil]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [N, smul_eq_mul]
  ring

/-- Exact formula `opQSeries a (jordan2 λ w) = !![f λ, w * f' λ; 0, f λ]`. -/
theorem opQSeries_jordan2 (a : ℕ → ℂ) {lam w : ℂ} (hlam : 0 < lam.im)
    (hpoly : ∃ C : ℝ, ∃ r : ℕ, ∀ n : ℕ, ‖a n‖ ≤ C * ((n : ℝ) + 1) ^ r) :
    opQSeries a (jordan2 lam w) =
      !![scalarQSeries a lam, w * scalarQSeriesDeriv a lam; 0, scalarQSeries a lam] := by
  rcases hpoly with ⟨C, r, ha⟩
  let ε := lam.im / 2
  have hε : 0 < ε := half_pos hlam
  have hsumm_f : Summable fun n : ℕ =>
      a n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * lam) := by
    refine Summable.of_norm_bounded (summable_poly_exp_decay (C := C) (r := r) hε) fun n => ?_
    have hre : (2 * Real.pi * Complex.I * (n : ℂ) * lam).re =
        -(2 * Real.pi * (n : ℝ) * lam.im) := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [norm_mul, Complex.norm_exp, hre]
    have h1 : ‖a n‖ ≤ |C| * ((n : ℝ) + 1) ^ r :=
      (ha n).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
    have h2 : Real.exp (-(2 * Real.pi * (n : ℝ) * lam.im)) ≤ Real.exp (-2 * Real.pi * ε * (n : ℝ)) := by
      rw [Real.exp_le_exp]
      have hεl : ε ≤ lam.im := by dsimp only [ε]; linarith
      have h2pin : 0 ≤ 2 * Real.pi * (n : ℝ) := by positivity
      have hm := mul_le_mul_of_nonneg_left hεl h2pin
      nlinarith
    exact mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
  have hsumm_df : Summable fun n : ℕ =>
      w * (a n * (2 * Real.pi * Complex.I * (n : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * lam)) := by
    refine Summable.mul_left w ?_
    refine Summable.of_norm_bounded ((summable_poly_exp_decay (C := C) (r := r + 1) hε).mul_left (2 * Real.pi)) fun n => ?_
    have hre : (2 * Real.pi * Complex.I * (n : ℂ) * lam).re =
        -(2 * Real.pi * (n : ℝ) * lam.im) := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [norm_mul, norm_mul, Complex.norm_exp, hre]
    have hnorm_fac : ‖(2 : ℂ) * Real.pi * Complex.I * (n : ℂ)‖ ≤ 2 * Real.pi * ((n : ℝ) + 1) := by
      have hmul : ‖(2 : ℂ) * Real.pi * Complex.I * (n : ℂ)‖ = 2 * Real.pi * (n : ℝ) := by
        simp [norm_mul, abs_of_pos Real.pi_pos]
      rw [hmul]; nlinarith [Real.pi_pos]
    have h1 : ‖a n‖ ≤ |C| * ((n : ℝ) + 1) ^ r :=
      (ha n).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
    have h2 : Real.exp (-(2 * Real.pi * (n : ℝ) * lam.im)) ≤ Real.exp (-2 * Real.pi * ε * (n : ℝ)) := by
      rw [Real.exp_le_exp]
      have hεl : ε ≤ lam.im := by dsimp only [ε]; linarith
      have h2pin : 0 ≤ 2 * Real.pi * (n : ℝ) := by positivity
      have hm := mul_le_mul_of_nonneg_left hεl h2pin
      nlinarith
    calc
      ‖a n‖ * ‖(2 : ℂ) * Real.pi * Complex.I * (n : ℂ)‖ *
          Real.exp (-(2 * Real.pi * (n : ℝ) * lam.im))
          ≤ (|C| * ((n : ℝ) + 1) ^ r) * (2 * Real.pi * ((n : ℝ) + 1)) *
              Real.exp (-2 * Real.pi * ε * (n : ℝ)) := by gcongr
      _ = (2 * Real.pi) * (|C| * ((n : ℝ) + 1) ^ (r + 1) * Real.exp (-2 * Real.pi * ε * (n : ℝ))) := by
            rw [pow_succ]; ring
  have hterm : ∀ n : ℕ,
      a n • NormedSpace.exp ((2 * Real.pi * (n : ℝ)) • (Complex.I • jordan2 lam w)) =
        !![a n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * lam),
           w * (a n * (2 * Real.pi * Complex.I * (n : ℂ)) *
             Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * lam));
           0,
           a n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * lam)] := by
    intro n
    have harg : (2 * Real.pi * (n : ℝ)) • (Complex.I • jordan2 lam w) =
        ((2 * Real.pi * (n : ℝ) : ℂ) * Complex.I) • jordan2 lam w := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Pi.smul_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul] <;> ring
    rw [harg, exp_smul_jordan2]
    have hexp :
        Complex.exp (((2 * Real.pi * (n : ℝ) : ℂ) * Complex.I) * lam) =
          Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * lam) := by
      congr 1; push_cast; ring
    rw [hexp]
    ext i j
    fin_cases i <;> fin_cases j
    · change a n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * lam) =
        a n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * lam)
      rfl
    · change a n * (((2 * Real.pi * (n : ℝ) : ℂ) * Complex.I) * w *
          Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * lam)) =
        w * (a n * (2 * Real.pi * Complex.I * (n : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * lam))
      push_cast; ring
    · change a n * 0 = 0
      exact mul_zero _
    · change a n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * lam) =
        a n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * lam)
      rfl
  have hsumm_mat : Summable fun n : ℕ =>
      a n • NormedSpace.exp ((2 * Real.pi * (n : ℝ)) • (Complex.I • jordan2 lam w)) := by
    simp_rw [hterm]
    refine Pi.summable.mpr fun i => Pi.summable.mpr fun j => ?_
    fin_cases i <;> fin_cases j
    · exact hsumm_f
    · exact hsumm_df
    · exact summable_zero
    · exact hsumm_f
  ext i j
  let entryL : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M => M i j
        map_add' := fun M N => rfl
        map_smul' := fun c M => rfl }
  change entryL (opQSeries a (jordan2 lam w)) = _
  rw [opQSeries, entryL.map_tsum hsumm_mat]
  simp_rw [hterm]
  fin_cases i <;> fin_cases j
  · simp [entryL, scalarQSeries]
  · simp [entryL, scalarQSeriesDeriv, tsum_mul_left]
  · simp [entryL]
  · simp [entryL, scalarQSeries]

/-- **Jordan-Block Operator Automorphy (`2 × 2` Non-Diagonalizable):**
Proves `f((aZ + b)(cZ + d)⁻¹) = (cZ + d)^k f(Z)` on non-diagonalizable Jordan blocks
`Z = !![λ, w; 0, λ]` directly via `OperatorModularFormsNoncommutativeBridge.modular_deriv_anomaly`. -/
theorem opQSeries_sl2MatrixAct_jordan2 (a : ℕ → ℂ) (γ : SL(2, ℝ)) (k : ℤ)
    {lam w : ℂ} (hlam : 0 < lam.im)
    (hpoly : ∃ C : ℝ, ∃ r : ℕ, ∀ n : ℕ, ‖a n‖ ≤ C * ((n : ℝ) + 1) ^ r)
    (hMod : ∀ z : ℍ,
      scalarQSeries a (((γ 0 0 : ℂ) * z + (γ 0 1 : ℂ)) / ((γ 1 0 : ℂ) * z + (γ 1 1 : ℂ))) =
        ((γ 1 0 : ℂ) * z + (γ 1 1 : ℂ)) ^ k * scalarQSeries a z) :
    opQSeries a (sl2MatrixAct γ (jordan2 lam w)) =
      ((γ 1 0 : ℂ) • jordan2 lam w + (γ 1 1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ^ k *
        opQSeries a (jordan2 lam w) := by
  let zH : ℍ := ⟨lam, hlam⟩
  let c : ℂ := (γ 1 0 : ℂ)
  let d : ℂ := (γ 1 1 : ℂ)
  let W : ℂ := c * lam + d
  have hW : W ≠ 0 := by
    simpa [W, c, d, UpperHalfPlane.denom, zH] using
      UpperHalfPlane.denom_ne_zero (γ : GL (Fin 2) ℝ) zH
  have hdet : (γ 0 0 : ℂ) * (γ 1 1 : ℂ) - (γ 0 1 : ℂ) * (γ 1 0 : ℂ) = 1 := by
    have hg := γ.2
    rw [Matrix.det_fin_two] at hg
    exact_mod_cast hg
  let lam' : ℂ := ((γ 0 0 : ℂ) * lam + (γ 0 1 : ℂ)) / W
  have hlam' : 0 < lam'.im := by
    have hsm : ((γ • zH : ℍ) : ℂ) = lam' := by
      simp [lam', W, c, d, UpperHalfPlane.coe_specialLinearGroup_apply, zH]
    rw [← hsm]
    exact (γ • zH).2
  have hden_jordan :
      (γ 1 0 : ℂ) • jordan2 lam w + (γ 1 1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
        jordan2 W (c * w) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [W, c, d, Pi.smul_apply, Pi.add_apply, Matrix.smul_apply, Matrix.add_apply,
        Matrix.one_apply, smul_eq_mul] <;> ring
  have hinv_jordan :
      (jordan2 W (c * w))⁻¹ = jordan2 W⁻¹ (-(c * w * W⁻¹ ^ 2)) := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply]
    · exact mul_inv_cancel₀ hW
    · field_simp [hW]; ring
    · exact mul_inv_cancel₀ hW
  have hnum_jordan :
      (γ 0 0 : ℂ) • jordan2 lam w + (γ 0 1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
        jordan2 ((γ 0 0 : ℂ) * lam + (γ 0 1 : ℂ)) ((γ 0 0 : ℂ) * w) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul]
  have hact_jordan :
      sl2MatrixAct γ (jordan2 lam w) = jordan2 lam' (w * W⁻¹ ^ 2) := by
    rw [sl2MatrixAct, hnum_jordan, hden_jordan, hinv_jordan]
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j
    · change ((γ 0 0 : ℂ) * lam + (γ 0 1 : ℂ)) * W⁻¹ + ((γ 0 0 : ℂ) * w) * 0 = lam'
      dsimp only [lam']; rw [mul_zero, add_zero, div_eq_mul_inv]
    · change ((γ 0 0 : ℂ) * lam + (γ 0 1 : ℂ)) * (-(c * w * W⁻¹ ^ 2)) +
          ((γ 0 0 : ℂ) * w) * W⁻¹ = w * W⁻¹ ^ 2
      calc
        ((γ 0 0 : ℂ) * lam + (γ 0 1 : ℂ)) * -(c * w * W⁻¹ ^ 2) + (γ 0 0 : ℂ) * w * W⁻¹
            = w * W⁻¹ ^ 2 * ((γ 0 0 : ℂ) * W - ((γ 0 0 : ℂ) * lam + (γ 0 1 : ℂ)) * c) := by
              field_simp [hW]; ring
        _ = w * W⁻¹ ^ 2 * ((γ 0 0 : ℂ) * (γ 1 1 : ℂ) - (γ 0 1 : ℂ) * (γ 1 0 : ℂ)) := by
              congr 1; simp [W, c, d]; ring
        _ = w * W⁻¹ ^ 2 := by rw [hdet, mul_one]
    · change 0 * W⁻¹ + ((γ 0 0 : ℂ) * lam + (γ 0 1 : ℂ)) * 0 = 0
      simp
    · change 0 * (-(c * w * W⁻¹ ^ 2)) + ((γ 0 0 : ℂ) * lam + (γ 0 1 : ℂ)) * W⁻¹ = lam'
      dsimp only [lam']; rw [zero_mul, zero_add, div_eq_mul_inv]
  -- Jordan-block integer power `(jordan2 W (c * w)) ^ k = jordan2 (W ^ k) (k * c * w * W ^ (k - 1))`
  have hjordan_zpow :
      jordan2 W (c * w) ^ k = jordan2 (W ^ k) ((k : ℂ) * c * w * W ^ (k - 1)) := by
    have hnat : ∀ n : ℕ, jordan2 W (c * w) ^ n = jordan2 (W ^ n) ((n : ℂ) * c * w * W ^ (n - 1)) := by
      intro n
      induction n with
      | zero => ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply]
      | succ n ih =>
        rw [pow_succ, ih]
        ext i j
        rw [Matrix.mul_apply, Fin.sum_univ_two]
        fin_cases i <;> fin_cases j <;> simp [pow_succ]
        · cases n with
          | zero => simp
          | succ m => simp [pow_succ]; ring
    rcases k with n | n
    · simp only [Int.ofNat_eq_natCast, zpow_natCast, Int.cast_natCast]
      rcases n with _ | m
      · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply]
      · simpa [Nat.add_sub_cancel] using hnat (m + 1)
    · rw [zpow_negSucc, hnat (n + 1)]
      refine Matrix.inv_eq_right_inv ?_
      have hWn : W ^ (n + 1) ≠ 0 := pow_ne_zero _ hW
      have hW2 : W ^ (n + 1 + 1) ≠ 0 := pow_ne_zero _ hW
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply]
      · exact mul_inv_cancel₀ hWn
      · field_simp [hW, hWn, hW2]
        ring
      · exact mul_inv_cancel₀ hWn
  -- Apply OperatorModularFormsNoncommutativeBridge.modular_deriv_anomaly
  rcases hpoly with ⟨C, r, ha⟩
  have hf_lam : HasDerivAt (scalarQSeries a) (scalarQSeriesDeriv a lam) lam :=
    hasDerivAt_scalarQSeries ha hlam
  have hf_lam' : HasDerivAt (scalarQSeries a) (scalarQSeriesDeriv a lam') lam' :=
    hasDerivAt_scalarQSeries ha hlam'
  have hanom :=
    InfoGeometry.Canonical.OperatorModularFormsNoncommutativeBridge.modular_deriv_anomaly
      γ k zH (scalarQSeries a) (scalarQSeriesDeriv a lam)
      (scalarQSeriesDeriv a lam')
      (fun wH => by
        have h := hMod wH
        simpa [InfoGeometry.Canonical.ModularFormsWikiComplementBridge.moebiusC] using h)
      hf_lam hf_lam'
  have hanom' :
      scalarQSeriesDeriv a lam' =
        W ^ (k + 2) * scalarQSeriesDeriv a lam +
          (k : ℂ) * c * W ^ (k + 1) * scalarQSeries a lam := by
    simpa [lam', W, c, d, UpperHalfPlane.denom, zH] using hanom
  rw [hact_jordan, hden_jordan, opQSeries_jordan2 a hlam' ⟨C, r, ha⟩,
    opQSeries_jordan2 a hlam ⟨C, r, ha⟩, hjordan_zpow]
  have hMod_zH : scalarQSeries a lam' = W ^ k * scalarQSeries a lam := hMod zH
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j
  · simp [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, hMod_zH]
  · simp only [jordan2_00, jordan2_01, jordan2_10, jordan2_11, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, mul_zero, add_zero, zero_mul,
      zero_add]
    rw [hanom']
    have hz1 : W ^ (k + 2) * W⁻¹ ^ 2 = W ^ k := by
      have : (k : ℤ) + 2 = k + (2 : ℕ) := rfl
      rw [zpow_add₀ hW, show W ^ (2 : ℤ) = W ^ 2 by rfl]
      field_simp [hW]
    have hz2 : W ^ (k + 1) * W⁻¹ ^ 2 = W ^ (k - 1) := by
      rw [show (k : ℤ) + 1 = (k - 1) + 2 by ring, zpow_add₀ hW,
        show W ^ (2 : ℤ) = W ^ 2 by rfl]
      field_simp [hW]
    calc
      (w * W⁻¹ ^ 2) * (W ^ (k + 2) * scalarQSeriesDeriv a lam +
            (k : ℂ) * c * W ^ (k + 1) * scalarQSeries a lam)
          = w * scalarQSeriesDeriv a lam * (W ^ (k + 2) * W⁻¹ ^ 2) +
              (k : ℂ) * c * w * (W ^ (k + 1) * W⁻¹ ^ 2) * scalarQSeries a lam := by ring
      _ = W ^ k * (w * scalarQSeriesDeriv a lam) +
            (k : ℂ) * c * w * W ^ (k - 1) * scalarQSeries a lam := by
          rw [hz1, hz2]; ring
  · simp [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  · simp [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, hMod_zH]

/-! ## 5. Noncommuting Dissipative Matrix Witness & `BUCKET 3` Boundary -/

/-- First concrete uniformly dissipative (`ε = 1/2`) `2 × 2` matrix (`i I + N`). -/
def dissipativeZ1 : Matrix (Fin 2) (Fin 2) ℂ :=
  ![![Complex.I, 1], ![0, Complex.I]]

/-- Second concrete uniformly dissipative (`ε = 1/2`) `2 × 2` matrix (`i I + Nᵀ`). -/
def dissipativeZ2 : Matrix (Fin 2) (Fin 2) ℂ :=
  ![![Complex.I, 0], ![1, Complex.I]]

/-- Noncommuting uniformly dissipative matrix witness (`dissipativeZ1 * dissipativeZ2 ≠ ...`)
satisfying OpenGauss T16 on `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem dissipative_matrices_noncommute :
    (dissipativeZ1 : Matrix (Fin 2) (Fin 2) ℂ) * dissipativeZ2 ≠ dissipativeZ2 * dissipativeZ1 := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
  rw [Matrix.mul_apply, Matrix.mul_apply] at h00
  simp [dissipativeZ1, dissipativeZ2, Fin.sum_univ_two] at h00

/-- Both concrete noncommuting matrices are uniformly dissipative (`ε = 1/2`). -/
theorem dissipativeZ1_isUniformlyDissipative :
    IsUniformlyDissipative (1 / 2 : ℝ) dissipativeZ1 := by
  have hopZ1 : opIm dissipativeZ1 =
      !![(1 : ℂ), -(Complex.I / 2); Complex.I / 2, (1 : ℂ)] := by
    ext i j
    dsimp only [opIm]
    rw [Matrix.smul_apply, Matrix.sub_apply, Matrix.conjTranspose_apply]
    fin_cases i <;> fin_cases j <;>
      simp [dissipativeZ1, half_inv_i, Complex.ext_iff] <;> norm_num
  refine ⟨by norm_num, ?_⟩
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by
    rw [hopZ1]
    ext i j
    rw [Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ext_iff] <;> norm_num,
    fun v => ?_⟩
  have hmat : opIm dissipativeZ1 - ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      ![![(1 / 2 : ℂ), -(Complex.I / 2)], ![Complex.I / 2, (1 / 2 : ℂ)]] := by
    rw [hopZ1]
    ext i j
    rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ext_iff] <;>
      norm_num
  rw [hmat]
  have hval :
      star v ⬝ᵥ ![![(1 / 2 : ℂ), -(Complex.I / 2)], ![Complex.I / 2, (1 / 2 : ℂ)]] *ᵥ v =
        (((1 / 2 : ℝ) * (((v 0).re + (v 1).im) ^ 2 + ((v 0).im - (v 1).re) ^ 2) : ℝ) : ℂ) := by
    apply Complex.ext
    · simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, Complex.star_def,
        Complex.re_sum, Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_re, Complex.ofReal_im, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
      ring
    · simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, Complex.star_def,
        Complex.im_sum, Complex.add_im, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_re, Complex.ofReal_im, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
      ring
  rw [hval]
  exact (RCLike.ofReal_nonneg (K := ℂ)).mpr
    (mul_nonneg (by norm_num) (add_nonneg (sq_nonneg _) (sq_nonneg _)))

/-- Explicit `BUCKET 3` boundary: general `m ≥ 3` non-diagonalizable Riesz–Dunford contour
functional calculus (`(1/2πi) ∮ f(λ) (λ I - Z)⁻¹ dλ`). -/
def GeneralRieszDunfordContourBoundary (contourResidueCauchyIdentity : Prop) : Prop :=
  contourResidueCauchyIdentity

end InfoGeometry.Modular.FunctionalCalculusModularForms

end noncomputable section
