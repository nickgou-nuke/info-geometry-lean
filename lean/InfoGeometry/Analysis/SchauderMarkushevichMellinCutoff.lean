/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Schauder vs. Markushevich Regularity Bounds and Mellin Cutoff Pole Exclusion

Formalization of the two self-contained functional-analytic and complex-analytic pillars
highlighted in John Baez's November 22, 2026 *Azimuth* exposition *"Masullo on the
Riemann Hypothesis"*:

1. **`SchauderRegularityBound`**:
   For any Schauder-type system `(e, f)` with partial-sum operators `P n` (`P 0 x = f 0 x • e 0`,
   `(P (n + 1) - P n) x = f (n + 1) x • e (n + 1)`), uniform boundedness `‖P n‖ ≤ M` and
   regularity `δ ≤ ‖e n‖` (`0 < δ`) imply uniform boundedness of the coordinate functionals:
   `‖f n‖ ≤ 2 * M / δ`.
2. **`MarkushevichCounterexample`**:
   Explicit 2×2 block-sheared biorthogonal system in `ℓ²(ℕ, ℝ)` (`lp (fun _ : ℕ => ℝ) 2`) that
   is biorthogonal, total, dense-spanning (hence a **Markushevich basis**), and regular
   (`1 ≤ ‖markushevichVec n‖`), yet has unbounded coordinate functionals
   (`(k + 1 : ℝ) ≤ ‖markushevichCoord (2 * k + 1)‖`) and therefore admits **no** uniformly
   bounded sequence of rank-one-difference partial-sum projections (refuting the p. 444
   Schauder-to-Markushevich regularity conflation).
3. **`MellinCutoffAndPoleExclusion`**:
   Exact finite-cutoff Mellin integral `∫ t in 0..T, exp (-z * t) = (1 - exp (-z * T)) / z`,
   `atTop` convergence to `1 / z` for `0 < z.re`, and Montel/holomorphic-limit pole exclusion:
   a locally bounded function cannot retain a nonzero simple-pole residue `c / (s - ρ)`.
-/

namespace InfoGeometry.Analysis.SchauderMarkushevichMellinCutoff

section SchauderRegularityBound

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

private lemma norm_coord_mul_le_of_rankOne {f : E →L[𝕜] 𝕜} {e : E} {T : E →L[𝕜] E}
    (hT : ∀ x, T x = f x • e) :
    ‖f‖ * ‖e‖ ≤ ‖T‖ := by
  by_cases he : ‖e‖ = 0
  · simp [he, norm_nonneg]
  · have he_pos : 0 < ‖e‖ := lt_of_le_of_ne (norm_nonneg e) (Ne.symm he)
    have hf_le : ‖f‖ ≤ ‖T‖ / ‖e‖ := by
      apply ContinuousLinearMap.opNorm_le_bound f (div_nonneg (norm_nonneg T) (le_of_lt he_pos))
      intro x
      have h1 : ‖f x‖ * ‖e‖ = ‖T x‖ := by
        rw [hT x, norm_smul]
      have h2 : ‖T x‖ ≤ ‖T‖ * ‖x‖ := T.le_opNorm x
      have h3 : ‖f x‖ * ‖e‖ ≤ ‖T‖ * ‖x‖ := h1 ▸ h2
      calc
        ‖f x‖ = (‖f x‖ * ‖e‖) / ‖e‖ := by field_simp [he]
        _ ≤ (‖T‖ * ‖x‖) / ‖e‖ := div_le_div_of_nonneg_right h3 (le_of_lt he_pos)
        _ = (‖T‖ / ‖e‖) * ‖x‖ := by ring
    calc
      ‖f‖ * ‖e‖ ≤ (‖T‖ / ‖e‖) * ‖e‖ := mul_le_mul_of_nonneg_right hf_le (le_of_lt he_pos)
      _ = ‖T‖ := div_mul_cancel₀ _ he

theorem norm_coord_zero_mul_le (e : ℕ → E) (f : ℕ → (E →L[𝕜] 𝕜)) (P : ℕ → (E →L[𝕜] E))
    (hP0 : ∀ x, P 0 x = f 0 x • e 0) :
    ‖f 0‖ * ‖e 0‖ ≤ ‖P 0‖ :=
  norm_coord_mul_le_of_rankOne hP0

theorem norm_coord_succ_mul_le (e : ℕ → E) (f : ℕ → (E →L[𝕜] 𝕜)) (P : ℕ → (E →L[𝕜] E))
    (hdiff : ∀ n x, (P (n + 1) - P n) x = f (n + 1) x • e (n + 1)) (n : ℕ) :
    ‖f (n + 1)‖ * ‖e (n + 1)‖ ≤ ‖P (n + 1) - P n‖ :=
  norm_coord_mul_le_of_rankOne (hdiff n)

/-- **Schauder Regularity Bound**: uniform boundedness of partial-sum projections `‖P n‖ ≤ M`
together with vector regularity `δ ≤ ‖e n‖` (`0 < δ`) implies uniform boundedness of the
biorthogonal coordinate functionals `‖f n‖ ≤ 2 * M / δ`. -/
theorem schauder_regular_biorthogonal_bound (e : ℕ → E) (f : ℕ → (E →L[𝕜] 𝕜))
    (P : ℕ → (E →L[𝕜] E))
    (hP0 : ∀ x, P 0 x = f 0 x • e 0)
    (hdiff : ∀ n x, (P (n + 1) - P n) x = f (n + 1) x • e (n + 1))
    {M δ : ℝ} (hM0 : 0 ≤ M) (hPM : ∀ n, ‖P n‖ ≤ M) (hδ : 0 < δ) (he : ∀ n, δ ≤ ‖e n‖) :
    ∀ n, ‖f n‖ ≤ 2 * M / δ := by
  intro n
  cases n with
  | zero =>
    have hmul : ‖f 0‖ * δ ≤ M := by
      calc
        ‖f 0‖ * δ ≤ ‖f 0‖ * ‖e 0‖ := mul_le_mul_of_nonneg_left (he 0) (norm_nonneg _)
        _ ≤ ‖P 0‖ := norm_coord_zero_mul_le e f P hP0
        _ ≤ M := hPM 0
    have h1 : ‖f 0‖ ≤ M / δ := (le_div_iff₀ hδ).mpr hmul
    have h2 : M / δ ≤ 2 * M / δ := div_le_div_of_nonneg_right (by linarith) (le_of_lt hδ)
    exact h1.trans h2
  | succ k =>
    have hPdiff : ‖P (k + 1) - P k‖ ≤ 2 * M := by
      calc
        ‖P (k + 1) - P k‖ ≤ ‖P (k + 1)‖ + ‖P k‖ := norm_sub_le _ _
        _ ≤ M + M := add_le_add (hPM (k + 1)) (hPM k)
        _ = 2 * M := by ring
    have hmul : ‖f (k + 1)‖ * δ ≤ 2 * M := by
      calc
        ‖f (k + 1)‖ * δ ≤ ‖f (k + 1)‖ * ‖e (k + 1)‖ :=
          mul_le_mul_of_nonneg_left (he (k + 1)) (norm_nonneg _)
        _ ≤ ‖P (k + 1) - P k‖ := norm_coord_succ_mul_le e f P hdiff k
        _ ≤ 2 * M := hPdiff
    exact (le_div_iff₀ hδ).mpr hmul

end SchauderRegularityBound

section MarkushevichCounterexample

noncomputable section

abbrev L2Seq : Type := lp (fun _ : ℕ => ℝ) 2

local instance fact_one_le_two : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩

/-- 2×2 block-sheared Markushevich vectors in `ℓ²(ℕ, ℝ)`. -/
def markushevichVec (n : ℕ) : L2Seq :=
  if n % 2 = 0 then
    lp.single 2 n 1
  else
    lp.single 2 (2 * (n / 2)) 1 + ((1 : ℝ) / ((n / 2 : ℕ) + 1)) • lp.single 2 (2 * (n / 2) + 1) 1

/-- Biorthogonal coordinate functionals corresponding to `markushevichVec`. -/
def markushevichCoord (n : ℕ) : L2Seq →L[ℝ] ℝ :=
  if n % 2 = 0 then
    lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 (2 * (n / 2)) -
      (((n / 2 : ℕ) + 1 : ℝ) • lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 (2 * (n / 2) + 1))
  else
    (((n / 2 : ℕ) + 1 : ℝ) • lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 (2 * (n / 2) + 1))

theorem markushevichVec_two_mul (k : ℕ) :
    markushevichVec (2 * k) = lp.single 2 (2 * k) 1 := by
  simp [markushevichVec]

theorem markushevichVec_two_mul_add_one (k : ℕ) :
    markushevichVec (2 * k + 1) =
      lp.single 2 (2 * k) 1 + ((1 : ℝ) / (k + 1)) • lp.single 2 (2 * k + 1) 1 := by
  have hd : (2 * k + 1) / 2 = k := by omega
  simp [markushevichVec, hd]

theorem markushevichCoord_two_mul (k : ℕ) :
    markushevichCoord (2 * k) =
      lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 (2 * k) -
        ((k + 1 : ℝ) • lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 (2 * k + 1)) := by
  simp [markushevichCoord]

theorem markushevichCoord_two_mul_add_one (k : ℕ) :
    markushevichCoord (2 * k + 1) =
      (k + 1 : ℝ) • lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 (2 * k + 1) := by
  have hd : (2 * k + 1) / 2 = k := by omega
  simp [markushevichCoord, hd]

private lemma evalCLM_single (i j : ℕ) :
    lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 i (lp.single 2 j (1 : ℝ)) = if i = j then 1 else 0 := by
  change (lp.single (E := fun _ : ℕ => ℝ) 2 j (1 : ℝ)) i = if i = j then 1 else 0
  by_cases h : i = j
  · subst h
    simp
  · simp [h]

/-- Exact biorthogonality: `markushevichCoord n (markushevichVec m) = δ_{n,m}`. -/
theorem markushevich_biorthogonal (n m : ℕ) :
    markushevichCoord n (markushevichVec m) = if n = m then 1 else 0 := by
  rcases Nat.even_or_odd' n with ⟨i, rfl | rfl⟩ <;>
    rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
  · rw [markushevichCoord_two_mul, markushevichVec_two_mul]
    simp only [sub_apply, smul_apply, smul_eq_mul, evalCLM_single]
    by_cases h : i = j
    · subst h
      simp
    · have h1 : 2 * i ≠ 2 * j := by omega
      have h2 : 2 * i + 1 ≠ 2 * j := by omega
      simp [h1, h2]
  · rw [markushevichCoord_two_mul, markushevichVec_two_mul_add_one]
    simp only [sub_apply, smul_apply, map_add, map_smul, smul_eq_mul, evalCLM_single]
    by_cases h : i = j
    · subst h
      have hpos : (i : ℝ) + 1 ≠ 0 := by positivity
      simp
      field_simp [hpos]
      ring
    · have h1 : 2 * i ≠ 2 * j := by omega
      have h2 : 2 * i ≠ 2 * j + 1 := by omega
      have h3 : 2 * i + 1 ≠ 2 * j := by omega
      simp [h1, h2, h3]
  · rw [markushevichCoord_two_mul_add_one, markushevichVec_two_mul]
    simp only [smul_apply, smul_eq_mul, evalCLM_single]
    have h1 : 2 * i + 1 ≠ 2 * j := by omega
    simp [h1]
  · rw [markushevichCoord_two_mul_add_one, markushevichVec_two_mul_add_one]
    simp only [smul_apply, map_add, map_smul, smul_eq_mul, evalCLM_single]
    by_cases h : i = j
    · subst h
      have hpos : (i : ℝ) + 1 ≠ 0 := by positivity
      simp
      field_simp [hpos]
    · have h1 : 2 * i + 1 ≠ 2 * j := by omega
      simp [h, h1]

/-- Totality of the biorthogonal functionals: `∀ n, f_n(x) = 0 → x = 0`. -/
theorem markushevich_total {x : L2Seq} (hx : ∀ n, markushevichCoord n x = 0) : x = 0 := by
  ext m
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · have h0 := hx (2 * k)
    have h1 := hx (2 * k + 1)
    rw [markushevichCoord_two_mul] at h0
    rw [markushevichCoord_two_mul_add_one] at h1
    simp only [sub_apply, smul_apply, smul_eq_mul] at h0 h1
    change (x (2 * k) : ℝ) - ((k : ℝ) + 1) * (x (2 * k + 1) : ℝ) = 0 at h0
    change ((k : ℝ) + 1) * (x (2 * k + 1) : ℝ) = 0 at h1
    change (x (2 * k) : ℝ) = 0
    linarith
  · have h1 := hx (2 * k + 1)
    rw [markushevichCoord_two_mul_add_one] at h1
    simp only [smul_apply, smul_eq_mul] at h1
    change ((k : ℝ) + 1) * (x (2 * k + 1) : ℝ) = 0 at h1
    have hpos : (k : ℝ) + 1 ≠ 0 := by positivity
    change (x (2 * k + 1) : ℝ) = 0
    exact (mul_eq_zero.mp h1).resolve_left hpos

private lemma single_mem_span_markushevichVec (i : ℕ) :
    lp.single 2 i (1 : ℝ) ∈ Submodule.span ℝ (Set.range markushevichVec) := by
  set S := Submodule.span ℝ (Set.range markushevichVec)
  rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
  · rw [← markushevichVec_two_mul]
    exact Submodule.subset_span ⟨2 * k, rfl⟩
  · have h1 : markushevichVec (2 * k + 1) - markushevichVec (2 * k) =
        ((1 : ℝ) / (k + 1)) • lp.single 2 (2 * k + 1) (1 : ℝ) := by
      rw [markushevichVec_two_mul_add_one, markushevichVec_two_mul]
      abel
    have h2 : lp.single 2 (2 * k + 1) (1 : ℝ) =
        (k + 1 : ℝ) • (markushevichVec (2 * k + 1) - markushevichVec (2 * k)) := by
      rw [h1, smul_smul]
      have hpos : (k : ℝ) + 1 ≠ 0 := by positivity
      have hmul : ((k : ℝ) + 1) * (1 / ((k : ℝ) + 1)) = 1 := by field_simp [hpos]
      rw [hmul, one_smul]
    rw [h2]
    exact S.smul_mem _ (S.sub_mem (Submodule.subset_span ⟨2 * k + 1, rfl⟩)
      (Submodule.subset_span ⟨2 * k, rfl⟩))

/-- Density of `span(markushevichVec)` in `ℓ²(ℕ, ℝ)`: together with biorthogonality and totality,
`markushevichVec` forms a genuine **Markushevich basis**. -/
theorem markushevich_span_dense :
    Dense (Submodule.span ℝ (Set.range markushevichVec) : Set L2Seq) := by
  set S := Submodule.span ℝ (Set.range markushevichVec)
  rw [dense_iff_closure_eq]
  apply Set.eq_univ_of_forall
  intro x
  have hsum : HasSum (fun i : ℕ => lp.single 2 i (x i : ℝ)) x :=
    lp.hasSum_single (by norm_num : (2 : ENNReal) ≠ ⊤) x
  rw [HasSum] at hsum
  refine mem_closure_of_tendsto hsum ?_
  filter_upwards with s
  refine S.sum_mem ?_
  intro i _
  have hsmul : lp.single 2 i (x i : ℝ) = (x i : ℝ) • lp.single (E := fun _ : ℕ => ℝ) 2 i (1 : ℝ) := by
    simpa [smul_eq_mul, mul_one] using lp.single_smul (E := fun _ : ℕ => ℝ) 2 i (x i : ℝ) (1 : ℝ)
  rw [hsmul]
  exact S.smul_mem _ (single_mem_span_markushevichVec i)

/-- **Regularity**: every vector in `markushevichVec` satisfies `‖e_n‖ ≥ 1 > 0`. -/
theorem markushevich_regular (n : ℕ) : (1 : ℝ) ≤ ‖markushevichVec n‖ := by
  have hp : (2 : ENNReal) ≠ 0 := by norm_num
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [markushevichVec_two_mul, lp.norm_single (by norm_num : (0 : ENNReal) < 2)]
    norm_num
  · have hcoord : (markushevichVec (2 * k + 1) (2 * k) : ℝ) = 1 := by
      rw [markushevichVec_two_mul_add_one]
      have hne : 2 * k ≠ 2 * k + 1 := by omega
      simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        lp.single_apply]
      simp
    calc
      (1 : ℝ) = ‖(markushevichVec (2 * k + 1) (2 * k) : ℝ)‖ := by rw [hcoord]; norm_num
      _ ≤ ‖markushevichVec (2 * k + 1)‖ := lp.norm_apply_le_norm hp _ _

/-- **Failure of Masullo's p. 444 claim**: the coordinate norms grow at least as `k + 1`. -/
theorem markushevich_coord_norm_ge (k : ℕ) :
    (k + 1 : ℝ) ≤ ‖markushevichCoord (2 * k + 1)‖ := by
  set u : L2Seq := lp.single 2 (2 * k + 1) 1
  have hu : ‖u‖ = 1 := by
    dsimp [u]
    rw [lp.norm_single (by norm_num : (0 : ENNReal) < 2)]
    norm_num
  have hval : ‖markushevichCoord (2 * k + 1) u‖ = (k + 1 : ℝ) := by
    rw [markushevichCoord_two_mul_add_one]
    simp only [smul_apply, smul_eq_mul]
    have heval : lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 (2 * k + 1) u = 1 := by
      dsimp [u]
      rw [evalCLM_single]
      simp
    rw [heval, mul_one, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    (k + 1 : ℝ) = ‖markushevichCoord (2 * k + 1) u‖ := hval.symm
    _ ≤ ‖markushevichCoord (2 * k + 1)‖ * ‖u‖ := (markushevichCoord (2 * k + 1)).le_opNorm u
    _ = ‖markushevichCoord (2 * k + 1)‖ := by rw [hu, mul_one]

theorem markushevich_coords_unbounded :
    ¬ ∃ C : ℝ, ∀ n, ‖markushevichCoord n‖ ≤ C := by
  rintro ⟨C, hC⟩
  rcases exists_nat_gt C with ⟨k, hk⟩
  have hge := markushevich_coord_norm_ge k
  have hle := hC (2 * k + 1)
  linarith

/-- Therefore `(markushevichVec, markushevichCoord)` cannot admit any uniformly bounded
sequence of Schauder partial-sum projections `P n`. -/
theorem markushevich_not_schauder :
    ¬ ∃ (P : ℕ → (L2Seq →L[ℝ] L2Seq)) (M : ℝ),
      (∀ x, P 0 x = markushevichCoord 0 x • markushevichVec 0) ∧
      (∀ n x, (P (n + 1) - P n) x = markushevichCoord (n + 1) x • markushevichVec (n + 1)) ∧
      0 ≤ M ∧
      (∀ n, ‖P n‖ ≤ M) := by
  rintro ⟨P, M, hP0, hdiff, hM0, hPM⟩
  apply markushevich_coords_unbounded
  exact ⟨2 * M / 1, schauder_regular_biorthogonal_bound markushevichVec markushevichCoord P
    hP0 hdiff hM0 hPM (by norm_num) markushevich_regular⟩

end

end MarkushevichCounterexample

section MellinCutoffAndPoleExclusion

noncomputable section

/-- Exact finite-cutoff Mellin integral of the one-sided exponential cutoff:
`∫ t in 0..T, exp (-z * t) = (1 - exp (-z * T)) / z` for `z ≠ 0`. -/
theorem mellinCutoffIntegral_eq {z : ℂ} (hz : z ≠ 0) (T : ℝ) :
    (∫ t in (0 : ℝ)..T, Complex.exp (-z * (t : ℂ))) = (1 - Complex.exp (-z * (T : ℂ))) / z := by
  let F : ℝ → ℂ := fun t => -Complex.exp (-z * (t : ℂ)) / z
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt F (Complex.exp (-z * (t : ℂ))) t := by
    intro t _
    have hofReal : HasDerivAt (fun x : ℝ => (x : ℂ)) (1 : ℂ) t :=
      (hasDerivAt_id t).ofReal_comp
    have hlin : HasDerivAt (fun x : ℝ => -z * (x : ℂ)) (-z) t := by
      simpa [mul_one] using hofReal.const_mul (-z)
    have hexp : HasDerivAt (fun x : ℝ => Complex.exp (-z * (x : ℂ)))
        (Complex.exp (-z * (t : ℂ)) * (-z)) t :=
      (Complex.hasDerivAt_exp (-z * (t : ℂ))).comp t hlin
    have hF : HasDerivAt F (-(Complex.exp (-z * (t : ℂ)) * (-z)) / z) t :=
      (hexp.neg).div_const z
    convert hF using 1
    field_simp [hz]
  have hcont : Continuous (fun t : ℝ => Complex.exp (-z * (t : ℂ))) := by
    fun_prop
  have hint : IntervalIntegrable (fun t : ℝ => Complex.exp (-z * (t : ℂ)))
      MeasureTheory.volume 0 T :=
    hcont.intervalIntegrable 0 T
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  ring

/-- For `Re(z) > 0`, the finite Mellin cutoff integral converges to `1 / z` as `T → ∞`. -/
theorem mellinCutoffIntegral_tendsto {z : ℂ} (hz : 0 < z.re) :
    Filter.Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T, Complex.exp (-z * (t : ℂ)))
      Filter.atTop (nhds (1 / z)) := by
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hz
    exact lt_irrefl 0 hz
  have hrewrite :
      (fun T : ℝ => ∫ t in (0 : ℝ)..T, Complex.exp (-z * (t : ℂ))) =
        fun T : ℝ => (1 - Complex.exp (-z * (T : ℂ))) / z := by
    ext T
    exact mellinCutoffIntegral_eq hz0 T
  rw [hrewrite]
  have hnorm_tendsto :
      Filter.Tendsto (fun T : ℝ => ‖Complex.exp (-z * (T : ℂ))‖) Filter.atTop (nhds 0) := by
    have hnorm_eq :
        (fun T : ℝ => ‖Complex.exp (-z * (T : ℂ))‖) =
          fun T : ℝ => Real.exp (-(z.re * T)) := by
      ext T
      rw [Complex.norm_exp]
      simp [Complex.mul_re]
    rw [hnorm_eq]
    have hlin : Filter.Tendsto (fun T : ℝ => z.re * T) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop hz Filter.tendsto_id
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin
  have hexp_tendsto :
      Filter.Tendsto (fun T : ℝ => Complex.exp (-z * (T : ℂ))) Filter.atTop (nhds (0 : ℂ)) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_tendsto
  have hnum : Filter.Tendsto (fun T : ℝ => (1 : ℂ) - Complex.exp (-z * (T : ℂ)))
      Filter.atTop (nhds ((1 : ℂ) - 0)) :=
    tendsto_const_nhds.sub hexp_tendsto
  simpa using hnum.div_const z

/-- **Pole-Exclusion Principle (Montel / Local Boundedness Step)**:
if `g(s) = c / (s - ρ) + h(s)` on a punctured disk `0 < ‖s - ρ‖ < r` where both `g` and `h`
are uniformly bounded, then the residue `c` must vanish (`c = 0`). -/
theorem simple_pole_excluded_of_locally_bounded {g h : ℂ → ℂ} {ρ c : ℂ} {r M K : ℝ}
    (hr : 0 < r)
    (hsplit : ∀ s : ℂ, 0 < ‖s - ρ‖ → ‖s - ρ‖ < r → g s = c / (s - ρ) + h s)
    (hg : ∀ s : ℂ, 0 < ‖s - ρ‖ → ‖s - ρ‖ < r → ‖g s‖ ≤ M)
    (hh : ∀ s : ℂ, 0 < ‖s - ρ‖ → ‖s - ρ‖ < r → ‖h s‖ ≤ K) :
    c = 0 := by
  by_contra hc
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hM_nonneg : 0 ≤ M := by
    let s₀ : ℂ := ρ + ((r / 2 : ℝ) : ℂ)
    have hs0_norm : ‖s₀ - ρ‖ = r / 2 := by
      dsimp [s₀]
      rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
    have hs0_pos : 0 < ‖s₀ - ρ‖ := by rw [hs0_norm]; linarith
    have hs0_lt : ‖s₀ - ρ‖ < r := by rw [hs0_norm]; linarith
    exact (norm_nonneg _).trans (hg s₀ hs0_pos hs0_lt)
  have hK_nonneg : 0 ≤ K := by
    let s₀ : ℂ := ρ + ((r / 2 : ℝ) : ℂ)
    have hs0_norm : ‖s₀ - ρ‖ = r / 2 := by
      dsimp [s₀]
      rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
    have hs0_pos : 0 < ‖s₀ - ρ‖ := by rw [hs0_norm]; linarith
    have hs0_lt : ‖s₀ - ρ‖ < r := by rw [hs0_norm]; linarith
    exact (norm_nonneg _).trans (hh s₀ hs0_pos hs0_lt)
  have hMK_pos : 0 < M + K + 1 := by linarith
  let δ : ℝ := min (r / 2) (‖c‖ / (2 * (M + K + 1)))
  have hδ_pos : 0 < δ := by
    refine lt_min (half_pos hr) ?_
    exact div_pos hc_pos (by linarith)
  have hδ_lt_r : δ < r := (min_le_left _ _).trans_lt (by linarith)
  have hδ_le_c : δ ≤ ‖c‖ / (2 * (M + K + 1)) := min_le_right _ _
  let s : ℂ := ρ + (δ : ℂ)
  have hs_sub : s - ρ = (δ : ℂ) := by
    dsimp [s]
    ring
  have hs_norm : ‖s - ρ‖ = δ := by
    rw [hs_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ_pos]
  have hs_pos : 0 < ‖s - ρ‖ := by rw [hs_norm]; exact hδ_pos
  have hs_lt : ‖s - ρ‖ < r := by rw [hs_norm]; exact hδ_lt_r
  have hpole : c / (s - ρ) = g s - h s := by
    have := hsplit s hs_pos hs_lt
    rw [this]
    ring
  have hbound : ‖c‖ / δ ≤ M + K := by
    calc
      ‖c‖ / δ = ‖c / (s - ρ)‖ := by rw [norm_div, hs_norm]
      _ = ‖g s - h s‖ := by rw [hpole]
      _ ≤ ‖g s‖ + ‖h s‖ := norm_sub_le _ _
      _ ≤ M + K := add_le_add (hg s hs_pos hs_lt) (hh s hs_pos hs_lt)
  have hlow : 2 * (M + K + 1) ≤ ‖c‖ / δ := by
    rw [le_div_iff₀ hδ_pos]
    calc
      2 * (M + K + 1) * δ ≤ 2 * (M + K + 1) * (‖c‖ / (2 * (M + K + 1))) :=
        mul_le_mul_of_nonneg_left hδ_le_c (by linarith)
      _ = ‖c‖ := by
        have hne : 2 * (M + K + 1) ≠ 0 := by linarith
        field_simp [hne]
  linarith

end

end MellinCutoffAndPoleExclusion

section PrimeTwoIncompatibleSupportObstruction

noncomputable section

/-- The prime-2 von Mangoldt atom equals `Real.log 2`. -/
theorem vonMangoldt_two_eq_log_two :
    ArithmeticFunction.vonMangoldt 2 = Real.log 2 := by
  simpa using ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two

/-- `0 < Real.log 2`: the prime-2 von Mangoldt weight is strictly positive. -/
theorem zero_lt_log_two : (0 : ℝ) < Real.log 2 := by
  exact Real.log_pos (by norm_num)

/-- `0 ≠ Real.log 2`: Baez's prime-2 atom cannot vanish. -/
theorem zero_ne_log_two : (0 : ℝ) ≠ Real.log 2 :=
  zero_lt_log_two.ne

/-- Every integer `n ≥ 2` has logarithmic position `Real.log n ≥ Real.log 2`. -/
theorem log_two_le_log_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    Real.log 2 ≤ Real.log (n : ℝ) := by
  apply Real.log_le_log (by norm_num)
  exact_mod_cast hn

/-- Any cutoff function supported in `(-Real.log 2, Real.log 2)` vanishes at `Real.log 2`. -/
theorem cutoff_eq_zero_at_log_two_of_support_Ioo {α : Type*} [Zero α] {φ : ℝ → α}
    (hsupp : Function.support φ ⊆ Set.Ioo (-Real.log 2) (Real.log 2)) :
    φ (Real.log 2) = 0 := by
  by_contra hne
  have hmem : Real.log 2 ∈ Set.Ioo (-Real.log 2) (Real.log 2) :=
    hsupp (Function.mem_support.mpr hne)
  exact lt_irrefl (Real.log 2) hmem.2

/-- Any cutoff function whose support is disjoint from `{Real.log 2}` vanishes at `Real.log 2`. -/
theorem cutoff_eq_zero_at_log_two_of_disjoint {α : Type*} [Zero α] {φ : ℝ → α}
    (hdisj : Disjoint (Function.support φ) {Real.log 2}) :
    φ (Real.log 2) = 0 := by
  by_contra hne
  exact (Set.disjoint_left.mp hdisj) (Function.mem_support.mpr hne) (Set.mem_singleton _)

/-- Incompatible-support obstruction: a cutoff supported inside `(-Real.log 2, Real.log 2)`
cannot match the prime-2 von Mangoldt weight `Λ 2 = Real.log 2`. -/
theorem cutoff_ne_vonMangoldt_two_of_support_Ioo {φ : ℝ → ℝ}
    (hsupp : Function.support φ ⊆ Set.Ioo (-Real.log 2) (Real.log 2)) :
    φ (Real.log 2) ≠ ArithmeticFunction.vonMangoldt 2 := by
  rw [cutoff_eq_zero_at_log_two_of_support_Ioo hsupp, vonMangoldt_two_eq_log_two]
  exact zero_ne_log_two

/-- Complex-valued incompatible-support obstruction at the prime-2 atom `Λ 2 = Real.log 2`. -/
theorem complex_cutoff_ne_vonMangoldt_two_of_support_Ioo {φ : ℝ → ℂ}
    (hsupp : Function.support φ ⊆ Set.Ioo (-Real.log 2) (Real.log 2)) :
    φ (Real.log 2) ≠ (ArithmeticFunction.vonMangoldt 2 : ℂ) := by
  rw [cutoff_eq_zero_at_log_two_of_support_Ioo hsupp, vonMangoldt_two_eq_log_two]
  intro h
  exact zero_ne_log_two (Complex.ofReal_injective h)

/-- A cutoff supported inside `(-Real.log 2, Real.log 2)` annihilates every prime-power
von Mangoldt term `Λ n * φ (Real.log n)` (`n : ℕ`). -/
theorem vonMangoldt_mul_cutoff_eq_zero_of_support_Ioo {φ : ℝ → ℝ}
    (hsupp : Function.support φ ⊆ Set.Ioo (-Real.log 2) (Real.log 2)) (n : ℕ) :
    ArithmeticFunction.vonMangoldt n * φ (Real.log (n : ℝ)) = 0 := by
  rcases lt_or_ge n 2 with hn | hn
  · have hn01 : n = 0 ∨ n = 1 := by omega
    rcases hn01 with rfl | rfl <;> simp
  · have hnot : Real.log (n : ℝ) ∉ Set.Ioo (-Real.log 2) (Real.log 2) := by
      intro hmem
      linarith [log_two_le_log_of_two_le hn, hmem.2]
    have hphi : φ (Real.log (n : ℝ)) = 0 := by
      by_contra hne
      exact hnot (hsupp (Function.mem_support.mpr hne))
    simp [hphi]

/-- Complex-valued prime-power annihilation for a sub-`log 2` cutoff. -/
theorem complex_vonMangoldt_mul_cutoff_eq_zero_of_support_Ioo {φ : ℝ → ℂ}
    (hsupp : Function.support φ ⊆ Set.Ioo (-Real.log 2) (Real.log 2)) (n : ℕ) :
    (ArithmeticFunction.vonMangoldt n : ℂ) * φ (Real.log (n : ℝ)) = 0 := by
  rcases lt_or_ge n 2 with hn | hn
  · have hn01 : n = 0 ∨ n = 1 := by omega
    rcases hn01 with rfl | rfl <;> simp
  · have hnot : Real.log (n : ℝ) ∉ Set.Ioo (-Real.log 2) (Real.log 2) := by
      intro hmem
      linarith [log_two_le_log_of_two_le hn, hmem.2]
    have hphi : φ (Real.log (n : ℝ)) = 0 := by
      by_contra hne
      exact hnot (hsupp (Function.mem_support.mpr hne))
    simp [hphi]

/-- **Noncommutative Operator-Ring Prime-2 Cutoff Obstruction**:
over any genuine noncommutative ring `[Ring B] [Module ℝ B]` with an additive trace
`τ : B →+ ℝ` and operator family `T : ℕ → B` satisfying `τ (T 2) ≠ 0`, any cutoff
`φ : ℝ → ℝ` supported inside `(-Real.log 2, Real.log 2)` produces a vanishing trace sum
and therefore cannot match the prime-2 von Mangoldt trace contribution `Λ 2 * τ (T 2)`. -/
theorem operator_ring_prime_two_cutoff_obstruction
    {B : Type*} [Ring B] [Module ℝ B]
    (τ : B →+ ℝ) (T : ℕ → B) (hT2 : τ (T 2) ≠ 0)
    {φ : ℝ → ℝ} (hsupp : Function.support φ ⊆ Set.Ioo (-Real.log 2) (Real.log 2))
    (N : ℕ) :
    (∑ n ∈ Finset.range N,
      τ ((ArithmeticFunction.vonMangoldt n * φ (Real.log (n : ℝ))) • T n)) = 0 ∧
    (∑ n ∈ Finset.range N,
      τ ((ArithmeticFunction.vonMangoldt n * φ (Real.log (n : ℝ))) • T n)) ≠
      ArithmeticFunction.vonMangoldt 2 * τ (T 2) := by
  have hsum : (∑ n ∈ Finset.range N,
      τ ((ArithmeticFunction.vonMangoldt n * φ (Real.log (n : ℝ))) • T n)) = 0 := by
    refine Finset.sum_eq_zero fun n _ => ?_
    rw [vonMangoldt_mul_cutoff_eq_zero_of_support_Ioo hsupp n, zero_smul, map_zero]
  refine ⟨hsum, ?_⟩
  rw [hsum, vonMangoldt_two_eq_log_two]
  exact (mul_ne_zero zero_ne_log_two.symm hT2).symm

/-- Prime-2 weighted Markushevich coordinate functionals in `L2Seq →L[ℝ] ℝ`. -/
def primeTwoScaledCoord (n : ℕ) : L2Seq →L[ℝ] ℝ :=
  ArithmeticFunction.vonMangoldt 2 • markushevichCoord n

/-- The prime-2 scaled Markushevich coordinate functionals retain linear growth `log 2 * (k + 1)`. -/
theorem primeTwoScaledCoord_norm_ge (k : ℕ) :
    Real.log 2 * (k + 1 : ℝ) ≤ ‖primeTwoScaledCoord (2 * k + 1)‖ := by
  rw [primeTwoScaledCoord, vonMangoldt_two_eq_log_two, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg zero_lt_log_two.le]
  exact mul_le_mul_of_nonneg_left (markushevich_coord_norm_ge k) zero_lt_log_two.le

/-- Any cutoff-preserving prime-2 scaling of the Markushevich system in the noncommutative
operator ring `L2Seq →L[ℝ] L2Seq` fails uniform Schauder boundedness. -/
theorem primeTwoScaled_markushevich_not_schauder :
    ¬ ∃ (P : ℕ → (L2Seq →L[ℝ] L2Seq)) (M : ℝ),
      (∀ x, P 0 x = primeTwoScaledCoord 0 x • markushevichVec 0) ∧
      (∀ n x, (P (n + 1) - P n) x =
        primeTwoScaledCoord (n + 1) x • markushevichVec (n + 1)) ∧
      0 ≤ M ∧
      (∀ n, ‖P n‖ ≤ M) := by
  rintro ⟨P, M, hP0, hdiff, hM0, hPM⟩
  have hbound : ∀ n, ‖primeTwoScaledCoord n‖ ≤ 2 * M / 1 :=
    schauder_regular_biorthogonal_bound markushevichVec primeTwoScaledCoord P
      hP0 hdiff hM0 hPM (by norm_num) markushevich_regular
  obtain ⟨k, hk⟩ := exists_nat_gt ((2 * M / 1) / Real.log 2)
  have hmul : 2 * M / 1 < Real.log 2 * (k : ℝ) := by
    rwa [div_lt_iff₀' zero_lt_log_two] at hk
  have hge := primeTwoScaledCoord_norm_ge k
  have hle := hbound (2 * k + 1)
  have hlt : Real.log 2 * (k : ℝ) < Real.log 2 * (k + 1 : ℝ) :=
    mul_lt_mul_of_pos_left (by linarith) zero_lt_log_two
  linarith

/-- **Baez Prime-2 Incompatible-Support vs. Schauder Operator-Ring Dichotomy**:
if a cutoff multiplier `φ : ℝ → ℝ` matches the prime-2 von Mangoldt weight
`φ (Real.log 2) = Λ 2`, then (1) `φ` cannot be supported inside `(-Real.log 2, Real.log 2)`
(nor disjoint from `{Real.log 2}`), and (2) the `φ`-weighted Markushevich partial-sum operators
in `L2Seq →L[ℝ] L2Seq` admit no uniform operator-norm bound. -/
theorem baez_prime_two_cutoff_or_schauder_obstruction {φ : ℝ → ℝ}
    (hmatch : φ (Real.log 2) = ArithmeticFunction.vonMangoldt 2) :
    (¬ Function.support φ ⊆ Set.Ioo (-Real.log 2) (Real.log 2)) ∧
    (¬ Disjoint (Function.support φ) {Real.log 2}) ∧
    (¬ ∃ (P : ℕ → (L2Seq →L[ℝ] L2Seq)) (M : ℝ),
      (∀ x, P 0 x = (φ (Real.log 2) • markushevichCoord 0) x • markushevichVec 0) ∧
      (∀ n x, (P (n + 1) - P n) x =
        (φ (Real.log 2) • markushevichCoord (n + 1)) x • markushevichVec (n + 1)) ∧
      0 ≤ M ∧
      (∀ n, ‖P n‖ ≤ M)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hsupp
    exact cutoff_ne_vonMangoldt_two_of_support_Ioo hsupp hmatch
  · intro hdisj
    have hzero := cutoff_eq_zero_at_log_two_of_disjoint hdisj
    rw [hmatch, vonMangoldt_two_eq_log_two] at hzero
    exact zero_ne_log_two hzero.symm
  · simpa [hmatch, primeTwoScaledCoord] using primeTwoScaled_markushevich_not_schauder

end

end PrimeTwoIncompatibleSupportObstruction

end InfoGeometry.Analysis.SchauderMarkushevichMellinCutoff

end
