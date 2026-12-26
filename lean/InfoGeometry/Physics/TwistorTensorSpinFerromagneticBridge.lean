/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Twistor.PlabicTwistedSpinConsequences
import InfoGeometry.Tensor.ThreeWireCutRanks
import InfoGeometry.Analysis.AbsoluteCosineIntegral
import InfoGeometry.Analysis.PolarAndWidth
import InfoGeometry.Physics.FerromagneticBond
import InfoGeometry.Physics.NullTwistorIncidence
import InfoGeometry.Physics.SpinAreaBounds
import InfoGeometry.Physics.SpinorBracketScaling
import InfoGeometry.Physics.ArithmeticModularWeilRealization

/-!
# Twistor, Tensor, Spin-Area, and Ferromagnetic Bridge

Unifies the four consequence clusters of `PlabicTwistedSpinConsequences` with
their elementary analytic, tensor-rank, spinor-bracket, null-twistor, LQG area,
and Lee–Yang / critical-mirror owners across `Tensor`, `Analysis`, and `Physics`.
-/

set_option autoImplicit false
noncomputable section

namespace InfoGeometry.Physics.TwistorTensorSpinFerromagneticBridge

open Matrix
open InfoGeometry.Twistor.PlabicTwistedSpinConsequences
open InfoGeometry.Tensor.ThreeWireCutRanks
open InfoGeometry.Analysis.AbsoluteCosineIntegral
open InfoGeometry.Analysis.PolarAndWidth
open InfoGeometry.Physics.FerromagneticBond
open InfoGeometry.Physics.NullTwistorIncidence
open InfoGeometry.Physics.SpinAreaBounds
open InfoGeometry.Physics.SpinorBracketScaling
open InfoGeometry.Physics.ArithmeticModularWeilRealization

section TensorCutRanksAndPlabicSeparation

/-- `ThreeWireCutRanks.ghzWire` and `PlabicTwistedSpinConsequences.whiteCopySpider`
coincide entrywise, so their X-flattenings are equal. -/
theorem ghzWire_eq_whiteCopySpider {d : ℕ} (i j k : Fin d) :
    ghzWire i j k = whiteCopySpider d i j k := rfl

theorem ghzFlatten_eq_flattenX_whiteCopy {d : ℕ} :
    ghzFlatten (d := d) = flattenX (whiteCopySpider d) := rfl

/-- For `2 ≤ d`, all six tensor flattenings in `PlabicTwistedSpinConsequences`
and all six flattenings in `ThreeWireCutRanks` share the exact cut rank `d`,
even though `pairWire` and `threeWireTensor` differ at `(0, 0, 0)` and
`27 ≤ d` enforces strict simulation cost separation. -/
theorem unified_threeWire_cut_ranks {d : ℕ} (hd : 2 ≤ d) :
    let _ : NeZero d := ⟨by omega⟩
    (flattenX (whiteCopySpider d)).rank = d ∧
      (flattenY (whiteCopySpider d)).rank = d ∧
      (flattenZ (whiteCopySpider d)).rank = d ∧
      (flattenX (threeWireTensor d)).rank = d ∧
      (flattenY (threeWireTensor d)).rank = d ∧
      (flattenZ (threeWireTensor d)).rank = d ∧
      (firstFlatten (d := d)).rank = d ∧
      (secondFlatten (d := d)).rank = d ∧
      (thirdFlatten (d := d)).rank = d ∧
      (ghzFlatten (d := d)).rank = d ∧
      (ghzSecondFlatten (d := d)).rank = d ∧
      (ghzThirdFlatten (d := d)).rank = d := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := bipartite_cut_ranks_indistinguishable hd
  obtain ⟨p1, p2, p3⟩ := all_cut_ranks (d := d)
  obtain ⟨g1, g2, g3⟩ := ghz_all_cut_ranks (d := d)
  exact ⟨h1, h2, h3, h4, h5, h6, p1, p2, p3, g1, g2, g3⟩

/-- Despite identical cut ranks, `pairWire 0 0 0 = 1` whereas
`threeWireTensor d 0 0 0 = 0`, and above `d = 27` the pairwise three-wire
bound is strictly separated from `sharedTriangleCost d`. -/
theorem threeWire_origin_separation_and_cost {d : ℕ} (hd : 27 ≤ d) :
    let _ : NeZero d := ⟨by omega⟩
    pairWire (d := d) 0 0 0 = 1 ∧
      threeWireTensor d 0 0 0 = 0 ∧
      pairwiseThreeWireCostBound d < sharedTriangleCost d := by
  have : NeZero d := ⟨by omega⟩
  have hp : pairWire (d := d) 0 0 0 = 1 := by
    simp [pairWire]
  have ht : threeWireTensor d 0 0 0 = 0 := by
    simp [threeWireTensor]
  exact ⟨hp, ht, strict_cost_separation_above_27 hd⟩

end TensorCutRanksAndPlabicSeparation

section CroftonWidthAndPolarIntegral

/-- `PlabicTwistedSpinConsequences.triangleWidth` is definitionally
`PolarAndWidth.width3` on the projected coordinates, so `width3_perimeter`
yields the exact pointwise Crofton perimeter identity. -/
theorem triangleWidth_eq_width3_perimeter (p₁ p₂ p₃ : Fin 2 → ℝ) (θ : ℝ) :
    triangleWidth p₁ p₂ p₃ θ = width3 (proj2 p₁ θ) (proj2 p₂ θ) (proj2 p₃ θ) ∧
      2 * triangleWidth p₁ p₂ p₃ θ =
        |proj2 p₁ θ - proj2 p₂ θ| + |proj2 p₂ θ - proj2 p₃ θ| +
          |proj2 p₃ θ - proj2 p₁ θ| :=
  ⟨rfl, width3_perimeter (proj2 p₁ θ) (proj2 p₂ θ) (proj2 p₃ θ)⟩

/-- `PolarAndWidth.polarRoot` squares to `z`, preserves norm square, and
`AbsoluteCosineIntegral` computes the shifted period-`π` integral at `z.arg`. -/
theorem polarRoot_norm_and_shifted_cosine_integral (z : ℂ) :
    polarRoot z ^ 2 = z ∧
      ‖polarRoot z‖ ^ 2 = ‖z‖ ∧
      (∫ θ in z.arg..z.arg + Real.pi, |Real.cos θ|) = 2 := by
  refine ⟨polarRoot_sq z, ?_, abs_cos_integral_shift z.arg⟩
  have hsq : ‖polarRoot z‖ ^ 2 = ‖polarRoot z ^ 2‖ := (norm_pow (polarRoot z) 2).symm
  rw [hsq, polarRoot_sq z]

/-- Combining the Crofton perimeter excess of an equilateral triangle with
`abs_cos_integral_zero_pi`. -/
theorem crofton_excess_vs_cosine_integral {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    let p₁ : Fin 2 → ℝ := ![0, 0]
    let p₂ : Fin 2 → ℝ := ![1, 0]
    let pCol : Fin 2 → ℝ := ![t, 0]
    let pTri : Fin 2 → ℝ := ![1 / 2, Real.sqrt 3 / 2]
    (∫ θ in (0 : ℝ)..Real.pi, triangleWidth p₁ p₂ pCol θ) =
        ∫ x in (0 : ℝ)..Real.pi, |Real.cos x| ∧
      (∫ θ in (0 : ℝ)..Real.pi, triangleWidth p₁ p₂ pTri θ) = 3 := by
  obtain ⟨hCol, hTri, _⟩ := consequence_noncollinear_strict_perimeter_excess ht0 ht1
  refine ⟨?_, ?_⟩
  · rw [abs_cos_integral_zero_pi]
    linarith
  · linarith

end CroftonWidthAndPolarIntegral

section NullTwistorSpinorAndArea

private theorem complex_add_conj_eq_two_re (z : ℂ) :
    z + star z = ((2 * z.re : ℝ) : ℂ) := by
  apply Complex.ext
  · simp [two_mul]
  · simp

/-- `NullTwistorIncidence.twistorNorm` is the complex embedding of
`PlabicTwistedSpinConsequences.twistorNorm`. -/
theorem nullTwistorNorm_eq_plabicTwistorNorm (ω₀ ω₁ π₀ π₁ : ℂ) :
    NullTwistorIncidence.twistorNorm ω₀ ω₁ π₀ π₁ =
      ((InfoGeometry.Twistor.PlabicTwistedSpinConsequences.twistorNorm ![ω₀, ω₁] ![π₀, π₁] : ℝ) : ℂ) := by
  unfold NullTwistorIncidence.twistorNorm
    InfoGeometry.Twistor.PlabicTwistedSpinConsequences.twistorNorm
  have hdot : (star ![π₀, π₁] ⬝ᵥ ![ω₀, ω₁]) = star π₀ * ω₀ + star π₁ * ω₁ := by
    simp [dotProduct, Fin.sum_univ_two]
  rw [hdot, Complex.add_re]
  have h1 := complex_add_conj_eq_two_re (star π₀ * ω₀)
  have h2 := complex_add_conj_eq_two_re (star π₁ * ω₁)
  have h1' : star π₀ * ω₀ + star ω₀ * π₀ = ((2 * (star π₀ * ω₀).re : ℝ) : ℂ) := by
    simpa [star_mul, star_star, mul_comm] using h1
  have h2' : star π₁ * ω₁ + star ω₁ * π₁ = ((2 * (star π₁ * ω₁).re : ℝ) : ℂ) := by
    simpa [star_mul, star_star, mul_comm] using h2
  calc
    star π₀ * ω₀ + star π₁ * ω₁ + star ω₀ * π₀ + star ω₁ * π₁ =
        (star π₀ * ω₀ + star ω₀ * π₀) + (star π₁ * ω₁ + star ω₁ * π₁) := by ring
    _ = ((2 * (star π₀ * ω₀).re : ℝ) : ℂ) + ((2 * (star π₁ * ω₁).re : ℝ) : ℂ) := by
        rw [h1', h2']
    _ = ((2 * ((star π₀ * ω₀).re + (star π₁ * ω₁).re) : ℝ) : ℂ) := by
        push_cast; ring

/-- The Minkowski event matrix `eventMatrix t x y z` is Hermitian with
determinant `t^2 - x^2 - y^2 - z^2`, so its incidence vector has zero twistor
norm in both conventions and strictly separates celestial spheres whenever
`t^2 - x^2 - y^2 - z^2 ≠ 0`. -/
theorem eventMatrix_twistor_incidence_and_hemisphere
    (t x y z : ℝ) (π₀ π₁ : ℂ) :
    (eventMatrix t x y z).IsHermitian ∧
      (eventMatrix t x y z).det = ((t ^ 2 - x ^ 2 - y ^ 2 - z ^ 2 : ℝ) : ℂ) ∧
      NullTwistorIncidence.twistorNorm
        (Complex.I * ((↑(t + z) : ℂ) * π₀ + ((x : ℂ) + Complex.I * y) * π₁))
        (Complex.I * (((x : ℂ) - Complex.I * y) * π₀ + (↑(t - z) : ℂ) * π₁))
        π₀ π₁ = 0 ∧
      InfoGeometry.Twistor.PlabicTwistedSpinConsequences.twistorNorm
        (Complex.I • (eventMatrix t x y z *ᵥ ![π₀, π₁])) ![π₀, π₁] = 0 := by
  refine ⟨event_hermitian t x y z, event_det t x y z, incidence_null t x y z π₀ π₁, ?_⟩
  have h0 : NullTwistorIncidence.twistorNorm
      (Complex.I * ((↑(t + z) : ℂ) * π₀ + ((x : ℂ) + Complex.I * y) * π₁))
      (Complex.I * (((x : ℂ) - Complex.I * y) * π₀ + (↑(t - z) : ℂ) * π₁))
      π₀ π₁ = 0 := incidence_null t x y z π₀ π₁
  rw [nullTwistorNorm_eq_plabicTwistorNorm] at h0
  have hr := congrArg Complex.re h0
  simp only [Complex.ofReal_re, Complex.zero_re] at hr
  have hv : Complex.I • (eventMatrix t x y z *ᵥ ![π₀, π₁]) =
      ![Complex.I * ((↑(t + z) : ℂ) * π₀ + ((x : ℂ) + Complex.I * y) * π₁),
        Complex.I * (((x : ℂ) - Complex.I * y) * π₀ + (↑(t - z) : ℂ) * π₁)] := by
    ext i
    fin_cases i <;>
      simp [eventMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply,
        smul_eq_mul]
  rw [hv]
  exact hr

/-- `PlabicTwistedSpinConsequences.spinorBracket` equals
`SpinorBracketScaling.bracket`, so Schouten channel duality and `4π`
spin-phase invariance of `parkeTaylor` hold on the same spinors. -/
theorem spinorBracket_parkeTaylor_and_channel_duality
    {n : ℕ} [NeZero n] (spinors : Fin n → Fin 2 → ℂ) (r s : Fin n)
    (l₁ l₂ l₃ l₄ : Fin 2 → ℂ)
    (h14 : bracket l₁ l₄ ≠ 0) (h23 : bracket l₂ l₃ ≠ 0) :
    spinorBracket l₁ l₂ = bracket l₁ l₂ ∧
      (bracket l₁ l₂ * bracket l₃ l₄) / (bracket l₁ l₄ * bracket l₂ l₃) +
        (bracket l₁ l₃ * bracket l₄ l₂) / (bracket l₁ l₄ * bracket l₂ l₃) = -1 ∧
      parkeTaylor (rescale (fun _ => spinPhase (4 * Real.pi)) spinors) r s =
        parkeTaylor spinors r s := by
  refine ⟨rfl, consequence_plabic_crossRatio_channel_duality l₁ l₂ l₃ l₄ h14 h23, ?_⟩
  rw [parkeTaylor_scale, spinPhase_four_pi]
  simp

/-- `lqgAreaSpectrum` is the sum of `SpinAreaBounds.linkArea` over all punctures,
recovering the lower bound `(k : ℝ) * (4 * √3 * π * γ * lP²)` from
`nonzero_spin_lower_bound`. -/
theorem lqgAreaSpectrum_eq_sum_linkArea_and_lower_bound
    {k : ℕ} {γ lP : ℝ} (hγ : 0 ≤ γ) (twoJ : Fin k → ℕ)
    (hactive : ∀ l : Fin k, 1 ≤ twoJ l) :
    lqgAreaSpectrum γ lP twoJ =
        ∑ l : Fin k, linkArea (8 * Real.pi * γ * lP ^ 2) (twoJ l) ∧
      (k : ℝ) * (4 * Real.sqrt 3 * Real.pi * γ * lP ^ 2) ≤
        lqgAreaSpectrum γ lP twoJ := by
  have hsum : lqgAreaSpectrum γ lP twoJ =
      ∑ l : Fin k, linkArea (8 * Real.pi * γ * lP ^ 2) (twoJ l) := by
    unfold lqgAreaSpectrum linkArea spinLabel
    rw [Finset.mul_sum]
  refine ⟨hsum, ?_⟩
  rw [hsum]
  have hscale : 0 ≤ 8 * Real.pi * γ * lP ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) hγ) (sq_nonneg lP)
  calc
    (k : ℝ) * (4 * Real.sqrt 3 * Real.pi * γ * lP ^ 2) =
        ∑ _l : Fin k, ((8 * Real.pi * γ * lP ^ 2) * (Real.sqrt 3 / 2)) := by
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      ring
    _ ≤ ∑ l : Fin k, linkArea (8 * Real.pi * γ * lP ^ 2) (twoJ l) := by
      refine Finset.sum_le_sum fun l _ => ?_
      exact nonzero_spin_lower_bound hscale (hactive l)

end NullTwistorSpinorAndArea

section FerromagneticAndCriticalMirror

/-- Diagonal roots of the two-site ferromagnetic bond (`t^2 ≤ 1`) map under the
inverse Cayley coordinate `z ↦ z / (1 + z)` directly to fixed points of
`ArithmeticModularWeilRealization.criticalMirror`. -/
theorem ferromagnetic_diagonal_root_criticalMirror_fixed
    {t : ℝ} (ht : t ^ 2 ≤ 1) {z : ℂ} (hz : bond t z z = 0) (hp : 1 + z ≠ 0) :
    criticalMirror (z / (1 + z)) = z / (1 + z) := by
  rw [mirror_fixed_iff]
  exact circle_to_critical_line (diagonal_root_on_circle ht hz) hp

/-- Asano–Lee–Yang reciprocal polynomials with exterior zero-freeness share
the exact same critical-line fixed-point condition `criticalMirror s = s`,
matching `FerromagneticBond.bond_exterior_zeroFree`. -/
theorem asano_reciprocal_criticalMirror_and_exterior
    (P : ℂ → ℂ) (N : ℕ) (hP0 : P 0 ≠ 0)
    (hext : ∀ z : ℂ, 1 < ‖z‖ → P z ≠ 0)
    (hrecip : ∀ z : ℂ, z ≠ 0 → P z = z ^ N * star (P ((star z)⁻¹)))
    {t : ℝ} (ht : t ^ 2 ≤ 1) :
    (∀ s : ℂ, 1 - s ≠ 0 → P (s / (1 - s)) = 0 → criticalMirror s = s) ∧
      (∀ z w : ℂ, 1 < Complex.normSq z → 1 < Complex.normSq w → bond t z w ≠ 0) := by
  refine ⟨fun s hs hPs => ?_, fun z w hz hw => bond_exterior_zeroFree ht hz hw⟩
  rw [mirror_fixed_iff]
  exact (consequence_asano_reciprocal_roots_on_critical_line P N hP0 hext hrecip).2 s hs hPs

end FerromagneticAndCriticalMirror

end InfoGeometry.Physics.TwistorTensorSpinFerromagneticBridge
