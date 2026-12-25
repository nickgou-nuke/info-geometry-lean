/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Tactic
import InfoGeometry.Algebra.FiniteSpinAlgebra
import InfoGeometry.Meta.BridgeTarget
import InfoGeometry.Meta.SocketTarget

/-!
# InfoGeometry.Canonical.CayleyCriticalLineCircleBridge

The theorem-safe Cayley/Mobius geometry behind the Lee--Yang/Riemann
dictionary, plus native Lee--Yang circle localization and critical-line
pullback theorems:

* `z = s / (1 - s)` sends the Riemann critical line to the unit circle;
* `s = z / (1 + z)` sends the unit circle, away from `z = -1`, back to the
  critical line;
* `s ↦ 1 - s` corresponds to fugacity inversion `z ↦ z⁻¹`;
* `cayley_circle_localization_of_unitDisk_zeroFree` and
  `palindromicQuadratic_zero_onLeeYangCircle`: interior/exterior zero-free
  functions and palindromic Lee--Yang factors `1 + a z + z²` (`a² ≤ 4`) have
  zeros strictly on `OnLeeYangCircle z`, pulling back to `OnCriticalLine`.
  (The full multivariate `multiPartition` theorem lives in downstream
  `LeeYangStabilityPacket` to avoid cyclic imports.)

Analytic continuation of zeta and a completed-`xi` determinant identity are
outside this module's scope. The abstract circle theorems do not identify a
specific partition function with completed `xi` or imply RH.
-/

noncomputable section

namespace InfoGeometry.Canonical.CayleyCriticalLineCircleBridge

/-- Cayley/Mobius coordinate from Riemann temperature `s` to fugacity `z`. -/
def cayleyToFugacity (s : ℂ) : ℂ :=
  s / (1 - s)

/-- Inverse Cayley/Mobius coordinate from fugacity `z` to Riemann temperature `s`. -/
def cayleyToTemperature (z : ℂ) : ℂ :=
  z / (1 + z)

/-- The Riemann critical-line real-part condition. -/
def OnCriticalLine (s : ℂ) : Prop :=
  s.re = (1 / 2 : ℝ)

/-- The Lee--Yang unit-circle condition, expressed by squared norm. -/
def OnLeeYangCircle (z : ℂ) : Prop :=
  Complex.normSq z = 1

/-! Set-level forms of the same two pointwise predicates. -/

def unitCircleSet : Set ℂ := {z | OnLeeYangCircle z}

def cayleyImage (S : Set ℂ) : Set ℂ := cayleyToFugacity '' S

/--
The Cayley maps are inverse away from the pole `s = 1`.

Lean's field division is total, so the pole is recorded explicitly as a
hypothesis.
-/
theorem cayleyToTemperature_cayleyToFugacity
    (s : ℂ)
    (hs : 1 - s ≠ 0) :
    cayleyToTemperature (cayleyToFugacity s) = s := by
  unfold cayleyToTemperature cayleyToFugacity
  field_simp [hs]
  ring

/--
The inverse Cayley maps are inverse away from the pole `z = -1`.

Lean's field division is total, so the pole is recorded explicitly as a
hypothesis.
-/
theorem cayleyToFugacity_cayleyToTemperature
    (z : ℂ)
    (hz : 1 + z ≠ 0) :
    cayleyToFugacity (cayleyToTemperature z) = z := by
  unfold cayleyToFugacity cayleyToTemperature
  field_simp [hz]
  ring

/--
The Cayley transform maps the critical line to the Lee--Yang unit circle.

This is the algebraic core of the dictionary
`Re(s) = 1/2` ↔ `|z| = 1`, with `z = s / (1 - s)`.
-/
theorem cayleyToFugacity_mem_unitCircle_of_criticalLine
    (s : ℂ)
    (hs : OnCriticalLine s) :
    OnLeeYangCircle (cayleyToFugacity s) := by
  have hsre : s.re = (1 / 2 : ℝ) := hs
  unfold OnLeeYangCircle cayleyToFugacity
  rw [Complex.normSq_div]
  have hnorm : Complex.normSq s = Complex.normSq (1 - s) := by
    simp [Complex.normSq_apply]
    nlinarith [hsre]
  rw [hnorm]
  have hne : Complex.normSq (1 - s) ≠ 0 := by
    intro h
    have hz : (1 - s : ℂ) = 0 := Complex.normSq_eq_zero.mp h
    have hre0 : (1 - s).re = 0 := by
      rw [hz]
      simp
    simp at hre0
    nlinarith [hsre, hre0]
  field_simp [hne]

/--
The Cayley transform identifies the Riemann critical line with the Lee--Yang
unit circle.

This is the precise algebraic reformulation
`Re(s) = 1/2 ↔ |s / (1 - s)| = 1`, expressed through squared norm.
-/
theorem criticalLine_iff_cayley_unitCircle
    (s : ℂ) :
    OnCriticalLine s ↔ OnLeeYangCircle (cayleyToFugacity s) := by
  constructor
  · exact cayleyToFugacity_mem_unitCircle_of_criticalLine s
  · intro h
    unfold OnLeeYangCircle cayleyToFugacity at h
    rw [Complex.normSq_div] at h
    have hden : Complex.normSq (1 - s) ≠ 0 := by
      intro h0
      rw [h0] at h
      norm_num at h
    have hnorm : Complex.normSq s = Complex.normSq (1 - s) := by
      field_simp [hden] at h
      exact h
    unfold OnCriticalLine
    rw [Complex.normSq_apply, Complex.normSq_apply] at hnorm
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im] at hnorm
    nlinarith

/-- The Lee--Yang unit circle condition is equivalent to the critical line after Cayley. -/
@[simp]
theorem cayleyToFugacity_mem_unitCircle_iff_criticalLine
    (s : ℂ) :
    OnLeeYangCircle (cayleyToFugacity s) ↔ OnCriticalLine s := by
  simpa using (criticalLine_iff_cayley_unitCircle s).symm

/-- The signed squared-radius defect of the Cayley coordinate is controlled by
the signed real-part displacement from the critical line, divided by a positive
denominator. The pole `s = 1` is excluded because Lean's totalized division
maps it to zero. -/
theorem cayleyToFugacity_normSq_sub_one
    (s : ℂ) (hs : s ≠ 1) :
    Complex.normSq (cayleyToFugacity s) - 1 =
      (2 * s.re - 1) / Complex.normSq (1 - s) := by
  have hden : Complex.normSq (1 - s) ≠ 0 := by
    intro h
    have hz : (1 - s : ℂ) = 0 := Complex.normSq_eq_zero.mp h
    exact hs (sub_eq_zero.mp hz).symm
  have hnum : Complex.normSq s - Complex.normSq (1 - s) = 2 * s.re - 1 := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.one_re,
      Complex.sub_im, Complex.one_im]
    ring
  unfold cayleyToFugacity
  rw [Complex.normSq_div]
  rw [← hnum]
  field_simp [hden]

/-- Away from its pole, the right half-plane maps outside the unit disk under
`s ↦ s / (1-s)`, and the critical line is the boundary. -/
theorem cayleyToFugacity_normSq_gt_one_iff
    (s : ℂ) (hs : s ≠ 1) :
    1 < Complex.normSq (cayleyToFugacity s) ↔ (1 / 2 : ℝ) < s.re := by
  rw [← sub_pos, cayleyToFugacity_normSq_sub_one s hs]
  have hden : 0 < Complex.normSq (1 - s) :=
    Complex.normSq_pos.mpr (sub_ne_zero.mpr hs.symm)
  constructor
  · intro h
    have hsign := (div_pos_iff_of_pos_right hden).mp h
    linarith
  · intro h
    exact div_pos (by linarith) hden

/-- Away from its pole, the left half-plane maps inside the unit disk under
`s ↦ s / (1-s)`, and the critical line is the boundary. -/
theorem cayleyToFugacity_normSq_lt_one_iff
    (s : ℂ) (hs : s ≠ 1) :
    Complex.normSq (cayleyToFugacity s) < 1 ↔ s.re < (1 / 2 : ℝ) := by
  have hden : 0 < Complex.normSq (1 - s) :=
    Complex.normSq_pos.mpr (sub_ne_zero.mpr hs.symm)
  have hformula := cayleyToFugacity_normSq_sub_one s hs
  constructor
  · intro h
    have hsigned : Complex.normSq (cayleyToFugacity s) - 1 < 0 :=
      sub_lt_zero.mpr h
    have hquot : (2 * s.re - 1) / Complex.normSq (1 - s) < 0 := by
      rw [← hformula]
      exact hsigned
    have hnum : 2 * s.re - 1 < 0 := by
      have hmul := (div_lt_iff₀ hden).mp hquot
      simpa using hmul
    linarith
  · intro h
    have hnum : 2 * s.re - 1 < 0 := by linarith
    have hquot : (2 * s.re - 1) / Complex.normSq (1 - s) < 0 := by
      apply (div_lt_iff₀ hden).2
      simpa using hnum
    have hsigned : Complex.normSq (cayleyToFugacity s) - 1 < 0 := by
      rw [hformula]
      exact hquot
    exact sub_lt_zero.mp hsigned

theorem subset_cayley_unitCircle_iff_subset_criticalLine (S : Set ℂ) :
    (∀ s ∈ S, OnLeeYangCircle (cayleyToFugacity s)) ↔
      S ⊆ {s | OnCriticalLine s} := by
  constructor
  · intro h s hs
    exact (criticalLine_iff_cayley_unitCircle s).2 (h s hs)
  · intro h s hs
    exact (criticalLine_iff_cayley_unitCircle s).1 (h hs)

theorem cayleyImage_subset_unitCircle_iff (S : Set ℂ) :
    cayleyImage S ⊆ {z | OnLeeYangCircle z} ↔
      S ⊆ {s | OnCriticalLine s} := by
  constructor
  · intro h s hs
    exact (criticalLine_iff_cayley_unitCircle s).2 (h ⟨s, hs, rfl⟩)
  · intro h z hz
    rcases hz with ⟨s, hs, rfl⟩
    exact (criticalLine_iff_cayley_unitCircle s).1 (h hs)

theorem cayleyImage_subset_unitCircleSet_iff (S : Set ℂ) :
    cayleyImage S ⊆ unitCircleSet ↔
      S ⊆ {s | OnCriticalLine s} := by
  simpa [unitCircleSet] using cayleyImage_subset_unitCircle_iff S

/-- The finite Cayley chart never attains its projective endpoint. -/
theorem cayleyToFugacity_ne_neg_one (s : ℂ) :
    cayleyToFugacity s ≠ -1 := by
  by_cases hs : 1 - s = 0
  · simp [cayleyToFugacity, hs]
  · intro h
    have heq : s = (-1 : ℂ) * (1 - s) :=
      (div_eq_iff hs).mp h
    have hzero : (1 : ℂ) = 0 := by linear_combination heq
    exact one_ne_zero hzero

/-- The finite critical line parametrizes the punctured circle, not the
whole compact circle. The excluded point is the image of projective infinity. -/
theorem cayleyImage_criticalLine :
    cayleyImage {s | OnCriticalLine s} =
      {z | OnLeeYangCircle z ∧ z ≠ -1} := by
  ext z
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨(criticalLine_iff_cayley_unitCircle s).mp hs,
      cayleyToFugacity_ne_neg_one s⟩
  · rintro ⟨hz, hne⟩
    have hden : 1 + z ≠ 0 := by
      intro h
      apply hne
      linear_combination h
    have hinv := cayleyToFugacity_cayleyToTemperature z hden
    refine ⟨cayleyToTemperature z, ?_, hinv⟩
    apply (criticalLine_iff_cayley_unitCircle _).mpr
    rwa [hinv]

/--
The inverse Cayley transform maps the Lee--Yang unit circle back to the
critical line.

The hypothesis `z.re ≠ -1` excludes the point `z = -1`, where
`s = z / (1 + z)` is singular. On the unit circle this is the same excluded
endpoint of the Cayley chart.
-/
theorem cayleyToTemperature_mem_criticalLine_of_unitCircle
    (z : ℂ)
    (hz : OnLeeYangCircle z)
    (hre : z.re ≠ -1) :
    OnCriticalLine (cayleyToTemperature z) := by
  have hzs : Complex.normSq z = 1 := hz
  rw [Complex.normSq_apply] at hzs
  unfold OnCriticalLine cayleyToTemperature
  rw [Complex.div_re]
  have hnorm : Complex.normSq (1 + z) = 2 * (1 + z.re) := by
    simp [Complex.normSq_apply]
    nlinarith [hzs]
  have hnum : z.re * (1 + z.re) + z.im * z.im = 1 + z.re := by
    nlinarith [hzs]
  have hden : 2 * (1 + z.re) ≠ 0 := by
    intro h
    have : z.re = -1 := by
      linarith
    exact hre this
  have hden' : 1 + z.re ≠ 0 := by
    intro h
    have : z.re = -1 := by
      linarith
    exact hre this
  rw [hnorm]
  simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add]
  have hcombine :
      z.re * (1 + z.re) / (2 * (1 + z.re)) +
          z.im * z.im / (2 * (1 + z.re)) =
        (z.re * (1 + z.re) + z.im * z.im) / (2 * (1 + z.re)) := by
    ring
  rw [hcombine, hnum]
  field_simp [hden, hden']

/--
The Riemann reflection `s ↦ 1 - s` becomes fugacity inversion.

This is the exact algebraic form of the UV/IR or particle-hole dictionary in
the Cayley coordinate.
-/
theorem cayleyToFugacity_one_sub_eq_inv
    (s : ℂ) :
    cayleyToFugacity (1 - s) = (cayleyToFugacity s)⁻¹ := by
  unfold cayleyToFugacity
  by_cases hs : s = 0
  · simp [hs]
  by_cases h1s : 1 - s = 0
  · simp [h1s]
  field_simp [hs, h1s]
  ring

/-! ## Lee--Yang admissibility socket -/

/--
Data carrier for a possible Lee--Yang admissible determinant readout through
the Cayley transform.

Abstract circle localization and palindromic quadratic Lee--Yang stability are
proved below (`cayley_circle_localization_of_unitDisk_zeroFree`,
`palindromicQuadratic_zero_onLeeYangCircle`), while downstream
`LeeYangStabilityPacket` discharges the full multivariate finite prime-gas
witness. Any abstract carrier must still supply its completed-`xi` determinant
identification.
-/
@[socket_debt_tag]
structure LeeYangCayleyRiemannWitness
    (PartitionFunction CompletedXiReadout ZeroReadout : Type*) where
  partitionFunction : PartitionFunction
  completedXiReadout : CompletedXiReadout
  zeroReadout : ZeroReadout

/-! ## Prime-gas Lee--Yang approximation socket -/

/--
Finite-volume Lee--Yang approximation scheme for the completed
Riemann determinant in Cayley fugacity coordinates.

This records the data for connecting a finite-volume approximation scheme to a
completed-`xi` Cayley readout:

* each finite `Z N` is a genuine Lee--Yang polynomial;
* reciprocal symmetry must be proved in a concrete model;
* nonvanishing renormalization must be proved in a concrete model;
* convergence to the completed-`xi` Cayley readout is external to this carrier;
* absence of spurious zeros is external to this carrier.

This data carrier alone proves none of those model or limit obligations and
does not imply RH. The separate `LeeYangStabilityPacket` proves interior and
exterior zero-freeness for `multiPartition` when `0 < lam`; the uniform
circle-localization and Cayley pullback theorems below use that result. No
identification with completed `xi` or limiting zero theorem is asserted here.
-/
structure LeeYangPrimeApproximation
    (CompletedXiReadout : Type*) where
  /-- Finite-volume prime-gas partition polynomial in fugacity coordinates. -/
  Z : ℕ → Polynomial ℂ
  /-- Renormalization factor for the finite-volume determinant readout. -/
  renormalization : ℕ → ℂ → ℂ
  /-- The completed `xi` readout in Cayley fugacity coordinates. -/
  completedXiCayley : CompletedXiReadout

namespace LeeYangPrimeApproximation

variable {CompletedXiReadout : Type*}
variable (A : LeeYangPrimeApproximation CompletedXiReadout)

end LeeYangPrimeApproximation

section NativeLeeYangCircleLocalization

/-- Any function nonvanishing on both the open unit disk `|w|² < 1` and its exterior `1 < |w|²`
has all complex zeros strictly on `OnLeeYangCircle`. -/
theorem cayley_circle_localization_of_unitDisk_zeroFree (f : ℂ → ℂ)
    (hin : ∀ w : ℂ, Complex.normSq w < 1 → f w ≠ 0)
    (hout : ∀ w : ℂ, 1 < Complex.normSq w → f w ≠ 0)
    {z : ℂ} (hz : f z = 0) :
    OnLeeYangCircle z := by
  rcases lt_trichotomy (Complex.normSq z) 1 with hlt | heq | hgt
  · exact False.elim (hin z hlt hz)
  · exact heq
  · exact False.elim (hout z hgt hz)

/-- Any zero of an interior/exterior zero-free function away from `z = -1`
pulls back under `cayleyToTemperature` to `OnCriticalLine`. -/
theorem cayley_criticalLine_of_unitDisk_zeroFree (f : ℂ → ℂ)
    (hin : ∀ w : ℂ, Complex.normSq w < 1 → f w ≠ 0)
    (hout : ∀ w : ℂ, 1 < Complex.normSq w → f w ≠ 0)
    {z : ℂ} (hz : f z = 0) (hne : 1 + z ≠ 0) :
    OnCriticalLine (cayleyToTemperature z) := by
  have hcirc : OnLeeYangCircle z :=
    cayley_circle_localization_of_unitDisk_zeroFree f hin hout hz
  have hre : z.re ≠ -1 := by
    intro hre_eq
    have hnsq : Complex.normSq z = 1 := hcirc
    rw [Complex.normSq_apply, hre_eq] at hnsq
    have him2 : z.im * z.im = 0 := by linarith
    have him : z.im = 0 := mul_self_eq_zero.mp him2
    apply hne
    apply Complex.ext <;> simp [hre_eq, him]
  exact cayleyToTemperature_mem_criticalLine_of_unitCircle z hcirc hre

/-- **Palindromic Quadratic Lee--Yang Circle Theorem**:
for any real coupling `a : ℝ` in the ferromagnetic/critical strip `a² ≤ 4`, every root `z : ℂ`
of `(1 : ℂ) + (a : ℂ) * z + z ^ 2 = 0` lies on `OnLeeYangCircle z`. -/
theorem palindromicQuadratic_zero_onLeeYangCircle {a : ℝ} (ha : a ^ 2 ≤ 4)
    {z : ℂ} (hz : (1 : ℂ) + (a : ℂ) * z + z ^ 2 = 0) :
    OnLeeYangCircle z := by
  by_contra hnot
  have hz_ne : z ≠ 0 := by
    intro h0
    rw [h0] at hz
    norm_num at hz
  have hnsq_pos : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz_ne
  have hnsq_ne : Complex.normSq z ≠ 0 := hnsq_pos.ne'
  have hsum_real : z + z⁻¹ = -((a : ℝ) : ℂ) := by
    field_simp [hz_ne]
    linear_combination hz
  have him_sum : (z + z⁻¹).im = (-((a : ℝ) : ℂ)).im := congrArg Complex.im hsum_real
  have him_inv : (z⁻¹).im = -z.im / Complex.normSq z := by
    simp [Complex.inv_im]
  rw [Complex.add_im, him_inv, Complex.neg_im, Complex.ofReal_im, neg_zero] at him_sum
  have him_eq : z.im * (Complex.normSq z - 1) = 0 := by
    have hmul := congrArg (fun x : ℝ => x * Complex.normSq z) him_sum
    field_simp [hnsq_ne] at hmul
    linarith
  have him_zero : z.im = 0 := by
    rcases mul_eq_zero.mp him_eq with him0 | hns1
    · exact him0
    · exact False.elim (hnot (sub_eq_zero.mp hns1))
  have hz_real : (1 : ℝ) + a * z.re + z.re ^ 2 = 0 := by
    have hre := congrArg Complex.re hz
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, sub_zero, sq, him_zero, mul_zero, Complex.zero_re] at hre
    linarith
  have hsq_sum : (2 * z.re + a) ^ 2 + (4 - a ^ 2) = 0 := by linarith
  have h4a : 4 - a ^ 2 = 0 := by nlinarith [sq_nonneg (2 * z.re + a)]
  have h2z : 2 * z.re + a = 0 := by nlinarith
  have hnsq_one : Complex.normSq z = 1 := by
    rw [Complex.normSq_apply, him_zero, mul_zero, add_zero]
    nlinarith
  exact hnot hnsq_one

/-- Every root of a palindromic quadratic `(1 : ℂ) + (a : ℂ) * z + z ^ 2 = 0` with `a² ≤ 4`
away from `z = -1` maps to the Riemann critical line under `cayleyToTemperature`. -/
theorem palindromicQuadratic_zero_cayleyToTemperature_onCriticalLine {a : ℝ} (ha : a ^ 2 ≤ 4)
    {z : ℂ} (hz : (1 : ℂ) + (a : ℂ) * z + z ^ 2 = 0) (hne : 1 + z ≠ 0) :
    OnCriticalLine (cayleyToTemperature z) :=
  cayley_criticalLine_of_unitDisk_zeroFree (fun w => 1 + (a : ℂ) * w + w ^ 2)
    (fun _ hw heq => absurd (palindromicQuadratic_zero_onLeeYangCircle ha heq) (ne_of_lt hw))
    (fun _ hw heq => absurd (palindromicQuadratic_zero_onLeeYangCircle ha heq) (ne_of_gt hw))
    hz hne

end NativeLeeYangCircleLocalization

end InfoGeometry.Canonical.CayleyCriticalLineCircleBridge
