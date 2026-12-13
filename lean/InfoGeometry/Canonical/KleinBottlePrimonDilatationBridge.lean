/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.NumberTheory.ArithmeticFunction.Liouville
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import InfoGeometry.Canonical.CayleyCriticalLineCircleBridge
import InfoGeometry.Arithmetic.FermionicZetaSeries
import InfoGeometry.Arithmetic.KreinCenteredXiGlideBridge
import InfoGeometry.Arithmetic.RiemannXiCayleyZeroBridge
import InfoGeometry.Arithmetic.ActualRiemannXiSchwarzBridge
import InfoGeometry.Topology.KleinXiAutomorphyObstructionBridge
import InfoGeometry.Canonical.SouriauBivectorQuantizationDualFlat

/-!
# Klein-Bottle Krein Seam, Superalgebraic Primon Gas, Hyperbolic Dilatation Well, and EP₂ Normal Form

This owner file formalizes the four provable bridges linking:

1. **Two polarized punctured Riemann spheres glued at the Klein-bottle Krein throat**:
   Under the Cayley/Möbius chart `z = s / (1 - s)`, the punctured left half-plane
   `{Re(s) < 1/2} \ {0}` maps onto the punctured open unit disk `0 < |z| < 1`, the punctured
   right half-plane `{Re(s) > 1/2} \ {1}` maps onto the exterior `|z| > 1`, the antiunitary Krein
   involution `J(s) = 1 - conj s` acts on the Cayley sphere as circle inversion `z ↦ (conj z)⁻¹`,
   swaps the punctures `0 ↔ 1`, and fixes uniquely the critical throat `Re(s) = 1/2 ↔ |z| = 1`.
   The affine Klein glide `G_T(u, γ) = (-u, γ + T)` swaps the two polarized sheets, fixes the
   throat `u = 0` setwise, satisfies `G_T^2 = V_{2T}` and `det dG_T = -1`, and obstructs naive
   scalar descent unless `2T`-periodicity holds.
2. **Superalgebraic primon gas twisted-KMS readout `η_Dtilde(s) = ζ(2s) / ζ(s)`**:
   Realized constructively via the Liouville Dirichlet series `LSeries (liouville) s`:
   the divisor sum `∑ d ∣ n, λ(d)` equals the square indicator `1_□(n)` (and `1 * λ = 1_□` under
   Dirichlet convolution), the Euler factor `(1 + p^{-s})⁻¹ = (1 - p^{-s}) / (1 - p^{-2s})` yields
   `liouvilleZeta s = riemannZeta (2 * s) / riemannZeta s` and
   `fermionicZeta s * liouvilleZeta s = 1` on `Re(s) > 1`, and Mathlib's nonvanishing theorem on
   `Re ≥ 1` proves that `riemannZeta (2 * s) ≠ 0` everywhere on `Re(s) ≥ 1/2` (so no zero of `ζ(s)`
   in `Re(s) ≥ 1/2` can be cancelled by `ζ(2s)`).
3. **Hyperbolic Bregman dilatation well `V_p(u) = (1/2) (p^u - p^{-u})^2 = cosh(2 u ln p) - 1`**:
   Relates the mirror amplitude ratio `‖p^{-(1 - conj s)}‖ / ‖p^{-s}‖ = p^{2u}` to the symmetrized
   Bregman exponential excess `expCosh - 1`, proves strict positivity of `V_p''(u)` for `p ≥ 2`,
   and characterizes `u = 0` as the unique global minimum of `V_p` and of finite-prime sums
   `∑_{p ∈ S} V_p(u)`.
4. **Krein mirror zero-pairing and constructive `2 × 2` EP₂ pitchfork normal form**:
   Pairs off-throat zeros of `completedRiemannZeta` into distinct Krein mirror doublets
   `{s, 1 - conj s}` and exhibits an explicit `J`-self-adjoint `2 × 2` family `H(μ)` with unbroken
   real doublet (`μ > 0`), defective nilpotent EP₂ shear (`μ = 0`, matching `Mat2C.nullShear2`),
   and broken complex-conjugate doublet (`μ < 0`).

This module does **not** assert or prove the Riemann Hypothesis, Weil positivity, or positivity of a
global Hilbert–Pólya/Krein inner product; those remain explicitly outside its scope.
-/

noncomputable section

open Complex Real Filter
open scoped BigOperators Topology LSeries.notation ArithmeticFunction
open InfoGeometry.Canonical.CayleyCriticalLineCircleBridge
open InfoGeometry.Arithmetic.FermionicZetaSeries
open InfoGeometry.Arithmetic.KreinCenteredXiGlideBridge
open InfoGeometry.Arithmetic.RiemannXiCayleyZeroBridge
open InfoGeometry.Arithmetic.ActualRiemannXiSchwarzBridge
open InfoGeometry.Canonical.HolographicSouriauClosure
open InfoGeometry.Topology.KleinXiAutomorphyObstructionBridge
open InfoGeometry.Canonical.SouriauBivectorQuantizationDualFlat

namespace InfoGeometry.Canonical.KleinBottlePrimonDilatationBridge

-- ============================================================================
-- SECTION 1: Polarized Punctured Spheres, Circle Inversion, and Klein Throat
-- ============================================================================

section PolarizedSpheresAndKleinThroat

/-- Antiunitary Krein critical-line mirror `s ↦ 1 - conj s`. -/
def kreinMirror (s : ℂ) : ℂ :=
  1 - starRingEnd ℂ s

/-- Positively polarized half-plane (`Re(s) > 1/2`) punctured at the zeta pole `s = 1`. -/
def polarizedPlusPunctured : Set ℂ :=
  {s : ℂ | (1 / 2 : ℝ) < s.re ∧ s ≠ 1}

/-- Negatively polarized half-plane (`Re(s) < 1/2`) punctured at `s = 0`. -/
def polarizedMinusPunctured : Set ℂ :=
  {s : ℂ | s.re < (1 / 2 : ℝ) ∧ s ≠ 0}

/-- Riemann-sphere inversion `z ↦ (conj z)⁻¹` across the Lee–Yang unit circle. -/
def circleInversion (z : ℂ) : ℂ :=
  (starRingEnd ℂ z)⁻¹

/-- Centered Klein-bottle strip parameter `s(u, γ) = (1/2 + u) + i γ`. -/
def kleinParam (u γ : ℝ) : ℂ :=
  (((1 / 2 : ℝ) + u : ℝ) : ℂ) + (γ : ℂ) * Complex.I

/-- Linear derivative part of the orientation-reversing Klein glide `(u, γ) ↦ (-u, γ + T)`. -/
def kleinGlideLinearPart : Mat2C ℝ :=
  ⟨-1, 0, 0, 1⟩

theorem kreinMirror_eq_antiunitaryCriticalReflection (s : ℂ) :
    kreinMirror s =
      InfoGeometry.Arithmetic.ZetaCoordinateSymmetry.antiunitaryCriticalReflection s := by
  unfold kreinMirror
  unfold InfoGeometry.Arithmetic.ZetaCoordinateSymmetry.antiunitaryCriticalReflection
  rfl

@[simp]
theorem kreinMirror_re (s : ℂ) : (kreinMirror s).re = 1 - s.re := by
  unfold kreinMirror
  rw [Complex.sub_re, Complex.one_re, Complex.conj_re]

@[simp]
theorem kreinMirror_im (s : ℂ) : (kreinMirror s).im = s.im := by
  unfold kreinMirror
  rw [Complex.sub_im, Complex.one_im, Complex.conj_im, zero_sub, neg_neg]

theorem kreinMirror_involutive (s : ℂ) : kreinMirror (kreinMirror s) = s := by
  apply Complex.ext
  · rw [kreinMirror_re, kreinMirror_re]
    ring
  · rw [kreinMirror_im, kreinMirror_im]

theorem kreinMirror_zero : kreinMirror 0 = 1 := by
  unfold kreinMirror
  rw [map_zero, sub_zero]

theorem kreinMirror_one : kreinMirror 1 = 0 := by
  unfold kreinMirror
  rw [map_one, sub_self]

theorem kreinMirror_fixed_iff_onCriticalLine (s : ℂ) :
    kreinMirror s = s ↔ OnCriticalLine s := by
  unfold OnCriticalLine
  constructor
  · intro h
    have hre := congrArg Complex.re h
    rw [kreinMirror_re] at hre
    linarith
  · intro hre
    apply Complex.ext
    · rw [kreinMirror_re]
      linarith
    · exact kreinMirror_im s

theorem kreinMirror_maps_plus_to_minus {s : ℂ} (hs : s ∈ polarizedPlusPunctured) :
    kreinMirror s ∈ polarizedMinusPunctured := by
  rcases hs with ⟨hre, hs1⟩
  refine ⟨?_, ?_⟩
  · rw [kreinMirror_re]
    linarith
  · intro hzero
    have h1 := congrArg kreinMirror hzero
    rw [kreinMirror_involutive, kreinMirror_zero] at h1
    exact hs1 h1

theorem kreinMirror_maps_minus_to_plus {s : ℂ} (hs : s ∈ polarizedMinusPunctured) :
    kreinMirror s ∈ polarizedPlusPunctured := by
  rcases hs with ⟨hre, hs0⟩
  refine ⟨?_, ?_⟩
  · rw [kreinMirror_re]
    linarith
  · intro hone
    have h0 := congrArg kreinMirror hone
    rw [kreinMirror_involutive, kreinMirror_one] at h0
    exact hs0 h0

theorem cayley_maps_minusPunctured_to_puncturedDisk {s : ℂ}
    (hs : s ∈ polarizedMinusPunctured) :
    0 < Complex.normSq (cayleyToFugacity s) ∧ Complex.normSq (cayleyToFugacity s) < 1 := by
  rcases hs with ⟨hre, hs0⟩
  have hs1 : s ≠ 1 := by
    intro h
    rw [h, Complex.one_re] at hre
    norm_num at hre
  have hden : (1 - s : ℂ) ≠ 0 := sub_ne_zero.mpr hs1.symm
  have hz0 : cayleyToFugacity s ≠ 0 := by
    unfold cayleyToFugacity
    exact div_ne_zero hs0 hden
  refine ⟨Complex.normSq_pos.mpr hz0, ?_⟩
  exact (cayleyToFugacity_normSq_lt_one_iff s hs1).mpr hre

theorem cayley_maps_plusPunctured_to_exterior {s : ℂ}
    (hs : s ∈ polarizedPlusPunctured) :
    1 < Complex.normSq (cayleyToFugacity s) := by
  rcases hs with ⟨hre, hs1⟩
  exact (cayleyToFugacity_normSq_gt_one_iff s hs1).mpr hre

theorem cayley_kreinMirror_eq_circleInversion (s : ℂ) :
    cayleyToFugacity (kreinMirror s) = circleInversion (cayleyToFugacity s) := by
  unfold cayleyToFugacity kreinMirror circleInversion
  rw [map_div₀, map_sub, map_one, inv_div, sub_sub_cancel]

theorem circleInversion_involutive (z : ℂ) : circleInversion (circleInversion z) = z := by
  unfold circleInversion
  rw [map_inv₀, inv_inv]
  exact Complex.conj_conj z

theorem circleInversion_fixed_iff_onLeeYangCircle {z : ℂ} (hz : z ≠ 0) :
    circleInversion z = z ↔ OnLeeYangCircle z := by
  unfold circleInversion OnLeeYangCircle
  have hconj : starRingEnd ℂ z ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hz
  have hmul : z * starRingEnd ℂ z = (Complex.normSq z : ℂ) := Complex.mul_conj z
  constructor
  · intro h
    have hmul_eq : z * starRingEnd ℂ z = 1 := by
      calc
        z * starRingEnd ℂ z = (starRingEnd ℂ z)⁻¹ * starRingEnd ℂ z := by nth_rw 1 [← h]
        _ = 1 := inv_mul_cancel₀ hconj
    rw [hmul] at hmul_eq
    have hre := congrArg Complex.re hmul_eq
    rw [Complex.ofReal_re, Complex.one_re] at hre
    exact hre
  · intro hnorm
    have hmul_eq : z * starRingEnd ℂ z = 1 := by
      rw [hmul, hnorm, Complex.ofReal_one]
    exact (eq_inv_of_mul_eq_one_left hmul_eq).symm

theorem kleinParam_re (u γ : ℝ) : (kleinParam u γ).re = (1 / 2 : ℝ) + u := by
  unfold kleinParam
  rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
    Complex.ofReal_im, Complex.I_im]
  ring

theorem kleinParam_im (u γ : ℝ) : (kleinParam u γ).im = γ := by
  unfold kleinParam
  rw [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
    Complex.ofReal_im, Complex.I_re]
  ring

theorem kreinMirror_kleinParam (u γ : ℝ) :
    kreinMirror (kleinParam u γ) = kleinParam (-u) γ := by
  apply Complex.ext
  · rw [kreinMirror_re, kleinParam_re, kleinParam_re]
    ring
  · rw [kreinMirror_im, kleinParam_im, kleinParam_im]

theorem affineGlide_swaps_polarized_sheets (T : ℝ)
    (p : InfoGeometry.Topology.ZetaCenteredCoordinate.ZetaFlowPoint) :
    (0 < p.u ↔ (affineGlide T p).u < 0) ∧
      (p.u < 0 ↔ 0 < (affineGlide T p).u) ∧
      (p.u = 0 ↔ (affineGlide T p).u = 0) := by
  rw [affineGlide_apply_u]
  refine ⟨?_, ?_, ?_⟩
  · constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith

theorem kleinGlideLinearPart_sq :
    kleinGlideLinearPart * kleinGlideLinearPart = (1 : Mat2C ℝ) := by
  ext
  · change (-1 : ℝ) * (-1) + 0 * 0 = 1
    ring
  · change (-1 : ℝ) * 0 + 0 * 1 = 0
    ring
  · change (0 : ℝ) * (-1) + 1 * 0 = 0
    ring
  · change (0 : ℝ) * 0 + 1 * 1 = 1
    ring

theorem kleinGlideLinearPart_det :
    kleinGlideLinearPart.m00 * kleinGlideLinearPart.m11 -
      kleinGlideLinearPart.m01 * kleinGlideLinearPart.m10 = (-1 : ℝ) := by
  change (-1 : ℝ) * 1 - 0 * 0 = -1
  ring

theorem klein_glide_periodicity_obstruction {α : Type*} (T : ℝ)
    (F : InfoGeometry.Topology.ZetaCenteredCoordinate.ZetaFlowPoint → α)
    (hF : ScalarGlideInvariant T F) (τ : ℝ) :
    F (criticalCore (τ + 2 * T)) = F (criticalCore τ) := by
  exact scalarGlideInvariant_implies_vertical_periodicity_on_core T F τ hF

theorem klein_glide_vertical_coordinate_obstructed (T : ℝ) (hT : T ≠ 0) :
    ¬ ScalarGlideInvariant T
      (fun p : InfoGeometry.Topology.ZetaCenteredCoordinate.ZetaFlowPoint => p.tau) := by
  exact verticalCoordinate_not_scalarGlideInvariant T hT

end PolarizedSpheresAndKleinThroat

-- ============================================================================
-- SECTION 2: Superalgebraic Primon Gas η_Dtilde(s) = ζ(2s) / ζ(s)
-- ============================================================================

section SuperalgebraicPrimonGas

/-- Complexified Liouville coefficient `λ(n) = (-1)^{Ω(n)}`. -/
def liouvilleCoeff (n : ℕ) : ℂ :=
  (ArithmeticFunction.liouville n : ℂ)

/-- Superalgebraic primon twisted-KMS L-series `L(λ, s)`. -/
def liouvilleZeta (s : ℂ) : ℂ :=
  LSeries liouvilleCoeff s

/-- Arithmetic indicator of nonzero perfect squares in `ℤ`. -/
def squareIndicatorInt : ArithmeticFunction ℤ where
  toFun n := if n = 0 then 0 else if IsSquare n then 1 else 0
  map_zero' := rfl

theorem liouville_prime {p : ℕ} (hp : p.Prime) :
    ArithmeticFunction.liouville p = -1 := by
  rw [ArithmeticFunction.liouville_apply hp.ne_zero, ArithmeticFunction.cardFactors_apply_prime hp,
    pow_one]

theorem liouville_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ArithmeticFunction.liouville (p ^ e) = (-1 : ℤ) ^ e := by
  rw [ArithmeticFunction.liouville_apply (pow_ne_zero e hp.ne_zero),
    ArithmeticFunction.cardFactors_apply_prime_pow hp]

private theorem isSquare_iff_forall_even_factorization {n : ℕ} (hn : n ≠ 0) :
    IsSquare n ↔ ∀ p : ℕ, Even (n.factorization p) := by
  constructor
  · rintro ⟨r, rfl⟩ p
    have hr : r ≠ 0 := by
      intro h
      rw [h, mul_zero] at hn
      exact hn rfl
    rw [Nat.factorization_mul hr hr, Finsupp.add_apply, ← two_mul]
    exact even_two_mul (r.factorization p)
  · intro hev
    let r : ℕ := ∏ p ∈ n.factorization.support, p ^ (n.factorization p / 2)
    refine ⟨r, ?_⟩
    have hr_mul :
        r * r = ∏ p ∈ n.factorization.support, p ^ (2 * (n.factorization p / 2)) := by
      dsimp [r]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p _ => ?_
      rw [two_mul, pow_add]
    have hexp :
        (∏ p ∈ n.factorization.support, p ^ (2 * (n.factorization p / 2))) =
          ∏ p ∈ n.factorization.support, p ^ (n.factorization p) := by
      refine Finset.prod_congr rfl fun p _ => ?_
      rcases hev p with ⟨k, hk⟩
      have hdiv : 2 * (n.factorization p / 2) = n.factorization p := by omega
      rw [hdiv]
    calc
      n = n.factorization.prod (fun p e => p ^ e) := (Nat.prod_factorization_pow_eq_self hn).symm
      _ = ∏ p ∈ n.factorization.support, p ^ (n.factorization p) := rfl
      _ = r * r := (hr_mul.trans hexp).symm

private theorem isSquare_mul_of_coprime {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hmn : Nat.Coprime m n) :
    IsSquare (m * n) ↔ IsSquare m ∧ IsSquare n := by
  rw [isSquare_iff_forall_even_factorization (mul_ne_zero hm hn),
    isSquare_iff_forall_even_factorization hm, isSquare_iff_forall_even_factorization hn]
  constructor
  · intro h
    refine ⟨fun p => ?_, fun p => ?_⟩
    · by_cases hmp : p ∈ m.primeFactors
      · have hnp0 : n.factorization p = 0 := by
          have hnot : p ∉ n.primeFactors := Finset.disjoint_left.mp hmn.disjoint_primeFactors hmp
          rw [← Nat.support_factorization] at hnot
          exact Finsupp.notMem_support_iff.mp hnot
        have hp := h p
        rw [Nat.factorization_mul hm hn, Finsupp.add_apply, hnp0, add_zero] at hp
        exact hp
      · rw [← Nat.support_factorization] at hmp
        rw [Finsupp.notMem_support_iff.mp hmp]
        exact ⟨0, rfl⟩
    · by_cases hnp : p ∈ n.primeFactors
      · have hmp0 : m.factorization p = 0 := by
          have hnot : p ∉ m.primeFactors := Finset.disjoint_right.mp hmn.disjoint_primeFactors hnp
          rw [← Nat.support_factorization] at hnot
          exact Finsupp.notMem_support_iff.mp hnot
        have hp := h p
        rw [Nat.factorization_mul hm hn, Finsupp.add_apply, hmp0, zero_add] at hp
        exact hp
      · rw [← Nat.support_factorization] at hnp
        rw [Finsupp.notMem_support_iff.mp hnp]
        exact ⟨0, rfl⟩
  · rintro ⟨hm_ev, hn_ev⟩ p
    rw [Nat.factorization_mul hm hn, Finsupp.add_apply]
    exact (hm_ev p).add (hn_ev p)

theorem isMultiplicative_squareIndicatorInt :
    squareIndicatorInt.IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨?_, ?_⟩
  · have h1 : IsSquare (1 : ℕ) := ⟨1, mul_one 1⟩
    change (if (1 : ℕ) = 0 then (0 : ℤ) else if IsSquare (1 : ℕ) then 1 else 0) = 1
    simp [h1]
  · intro m n hm hn hmn
    have hmn0 : m * n ≠ 0 := mul_ne_zero hm hn
    change (if m * n = 0 then (0 : ℤ) else if IsSquare (m * n) then 1 else 0) =
      (if m = 0 then (0 : ℤ) else if IsSquare m then 1 else 0) *
        (if n = 0 then (0 : ℤ) else if IsSquare n then 1 else 0)
    have hsq := isSquare_mul_of_coprime hm hn hmn
    by_cases hms : IsSquare m <;> by_cases hns : IsSquare n
    · have hmns : IsSquare (m * n) := hsq.mpr ⟨hms, hns⟩
      simp [hmn0, hm, hn, hmns, hms, hns]
    · have hmns : ¬ IsSquare (m * n) := fun h => hns (hsq.mp h).2
      simp [hmn0, hm, hn, hmns, hms, hns]
    · have hmns : ¬ IsSquare (m * n) := fun h => hms (hsq.mp h).1
      simp [hmn0, hm, hn, hmns, hms, hns]
    · have hmns : ¬ IsSquare (m * n) := fun h => hms (hsq.mp h).1
      simp [hmn0, hm, hn, hmns, hms, hns]

private theorem prime_pow_isSquare_iff {p : ℕ} (hp : p.Prime) (e : ℕ) :
    IsSquare (p ^ e) ↔ Even e := by
  rw [isSquare_iff_forall_even_factorization (pow_ne_zero e hp.ne_zero)]
  constructor
  · intro h
    have hq := h p
    rw [Nat.Prime.factorization_pow hp, Finsupp.single_eq_same] at hq
    exact hq
  · intro hev q
    rw [Nat.Prime.factorization_pow hp]
    by_cases hqp : p = q
    · subst hqp
      rw [Finsupp.single_eq_same]
      exact hev
    · rw [Finsupp.single_eq_of_ne (Ne.symm hqp)]
      exact ⟨0, rfl⟩

private theorem sum_range_neg_one_pow (e : ℕ) :
    (∑ i ∈ Finset.range (e + 1), (-1 : ℤ) ^ i) = if Even e then 1 else 0 := by
  induction e with
  | zero =>
    rw [Finset.sum_range_one, pow_zero]
    simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases hk : Even k
    · have hk1 : ¬ Even (k + 1) := by
        rw [Nat.even_add_one]
        exact fun h => h hk
      have hpow : (-1 : ℤ) ^ (k + 1) = -1 := by
        rw [pow_succ, hk.neg_one_pow, one_mul]
      simp [hk, hk1, hpow]
    · have hk1 : Even (k + 1) := by
        rw [Nat.even_add_one]
        exact hk
      have hk_odd : Odd k := Nat.not_even_iff_odd.mp hk
      have hpow : (-1 : ℤ) ^ (k + 1) = 1 := by
        rw [pow_succ, hk_odd.neg_one_pow]
        norm_num
      simp [hk, hk1, hpow]

theorem liouville_mul_zeta_eq_squareIndicatorInt :
    (ArithmeticFunction.liouville * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) =
      squareIndicatorInt := by
  have hmultF :
      (ArithmeticFunction.liouville * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)).IsMultiplicative :=
    ArithmeticFunction.isMultiplicative_liouville.mul ArithmeticFunction.isMultiplicative_zeta.natCast
  rw [ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _ hmultF squareIndicatorInt
    isMultiplicative_squareIndicatorInt]
  intro p e hp
  rw [ArithmeticFunction.coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp]
  have hsum :
      (∑ i ∈ Finset.range (e + 1), ArithmeticFunction.liouville (p ^ i)) =
        ∑ i ∈ Finset.range (e + 1), (-1 : ℤ) ^ i := by
    refine Finset.sum_congr rfl fun i _ => liouville_prime_pow hp i
  rw [hsum, sum_range_neg_one_pow e]
  change (if Even e then (1 : ℤ) else 0) =
    if p ^ e = 0 then 0 else if IsSquare (p ^ e) then 1 else 0
  have hpe0 : p ^ e ≠ 0 := pow_ne_zero e hp.ne_zero
  simp only [hpe0, ↓reduceIte, prime_pow_isSquare_iff hp e]

/-- For every nonzero natural number `n`, `∑_{d ∣ n} λ(d)` equals `1` if `n` is a square and
`0` otherwise. -/
theorem liouville_divisor_sum_eq_squareIndicator {n : ℕ} (hn : n ≠ 0) :
    (∑ d ∈ n.divisors, ArithmeticFunction.liouville d) = if IsSquare n then 1 else 0 := by
  have heval := congrArg (fun f : ArithmeticFunction ℤ => f n)
    liouville_mul_zeta_eq_squareIndicatorInt
  rw [ArithmeticFunction.coe_mul_zeta_apply] at heval
  change (∑ d ∈ n.divisors, ArithmeticFunction.liouville d) =
    if n = 0 then (0 : ℤ) else if IsSquare n then 1 else 0 at heval
  simpa [hn] using heval

theorem liouvilleCoeff_zero : liouvilleCoeff 0 = 0 := by
  unfold liouvilleCoeff
  rw [ArithmeticFunction.map_zero, Int.cast_zero]

theorem liouvilleCoeff_one : liouvilleCoeff 1 = 1 := by
  unfold liouvilleCoeff
  rw [ArithmeticFunction.liouville_apply_one, Int.cast_one]

theorem liouvilleCoeff_norm_le_one (n : ℕ) : ‖liouvilleCoeff n‖ ≤ 1 := by
  unfold liouvilleCoeff
  rcases eq_or_ne n 0 with rfl | hn
  · rw [ArithmeticFunction.map_zero, Int.cast_zero, norm_zero]
    exact zero_le_one
  · rw [ArithmeticFunction.liouville_apply hn, Int.cast_pow, Int.cast_neg, Int.cast_one,
      norm_pow, norm_neg, norm_one, one_pow]

theorem liouvilleCoeff_mul (m n : ℕ) :
    liouvilleCoeff (m * n) = liouvilleCoeff m * liouvilleCoeff n := by
  unfold liouvilleCoeff
  rw [ArithmeticFunction.liouville_apply_mul, Int.cast_mul]

theorem liouvilleZeta_summable {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable liouvilleCoeff s :=
  LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ => liouvilleCoeff_norm_le_one n) hs

private theorem liouvilleTerm_zero (s : ℂ) : LSeries.term liouvilleCoeff s 0 = 0 :=
  LSeries.term_zero liouvilleCoeff s

private theorem liouvilleTerm_one (s : ℂ) : LSeries.term liouvilleCoeff s 1 = 1 := by
  rw [LSeries.term_of_ne_zero one_ne_zero, liouvilleCoeff_one, Nat.cast_one, one_cpow, div_one]

private theorem liouvilleTerm_mul (s : ℂ) (m n : ℕ) :
    LSeries.term liouvilleCoeff s (m * n) =
      LSeries.term liouvilleCoeff s m * LSeries.term liouvilleCoeff s n := by
  rcases eq_or_ne m 0 with rfl | hm
  · rw [zero_mul, liouvilleTerm_zero, zero_mul]
  rcases eq_or_ne n 0 with rfl | hn
  · rw [mul_zero, liouvilleTerm_zero, mul_zero]
  have hmn0 : m * n ≠ 0 := mul_ne_zero hm hn
  rw [LSeries.term_of_ne_zero hmn0, LSeries.term_of_ne_zero hm, LSeries.term_of_ne_zero hn,
    liouvilleCoeff_mul, Nat.cast_mul, Complex.natCast_mul_natCast_cpow, div_mul_div_comm]

private theorem liouvilleTerm_prime (s : ℂ) {p : ℕ} (hp : p.Prime) :
    LSeries.term liouvilleCoeff s p = -(p : ℂ) ^ (-s) := by
  rw [LSeries.term_of_ne_zero hp.ne_zero]
  unfold liouvilleCoeff
  rw [liouville_prime hp, Int.cast_neg, Int.cast_one, Complex.cpow_neg, div_eq_mul_inv,
    neg_one_mul]

private theorem neg_prime_cpow_norm_lt_one {s : ℂ} (hs : 1 < s.re) {p : ℕ} (hp : p.Prime) :
    ‖-(p : ℂ) ^ (-s)‖ < 1 := by
  rw [norm_neg, Complex.norm_natCast_cpow_of_pos hp.pos]
  have hre : (-s).re < 0 := by
    rw [Complex.neg_re]
    linarith [hs]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) hre

private theorem one_add_prime_cpow_ne_zero {s : ℂ} (hs : 1 < s.re) {p : ℕ} (hp : p.Prime) :
    1 + (p : ℂ) ^ (-s) ≠ 0 := by
  intro h
  have heq : -(p : ℂ) ^ (-s) = 1 := by
    linear_combination -h
  have hlt := neg_prime_cpow_norm_lt_one hs hp
  rw [heq, norm_one] at hlt
  exact lt_irrefl (1 : ℝ) hlt

private theorem liouvilleTerm_prime_pow (s : ℂ) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    LSeries.term liouvilleCoeff s (p ^ e) = (-(p : ℂ) ^ (-s)) ^ e := by
  induction e with
  | zero =>
    rw [pow_zero, pow_zero, liouvilleTerm_one s]
  | succ k ih =>
    rw [pow_succ, pow_succ, liouvilleTerm_mul s, ih, liouvilleTerm_prime s hp]

private theorem tsum_liouvilleTerm_prime_pow {s : ℂ} (hs : 1 < s.re) {p : ℕ}
    (hp : p.Prime) :
    (∑' e : ℕ, LSeries.term liouvilleCoeff s (p ^ e)) = (1 + (p : ℂ) ^ (-s))⁻¹ := by
  have hfun :
      (fun e : ℕ => LSeries.term liouvilleCoeff s (p ^ e)) =
        fun e : ℕ => (-(p : ℂ) ^ (-s)) ^ e :=
    funext fun e => liouvilleTerm_prime_pow s hp e
  rw [hfun, tsum_geometric_of_norm_lt_one (neg_prime_cpow_norm_lt_one hs hp), sub_neg_eq_add]

/-- Euler product identity `(1 + p^{-s})⁻¹ = (1 - p^{-s}) / (1 - p^{-2s})` for a prime `p`. -/
theorem liouville_eulerFactor_identity {s : ℂ} (hs : 1 < s.re) (p : Nat.Primes) :
    (1 - ((p : ℕ) : ℂ) ^ (-(2 * s)))⁻¹ / (1 - ((p : ℕ) : ℂ) ^ (-s))⁻¹ =
      (1 + ((p : ℕ) : ℂ) ^ (-s))⁻¹ := by
  have hp0 : ((p : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.prop.ne_zero
  have h2 : ((p : ℕ) : ℂ) ^ (-(2 * s)) = ((p : ℕ) : ℂ) ^ (-s) * ((p : ℕ) : ℂ) ^ (-s) := by
    rw [← Complex.cpow_add _ _ hp0]
    ring_nf
  have hsub : 1 - ((p : ℕ) : ℂ) ^ (-s) ≠ 0 := Complex.one_sub_prime_cpow_ne_zero p.prop hs
  have hadd : 1 + ((p : ℕ) : ℂ) ^ (-s) ≠ 0 := one_add_prime_cpow_ne_zero hs p.prop
  have hdiff :
      1 - ((p : ℕ) : ℂ) ^ (-s) * ((p : ℕ) : ℂ) ^ (-s) =
        (1 - ((p : ℕ) : ℂ) ^ (-s)) * (1 + ((p : ℕ) : ℂ) ^ (-s)) := by
    ring
  rw [h2, hdiff, div_eq_mul_inv, inv_inv, mul_inv_rev]
  field_simp [hsub, hadd]

/-- Euler product representation `∏_p (1 + p^{-s})⁻¹ = L(λ, s)` on `1 < s.re`. -/
theorem liouvilleZeta_eulerProduct_hasProd {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes => (1 + ((p : ℕ) : ℂ) ^ (-s))⁻¹) (liouvilleZeta s) := by
  have hnorm : Summable (fun n : ℕ => ‖LSeries.term liouvilleCoeff s n‖) :=
    (liouvilleZeta_summable hs).norm
  have heul := EulerProduct.eulerProduct_hasProd (liouvilleTerm_one s)
    (fun {_ _} _ => liouvilleTerm_mul s _ _) hnorm (liouvilleTerm_zero s)
  have heul' :
      HasProd (fun p : Nat.Primes => ∑' e : ℕ, LSeries.term liouvilleCoeff s ((p : ℕ) ^ e))
        (liouvilleZeta s) := heul
  have hfun :
      (fun p : Nat.Primes => ∑' e : ℕ, LSeries.term liouvilleCoeff s ((p : ℕ) ^ e)) =
        fun p : Nat.Primes => (1 + ((p : ℕ) : ℂ) ^ (-s))⁻¹ :=
    funext fun p => tsum_liouvilleTerm_prime_pow hs p.prop
  rwa [hfun] at heul'

/-- Twisted-KMS superalgebraic primon partition function on `1 < s.re`:
`η_Dtilde(s) = L(λ, s) = ζ(2s) / ζ(s)`. -/
theorem liouvilleZeta_eq_riemannZeta_two_div {s : ℂ} (hs : 1 < s.re) :
    liouvilleZeta s = riemannZeta (2 * s) / riemannZeta s := by
  have hs2 : 1 < (2 * s).re := by
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
    linarith [hs]
  have h2 := riemannZeta_eulerProduct_hasProd hs2
  have h1 := riemannZeta_eulerProduct_hasProd hs
  have hne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs
  have hdiv :
      HasProd (fun p : Nat.Primes => (1 + ((p : ℕ) : ℂ) ^ (-s))⁻¹)
        (riemannZeta (2 * s) / riemannZeta s) := by
    simpa only [liouville_eulerFactor_identity hs] using h2.div₀ h1 hne
  exact (liouvilleZeta_eulerProduct_hasProd hs).unique hdiv

theorem liouvilleZeta_mul_riemannZeta {s : ℂ} (hs : 1 < s.re) :
    liouvilleZeta s * riemannZeta s = riemannZeta (2 * s) := by
  rw [liouvilleZeta_eq_riemannZeta_two_div hs,
    div_mul_cancel₀ _ (riemannZeta_ne_zero_of_one_lt_re hs)]

/-- Reciprocity between the fermionic zeta series `Z_f(s) = ζ(s)/ζ(2s)` and the twisted
superalgebraic Liouville partition function `η_Dtilde(s) = ζ(2s)/ζ(s)` on `1 < s.re`. -/
theorem fermionicZeta_mul_liouvilleZeta {s : ℂ} (hs : 1 < s.re) :
    fermionicZeta s * liouvilleZeta s = 1 := by
  have hs2 : 1 < (2 * s).re := by
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
    linarith [hs]
  have hne1 : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs
  have hne2 : riemannZeta (2 * s) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs2
  rw [fermionicZeta_eq_riemannZeta_div hs, liouvilleZeta_eq_riemannZeta_two_div hs]
  field_simp [hne1, hne2]

/-- **Non-cancellation on the closed `+`-polarized half-plane `Re(s) ≥ 1/2`**:
By Hadamard–de la Vallée Poussin (`riemannZeta_ne_zero_of_one_le_re`), `ζ(2s) ≠ 0` everywhere
on `Re(s) ≥ 1/2`. -/
theorem riemannZeta_two_mul_ne_zero_of_half_le_re {s : ℂ}
    (hs : (1 / 2 : ℝ) ≤ s.re) :
    riemannZeta (2 * s) ≠ 0 := by
  have hs2 : 1 ≤ (2 * s).re := by
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
    linarith [hs]
  exact riemannZeta_ne_zero_of_one_le_re hs2

/-- Away from `s = 1/2`, the numerator `ζ(2s)` of `η_Dtilde(s) = ζ(2s)/ζ(s)` is holomorphic and
nonvanishing on `Re(s) ≥ 1/2`. -/
theorem riemannZeta_two_mul_differentiableAt_and_ne_zero {s : ℂ}
    (hs : (1 / 2 : ℝ) ≤ s.re) (hs_ne : s ≠ (1 / 2 : ℂ)) :
    DifferentiableAt ℂ riemannZeta (2 * s) ∧ riemannZeta (2 * s) ≠ 0 := by
  have h2ne1 : 2 * s ≠ 1 := by
    intro h
    apply hs_ne
    linear_combination (1 / 2 : ℂ) * h
  exact ⟨differentiableAt_riemannZeta h2ne1, riemannZeta_two_mul_ne_zero_of_half_le_re hs⟩

/-- Any zeta zero `s` with `Re(s) ≥ 1/2` gives an uncancelled denominator zero of `ζ(2s)/ζ(s)`:
`ζ(2s) ≠ 0` while `ζ(s) = 0`. -/
theorem primon_twisted_kms_uncancelled_zero_of_half_le_re {s : ℂ}
    (hs : (1 / 2 : ℝ) ≤ s.re) (hz : riemannZeta s = 0) :
    riemannZeta (2 * s) ≠ 0 ∧ riemannZeta s = 0 :=
  ⟨riemannZeta_two_mul_ne_zero_of_half_le_re hs, hz⟩

end SuperalgebraicPrimonGas

-- ============================================================================
-- SECTION 3: Hyperbolic Bregman Dilatation Well V_p(u) = cosh(2 u ln p) - 1
-- ============================================================================

section HyperbolicDilatationWell

/-- Standard commutative real exponential algebra witnessing `ExpAlgebra ℝ ℝ`. -/
def realExpAlgebra : ExpAlgebra ℝ ℝ where
  exp := Real.exp
  exp_zero := Real.exp_zero
  exp_add_comm x y _ := Real.exp_add x y

/-- Primon dilatation mismatch potential `V_p(u) = (1/2) (p^u - p^{-u})^2`. -/
def primonDilatationPotential (p : ℕ) (u : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((p : ℝ) ^ u - (p : ℝ) ^ (-u)) ^ 2

/-- Collective dilatation potential across a finite prime register `S`. -/
def collectiveDilatationPotential (S : Finset ℕ) (u : ℝ) : ℝ :=
  ∑ p ∈ S, primonDilatationPotential p u

theorem primon_mode_norm_eq_rpow {p : ℕ} (hp : 0 < p) (u γ : ℝ) :
    ‖(p : ℂ) ^ (-(kleinParam u γ))‖ = (p : ℝ) ^ (-(1 / 2 : ℝ) - u) := by
  have _ := γ
  have hre : (-(kleinParam u γ)).re = -(1 / 2 : ℝ) - u := by
    rw [Complex.neg_re, kleinParam_re]
    ring
  rw [Complex.norm_natCast_cpow_of_pos hp, hre]

theorem primon_mode_mirror_norm_ratio {p : ℕ} (hp : 0 < p) (u γ : ℝ) :
    ‖(p : ℂ) ^ (-(kreinMirror (kleinParam u γ)))‖ /
      ‖(p : ℂ) ^ (-(kleinParam u γ))‖ = (p : ℝ) ^ (2 * u) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  rw [kreinMirror_kleinParam, primon_mode_norm_eq_rpow hp (-u) γ,
    primon_mode_norm_eq_rpow hp u γ, ← Real.rpow_sub hp_pos]
  congr 1
  ring

theorem primon_mode_mirror_norm_eq_iff_throat {p : ℕ} (hp : 2 ≤ p) (u γ : ℝ) :
    ‖(p : ℂ) ^ (-(kreinMirror (kleinParam u γ)))‖ = ‖(p : ℂ) ^ (-(kleinParam u γ))‖ ↔
      u = 0 := by
  have hp_pos : 0 < p := lt_of_lt_of_le (by norm_num) hp
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : 1 < 2) hp)
  have hden : ‖(p : ℂ) ^ (-(kleinParam u γ))‖ ≠ 0 := by
    rw [primon_mode_norm_eq_rpow hp_pos u γ]
    exact (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp_pos) _).ne'
  have hdiv :
      (‖(p : ℂ) ^ (-(kreinMirror (kleinParam u γ)))‖ /
        ‖(p : ℂ) ^ (-(kleinParam u γ))‖ = 1) ↔
        ‖(p : ℂ) ^ (-(kreinMirror (kleinParam u γ)))‖ = ‖(p : ℂ) ^ (-(kleinParam u γ))‖ := by
    constructor
    · intro h
      calc
        ‖(p : ℂ) ^ (-(kreinMirror (kleinParam u γ)))‖
            = (‖(p : ℂ) ^ (-(kreinMirror (kleinParam u γ)))‖ / ‖(p : ℂ) ^ (-(kleinParam u γ))‖) *
                ‖(p : ℂ) ^ (-(kleinParam u γ))‖ := (div_mul_cancel₀ _ hden).symm
        _ = 1 * ‖(p : ℂ) ^ (-(kleinParam u γ))‖ := by rw [h]
        _ = ‖(p : ℂ) ^ (-(kleinParam u γ))‖ := one_mul _
    · intro h
      rw [h, div_self hden]
  rw [← hdiv, primon_mode_mirror_norm_ratio hp_pos u γ]
  rw [← Real.rpow_zero (p : ℝ),
    Real.rpow_right_inj (Nat.cast_pos.mpr hp_pos) hp_gt1.ne']
  constructor <;> intro h <;> linarith

theorem expCosh_realExpAlgebra (x : ℝ) :
    expCosh (R := ℝ) realExpAlgebra x = Real.cosh x := by
  unfold expCosh realExpAlgebra
  rw [Real.cosh_eq, smul_eq_mul, invOf_eq_inv, div_eq_inv_mul]

theorem primonDilatationPotential_eq_cosh_sub_one {p : ℕ} (hp : 0 < p) (u : ℝ) :
    primonDilatationPotential p u = Real.cosh (2 * u * Real.log (p : ℝ)) - 1 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hrpos : (p : ℝ) ^ u = Real.exp (u * Real.log (p : ℝ)) := by
    rw [Real.rpow_def_of_pos hp_pos, mul_comm]
  have hrneg : (p : ℝ) ^ (-u) = Real.exp (-(u * Real.log (p : ℝ))) := by
    rw [Real.rpow_def_of_pos hp_pos, mul_comm, neg_mul]
  have hadd : Real.exp (u * Real.log (p : ℝ)) ^ 2 = Real.exp (2 * u * Real.log (p : ℝ)) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hsub : Real.exp (-(u * Real.log (p : ℝ))) ^ 2 = Real.exp (-(2 * u * Real.log (p : ℝ))) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hmul :
      Real.exp (u * Real.log (p : ℝ)) * Real.exp (-(u * Real.log (p : ℝ))) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  unfold primonDilatationPotential
  rw [hrpos, hrneg, sub_sq, hadd, hsub, mul_assoc (2 : ℝ) (Real.exp _), hmul, mul_one,
    Real.cosh_eq]
  ring

theorem primonDilatationPotential_eq_symm_bregmanExpExcess {p : ℕ} (hp : 0 < p) (u : ℝ) :
    2 * primonDilatationPotential p u =
      bregmanExpExcess realExpAlgebra (2 * u * Real.log (p : ℝ)) +
        bregmanExpExcess realExpAlgebra (-(2 * u * Real.log (p : ℝ))) := by
  rw [primonDilatationPotential_eq_cosh_sub_one hp u,
    bregmanExpExcess_symm_eq_two_cosh_sub_one (R := ℝ) realExpAlgebra (2 * u * Real.log (p : ℝ)),
    smul_eq_mul, expCosh_realExpAlgebra]

theorem primonDilatationPotential_even (p : ℕ) (u : ℝ) :
    primonDilatationPotential p (-u) = primonDilatationPotential p u := by
  unfold primonDilatationPotential
  rw [neg_neg, sub_sq, sub_sq]
  ring

theorem primonDilatationPotential_nonneg (p : ℕ) (u : ℝ) :
    0 ≤ primonDilatationPotential p u := by
  unfold primonDilatationPotential
  exact mul_nonneg (by norm_num) (sq_nonneg _)

private theorem real_cosh_eq_one_iff (x : ℝ) : Real.cosh x = 1 ↔ x = 0 := by
  constructor
  · intro h
    have hexp_pos : 0 < Real.exp x := Real.exp_pos x
    have hsum : Real.exp x + (Real.exp x)⁻¹ = 2 := by
      rw [← Real.exp_neg]
      have hc : (Real.exp x + Real.exp (-x)) / 2 = 1 := by
        rw [← Real.cosh_eq]
        exact h
      linarith
    have hsq : (Real.exp x - 1) * (Real.exp x - 1) = 0 := by
      have hm := congrArg (fun t : ℝ => Real.exp x * t) hsum
      have hinv : Real.exp x * (Real.exp x)⁻¹ = 1 := mul_inv_cancel₀ hexp_pos.ne'
      rw [mul_add, hinv] at hm
      linarith
    have hexp1 : Real.exp x = 1 := sub_eq_zero.mp (mul_self_eq_zero.mp hsq)
    rw [← Real.log_exp x, hexp1, Real.log_one]
  · intro hx
    rw [hx]
    exact Real.cosh_zero

theorem primonDilatationPotential_eq_zero_iff {p : ℕ} (hp : 2 ≤ p) (u : ℝ) :
    primonDilatationPotential p u = 0 ↔ u = 0 := by
  have hp_pos : 0 < p := lt_of_lt_of_le (by norm_num) hp
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : 1 < 2) hp)
  have hlog : Real.log (p : ℝ) ≠ 0 := (Real.log_pos hp_gt1).ne'
  rw [primonDilatationPotential_eq_cosh_sub_one hp_pos u, sub_eq_zero, real_cosh_eq_one_iff]
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h2u | hlog0
    · rcases mul_eq_zero.mp h2u with h2 | hu
      · norm_num at h2
      · exact hu
    · exact (hlog hlog0).elim
  · intro hu
    rw [hu, mul_zero, zero_mul]

theorem primonDilatationPotential_hasDerivAt {p : ℕ} (hp : 0 < p) (u : ℝ) :
    HasDerivAt (primonDilatationPotential p)
      (2 * Real.log (p : ℝ) * Real.sinh (2 * u * Real.log (p : ℝ))) u := by
  have hfn :
      primonDilatationPotential p =
        fun t : ℝ => Real.cosh (2 * t * Real.log (p : ℝ)) - 1 :=
    funext fun t => primonDilatationPotential_eq_cosh_sub_one hp t
  rw [hfn]
  have hlin : HasDerivAt (fun t : ℝ => 2 * t * Real.log (p : ℝ)) (2 * Real.log (p : ℝ)) u := by
    have hid : HasDerivAt (fun t : ℝ => t) 1 u := hasDerivAt_id u
    have hmul : HasDerivAt (fun t : ℝ => (2 * Real.log (p : ℝ)) * t) (2 * Real.log (p : ℝ)) u := by
      simpa using hid.const_mul (2 * Real.log (p : ℝ))
    refine hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    ring
  have hcosh := (Real.hasDerivAt_cosh _).comp u hlin
  have hsub := hcosh.sub_const (1 : ℝ)
  refine hsub.congr_deriv ?_
  ring

theorem primonDilatationPotential_deriv_hasDerivAt (p : ℕ) (u : ℝ) :
    HasDerivAt (fun t : ℝ => 2 * Real.log (p : ℝ) * Real.sinh (2 * t * Real.log (p : ℝ)))
      (4 * (Real.log (p : ℝ)) ^ 2 * Real.cosh (2 * u * Real.log (p : ℝ))) u := by
  have hlin : HasDerivAt (fun t : ℝ => 2 * t * Real.log (p : ℝ)) (2 * Real.log (p : ℝ)) u := by
    have hid : HasDerivAt (fun t : ℝ => t) 1 u := hasDerivAt_id u
    have hmul : HasDerivAt (fun t : ℝ => (2 * Real.log (p : ℝ)) * t) (2 * Real.log (p : ℝ)) u := by
      simpa using hid.const_mul (2 * Real.log (p : ℝ))
    refine hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    ring
  have hsinh := ((Real.hasDerivAt_sinh _).comp u hlin).const_mul (2 * Real.log (p : ℝ))
  refine hsinh.congr_deriv ?_
  ring

theorem primonDilatationPotential_secondDeriv_pos {p : ℕ} (hp : 2 ≤ p) (u : ℝ) :
    0 < 4 * (Real.log (p : ℝ)) ^ 2 * Real.cosh (2 * u * Real.log (p : ℝ)) := by
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : 1 < 2) hp)
  have hlog : 0 < Real.log (p : ℝ) := Real.log_pos hp_gt1
  have hcosh : 0 < Real.cosh (2 * u * Real.log (p : ℝ)) := Real.cosh_pos _
  exact mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hlog)) hcosh

theorem collectiveDilatationPotential_nonneg (S : Finset ℕ) (u : ℝ) :
    0 ≤ collectiveDilatationPotential S u :=
  Finset.sum_nonneg fun p _ => primonDilatationPotential_nonneg p u

theorem collectiveDilatationPotential_eq_zero_iff {S : Finset ℕ} (hS : S.Nonempty)
    (hprimes : ∀ p ∈ S, 2 ≤ p) (u : ℝ) :
    collectiveDilatationPotential S u = 0 ↔ u = 0 := by
  unfold collectiveDilatationPotential
  rw [Finset.sum_eq_zero_iff_of_nonneg fun p _ => primonDilatationPotential_nonneg p u]
  constructor
  · intro h
    rcases hS with ⟨p, hp⟩
    exact (primonDilatationPotential_eq_zero_iff (hprimes p hp) u).mp (h p hp)
  · intro hu p hp
    exact (primonDilatationPotential_eq_zero_iff (hprimes p hp) u).mpr hu

end HyperbolicDilatationWell

-- ============================================================================
-- SECTION 4: Krein Mirror Zero-Pairing & Constructive 2×2 EP₂ Pitchfork Form
-- ============================================================================

section KreinMirrorZeroPairingAndEP2Pitchfork

theorem completedRiemannZeta_kreinMirror (s : ℂ) :
    completedRiemannZeta (kreinMirror s) = starRingEnd ℂ (completedRiemannZeta s) := by
  unfold kreinMirror
  rw [completedRiemannZeta_one_sub]
  exact _root_.completedRiemannZeta_conj s

theorem completedRiemannZeta_kreinMirror_zero_iff (s : ℂ) :
    completedRiemannZeta (kreinMirror s) = 0 ↔ completedRiemannZeta s = 0 := by
  rw [completedRiemannZeta_kreinMirror s]
  exact map_eq_zero (starRingEnd ℂ)

/-- Any off-throat zero of `completedRiemannZeta` generates a strictly distinct Krein mirror pair
`{s, 1 - conj s}` of zeros. -/
theorem off_throat_zero_gives_distinct_mirror_pair {s : ℂ}
    (hu : ¬ OnCriticalLine s) (hz : completedRiemannZeta s = 0) :
    completedRiemannZeta (kreinMirror s) = 0 ∧ kreinMirror s ≠ s := by
  refine ⟨(completedRiemannZeta_kreinMirror_zero_iff s).mpr hz, ?_⟩
  intro hfix
  exact hu ((kreinMirror_fixed_iff_onCriticalLine s).mp hfix)

/-- Bridge to `KreinCenteredXiGlideBridge`: the fundamental Krein symmetry
`fundamentalSymmetryKlein` intertwines with `kreinMirror` on `kreinCenteredParameter` and
preserves centered entire Xi zeros. -/
theorem kreinCarrier_mirror_zero_bridge (p : KleinBottleCarrier) :
    kreinCenteredParameter (fundamentalSymmetryKlein p) =
      kreinMirror (kreinCenteredParameter p) ∧
    (InfoGeometry.Arithmetic.ActualRiemannXiEntireBridge.entireRiemannXi
        (kreinCenteredParameter p) = 0 ↔
      InfoGeometry.Arithmetic.ActualRiemannXiEntireBridge.entireRiemannXi
        (kreinMirror (kreinCenteredParameter p)) = 0) := by
  have hint :
      kreinCenteredParameter (fundamentalSymmetryKlein p) =
        kreinMirror (kreinCenteredParameter p) := by
    rw [fundamentalSymmetryKlein_intertwines_Xi_reflection p,
      ← kreinMirror_eq_antiunitaryCriticalReflection]
  refine ⟨hint, ?_⟩
  rw [← hint]
  exact entireRiemannXi_zero_iff_fundamentalSymmetry p

/-- Symmetric off-diagonal Krein metric `J = [[0, 1], [1, 0]]` on `Mat2C R`. -/
def kreinMetric2 {R : Type*} [CommRing R] : Mat2C R :=
  ⟨0, 1, 1, 0⟩

/-- Matrix transpose on `Mat2C R`. -/
def mat2Transpose {R : Type*} (A : Mat2C R) : Mat2C R :=
  ⟨A.m00, A.m10, A.m01, A.m11⟩

/-- `J`-self-adjointness relation `J * A = Aᵀ * J` on `Mat2C R`. -/
def IsKreinSelfAdjoint2 {R : Type*} [CommRing R] (J A : Mat2C R) : Prop :=
  J * A = mat2Transpose A * J

/-- Constructive `2 × 2` EP₂ Krein pitchfork family `H(γ, μ) = [[γ, 1], [μ, γ]]`. -/
def kreinPitchfork2 {R : Type*} [One R] (γ μ : R) : Mat2C R :=
  ⟨γ, 1, μ, γ⟩

/-- Action of a `2 × 2` matrix `A : Mat2C R` on a 2-vector `v : R × R`. -/
def mat2MulVec {R : Type*} [Ring R] (A : Mat2C R) (v : R × R) : R × R :=
  (A.m00 * v.1 + A.m01 * v.2, A.m10 * v.1 + A.m11 * v.2)

/-- Indefinite Krein inner product `<v, J v> = 2 v₁ v₂` (for `J = [[0, 1], [1, 0]]`). -/
def kreinQuadForm2 {R : Type*} [CommRing R] (v : R × R) : R :=
  v.1 * (mat2MulVec kreinMetric2 v).1 + v.2 * (mat2MulVec kreinMetric2 v).2

/-- Characteristic polynomial `λ² - tr(A) λ + det(A)` of `A : Mat2C R`. -/
def mat2CharPoly {R : Type*} [CommRing R] (A : Mat2C R) (lam : R) : R :=
  lam * lam - (A.m00 + A.m11) * lam + (A.m00 * A.m11 - A.m01 * A.m10)

theorem kreinMetric2_sq {R : Type*} [CommRing R] :
    (kreinMetric2 : Mat2C R) * kreinMetric2 = 1 := by
  ext
  · change (0 : R) * 0 + 1 * 1 = 1
    ring
  · change (0 : R) * 1 + 1 * 0 = 0
    ring
  · change (1 : R) * 0 + 0 * 1 = 0
    ring
  · change (1 : R) * 1 + 0 * 0 = 1
    ring

theorem kreinMetric2_indefinite_signature :
    kreinQuadForm2 ((1 : ℝ), (1 : ℝ)) = 2 ∧
      kreinQuadForm2 ((1 : ℝ), (-1 : ℝ)) = -2 := by
  unfold kreinQuadForm2 mat2MulVec kreinMetric2
  constructor <;> ring

theorem kreinPitchfork2_isKreinSelfAdjoint {R : Type*} [CommRing R] (γ μ : R) :
    IsKreinSelfAdjoint2 (kreinMetric2 : Mat2C R) (kreinPitchfork2 γ μ) := by
  unfold IsKreinSelfAdjoint2
  ext
  · change (0 : R) * γ + 1 * μ = γ * 0 + μ * 1
    ring
  · change (0 : R) * 1 + 1 * γ = γ * 1 + μ * 0
    ring
  · change (1 : R) * γ + 0 * μ = 1 * 0 + γ * 1
    ring
  · change (1 : R) * 1 + 0 * γ = 1 * 1 + γ * 0
    ring

theorem kreinPitchfork2_charPoly {R : Type*} [CommRing R] (γ μ lam : R) :
    mat2CharPoly (kreinPitchfork2 γ μ) lam = (lam - γ) * (lam - γ) - μ := by
  unfold mat2CharPoly kreinPitchfork2
  ring

theorem kreinPitchfork2_ep2_nilpotent_shift {R : Type*} [CommRing R] (γ : R) :
    kreinPitchfork2 γ 0 - γ • (1 : Mat2C R) = Mat2C.nullShear2 ∧
      (kreinPitchfork2 γ 0 - γ • (1 : Mat2C R)) *
        (kreinPitchfork2 γ 0 - γ • (1 : Mat2C R)) = 0 := by
  have hshift : kreinPitchfork2 γ 0 - γ • (1 : Mat2C R) = Mat2C.nullShear2 := by
    ext
    · change γ - γ * 1 = 0
      ring
    · change (1 : R) - γ * 0 = 1
      ring
    · change (0 : R) - γ * 0 = 0
      ring
    · change γ - γ * 1 = 0
      ring
  refine ⟨hshift, ?_⟩
  rw [hshift]
  exact Mat2C.nullShear2_sq

theorem kreinPitchfork2_ep2_eigenspace_dim_one {R : Type*} [CommRing R] (γ : R)
    (v : R × R) (hv : mat2MulVec (kreinPitchfork2 γ 0) v = (γ * v.1, γ * v.2)) :
    v.2 = 0 := by
  have h1 := congrArg Prod.fst hv
  unfold mat2MulVec kreinPitchfork2 at h1
  change γ * v.1 + 1 * v.2 = γ * v.1 at h1
  linear_combination h1

theorem kreinPitchfork2_real_doublet {γ μ : ℝ} (hμ : 0 < μ) :
    mat2MulVec (kreinPitchfork2 γ μ) (1, Real.sqrt μ) =
      ((γ + Real.sqrt μ) * 1, (γ + Real.sqrt μ) * Real.sqrt μ) ∧
    mat2MulVec (kreinPitchfork2 γ μ) (1, -Real.sqrt μ) =
      ((γ - Real.sqrt μ) * 1, (γ - Real.sqrt μ) * (-Real.sqrt μ)) ∧
    γ + Real.sqrt μ ≠ γ - Real.sqrt μ := by
  have hsq : Real.sqrt μ * Real.sqrt μ = μ := Real.mul_self_sqrt (le_of_lt hμ)
  have hrt : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ
  refine ⟨?_, ?_, ?_⟩
  · unfold mat2MulVec kreinPitchfork2
    ext
    · dsimp; ring
    · dsimp; linarith [hsq]
  · unfold mat2MulVec kreinPitchfork2
    ext
    · dsimp; ring
    · dsimp; linarith [hsq]
  · linarith

theorem kreinPitchfork2_complex_conjugate_doublet {γ μ : ℝ} (hμ : μ < 0) :
    IsKreinSelfAdjoint2 (kreinMetric2 : Mat2C ℂ) (kreinPitchfork2 (γ : ℂ) (μ : ℂ)) ∧
    mat2MulVec (kreinPitchfork2 (γ : ℂ) (μ : ℂ)) (1, Complex.I * (Real.sqrt (-μ) : ℂ)) =
      (((γ : ℂ) + Complex.I * (Real.sqrt (-μ) : ℂ)) * 1,
       ((γ : ℂ) + Complex.I * (Real.sqrt (-μ) : ℂ)) * (Complex.I * (Real.sqrt (-μ) : ℂ))) ∧
    mat2MulVec (kreinPitchfork2 (γ : ℂ) (μ : ℂ)) (1, -Complex.I * (Real.sqrt (-μ) : ℂ)) =
      (((γ : ℂ) - Complex.I * (Real.sqrt (-μ) : ℂ)) * 1,
       ((γ : ℂ) - Complex.I * (Real.sqrt (-μ) : ℂ)) * (-Complex.I * (Real.sqrt (-μ) : ℂ))) ∧
    ((γ : ℂ) + Complex.I * (Real.sqrt (-μ) : ℂ)).im ≠ 0 := by
  have hpos : 0 < -μ := neg_pos.mpr hμ
  have hsq : (Real.sqrt (-μ) : ℂ) * (Real.sqrt (-μ) : ℂ) = (-μ : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (le_of_lt hpos)
  have hrt : Real.sqrt (-μ) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  refine ⟨kreinPitchfork2_isKreinSelfAdjoint (γ : ℂ) (μ : ℂ), ?_, ?_, ?_⟩
  · unfold mat2MulVec kreinPitchfork2
    ext
    · dsimp; ring
    · dsimp
      calc
        (μ : ℂ) * 1 + (γ : ℂ) * (Complex.I * (Real.sqrt (-μ) : ℂ))
            = -(-μ : ℂ) + (γ : ℂ) * (Complex.I * (Real.sqrt (-μ) : ℂ)) := by ring
        _ = (Complex.I * Complex.I) * ((Real.sqrt (-μ) : ℂ) * (Real.sqrt (-μ) : ℂ)) +
              (γ : ℂ) * (Complex.I * (Real.sqrt (-μ) : ℂ)) := by rw [hsq, Complex.I_mul_I]; ring
        _ = ((γ : ℂ) + Complex.I * (Real.sqrt (-μ) : ℂ)) * (Complex.I * (Real.sqrt (-μ) : ℂ)) := by
              ring
  · unfold mat2MulVec kreinPitchfork2
    ext
    · dsimp; ring
    · dsimp
      calc
        (μ : ℂ) * 1 + (γ : ℂ) * (-Complex.I * (Real.sqrt (-μ) : ℂ))
            = -(-μ : ℂ) + (γ : ℂ) * (-Complex.I * (Real.sqrt (-μ) : ℂ)) := by ring
        _ = (Complex.I * Complex.I) * ((Real.sqrt (-μ) : ℂ) * (Real.sqrt (-μ) : ℂ)) +
              (γ : ℂ) * (-Complex.I * (Real.sqrt (-μ) : ℂ)) := by rw [hsq, Complex.I_mul_I]; ring
        _ = ((γ : ℂ) - Complex.I * (Real.sqrt (-μ) : ℂ)) * (-Complex.I * (Real.sqrt (-μ) : ℂ)) := by
              ring
  · rw [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, zero_add, zero_add]
    exact hrt

/-- **Honest spectral boundary**: `J`-self-adjointness with respect to an indefinite Krein metric
does not by itself imply a real spectrum; concrete witness at `γ = 0, μ = -1` has nonzero
eigenvalues `±i`. -/
theorem krein_selfAdjoint_does_not_imply_real_spectrum :
    ∃ A : Mat2C ℂ,
      IsKreinSelfAdjoint2 (kreinMetric2 : Mat2C ℂ) A ∧
      ∃ (lam : ℂ) (v : ℂ × ℂ),
        v ≠ 0 ∧ mat2MulVec A v = (lam * v.1, lam * v.2) ∧ lam.im ≠ 0 := by
  refine ⟨kreinPitchfork2 (0 : ℂ) (-1 : ℂ), kreinPitchfork2_isKreinSelfAdjoint (0 : ℂ) (-1 : ℂ),
    Complex.I, (1, Complex.I), ?_, ?_, ?_⟩
  · intro hv
    have h1 := congrArg Prod.fst hv
    exact one_ne_zero h1
  · unfold mat2MulVec kreinPitchfork2
    ext
    · dsimp; ring
    · dsimp
      rw [Complex.I_mul_I]
      ring
  · rw [Complex.I_im]
    exact one_ne_zero

end KreinMirrorZeroPairingAndEP2Pitchfork

end InfoGeometry.Canonical.KleinBottlePrimonDilatationBridge
