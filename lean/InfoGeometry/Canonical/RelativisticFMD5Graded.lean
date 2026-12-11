/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic
import InfoGeometry.Canonical.RelativisticFMDCl13Rotors
import InfoGeometry.OperatorAlgebra.WeylWeightBalance

set_option autoImplicit false

/-!
# Relativistic FMD: Synge–Kähler Envelope, Dilaton Weight Scaling, and a Finite Matrix 5-Grading

This module complements `InfoGeometry.Canonical.RelativisticFMDCl13Rotors` with the
orbital, dilaton, spacetime-inversion, and finite matrix 5-grading identities that fail for
nonrelativistic 3D Galilean Gaussian wavepackets:

1. **Minkowski Pairing, Synge–Kähler Complex Worldline Envelope & Timelike/Forward-Tube Signs:**
   * Real `(minkEta)` and complex `(minkEtaC)` `(+---)` Minkowski pairings;
   * Exact complex exponent decomposition of the covariant worldline kernel
     `η_ℂ(x - (x₀ + i σ u), x - (x₀ + i σ u)) / (2σ) = (η(x - x₀) - σ²) / (2σ) - i (u · (x - x₀))`;
   * Exact proof via the 3D Lagrange identity that `minkEta` is strictly negative definite on
     the hyperplane orthogonal to any unit timelike `u`, positive (`+τ²`) along proper time `τ • u`,
     and that the induced Synge–Kähler Riemannian metric `2 (u·v)(u·w) - (v·w)` is globally
     positive definite and Lorentz equivariant;
   * Reverse Cauchy–Schwarz on the future mass shell (`0 < m`, `p² = m²`, `p₀ > 0`, `u² = 1`,
     `u₀ > 0`, `0 < σ` implies `m σ ≤ p · (σ u)` and forward-tube exponential decay
     `exp(-(p · (σ u))) ≤ exp(-m σ)`).
2. **Dilaton Width Scaling (`σ = exp (-2 φ)`), Strong Casimir, Poincaré–Dilaton Laws, and Inversion:**
   * Under `x ↦ e^λ x` and dilaton shift `φ ↦ φ - λ` (`σ ↦ e^{2λ} σ`), the coordinate ratio
     `η(x - x₀) / (2σ)` and projected Synge–Kähler ratio `g_u(x - x₀) / (2σ)` are invariant,
     while `(η(x - x₀) - σ²) / (2σ)` has a grade-zero coordinate term and a
     grade-`+2` width term; the latter transforms by its five-grade weight;
   * The rescaled mass-shell operator `C₀ = e^{2φ} η(p, p) - m₀²` is an exact strong weight-0
     dilaton Casimir under `p ↦ e^{-λ} p, φ ↦ φ + λ`, whereas `η(p, p) - m₀² e^{-2φ}` carries
     weak weight `-2` (scaling by `e^{-2λ}`);
   * Spacetime inversion `conformalInv x = (minkEta x x)⁻¹ • x` is involutive on non-null
     events and pulls back intervals by `(η(x) η(y))⁻¹`.
3. **Finite Matrix 5-Grading (`Matrix (Fin 6) (Fin 6) ℝ`):**
   * Realizes the Weyl weight decomposition `g_{-2} ⊕ g_{-1} ⊕ g_0 ⊕ g_{+1} ⊕ g_{+2}` via
     adjoint eigenvalues of `dilatonOp6 = diag(1, 1, 0, 0, -1, -1)` paired directly with
     `WeylWeightBalance.FiveGrade`;
   * Proves additive closure under `lieBracket6`, automatic commutativity within `g_{+2}` and
     `g_{-2}`, and grade reversal under the algebraically defined involution `invOp6`, and
     explicit nonzero witnesses closing `[g_{+1}, g_{+1}] = g_{+2}`, `[g_{-1}, g_{-1}] = g_{-2}`,
     and `[g_{+2}, g_{-2}] = g_0`. This owner does not identify this matrix algebra with
     the standard conformal Lie algebra or prove that `invOp6` is induced by `conformalInv`.
-/

noncomputable section

namespace InfoGeometry.Canonical.RelativisticFMD5Graded

open Matrix
open InfoGeometry.Clifford.DaviauRealDirac8x8
open InfoGeometry.Canonical.RelativisticFMDCl13Rotors
open InfoGeometry.OperatorAlgebra.WeylWeightBalance

/-! ## 1. Minkowski Pairing, Complex Worldline Envelope, and Forward-Tube Bounds -/

/-- Real `(+---)` Minkowski bilinear pairing on `Fin 4 → ℝ`. -/
def minkEta (u v : Fin 4 → ℝ) : ℝ :=
  u 0 * v 0 - u 1 * v 1 - u 2 * v 2 - u 3 * v 3

/-- Complex `(+---)` Minkowski bilinear pairing on `Fin 4 → ℂ`. -/
def minkEtaC (u v : Fin 4 → ℂ) : ℂ :=
  u 0 * v 0 - u 1 * v 1 - u 2 * v 2 - u 3 * v 3

/-- Complexified Minkowski worldline center `z = x₀ + i σ u`. -/
def worldlineZ (x₀ u : Fin 4 → ℝ) (σ : ℝ) : Fin 4 → ℂ :=
  fun μ => (x₀ μ : ℂ) + Complex.I * ((σ * u μ : ℝ) : ℂ)

/-- Exact Synge–Kähler complex worldline exponent decomposition. -/
theorem syngeKahler_complex_exponent
    (x x₀ u : Fin 4 → ℝ) {σ : ℝ} (hσ : σ ≠ 0) (hu : minkEta u u = 1) :
    minkEtaC (fun μ => (x μ : ℂ) - worldlineZ x₀ u σ μ)
        (fun μ => (x μ : ℂ) - worldlineZ x₀ u σ μ) / (2 * (σ : ℂ)) =
      (((minkEta (x - x₀) (x - x₀) - σ ^ 2) / (2 * σ) : ℝ) : ℂ) -
        Complex.I * ((minkEta u (x - x₀) : ℝ) : ℂ) := by
  have hσC : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ
  have hden : (2 : ℂ) * (σ : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hσC
  have huC : ((u 0 : ℂ) * u 0 - u 1 * u 1 - u 2 * u 2 - u 3 * u 3) = 1 := by
    exact_mod_cast hu
  rw [div_eq_iff hden, sub_mul, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
    div_mul_cancel₀ _ hden]
  dsimp [minkEtaC, minkEta, worldlineZ]
  push_cast
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination
    (σ : ℂ) ^ 2 * ((u 0 : ℂ) * u 0 - u 1 * u 1 - u 2 * u 2 - u 3 * u 3) * hI -
    (σ : ℂ) ^ 2 * huC

private lemma minkEta_hyperplane_lagrange (u v : Fin 4 → ℝ)
    (hu : minkEta u u = 1) (huv : minkEta u v = 0) :
    u 0 ^ 2 * minkEta v v =
      -(v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) -
        ((u 1 * v 2 - u 2 * v 1) ^ 2 + (u 2 * v 3 - u 3 * v 2) ^ 2 +
          (u 3 * v 1 - u 1 * v 3) ^ 2) := by
  dsimp [minkEta] at hu huv ⊢
  have hu0sq : u 0 ^ 2 = 1 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 := by linarith
  have huv0 : u 0 * v 0 = u 1 * v 1 + u 2 * v 2 + u 3 * v 3 := by linarith
  calc
    u 0 ^ 2 * (v 0 * v 0 - v 1 * v 1 - v 2 * v 2 - v 3 * v 3)
        = (u 0 * v 0) ^ 2 - u 0 ^ 2 * (v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) := by ring
    _ = (u 1 * v 1 + u 2 * v 2 + u 3 * v 3) ^ 2 -
          (1 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) * (v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) := by
        rw [huv0, hu0sq]
    _ = -(v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) -
          ((u 1 * v 2 - u 2 * v 1) ^ 2 + (u 2 * v 3 - u 3 * v 2) ^ 2 +
            (u 3 * v 1 - u 1 * v 3) ^ 2) := by ring

private lemma minkEta_u0_sq_ge_one {u : Fin 4 → ℝ} (hu : minkEta u u = 1) :
    1 ≤ u 0 ^ 2 := by
  dsimp [minkEta] at hu
  nlinarith [sq_nonneg (u 1), sq_nonneg (u 2), sq_nonneg (u 3)]

/-- On the hyperplane orthogonal to a unit timelike vector `u`, the `(+---)`
Minkowski pairing is negative semidefinite (`minkEta v v ≤ 0`). -/
theorem spacelike_hyperplane_minkEta_nonpos {u v : Fin 4 → ℝ}
    (hu : minkEta u u = 1) (huv : minkEta u v = 0) :
    minkEta v v ≤ 0 := by
  have hu0pos : 0 < u 0 ^ 2 := lt_of_lt_of_le zero_lt_one (minkEta_u0_sq_ge_one hu)
  have hlag := minkEta_hyperplane_lagrange u v hu huv
  have hprod : u 0 ^ 2 * minkEta v v ≤ 0 := by
    rw [hlag]
    nlinarith [sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3),
      sq_nonneg (u 1 * v 2 - u 2 * v 1), sq_nonneg (u 2 * v 3 - u 3 * v 2),
      sq_nonneg (u 3 * v 1 - u 1 * v 3)]
  exact nonpos_of_mul_nonpos_right hprod hu0pos

/-- On the hyperplane orthogonal to a unit timelike vector `u`, any nonzero
displacement is strictly spacelike (`minkEta v v < 0`). -/
theorem spacelike_hyperplane_minkEta_neg {u v : Fin 4 → ℝ}
    (hu : minkEta u u = 1) (huv : minkEta u v = 0) (hv : v ≠ 0) :
    minkEta v v < 0 := by
  refine lt_of_le_of_ne (spacelike_hyperplane_minkEta_nonpos hu huv) ?_
  intro hzero
  have hlag := minkEta_hyperplane_lagrange u v hu huv
  rw [hzero, mul_zero] at hlag
  have hsp : v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 = 0 := by
    nlinarith [sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3),
      sq_nonneg (u 1 * v 2 - u 2 * v 1), sq_nonneg (u 2 * v 3 - u 3 * v 2),
      sq_nonneg (u 3 * v 1 - u 1 * v 3)]
  have hv1 : v 1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (v 2), sq_nonneg (v 3)])
  have hv2 : v 2 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (v 1), sq_nonneg (v 3)])
  have hv3 : v 3 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)])
  have hu0ne : u 0 ≠ 0 := by
    intro h0
    have hge := minkEta_u0_sq_ge_one hu
    rw [h0] at hge
    norm_num at hge
  have huv0 : u 0 * v 0 = 0 := by
    dsimp [minkEta] at huv
    rw [hv1, hv2, hv3] at huv
    linarith
  have hv0 : v 0 = 0 := (mul_eq_zero.mp huv0).resolve_left hu0ne
  apply hv
  ext μ
  fin_cases μ <;> simp [hv0, hv1, hv2, hv3]

/-- Along the proper-time worldline `τ • u`, the unprojected Minkowski quadratic form
is strictly positive (`+τ²`), explaining why convergence uses either the projected
hyperplane metric or the Wick-rotated Synge–Kähler metric. -/
theorem timelike_worldline_minkEta_pos {u : Fin 4 → ℝ} (hu : minkEta u u = 1)
    {τ : ℝ} (hτ : τ ≠ 0) :
    minkEta (τ • u) (τ • u) = τ ^ 2 ∧ 0 < minkEta (τ • u) (τ • u) := by
  have heq : minkEta (τ • u) (τ • u) = τ ^ 2 := by
    dsimp [minkEta] at hu ⊢
    calc
      (τ * u 0) * (τ * u 0) - (τ * u 1) * (τ * u 1) -
          (τ * u 2) * (τ * u 2) - (τ * u 3) * (τ * u 3)
          = τ ^ 2 * (u 0 * u 0 - u 1 * u 1 - u 2 * u 2 - u 3 * u 3) := by ring
      _ = τ ^ 2 := by rw [hu, mul_one]
  exact ⟨heq, heq ▸ sq_pos_of_ne_zero hτ⟩

/-- Synge–Kähler Riemannian metric induced by unit timelike 4-velocity `u`:
`g_u(v, w) = 2 (u · v)(u · w) - (v · w)`. -/
def syngeKahlerMetric (u v w : Fin 4 → ℝ) : ℝ :=
  2 * minkEta u v * minkEta u w - minkEta v w

theorem syngeKahlerMetric_eq_neg_minkEta_on_hyperplane {u v w : Fin 4 → ℝ}
    (huv : minkEta u v = 0) :
    syngeKahlerMetric u v w = -minkEta v w := by
  simp [syngeKahlerMetric, huv]

private lemma minkEta_sub_smul_orth {u v : Fin 4 → ℝ} (hu : minkEta u u = 1) :
    minkEta u (v - minkEta u v • u) = 0 := by
  dsimp [minkEta] at hu ⊢
  calc
    u 0 * (v 0 - (u 0 * v 0 - u 1 * v 1 - u 2 * v 2 - u 3 * v 3) * u 0) -
        u 1 * (v 1 - (u 0 * v 0 - u 1 * v 1 - u 2 * v 2 - u 3 * v 3) * u 1) -
        u 2 * (v 2 - (u 0 * v 0 - u 1 * v 1 - u 2 * v 2 - u 3 * v 3) * u 2) -
        u 3 * (v 3 - (u 0 * v 0 - u 1 * v 1 - u 2 * v 2 - u 3 * v 3) * u 3)
        = (u 0 * v 0 - u 1 * v 1 - u 2 * v 2 - u 3 * v 3) *
            (1 - (u 0 * u 0 - u 1 * u 1 - u 2 * u 2 - u 3 * u 3)) := by ring
    _ = 0 := by rw [hu, sub_self, mul_zero]

private lemma minkEta_proj_decomp {u v : Fin 4 → ℝ} (hu : minkEta u u = 1) :
    minkEta v v = minkEta u v ^ 2 + minkEta (v - minkEta u v • u) (v - minkEta u v • u) := by
  dsimp [minkEta] at hu ⊢
  linear_combination -(u 0 * v 0 - u 1 * v 1 - u 2 * v 2 - u 3 * v 3) ^ 2 * hu

theorem syngeKahlerMetric_nonneg {u v : Fin 4 → ℝ} (hu : minkEta u u = 1) :
    0 ≤ syngeKahlerMetric u v v := by
  have hdecomp : syngeKahlerMetric u v v =
      minkEta u v ^ 2 - minkEta (v - minkEta u v • u) (v - minkEta u v • u) := by
    have hp := minkEta_proj_decomp hu (v := v)
    dsimp [syngeKahlerMetric]
    linarith
  rw [hdecomp]
  have hnonpos := spacelike_hyperplane_minkEta_nonpos hu (minkEta_sub_smul_orth hu (v := v))
  nlinarith [sq_nonneg (minkEta u v)]

theorem syngeKahlerMetric_pos_of_ne_zero {u v : Fin 4 → ℝ}
    (hu : minkEta u u = 1) (hv : v ≠ 0) :
    0 < syngeKahlerMetric u v v := by
  refine lt_of_le_of_ne (syngeKahlerMetric_nonneg hu) ?_
  intro hzero
  have hdecomp : syngeKahlerMetric u v v =
      minkEta u v ^ 2 - minkEta (v - minkEta u v • u) (v - minkEta u v • u) := by
    have hp := minkEta_proj_decomp hu (v := v)
    dsimp [syngeKahlerMetric]
    linarith
  rw [← hzero] at hdecomp
  have horth := minkEta_sub_smul_orth hu (v := v)
  have hnonpos := spacelike_hyperplane_minkEta_nonpos hu horth
  have hpar : minkEta u v = 0 :=
    sq_eq_zero_iff.mp (by nlinarith [hdecomp, hnonpos])
  have hwzero : minkEta (v - minkEta u v • u) (v - minkEta u v • u) = 0 := by
    have hsq0 : minkEta u v ^ 2 = 0 := by rw [hpar]; ring
    linarith [hdecomp, hsq0]
  have hperp : v - minkEta u v • u = 0 := by
    by_contra hne
    have hlt := spacelike_hyperplane_minkEta_neg hu horth hne
    linarith
  apply hv
  simpa [hpar] using sub_eq_zero.mp hperp

theorem syngeKahlerMetric_lorentz_equivariant (Λ : Matrix (Fin 4) (Fin 4) ℝ)
    (hΛ : ∀ a b, minkEta (Λ.mulVec a) (Λ.mulVec b) = minkEta a b)
    (u v w : Fin 4 → ℝ) :
    syngeKahlerMetric (Λ.mulVec u) (Λ.mulVec v) (Λ.mulVec w) = syngeKahlerMetric u v w := by
  simp [syngeKahlerMetric, hΛ]

/-- Forward-tube reverse Cauchy–Schwarz inequality: on the positive mass shell
`p² = m² > 0`, `p₀ > 0` with future-directed `u² = 1`, `u₀ > 0`, and `σ > 0`,
the Minkowski pairing satisfies `m σ ≤ p · (σ u)` and decays exponentially as
`exp(-(p · (σ u))) ≤ exp(-m σ)`. -/
theorem forwardTube_massShell_pairing_ge {p u : Fin 4 → ℝ} {m σ : ℝ}
    (hm : 0 < m) (hσ : 0 < σ)
    (hp0 : 0 < p 0) (hp : minkEta p p = m ^ 2)
    (hu0 : 0 < u 0) (hu : minkEta u u = 1) :
    m * σ ≤ minkEta p (σ • u) ∧ Real.exp (-minkEta p (σ • u)) ≤ Real.exp (-(m * σ)) := by
  have hp0u0 : 0 < minkEta u p := by
    dsimp [minkEta] at hp hu ⊢
    have hp3 : p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 < p 0 ^ 2 := by nlinarith [sq_pos_of_pos hm]
    have hu3 : u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 < u 0 ^ 2 := by linarith
    have hcs : (u 1 * p 1 + u 2 * p 2 + u 3 * p 3) ^ 2 ≤
        (u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) * (p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2) := by
      have hdiff : (u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) * (p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2) -
          (u 1 * p 1 + u 2 * p 2 + u 3 * p 3) ^ 2 =
          (u 1 * p 2 - u 2 * p 1) ^ 2 + (u 2 * p 3 - u 3 * p 2) ^ 2 +
            (u 3 * p 1 - u 1 * p 3) ^ 2 := by ring
      nlinarith [sq_nonneg (u 1 * p 2 - u 2 * p 1),
        sq_nonneg (u 2 * p 3 - u 3 * p 2), sq_nonneg (u 3 * p 1 - u 1 * p 3)]
    have hlt : (u 1 * p 1 + u 2 * p 2 + u 3 * p 3) ^ 2 < (u 0 * p 0) ^ 2 := by
      nlinarith [sq_nonneg (u 1), sq_nonneg (u 2), sq_nonneg (u 3),
        sq_nonneg (p 1), sq_nonneg (p 2), sq_nonneg (p 3)]
    have hpos_prod : 0 < u 0 * p 0 := mul_pos hu0 hp0
    nlinarith [sq_nonneg (u 0 * p 0 - (u 1 * p 1 + u 2 * p 2 + u 3 * p 3)),
      sq_nonneg (u 0 * p 0 + (u 1 * p 1 + u 2 * p 2 + u 3 * p 3))]
  have hdecomp := minkEta_proj_decomp hu (v := p)
  have hnonpos := spacelike_hyperplane_minkEta_nonpos hu (minkEta_sub_smul_orth hu (v := p))
  have hsq : m ^ 2 ≤ minkEta u p ^ 2 := by linarith
  have hm_le : m ≤ minkEta u p := by
    nlinarith [hsq, hm, hp0u0]
  have hscale : minkEta p (σ • u) = σ * minkEta u p := by
    dsimp [minkEta]
    ring
  have hmain : m * σ ≤ minkEta p (σ • u) := by
    rw [hscale]
    nlinarith [hm_le, hσ]
  exact ⟨hmain, Real.exp_le_exp.mpr (neg_le_neg hmain)⟩

/-! ## 2. Dilaton Weight Scaling, Poincaré Semidirect Laws, and Conformal Inversion -/

/-- Dilaton-coupled covariant packet width `σ(φ) = exp (-2 φ)`. -/
def dilatonWidth (φ : ℝ) : ℝ := Real.exp (-2 * φ)

theorem dilatonWidth_pos (φ : ℝ) : 0 < dilatonWidth φ := Real.exp_pos _

theorem dilatonWidth_shift (φ lam : ℝ) :
    dilatonWidth (φ - lam) = Real.exp (2 * lam) * dilatonWidth φ := by
  dsimp [dilatonWidth]
  rw [← Real.exp_add]
  congr 1
  ring

/-- Conformal dilaton rescaling `D(λ) x = e^λ x` on Minkowski coordinates. -/
def dilatonScaleX (lam : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  Real.exp lam • x

theorem minkEta_dilatonScale (lam : ℝ) (x y : Fin 4 → ℝ) :
    minkEta (dilatonScaleX lam x) (dilatonScaleX lam y) =
      Real.exp (2 * lam) * minkEta x y := by
  dsimp [dilatonScaleX, minkEta]
  have he : Real.exp lam * Real.exp lam = Real.exp (2 * lam) := by
    rw [← Real.exp_add]; congr 1; ring
  calc
    (Real.exp lam * x 0) * (Real.exp lam * y 0) -
        (Real.exp lam * x 1) * (Real.exp lam * y 1) -
        (Real.exp lam * x 2) * (Real.exp lam * y 2) -
        (Real.exp lam * x 3) * (Real.exp lam * y 3)
        = (Real.exp lam * Real.exp lam) * (x 0 * y 0 - x 1 * y 1 - x 2 * y 2 - x 3 * y 3) := by
          ring
    _ = _ := by rw [he]

/-- Exact transformation law for the worldline exponent under the stated
coordinate and dilaton rescalings. It is not invariant: relative to the
original exponent, the residual is `-(exp (2 * lam) - 1) * σ / 2`, where
`σ = dilatonWidth φ`. -/
theorem syngeKahler_exponent_dilaton_transform
    (lam φ : ℝ) (x x₀ : Fin 4 → ℝ) :
    (minkEta (dilatonScaleX lam x - dilatonScaleX lam x₀)
        (dilatonScaleX lam x - dilatonScaleX lam x₀) - dilatonWidth (φ - lam) ^ 2) /
      (2 * dilatonWidth (φ - lam)) =
      minkEta (x - x₀) (x - x₀) / (2 * dilatonWidth φ) -
        Real.exp (2 * lam) * dilatonWidth φ / 2 := by
  have hdiff : dilatonScaleX lam x - dilatonScaleX lam x₀ = dilatonScaleX lam (x - x₀) := by
    ext μ; simp [dilatonScaleX, mul_sub]
  rw [hdiff, minkEta_dilatonScale, dilatonWidth_shift]
  have he : Real.exp (2 * lam) ≠ 0 := ne_of_gt (Real.exp_pos _)
  have hw : dilatonWidth φ ≠ 0 := ne_of_gt (dilatonWidth_pos φ)
  field_simp [he, hw]

/-- The transformed worldline exponent differs from the original one by the
exact dilaton residual. -/
theorem syngeKahler_exponent_dilaton_residual
    (lam φ : ℝ) (x x₀ : Fin 4 → ℝ) :
    (minkEta (dilatonScaleX lam x - dilatonScaleX lam x₀)
        (dilatonScaleX lam x - dilatonScaleX lam x₀) -
        dilatonWidth (φ - lam) ^ 2) /
        (2 * dilatonWidth (φ - lam)) -
      (minkEta (x - x₀) (x - x₀) - dilatonWidth φ ^ 2) /
        (2 * dilatonWidth φ) =
      -((Real.exp (2 * lam) - 1) * dilatonWidth φ) / 2 := by
  rw [syngeKahler_exponent_dilaton_transform]
  have hw : dilatonWidth φ ≠ 0 := ne_of_gt (dilatonWidth_pos φ)
  field_simp [hw]
  ring

/-! The exponent is not a single homogeneous Weyl-grade element. Its coordinate
ratio belongs to grade zero, while its dilaton-width contribution belongs to
grade `+2`. The following coefficient carrier records that decomposition; the
finite matrix realization below identifies its `+2` term with the existing
`genP2` root vector. -/

/-- Coefficients of the Synge–Kähler exponent in the five Weyl grades.
Only the invariant coordinate ratio (`zero`) and the width term (`p2`) occur. -/
def syngeKahlerExponentGrade (φ : ℝ) (v : Fin 4 → ℝ) : FiveGrade → ℝ
  | .zero => minkEta v v / (2 * dilatonWidth φ)
  | .p2 => -dilatonWidth φ / 2
  | .m2 | .m1 | .p1 => 0

/-- The value represented by the two nonzero grade components is precisely
the scalar Synge–Kähler exponent. -/
theorem syngeKahler_exponent_grade_reconstruction
    (φ : ℝ) (v : Fin 4 → ℝ) :
    syngeKahlerExponentGrade φ v FiveGrade.zero +
        syngeKahlerExponentGrade φ v FiveGrade.p2 =
      (minkEta v v - dilatonWidth φ ^ 2) / (2 * dilatonWidth φ) := by
  have hw : dilatonWidth φ ≠ 0 := ne_of_gt (dilatonWidth_pos φ)
  simp [syngeKahlerExponentGrade]
  field_simp [hw]
  ring

/-- Dilaton scaling acts diagonally on the exponent's grade coefficients:
the grade-zero coordinate term is fixed and the grade-`+2` width term has
Weyl weight `+2`. -/
theorem syngeKahler_exponent_grade_transform
    (lam φ : ℝ) (v : Fin 4 → ℝ) :
    syngeKahlerExponentGrade (φ - lam) (dilatonScaleX lam v) FiveGrade.zero =
        syngeKahlerExponentGrade φ v FiveGrade.zero ∧
      syngeKahlerExponentGrade (φ - lam) (dilatonScaleX lam v) FiveGrade.p2 =
        Real.exp (2 * lam) * syngeKahlerExponentGrade φ v FiveGrade.p2 := by
  constructor
  · simp [syngeKahlerExponentGrade, minkEta_dilatonScale, dilatonWidth_shift]
    have he : Real.exp (2 * lam) ≠ 0 := ne_of_gt (Real.exp_pos _)
    have hw : dilatonWidth φ ≠ 0 := ne_of_gt (dilatonWidth_pos φ)
    field_simp [he, hw]
  · simp [syngeKahlerExponentGrade, dilatonWidth_shift]
    ring

/-- The change of the full worldline exponent under dilaton scaling is exactly
the change in its grade-`+2` coefficient. The grade-zero coordinate ratio is
fixed, so the residual is carried by the existing `p2` component rather than
being an external failure of invariance. -/
theorem syngeKahler_exponent_dilaton_residual_eq_p2_grade_increment
    (lam φ : ℝ) (x x₀ : Fin 4 → ℝ) :
    (minkEta (dilatonScaleX lam x - dilatonScaleX lam x₀)
        (dilatonScaleX lam x - dilatonScaleX lam x₀) -
        dilatonWidth (φ - lam) ^ 2) /
        (2 * dilatonWidth (φ - lam)) -
      (minkEta (x - x₀) (x - x₀) - dilatonWidth φ ^ 2) /
        (2 * dilatonWidth φ) =
      syngeKahlerExponentGrade (φ - lam) (dilatonScaleX lam (x - x₀)) FiveGrade.p2 -
        syngeKahlerExponentGrade φ (x - x₀) FiveGrade.p2 := by
  rw [syngeKahler_exponent_dilaton_residual,
    (syngeKahler_exponent_grade_transform lam φ (x - x₀)).2]
  simp [syngeKahlerExponentGrade]
  ring

/-- Exact weight-0 dilaton invariance of the quadratic spacetime interval over `2 σ(φ)`. -/
theorem minkEta_over_dilatonWidth_invariant
    (lam φ : ℝ) (x x₀ : Fin 4 → ℝ) :
    minkEta (dilatonScaleX lam x - dilatonScaleX lam x₀)
        (dilatonScaleX lam x - dilatonScaleX lam x₀) /
      (2 * dilatonWidth (φ - lam)) =
      minkEta (x - x₀) (x - x₀) / (2 * dilatonWidth φ) := by
  have hdiff : dilatonScaleX lam x - dilatonScaleX lam x₀ = dilatonScaleX lam (x - x₀) := by
    ext μ; simp [dilatonScaleX, mul_sub]
  rw [hdiff, minkEta_dilatonScale, dilatonWidth_shift]
  have he : Real.exp (2 * lam) ≠ 0 := ne_of_gt (Real.exp_pos _)
  have hw : dilatonWidth φ ≠ 0 := ne_of_gt (dilatonWidth_pos φ)
  field_simp [he, hw]

/-- Exact weight-0 dilaton invariance of the projected Synge–Kähler metric over `2 σ(φ)`. -/
theorem syngeKahlerMetric_over_dilatonWidth_invariant
    (lam φ : ℝ) (u x x₀ : Fin 4 → ℝ) :
    syngeKahlerMetric u (dilatonScaleX lam x - dilatonScaleX lam x₀)
        (dilatonScaleX lam x - dilatonScaleX lam x₀) /
      (2 * dilatonWidth (φ - lam)) =
      syngeKahlerMetric u (x - x₀) (x - x₀) / (2 * dilatonWidth φ) := by
  have hdiff : dilatonScaleX lam x - dilatonScaleX lam x₀ = dilatonScaleX lam (x - x₀) := by
    ext μ; simp [dilatonScaleX, mul_sub]
  have hsk : syngeKahlerMetric u (dilatonScaleX lam (x - x₀)) (dilatonScaleX lam (x - x₀)) =
      Real.exp (2 * lam) * syngeKahlerMetric u (x - x₀) (x - x₀) := by
    dsimp [syngeKahlerMetric, dilatonScaleX, minkEta]
    have he : Real.exp lam * Real.exp lam = Real.exp (2 * lam) := by
      rw [← Real.exp_add]; congr 1; ring
    calc
      2 * (u 0 * (Real.exp lam * (x 0 - x₀ 0)) - u 1 * (Real.exp lam * (x 1 - x₀ 1)) -
            u 2 * (Real.exp lam * (x 2 - x₀ 2)) - u 3 * (Real.exp lam * (x 3 - x₀ 3))) *
          (u 0 * (Real.exp lam * (x 0 - x₀ 0)) - u 1 * (Real.exp lam * (x 1 - x₀ 1)) -
            u 2 * (Real.exp lam * (x 2 - x₀ 2)) - u 3 * (Real.exp lam * (x 3 - x₀ 3))) -
          ((Real.exp lam * (x 0 - x₀ 0)) * (Real.exp lam * (x 0 - x₀ 0)) -
            (Real.exp lam * (x 1 - x₀ 1)) * (Real.exp lam * (x 1 - x₀ 1)) -
            (Real.exp lam * (x 2 - x₀ 2)) * (Real.exp lam * (x 2 - x₀ 2)) -
            (Real.exp lam * (x 3 - x₀ 3)) * (Real.exp lam * (x 3 - x₀ 3)))
          = (Real.exp lam * Real.exp lam) *
              (2 * (u 0 * (x 0 - x₀ 0) - u 1 * (x 1 - x₀ 1) -
                  u 2 * (x 2 - x₀ 2) - u 3 * (x 3 - x₀ 3)) *
                (u 0 * (x 0 - x₀ 0) - u 1 * (x 1 - x₀ 1) -
                  u 2 * (x 2 - x₀ 2) - u 3 * (x 3 - x₀ 3)) -
                ((x 0 - x₀ 0) * (x 0 - x₀ 0) - (x 1 - x₀ 1) * (x 1 - x₀ 1) -
                  (x 2 - x₀ 2) * (x 2 - x₀ 2) - (x 3 - x₀ 3) * (x 3 - x₀ 3))) := by ring
      _ = _ := by rw [he]
  rw [hdiff, hsk, dilatonWidth_shift]
  have he : Real.exp (2 * lam) ≠ 0 := ne_of_gt (Real.exp_pos _)
  have hw : dilatonWidth φ ≠ 0 := ne_of_gt (dilatonWidth_pos φ)
  field_simp [he, hw]

/-- Rescaled mass-shell operator `C₀ = e^{2φ} P_μ P^μ - m₀²` (exact strong weight-0 Casimir). -/
def strongDilatonCasimir (p : Fin 4 → ℝ) (φ m₀ : ℝ) : ℝ :=
  Real.exp (2 * φ) * minkEta p p - m₀ ^ 2

/-- Weak weight-`-2` mass-shell constraint `P_μ P^μ - m₀² e^{-2φ}`. -/
def weakDilatonMassShell (p : Fin 4 → ℝ) (φ m₀ : ℝ) : ℝ :=
  minkEta p p - m₀ ^ 2 * Real.exp (-2 * φ)

/-- Off-shell exact invariance of `strongDilatonCasimir` under `p ↦ e^{-λ} p, φ ↦ φ + λ`. -/
theorem strongDilatonCasimir_dilaton_invariant (lam φ m₀ : ℝ) (p : Fin 4 → ℝ) :
    strongDilatonCasimir (dilatonScaleX (-lam) p) (φ + lam) m₀ =
      strongDilatonCasimir p φ m₀ := by
  dsimp [strongDilatonCasimir]
  rw [minkEta_dilatonScale]
  have hexp : Real.exp (2 * (φ + lam)) * Real.exp (2 * -lam) = Real.exp (2 * φ) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [← mul_assoc, hexp]

/-- `weakDilatonMassShell` scales homogeneously with Weyl weight `-2` (`e^{-2λ}`). -/
theorem weakDilatonMassShell_dilaton_weight (lam φ m₀ : ℝ) (p : Fin 4 → ℝ) :
    weakDilatonMassShell (dilatonScaleX (-lam) p) (φ + lam) m₀ =
      Real.exp (-2 * lam) * weakDilatonMassShell p φ m₀ := by
  dsimp [weakDilatonMassShell]
  rw [minkEta_dilatonScale]
  have he1 : Real.exp (2 * -lam) = Real.exp (-2 * lam) := by congr 1; ring
  have he2 : Real.exp (-2 * (φ + lam)) = Real.exp (-2 * lam) * Real.exp (-2 * φ) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [he1, he2]
  ring

theorem strongDilatonCasimir_eq_exp_mul_weak (p : Fin 4 → ℝ) (φ m₀ : ℝ) :
    strongDilatonCasimir p φ m₀ = Real.exp (2 * φ) * weakDilatonMassShell p φ m₀ := by
  dsimp [strongDilatonCasimir, weakDilatonMassShell]
  have he : Real.exp (2 * φ) * Real.exp (-2 * φ) = 1 := by
    rw [← Real.exp_add, show 2 * φ + -2 * φ = 0 by ring, Real.exp_zero]
  calc
    Real.exp (2 * φ) * minkEta p p - m₀ ^ 2
        = Real.exp (2 * φ) * minkEta p p - m₀ ^ 2 * 1 := by ring
    _ = Real.exp (2 * φ) * minkEta p p -
          m₀ ^ 2 * (Real.exp (2 * φ) * Real.exp (-2 * φ)) := by rw [he]
    _ = Real.exp (2 * φ) * (minkEta p p - m₀ ^ 2 * Real.exp (-2 * φ)) := by ring

theorem strongDilatonCasimir_zero_iff_weak_zero (p : Fin 4 → ℝ) (φ m₀ : ℝ) :
    strongDilatonCasimir p φ m₀ = 0 ↔ weakDilatonMassShell p φ m₀ = 0 := by
  rw [strongDilatonCasimir_eq_exp_mul_weak, mul_eq_zero,
    or_iff_right (ne_of_gt (Real.exp_pos (2 * φ)))]

theorem dilaton_translate_comm (lam : ℝ) (a x : Fin 4 → ℝ) :
    dilatonScaleX lam (x + a) = dilatonScaleX lam x + dilatonScaleX lam a := by
  ext μ; simp [dilatonScaleX, mul_add]

theorem lorentz_dilaton_comm (Λ : Matrix (Fin 4) (Fin 4) ℝ) (lam : ℝ) (x : Fin 4 → ℝ) :
    Λ.mulVec (dilatonScaleX lam x) = dilatonScaleX lam (Λ.mulVec x) := by
  ext μ; simp [dilatonScaleX, Matrix.mulVec_smul]

/-- Conformal inversion `I(x) = x / η(x, x)` on non-null Minkowski vectors. -/
def conformalInv (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  (minkEta x x)⁻¹ • x

theorem minkEta_conformalInv_self {x : Fin 4 → ℝ} (hx : minkEta x x ≠ 0) :
    minkEta (conformalInv x) (conformalInv x) = (minkEta x x)⁻¹ := by
  dsimp [conformalInv, minkEta]
  calc
    ((minkEta x x)⁻¹ * x 0) * ((minkEta x x)⁻¹ * x 0) -
        ((minkEta x x)⁻¹ * x 1) * ((minkEta x x)⁻¹ * x 1) -
        ((minkEta x x)⁻¹ * x 2) * ((minkEta x x)⁻¹ * x 2) -
        ((minkEta x x)⁻¹ * x 3) * ((minkEta x x)⁻¹ * x 3)
        = (minkEta x x)⁻¹ ^ 2 *
            (x 0 * x 0 - x 1 * x 1 - x 2 * x 2 - x 3 * x 3) := by ring
    _ = (minkEta x x)⁻¹ ^ 2 * minkEta x x := rfl
    _ = (minkEta x x)⁻¹ := by field_simp [hx]

theorem conformalInv_involutive {x : Fin 4 → ℝ} (hx : minkEta x x ≠ 0) :
    conformalInv (conformalInv x) = x := by
  rw [conformalInv, minkEta_conformalInv_self hx, inv_inv]
  dsimp [conformalInv]
  rw [smul_smul, mul_inv_cancel₀ hx, one_smul]

theorem conformalInv_dilaton_reversal (lam : ℝ) {x : Fin 4 → ℝ} (hx : minkEta x x ≠ 0) :
    conformalInv (dilatonScaleX lam x) = dilatonScaleX (-lam) (conformalInv x) := by
  rw [conformalInv, minkEta_dilatonScale]
  ext μ
  simp only [dilatonScaleX, conformalInv, Pi.smul_apply, smul_eq_mul]
  rw [Real.exp_neg]
  have hexp : Real.exp (2 * lam) = Real.exp lam * Real.exp lam := by
    rw [← Real.exp_add]; congr 1; ring
  have he0 : Real.exp lam ≠ 0 := ne_of_gt (Real.exp_pos _)
  rw [hexp]
  field_simp [he0, hx]

theorem conformalInv_interval_pullback {x y : Fin 4 → ℝ}
    (hx : minkEta x x ≠ 0) (hy : minkEta y y ≠ 0) :
    minkEta (conformalInv x - conformalInv y) (conformalInv x - conformalInv y) =
      minkEta (x - y) (x - y) / (minkEta x x * minkEta y y) := by
  dsimp [conformalInv, minkEta]
  set dx := x 0 * x 0 - x 1 * x 1 - x 2 * x 2 - x 3 * x 3
  set dy := y 0 * y 0 - y 1 * y 1 - y 2 * y 2 - y 3 * y 3
  have hx' : dx ≠ 0 := hx
  have hy' : dy ≠ 0 := hy
  have hxy :
      ((dx⁻¹ * x 0 - dy⁻¹ * y 0) * (dx⁻¹ * x 0 - dy⁻¹ * y 0) -
        (dx⁻¹ * x 1 - dy⁻¹ * y 1) * (dx⁻¹ * x 1 - dy⁻¹ * y 1) -
        (dx⁻¹ * x 2 - dy⁻¹ * y 2) * (dx⁻¹ * x 2 - dy⁻¹ * y 2) -
        (dx⁻¹ * x 3 - dy⁻¹ * y 3) * (dx⁻¹ * x 3 - dy⁻¹ * y 3)) =
      dx⁻¹ ^ 2 * dx + dy⁻¹ ^ 2 * dy -
        2 * dx⁻¹ * dy⁻¹ * (x 0 * y 0 - x 1 * y 1 - x 2 * y 2 - x 3 * y 3) := by ring
  have hrhs :
      (x 0 - y 0) * (x 0 - y 0) - (x 1 - y 1) * (x 1 - y 1) -
        (x 2 - y 2) * (x 2 - y 2) - (x 3 - y 3) * (x 3 - y 3) =
      dx + dy - 2 * (x 0 * y 0 - x 1 * y 1 - x 2 * y 2 - x 3 * y 3) := by ring
  rw [hxy, hrhs]
  field_simp [hx', hy']
  ring

/-! ## 3. Finite Matrix 5-Grading (`Matrix (Fin 6) (Fin 6) ℝ`)

This is the weight grading of the full matrix Lie algebra under `dilatonOp6`.
The algebraic involution `invOp6` reverses its weights. No identification with
the standard conformal Lie algebra or with the spacetime map `conformalInv`
is constructed here. -/

/-- Matrix commutator bracket `[X, Y] = X Y - Y X` on `M₆(ℝ)`. -/
def lieBracket6 (X Y : Matrix (Fin 6) (Fin 6) ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  X * Y - Y * X

/-- Diagonal `g₀` dilaton grading operator `D = diag(1, 1, 0, 0, -1, -1)` whose adjoint
spectrum separates `M₆(ℝ)` into the exact five Weyl grades `{-2, -1, 0, +1, +2}`. -/
def dilatonOp6 : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.diagonal ![1, 1, 0, 0, -1, -1]

/-- Predicate asserting `X ∈ g_k` under `[D, X] = weight k • X`. -/
def HasFiveGrade (g : FiveGrade) (X : Matrix (Fin 6) (Fin 6) ℝ) : Prop :=
  lieBracket6 dilatonOp6 X = (FiveGrade.weight g : ℝ) • X

/-- Exact additive grading closure under the Lie bracket `[g_a, g_b] ⊆ g_{a+b}`. -/
theorem hasFiveGrade_lieBracket {g₁ g₂ g₃ : FiveGrade}
    (hsum : FiveGrade.weight g₁ + FiveGrade.weight g₂ = FiveGrade.weight g₃)
    {X Y : Matrix (Fin 6) (Fin 6) ℝ}
    (hX : HasFiveGrade g₁ X) (hY : HasFiveGrade g₂ Y) :
    HasFiveGrade g₃ (lieBracket6 X Y) := by
  dsimp [HasFiveGrade, lieBracket6] at hX hY ⊢
  have hjac :
      dilatonOp6 * (X * Y - Y * X) - (X * Y - Y * X) * dilatonOp6 =
        (dilatonOp6 * X - X * dilatonOp6) * Y + X * (dilatonOp6 * Y - Y * dilatonOp6) -
          ((dilatonOp6 * Y - Y * dilatonOp6) * X + Y * (dilatonOp6 * X - X * dilatonOp6)) := by
    noncomm_ring
  rw [hjac, hX, hY]
  have hwt : ((FiveGrade.weight g₁ : ℝ) + (FiveGrade.weight g₂ : ℝ)) =
      (FiveGrade.weight g₃ : ℝ) := by
    exact_mod_cast hsum
  simp only [Matrix.smul_mul, Matrix.mul_smul]
  rw [← add_smul, ← add_smul, add_comm (FiveGrade.weight g₂ : ℝ) (FiveGrade.weight g₁ : ℝ),
    ← smul_sub, hwt]

private lemma dilatonDiag_vals :
    ∀ k : Fin 6, (![1, 1, 0, 0, -1, -1] : Fin 6 → ℝ) k = 1 ∨
      (![1, 1, 0, 0, -1, -1] : Fin 6 → ℝ) k = 0 ∨
      (![1, 1, 0, 0, -1, -1] : Fin 6 → ℝ) k = -1 := by
  intro k; fin_cases k <;> simp

private lemma hasFiveGrade_entry_vanish {g : FiveGrade} {X : Matrix (Fin 6) (Fin 6) ℝ}
    (hX : HasFiveGrade g X) (i j : Fin 6)
    (hne : (![1, 1, 0, 0, -1, -1] : Fin 6 → ℝ) i -
      (![1, 1, 0, 0, -1, -1] : Fin 6 → ℝ) j ≠ (FiveGrade.weight g : ℝ)) :
    X i j = 0 := by
  have hij := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℝ => M i j) hX
  simp only [lieBracket6, dilatonOp6, Matrix.sub_apply, Matrix.diagonal_mul,
    Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul] at hij
  have hmul : ((![1, 1, 0, 0, -1, -1] : Fin 6 → ℝ) i -
      (![1, 1, 0, 0, -1, -1] : Fin 6 → ℝ) j - (FiveGrade.weight g : ℝ)) * X i j = 0 := by
    linarith
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne)

/-- Any two elements in the `+2` translation sector commute automatically (`g_{+4} = 0`). -/
theorem hasFiveGrade_p2_comm_zero {X Y : Matrix (Fin 6) (Fin 6) ℝ}
    (hX : HasFiveGrade FiveGrade.p2 X) (hY : HasFiveGrade FiveGrade.p2 Y) :
    lieBracket6 X Y = 0 := by
  have hmulZero : ∀ A B : Matrix (Fin 6) (Fin 6) ℝ,
      HasFiveGrade FiveGrade.p2 A → HasFiveGrade FiveGrade.p2 B → A * B = 0 := by
    intro A B hA hB
    ext i j
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rcases dilatonDiag_vals k with hk | hk | hk
    · have hA0 := hasFiveGrade_entry_vanish hA i k (by
        rcases dilatonDiag_vals i with hi | hi | hi <;>
          simp [hi, hk, FiveGrade.weight] <;> norm_num)
      rw [hA0, zero_mul]
    · have hA0 := hasFiveGrade_entry_vanish hA i k (by
        (rcases dilatonDiag_vals i with hi | hi | hi <;>
          simp [hi, hk, FiveGrade.weight]); norm_num)
      rw [hA0, zero_mul]
    · have hB0 := hasFiveGrade_entry_vanish hB k j (by
        rcases dilatonDiag_vals j with hj | hj | hj <;>
          simp [hk, hj, FiveGrade.weight] <;> norm_num)
      rw [hB0, mul_zero]
  rw [lieBracket6, hmulZero X Y hX hY, hmulZero Y X hY hX, sub_self]

/-- Any two elements in the `-2` special-conformal sector commute automatically (`g_{-4} = 0`). -/
theorem hasFiveGrade_m2_comm_zero {X Y : Matrix (Fin 6) (Fin 6) ℝ}
    (hX : HasFiveGrade FiveGrade.m2 X) (hY : HasFiveGrade FiveGrade.m2 Y) :
    lieBracket6 X Y = 0 := by
  have hmulZero : ∀ A B : Matrix (Fin 6) (Fin 6) ℝ,
      HasFiveGrade FiveGrade.m2 A → HasFiveGrade FiveGrade.m2 B → A * B = 0 := by
    intro A B hA hB
    ext i j
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rcases dilatonDiag_vals k with hk | hk | hk
    · have hB0 := hasFiveGrade_entry_vanish hB k j (by
        rcases dilatonDiag_vals j with hj | hj | hj <;>
          simp [hk, hj, FiveGrade.weight] <;> norm_num)
      rw [hB0, mul_zero]
    · have hA0 := hasFiveGrade_entry_vanish hA i k (by
        (rcases dilatonDiag_vals i with hi | hi | hi <;>
          simp [hi, hk, FiveGrade.weight]); norm_num)
      rw [hA0, zero_mul]
    · have hA0 := hasFiveGrade_entry_vanish hA i k (by
        rcases dilatonDiag_vals i with hi | hi | hi <;>
          simp [hi, hk, FiveGrade.weight] <;> norm_num)
      rw [hA0, zero_mul]
  rw [lieBracket6, hmulZero X Y hX hY, hmulZero Y X hY hX, sub_self]

/-- Algebraic involution `invOp6` swapping the `+1` and `-1` eigenspaces of
`dilatonOp6`. Its relation to spacetime `conformalInv` is not asserted. -/
def invOp6 : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j => if j = (![4, 5, 2, 3, 0, 1] : Fin 6 → Fin 6) i then 1 else 0

theorem invOp6_sq : invOp6 * invOp6 = (1 : Matrix (Fin 6) (Fin 6) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [invOp6, Matrix.mul_apply, Fin.sum_univ_six]

theorem invOp6_dilatonOp6 :
    invOp6 * dilatonOp6 * invOp6 = -dilatonOp6 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [invOp6, dilatonOp6, Matrix.mul_apply, Matrix.diagonal, Fin.sum_univ_six]

/-- The matrix involution reverses the five-grade Weyl weight `g ↦ -g`. -/
theorem hasFiveGrade_inv_conj {g g' : FiveGrade}
    (hopp : FiveGrade.weight g' = -FiveGrade.weight g)
    {X : Matrix (Fin 6) (Fin 6) ℝ} (hX : HasFiveGrade g X) :
    HasFiveGrade g' (invOp6 * X * invOp6) := by
  dsimp [HasFiveGrade, lieBracket6] at hX ⊢
  have h1 : dilatonOp6 * invOp6 = -(invOp6 * dilatonOp6) := by
    calc
      dilatonOp6 * invOp6 = (dilatonOp6 * invOp6) * (invOp6 * invOp6) := by
        rw [invOp6_sq, Matrix.mul_one]
      _ = dilatonOp6 * (invOp6 * invOp6) * invOp6 := by simp only [Matrix.mul_assoc]
      _ = -(invOp6 * dilatonOp6) := by
        calc
          dilatonOp6 * (invOp6 * invOp6) * invOp6
              = (-(invOp6 * dilatonOp6 * invOp6)) * invOp6 := by
                rw [invOp6_sq, Matrix.mul_one, invOp6_dilatonOp6, neg_neg]
          _ = -(invOp6 * dilatonOp6 * (invOp6 * invOp6)) := by
                simp only [Matrix.mul_assoc, neg_mul]
          _ = -(invOp6 * dilatonOp6) := by rw [invOp6_sq, Matrix.mul_one]
  have h2 : invOp6 * dilatonOp6 = -(dilatonOp6 * invOp6) := by
    rw [h1, neg_neg]
  have hwt : (FiveGrade.weight g' : ℝ) = -(FiveGrade.weight g : ℝ) := by
    exact_mod_cast hopp
  calc
    dilatonOp6 * (invOp6 * X * invOp6) - (invOp6 * X * invOp6) * dilatonOp6
        = -(invOp6 * dilatonOp6) * X * invOp6 - invOp6 * X * (-(dilatonOp6 * invOp6)) := by
          rw [← h1, ← h2]
          simp only [Matrix.mul_assoc]
    _ = -invOp6 * (dilatonOp6 * X - X * dilatonOp6) * invOp6 := by
          noncomm_ring
    _ = -invOp6 * ((FiveGrade.weight g : ℝ) • X) * invOp6 := by rw [hX]
    _ = (FiveGrade.weight g' : ℝ) • (invOp6 * X * invOp6) := by
          rw [hwt, Matrix.mul_smul, Matrix.smul_mul, Matrix.neg_mul, Matrix.neg_mul,
            smul_neg, neg_smul]

/-- Explicit nonzero generators realizing all five grades `g_{-2}, g_{-1}, g_0, g_{+1}, g_{+2}`. -/
def genP2 : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j => if i = 0 ∧ j = 4 then 1 else 0

def genQ1a : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j => if i = 0 ∧ j = 2 then 1 else 0

def genQ1b : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j => if i = 2 ∧ j = 4 then 1 else 0

def genM0 : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j => if i = 0 ∧ j = 0 then 1 else if i = 4 ∧ j = 4 then -1 else 0

def genS1a : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j => if i = 4 ∧ j = 2 then 1 else 0

def genS1b : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j => if i = 2 ∧ j = 0 then 1 else 0

def genK2 : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j => if i = 4 ∧ j = 0 then 1 else 0

theorem genP2_hasGrade : HasFiveGrade FiveGrade.p2 genP2 := by
  dsimp [HasFiveGrade, lieBracket6, dilatonOp6, genP2, FiveGrade.weight]
  ext i j; (fin_cases i <;> fin_cases j <;> simp); norm_num

/-- The width contribution is represented by the existing grade-`+2` root
vector of the finite five-graded matrix algebra. -/
def dilatonWidthGradeGenerator (φ : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  (-dilatonWidth φ / 2) • genP2

/-- The dilaton width term is a homogeneous element of grade `+2`, not an
invariance defect external to the five-grade algebra. -/
theorem dilatonWidthGradeGenerator_hasGrade (φ : ℝ) :
    HasFiveGrade FiveGrade.p2 (dilatonWidthGradeGenerator φ) := by
  have hp := genP2_hasGrade
  change lieBracket6 dilatonOp6 genP2 = (2 : ℝ) • genP2 at hp
  change lieBracket6 dilatonOp6 ((-dilatonWidth φ / 2) • genP2) =
    (2 : ℝ) • ((-dilatonWidth φ / 2) • genP2)
  calc
    lieBracket6 dilatonOp6 ((-dilatonWidth φ / 2) • genP2) =
        (-dilatonWidth φ / 2) • lieBracket6 dilatonOp6 genP2 := by
          simp [lieBracket6, ← smul_sub]
    _ = (2 : ℝ) • ((-dilatonWidth φ / 2) • genP2) := by
          rw [hp]
          simp [smul_smul, mul_comm]

/-- The grading operator acts on the width contribution with its natural
eigenvalue `+2`. -/
theorem dilatonWidthGradeGenerator_bracket (φ : ℝ) :
    lieBracket6 dilatonOp6 (dilatonWidthGradeGenerator φ) =
      (2 : ℝ) • dilatonWidthGradeGenerator φ := by
  exact dilatonWidthGradeGenerator_hasGrade φ

/-- Dilaton scaling acts on the concrete grade-`+2` matrix generator with its
native Weyl weight. -/
theorem dilatonWidthGradeGenerator_transform (lam φ : ℝ) :
    dilatonWidthGradeGenerator (φ - lam) =
      Real.exp (2 * lam) • dilatonWidthGradeGenerator φ := by
  dsimp [dilatonWidthGradeGenerator]
  rw [dilatonWidth_shift]
  rw [smul_smul]
  congr 1
  rw [neg_div, mul_div_assoc, ← mul_neg, ← neg_div]

/-- At the zero-displacement point, the grade-`+2` coefficient itself changes
by the grade action. For `λ = log 2`, it is multiplied by four, yielding `-2`
from its initial value `-1/2`. This is the former numerical discrepancy,
now witnessed as a natural grade component. -/
theorem syngeKahler_zero_displacement_p2_grade_action :
    syngeKahlerExponentGrade (0 - Real.log 2) (0 : Fin 4 → ℝ) FiveGrade.p2 =
        4 * syngeKahlerExponentGrade 0 (0 : Fin 4 → ℝ) FiveGrade.p2 ∧
      syngeKahlerExponentGrade 0 (0 : Fin 4 → ℝ) FiveGrade.p2 = -(1 / 2 : ℝ) ∧
      syngeKahlerExponentGrade (0 - Real.log 2) (0 : Fin 4 → ℝ) FiveGrade.p2 = -2 := by
  have hlog : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  have hlog2 : Real.exp (2 * Real.log 2) = 4 := by
    rw [show 2 * Real.log 2 = Real.log 2 + Real.log 2 by ring,
      Real.exp_add, hlog]
    norm_num
  simp [syngeKahlerExponentGrade, dilatonWidth, hlog2]
  norm_num

theorem genQ1a_hasGrade : HasFiveGrade FiveGrade.p1 genQ1a := by
  dsimp [HasFiveGrade, lieBracket6, dilatonOp6, genQ1a, FiveGrade.weight]
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem genQ1b_hasGrade : HasFiveGrade FiveGrade.p1 genQ1b := by
  dsimp [HasFiveGrade, lieBracket6, dilatonOp6, genQ1b, FiveGrade.weight]
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem genM0_hasGrade : HasFiveGrade FiveGrade.zero genM0 := by
  dsimp [HasFiveGrade, lieBracket6, dilatonOp6, genM0, FiveGrade.weight]
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem genS1a_hasGrade : HasFiveGrade FiveGrade.m1 genS1a := by
  dsimp [HasFiveGrade, lieBracket6, dilatonOp6, genS1a, FiveGrade.weight]
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem genS1b_hasGrade : HasFiveGrade FiveGrade.m1 genS1b := by
  dsimp [HasFiveGrade, lieBracket6, dilatonOp6, genS1b, FiveGrade.weight]
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem genK2_hasGrade : HasFiveGrade FiveGrade.m2 genK2 := by
  dsimp [HasFiveGrade, lieBracket6, dilatonOp6, genK2, FiveGrade.weight]
  ext i j; (fin_cases i <;> fin_cases j <;> simp); norm_num

/-- Non-vacuous 5-graded supertranslation, special-superconformal, and Poincaré–conformal
brackets (`[g_{+1}, g_{+1}] = g_{+2}`, `[g_{-1}, g_{-1}] = g_{-2}`, `[g_{+2}, g_{-2}] = g_0`). -/
theorem fiveGrade_witness_brackets :
    (lieBracket6 genQ1a genQ1b = genP2 ∧ genP2 ≠ 0) ∧
    (lieBracket6 genS1a genS1b = genK2 ∧ genK2 ≠ 0) ∧
    (lieBracket6 genP2 genK2 = genM0 ∧ genM0 ≠ 0) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [lieBracket6, genQ1a, genQ1b, genP2, Matrix.mul_apply]
  · intro h; have h04 := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℝ => M 0 4) h; norm_num [genP2] at h04
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [lieBracket6, genS1a, genS1b, genK2, Matrix.mul_apply]
  · intro h; have h40 := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℝ => M 4 0) h; norm_num [genK2] at h40
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [lieBracket6, genP2, genK2, genM0, Matrix.mul_apply]
  · intro h; have h00 := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℝ => M 0 0) h; norm_num [genM0] at h00

/-- The dilaton width component uses the naturally generated `+2` root:
the existing `p1`-by-`p1` bracket creates `genP2`, and scalar multiplication
by the width coefficient places the Synge–Kähler mass term in that grade. -/
theorem dilatonWidthGradeGenerator_from_grade_one_bracket (φ : ℝ) :
    dilatonWidthGradeGenerator φ =
      (-dilatonWidth φ / 2) • lieBracket6 genQ1a genQ1b := by
  change (-dilatonWidth φ / 2) • genP2 =
    (-dilatonWidth φ / 2) • lieBracket6 genQ1a genQ1b
  rw [← fiveGrade_witness_brackets.1.1]

private def fmdMatA : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => if i = 0 ∧ j = 0 then 1 else 0

private def fmdMatB : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0

theorem fmdMat_noncomm : fmdMatA * fmdMatB ≠ fmdMatB * fmdMatA := by
  intro h
  have h01 := congr_fun (congr_fun h 0) 1
  simp [fmdMatA, fmdMatB, Matrix.mul_apply] at h01

theorem fmdMat6_noncomm :
    ∃ a b : Matrix (Fin 6) (Fin 6) ℝ, a * b ≠ b * a := by
  refine ⟨Matrix.of fun i j => if i = 0 ∧ j = 0 then 1 else 0,
    Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0, ?_⟩
  intro h
  have h01 := congr_fun (congr_fun h 0) 1
  simp [Matrix.mul_apply] at h01

end InfoGeometry.Canonical.RelativisticFMD5Graded

#print axioms InfoGeometry.Canonical.RelativisticFMD5Graded.syngeKahler_exponent_dilaton_residual
#print axioms InfoGeometry.Canonical.RelativisticFMD5Graded.syngeKahler_exponent_grade_transform
#print axioms InfoGeometry.Canonical.RelativisticFMD5Graded.syngeKahler_exponent_dilaton_residual_eq_p2_grade_increment
#print axioms InfoGeometry.Canonical.RelativisticFMD5Graded.dilatonWidthGradeGenerator_bracket
#print axioms InfoGeometry.Canonical.RelativisticFMD5Graded.dilatonWidthGradeGenerator_transform
#print axioms InfoGeometry.Canonical.RelativisticFMD5Graded.dilatonWidthGradeGenerator_from_grade_one_bracket
#print axioms InfoGeometry.Canonical.RelativisticFMD5Graded.syngeKahler_zero_displacement_p2_grade_action
#print axioms InfoGeometry.Canonical.RelativisticFMD5Graded.fiveGrade_witness_brackets
