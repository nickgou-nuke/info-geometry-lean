/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
import InfoGeometry.Canonical.AitchisonCLRCartanSimplexBridge
import InfoGeometry.Dynamics.RapiditySpace
import InfoGeometry.Dynamics.HyperbolicComponent

set_option autoImplicit false

/-!
# Aitchison CLR Simplex, Relativistic Rapidity, and Weyl-Gauge Partition Invariance

This module connects `InfoGeometry.Canonical.AitchisonCLRCartanSimplexBridge` directly to
`InfoGeometry.Dynamics.RapiditySpace` and `InfoGeometry.Dynamics.HyperbolicComponent`:

1. **Binary Logit ↔ Rapidity ↔ Hyperbolic Boost Isomorphism:**
   * `probOfRapidity η = (1 + tanh η) / 2 = exp η / (exp η + exp (-η)) ∈ (0, 1)`;
   * `logit (probOfRapidity η) = 2 η`, `(clr1, clr2) (probOfRapidity η) = (η, -η)`, and
     `probOfRapidity (logit p / 2) = p` on `(0, 1)`;
   * Exact equivalence of Einstein velocity addition `(v₁ + v₂) / (1 + v₁ v₂)`, Aitchison
     binary perturbation `(p * q) / (p * q + (1 - p) * (1 - q))`, rapidity addition `η₁ + η₂`,
     and matrix multiplication of diagonal boosts `componentAReal η₁ * componentAReal η₂`.
2. **General `N`-Simplex Aitchison CLR & Weyl-Gauge Partition-of-Unity Invariance:**
   * Centered log-ratio `clrN p` sums to `0` (`∑ i, clrN p i = 0`) and linearizes the
     `N`-simplex Aitchison perturbation `clrN (aitchisonPerturbN p q) i = clrN p i + clrN q i`;
   * The partition-of-unity softmax `softmaxN η` is strictly invariant under uniform Weyl
     scale shifts `η ↦ (fun i => η i - Γ)` (`Z ↦ exp (-Γ) Z` cancels identically).
-/

noncomputable section

namespace InfoGeometry.Canonical.AitchisonRapidityWeylBridge

open scoped BigOperators
open InfoGeometry.Canonical.AitchisonCLRCartanSimplexBridge
open InfoGeometry.Dynamics.HyperbolicComponent

/-! ## 1. Binary Logit ↔ Rapidity ↔ Boost Isomorphism -/

/-- Binary forward-cone probability `(1 + tanh η) / 2` parameterized by rapidity `η : ℝ`. -/
def probOfRapidity (η : ℝ) : ℝ :=
  (1 + Real.tanh η) / 2

theorem probOfRapidity_eq_softmax (η : ℝ) :
    probOfRapidity η = Real.exp η / (Real.exp η + Real.exp (-η)) := by
  dsimp [probOfRapidity]
  rw [Real.tanh_eq]
  have hpos : Real.exp η + Real.exp (-η) ≠ 0 :=
    ne_of_gt (add_pos (Real.exp_pos η) (Real.exp_pos (-η)))
  field_simp [hpos]
  ring

theorem probOfRapidity_mem_Ioo (η : ℝ) :
    0 < probOfRapidity η ∧ probOfRapidity η < 1 := by
  rw [probOfRapidity_eq_softmax]
  have he1 : 0 < Real.exp η := Real.exp_pos η
  have he2 : 0 < Real.exp (-η) := Real.exp_pos (-η)
  have hden : 0 < Real.exp η + Real.exp (-η) := add_pos he1 he2
  exact ⟨div_pos he1 hden, (div_lt_one hden).mpr (by linarith)⟩

theorem one_sub_probOfRapidity (η : ℝ) :
    1 - probOfRapidity η = Real.exp (-η) / (Real.exp η + Real.exp (-η)) := by
  rw [probOfRapidity_eq_softmax]
  have hden : Real.exp η + Real.exp (-η) ≠ 0 :=
    ne_of_gt (add_pos (Real.exp_pos η) (Real.exp_pos (-η)))
  field_simp [hden]
  ring

/-- Exact logit-rapidity isomorphism: `logit (probOfRapidity η) = 2 η`. -/
theorem logit_probOfRapidity (η : ℝ) :
    logit (probOfRapidity η) = 2 * η := by
  dsimp [logit]
  rw [probOfRapidity_eq_softmax]
  have hden : Real.exp η + Real.exp (-η) ≠ 0 :=
    ne_of_gt (add_pos (Real.exp_pos η) (Real.exp_pos (-η)))
  have hsub : 1 - Real.exp η / (Real.exp η + Real.exp (-η)) =
      Real.exp (-η) / (Real.exp η + Real.exp (-η)) := by
    field_simp [hden]; ring
  rw [hsub, div_div_div_cancel_right₀ hden, ← Real.exp_sub, sub_neg_eq_add, Real.log_exp]
  ring

/-- Centered log-ratio coordinates recover `(η, -η)` directly from `probOfRapidity η`. -/
theorem clr_probOfRapidity (η : ℝ) :
    clr1 (probOfRapidity η) = η ∧ clr2 (probOfRapidity η) = -η := by
  dsimp [clr1, clr2]
  rw [logit_probOfRapidity]
  constructor <;> ring

/-- Inverse map: every interior probability `p ∈ (0, 1)` equals `probOfRapidity (logit p / 2)`. -/
theorem probOfRapidity_half_logit {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    probOfRapidity (logit p / 2) = p := by
  have h1mp : 0 < 1 - p := sub_pos.mpr hp1
  have hratio : 0 < p / (1 - p) := div_pos hp0 h1mp
  have hre : Real.exp (logit p / 2) * Real.exp (logit p / 2) = p / (1 - p) := by
    rw [← Real.exp_add, show logit p / 2 + logit p / 2 = logit p by ring]
    dsimp [logit]
    exact Real.exp_log hratio
  have hprod : Real.exp (logit p / 2) * Real.exp (-(logit p / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [probOfRapidity_eq_softmax]
  have hne : Real.exp (logit p / 2) ≠ 0 := ne_of_gt (Real.exp_pos _)
  have hden : Real.exp (logit p / 2) + Real.exp (-(logit p / 2)) ≠ 0 :=
    ne_of_gt (add_pos (Real.exp_pos _) (Real.exp_pos _))
  have h1pne : 1 - p ≠ 0 := ne_of_gt h1mp
  have hmul : Real.exp (logit p / 2) / (Real.exp (logit p / 2) + Real.exp (-(logit p / 2))) =
      (p / (1 - p)) / (p / (1 - p) + 1) := by
    calc
      Real.exp (logit p / 2) / (Real.exp (logit p / 2) + Real.exp (-(logit p / 2)))
          = (Real.exp (logit p / 2) * Real.exp (logit p / 2)) /
              ((Real.exp (logit p / 2) + Real.exp (-(logit p / 2))) * Real.exp (logit p / 2)) := by
            field_simp [hne, hden]
      _ = (Real.exp (logit p / 2) * Real.exp (logit p / 2)) /
            (Real.exp (logit p / 2) * Real.exp (logit p / 2) +
              Real.exp (-(logit p / 2)) * Real.exp (logit p / 2)) := by ring
      _ = (p / (1 - p)) / (p / (1 - p) + 1) := by
            rw [hre, mul_comm (Real.exp (-(logit p / 2))), hprod]
  rw [hmul]
  field_simp [h1pne]
  ring

private lemma tanh_eq_sq_div (η : ℝ) :
    Real.tanh η = (Real.exp η ^ 2 - 1) / (Real.exp η ^ 2 + 1) := by
  rw [Real.tanh_eq, Real.exp_neg]
  have he : Real.exp η ≠ 0 := ne_of_gt (Real.exp_pos η)
  field_simp [he]

private lemma probOfRapidity_eq_sq_div (η : ℝ) :
    probOfRapidity η = Real.exp η ^ 2 / (Real.exp η ^ 2 + 1) := by
  rw [probOfRapidity_eq_softmax, Real.exp_neg]
  have he : Real.exp η ≠ 0 := ne_of_gt (Real.exp_pos η)
  field_simp [he]

/-- Einstein relativistic velocity addition `(v₁ + v₂) / (1 + v₁ v₂)`. -/
def einsteinVelocityAdd (v₁ v₂ : ℝ) : ℝ :=
  (v₁ + v₂) / (1 + v₁ * v₂)

theorem tanh_add_eq_einsteinVelocityAdd (η₁ η₂ : ℝ) :
    Real.tanh (η₁ + η₂) = einsteinVelocityAdd (Real.tanh η₁) (Real.tanh η₂) := by
  dsimp [einsteinVelocityAdd]
  rw [tanh_eq_sq_div, tanh_eq_sq_div, tanh_eq_sq_div, Real.exp_add]
  set a := Real.exp η₁
  set b := Real.exp η₂
  have hden : ((a ^ 2 + 1) * (b ^ 2 + 1)) ≠ 0 := by positivity
  have hnum : (a ^ 2 - 1) / (a ^ 2 + 1) + (b ^ 2 - 1) / (b ^ 2 + 1) =
      (2 * (a ^ 2 * b ^ 2 - 1)) / ((a ^ 2 + 1) * (b ^ 2 + 1)) := by
    field_simp
    ring
  have hbot : 1 + (a ^ 2 - 1) / (a ^ 2 + 1) * ((b ^ 2 - 1) / (b ^ 2 + 1)) =
      (2 * (a ^ 2 * b ^ 2 + 1)) / ((a ^ 2 + 1) * (b ^ 2 + 1)) := by
    field_simp
    ring
  have hmul : (a * b) ^ 2 = a ^ 2 * b ^ 2 := by ring
  rw [hnum, hbot, hmul, div_div_div_cancel_right₀ hden, mul_div_mul_left _ _ (by norm_num)]

/-- Binary Aitchison simplex perturbation `(p * q) / (p * q + (1 - p) * (1 - q))`. -/
def aitchisonPerturb2 (p q : ℝ) : ℝ :=
  (p * q) / (p * q + (1 - p) * (1 - q))

/-- Aitchison perturbation is identically rapidity addition on `probOfRapidity`. -/
theorem aitchisonPerturb2_probOfRapidity (η₁ η₂ : ℝ) :
    aitchisonPerturb2 (probOfRapidity η₁) (probOfRapidity η₂) =
      probOfRapidity (η₁ + η₂) := by
  dsimp [aitchisonPerturb2]
  rw [probOfRapidity_eq_sq_div η₁, probOfRapidity_eq_sq_div η₂,
    probOfRapidity_eq_sq_div (η₁ + η₂), Real.exp_add]
  set a := Real.exp η₁
  set b := Real.exp η₂
  have hden : ((a ^ 2 + 1) * (b ^ 2 + 1)) ≠ 0 := by positivity
  have hbot : a ^ 2 / (a ^ 2 + 1) * (b ^ 2 / (b ^ 2 + 1)) +
      (1 - a ^ 2 / (a ^ 2 + 1)) * (1 - b ^ 2 / (b ^ 2 + 1)) =
      (a ^ 2 * b ^ 2 + 1) / ((a ^ 2 + 1) * (b ^ 2 + 1)) := by
    field_simp
    ring
  have hmul : (a * b) ^ 2 = a ^ 2 * b ^ 2 := by ring
  rw [hbot, hmul, div_mul_div_comm, div_div_div_cancel_right₀ hden]

theorem logit_aitchisonPerturb2 {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) :
    logit (aitchisonPerturb2 p q) = logit p + logit q := by
  rw [← probOfRapidity_half_logit hp0 hp1, ← probOfRapidity_half_logit hq0 hq1,
    aitchisonPerturb2_probOfRapidity, logit_probOfRapidity,
    logit_probOfRapidity, logit_probOfRapidity]
  ring

/-- Normalized `SL(2,ℝ)` hyperbolic component `componentAReal η = diag(e^η, e^{-η})` recovers
`probOfRapidity η` and transforms Aitchison perturbation into matrix multiplication. -/
theorem probOfRapidity_eq_componentAReal_ratio (η : ℝ) :
    probOfRapidity η =
      componentAReal η 0 0 / (componentAReal η 0 0 + componentAReal η 1 1) := by
  rw [probOfRapidity_eq_softmax]
  simp [componentAReal]

theorem aitchisonPerturb2_eq_componentAReal_mul (η₁ η₂ : ℝ) :
    aitchisonPerturb2 (probOfRapidity η₁) (probOfRapidity η₂) =
      (componentAReal η₁ * componentAReal η₂) 0 0 /
        ((componentAReal η₁ * componentAReal η₂) 0 0 +
          (componentAReal η₁ * componentAReal η₂) 1 1) := by
  rw [aitchisonPerturb2_probOfRapidity,
    InfoGeometry.Dynamics.RapiditySpace.rapidity_additive_composition,
    probOfRapidity_eq_componentAReal_ratio]

/-! ## 2. General `N`-Simplex Aitchison CLR & Weyl-Gauge Partition Invariance -/

/-- Centered log-ratio transform `clr(p)_i = log(p_i) - (1/n) ∑_k log(p_k)` on `Fin n`. -/
def clrN {n : ℕ} (p : Fin n → ℝ) (i : Fin n) : ℝ :=
  Real.log (p i) - (∑ k : Fin n, Real.log (p k)) / (n : ℝ)

theorem clrN_sum_zero {n : ℕ} (hn : 0 < n) (p : Fin n → ℝ) :
    ∑ i : Fin n, clrN p i = 0 := by
  dsimp [clrN]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  field_simp [hn0]
  ring

/-- `N`-simplex Aitchison perturbation `(p_i * q_i) / ∑_k (p_k * q_k)`. -/
def aitchisonPerturbN {n : ℕ} (p q : Fin n → ℝ) (i : Fin n) : ℝ :=
  (p i * q i) / (∑ k : Fin n, p k * q k)

theorem aitchisonPerturbN_pos_sum_one {n : ℕ} (hn : 0 < n) {p q : Fin n → ℝ}
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) :
    (∀ i, 0 < aitchisonPerturbN p q i) ∧ ∑ i : Fin n, aitchisonPerturbN p q i = 1 := by
  have hdenPos : 0 < ∑ k : Fin n, p k * q k :=
    Finset.sum_pos (fun k _ => mul_pos (hp k) (hq k))
      ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  refine ⟨fun i => div_pos (mul_pos (hp i) (hq i)) hdenPos, ?_⟩
  dsimp [aitchisonPerturbN]
  rw [← Finset.sum_div, div_self (ne_of_gt hdenPos)]

/-- Aitchison CLR is an exact additive homomorphism on the interior `N`-simplex. -/
theorem clrN_aitchisonPerturbN {n : ℕ} (hn : 0 < n) {p q : Fin n → ℝ}
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (i : Fin n) :
    clrN (aitchisonPerturbN p q) i = clrN p i + clrN q i := by
  have hdenPos : 0 < ∑ k : Fin n, p k * q k :=
    Finset.sum_pos (fun k _ => mul_pos (hp k) (hq k))
      ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hlog : ∀ k : Fin n,
      Real.log (aitchisonPerturbN p q k) =
        Real.log (p k) + Real.log (q k) - Real.log (∑ j : Fin n, p j * q j) := by
    intro k
    dsimp [aitchisonPerturbN]
    rw [Real.log_div (ne_of_gt (mul_pos (hp k) (hq k))) (ne_of_gt hdenPos),
      Real.log_mul (ne_of_gt (hp k)) (ne_of_gt (hq k))]
  dsimp [clrN]
  simp_rw [hlog]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  field_simp [hn0]
  ring

/-- Canonical Boltzmann/softmax map `exp(η_i) / ∑_k exp(η_k)` from rapidity space to `Δ^{n-1}`. -/
def softmaxN {n : ℕ} (η : Fin n → ℝ) (i : Fin n) : ℝ :=
  Real.exp (η i) / (∑ k : Fin n, Real.exp (η k))

theorem softmaxN_pos_sum_one {n : ℕ} (hn : 0 < n) (η : Fin n → ℝ) :
    (∀ i, 0 < softmaxN η i) ∧ ∑ i : Fin n, softmaxN η i = 1 := by
  have hdenPos : 0 < ∑ k : Fin n, Real.exp (η k) :=
    Finset.sum_pos (fun k _ => Real.exp_pos (η k)) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  refine ⟨fun i => div_pos (Real.exp_pos (η i)) hdenPos, ?_⟩
  dsimp [softmaxN]
  rw [← Finset.sum_div, div_self (ne_of_gt hdenPos)]

/-- Weyl-gauge partition-of-unity invariance: shifting all modular energies by a scale anomaly
`Γ` leaves `softmaxN` strictly unchanged because `Z ↦ exp (-Γ) Z` cancels in the ratio. -/
theorem softmaxN_weyl_shift_invariant {n : ℕ} (η : Fin n → ℝ) (Γ : ℝ) :
    softmaxN (fun i => η i - Γ) = softmaxN η := by
  ext i
  dsimp [softmaxN]
  have hsub : ∀ k : Fin n, Real.exp (η k - Γ) = Real.exp (-Γ) * Real.exp (η k) := by
    intro k
    rw [sub_eq_add_neg, add_comm, Real.exp_add]
  simp_rw [hsub, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ (ne_of_gt (Real.exp_pos (-Γ)))

/-- `clrN` inverts `softmaxN` up to the zero-sum Cartan projection `η_i - η̄`. -/
theorem clrN_softmaxN {n : ℕ} (hn : 0 < n) (η : Fin n → ℝ) (i : Fin n) :
    clrN (softmaxN η) i = η i - (∑ k : Fin n, η k) / (n : ℝ) := by
  have hdenPos : 0 < ∑ k : Fin n, Real.exp (η k) :=
    Finset.sum_pos (fun k _ => Real.exp_pos (η k)) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hlog : ∀ k : Fin n,
      Real.log (softmaxN η k) = η k - Real.log (∑ j : Fin n, Real.exp (η j)) := by
    intro k
    dsimp [softmaxN]
    rw [Real.log_div (ne_of_gt (Real.exp_pos (η k))) (ne_of_gt hdenPos), Real.log_exp]
  dsimp [clrN]
  simp_rw [hlog]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  field_simp [hn0]
  ring

end InfoGeometry.Canonical.AitchisonRapidityWeylBridge
