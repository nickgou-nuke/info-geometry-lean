/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.CFT.NarainTDuality
import InfoGeometry.Algebra.FiniteSpinAlgebra
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-!
# Narain T-Duality Capstone and Twisted Sector Bounds

Packages canonical Narain T-duality radius involution and momentum exchange together with:
- `TachyonFreeTwist`: level-matching twist vector `(δL, δR)` with `∑ δL² - ∑ δR² = 2`,
  establishing non-negativity of the twisted-sector left-moving mass squared;
- `IsSymmetricNarainLattice` and `rightParityFlip`: right-mover parity reflection;
- `symmetric_lattice_extremum`: criticality of duality-invariant boost functionals at `β = 0`.
-/

namespace InfoGeometry.Canonical.NarainTDualityCapstone

open InfoGeometry.CFT.NarainTDuality

/-- Canonical packaging of radius involution and momentum exchange. -/
theorem capstone_narain_t_duality_synthesis (n w : ℤ) (R : ℝ) (hR : R ≠ 0) :
    (tDualityRadius (tDualityRadius R) = R) ∧
    (narainLeftMomentum n w (tDualityRadius R) = narainLeftMomentum w n R) := by
  exact ⟨t_duality_involution R hR, t_duality_momentum_exchange n w R hR⟩

section TwistedNarainAndGlideKlein

/-- Tachyon-free twist vector `(δL, δR)` with `∑ δL² - ∑ δR² = 2`
    (Nair–Shapere–Strominger–Wilczek). -/
structure TachyonFreeTwist (p q : Type*) [Fintype p] [Fintype q] where
  δL : p → ℝ
  δR : q → ℝ
  norm_diff_eq_two : (∑ i, (δL i) ^ 2) - (∑ a, (δR a) ^ 2) = 2

/-- Constructive inhabitant of `TachyonFreeTwist (Fin 2) (Fin 1)` (`1² + 1² - 0² = 2`). -/
instance : Inhabited (TachyonFreeTwist (Fin 2) (Fin 1)) :=
  ⟨{ δL := ![1, 1]
     δR := ![0]
     norm_diff_eq_two := by norm_num [Fin.sum_univ_two] }⟩

/-- Every `TachyonFreeTwist` satisfies `2 ≤ ∑ i, (t.δL i) ^ 2`
    because `∑ a, (t.δR a) ^ 2 ≥ 0`. -/
theorem TachyonFreeTwist.sum_sq_δL_ge_two {p q : Type*} [Fintype p] [Fintype q]
    (t : TachyonFreeTwist p q) :
    2 ≤ ∑ i : p, (t.δL i) ^ 2 := by
  have hR : 0 ≤ ∑ a : q, (t.δR a) ^ 2 :=
    Finset.sum_nonneg fun a _ => sq_nonneg (t.δR a)
  linarith [t.norm_diff_eq_two]

/-- Symmetric Narain lattice: `(L, R) ∈ Γ ↔ (L, -R) ∈ Γ`. -/
def IsSymmetricNarainLattice {p q : Type*} (Γ : Set ((p → ℝ) × (q → ℝ))) : Prop :=
  ∀ L R, (L, R) ∈ Γ ↔ (L, -R) ∈ Γ

/-- Right-mover parity reflection `P_R : (L, R) ↦ (L, -R)`. -/
def rightParityFlip {p q : Type*} (v : (p → ℝ) × (q → ℝ)) : (p → ℝ) × (q → ℝ) :=
  (v.1, -v.2)

@[simp] theorem rightParityFlip_involutive {p q : Type*} (v : (p → ℝ) × (q → ℝ)) :
    rightParityFlip (rightParityFlip v) = v := by
  ext <;> simp [rightParityFlip]

/-- **Symmetric Narain Lattice Criticality (`deriv Λ 0 = 0`):**
    Any differentiable boost functional `Λ` satisfying `Sᵀ ↔ S⁻¹` duality `Λ(-β) = Λ(β)`
    has vanishing first derivative at the symmetric lattice `β = 0`. -/
theorem symmetric_lattice_extremum
    (Λ : ℝ → ℝ)
    (h_duality : ∀ β : ℝ, Λ (-β) = Λ β)
    (h_diff : DifferentiableAt ℝ Λ 0) :
    deriv Λ 0 = 0 := by
  have hcomp : deriv (fun β : ℝ => Λ (-β)) 0 = -deriv Λ 0 := by
    have hd : HasDerivAt Λ (deriv Λ 0) (-0) := by
      rw [neg_zero]
      exact h_diff.hasDerivAt
    have hneg : HasDerivAt (fun x : ℝ => -x) (-1) (0 : ℝ) :=
      HasDerivAt.neg (hasDerivAt_id (0 : ℝ))
    have hc : HasDerivAt (fun x : ℝ => Λ (-x)) (deriv Λ 0 * (-1)) 0 :=
      HasDerivAt.comp (0 : ℝ) hd hneg
    rw [hc.deriv]
    ring
  have heq : (fun β : ℝ => Λ (-β)) = Λ := funext h_duality
  rw [heq] at hcomp
  linarith

/-- Concrete smooth even boost functional witness inhabiting `symmetric_lattice_extremum`:
    `Λ(β) = β²` is duality-symmetric (`Λ(-β) = Λ(β)`) and differentiable at `0`. -/
theorem symmetric_lattice_extremum_sq_witness :
    deriv (fun β : ℝ => β ^ 2) 0 = 0 := by
  refine symmetric_lattice_extremum (fun β : ℝ => β ^ 2) ?_ ?_
  · intro β
    ring
  · exact (differentiableAt_id.pow 2)

/-- **Tachyon-Free Mass Bound in the Twisted Sector
    (Nair–Shapere–Strominger–Wilczek, Eq. 2 & §II):**
    When `(L + δ_L)² ≥ 2` (from `δ_L² - δ_R² = 2`) and oscillator level `N ≥ 0`,
    the left-moving mass-squared `m_L² = 2(L + δ_L)² + 4(N - 1) ≥ 0` is non-negative. -/
theorem twisted_sector_tachyon_free
    (L_shifted_sq : ℝ) (N : ℕ)
    (h_min : 2 ≤ L_shifted_sq) :
    0 ≤ 2 * L_shifted_sq + 4 * ((N : ℝ) - 1) := by
  have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  linarith [h_min, hN]

/-- Vector-lattice form of `twisted_sector_tachyon_free` for any `t : TachyonFreeTwist p q`
    and shifted momentum `L : p → ℝ` satisfying `2 ≤ ∑ i, (L i + t.δL i) ^ 2`. -/
theorem twisted_sector_tachyon_free_of_twist
    {p q : Type*} [Fintype p] [Fintype q]
    (t : TachyonFreeTwist p q) (L : p → ℝ) (N : ℕ)
    (h_min : 2 ≤ ∑ i : p, (L i + t.δL i) ^ 2) :
    0 ≤ 2 * (∑ i : p, (L i + t.δL i) ^ 2) + 4 * ((N : ℝ) - 1) :=
  twisted_sector_tachyon_free (∑ i : p, (L i + t.δL i) ^ 2) N h_min

/-- Unconditional tachyon-free bound at zero lattice momentum `L = 0`,
    discharged directly from `t.norm_diff_eq_two`. -/
theorem twisted_sector_tachyon_free_zero_momentum
    {p q : Type*} [Fintype p] [Fintype q]
    (t : TachyonFreeTwist p q) (N : ℕ) :
    0 ≤ 2 * (∑ i : p, ((0 : p → ℝ) i + t.δL i) ^ 2) + 4 * ((N : ℝ) - 1) := by
  have h_min : 2 ≤ ∑ i : p, ((0 : p → ℝ) i + t.δL i) ^ 2 := by
    simpa using t.sum_sq_δL_ge_two
  exact twisted_sector_tachyon_free_of_twist t 0 N h_min

/-- Concrete massless ground-state saturation witness on
    `default : TachyonFreeTwist (Fin 2) (Fin 1)` at `L = 0, N = 0`. -/
theorem default_twist_massless_ground_state :
    2 * (∑ i : Fin 2,
      ((0 : Fin 2 → ℝ) i + (default : TachyonFreeTwist (Fin 2) (Fin 1)).δL i) ^ 2) +
    4 * (((0 : ℕ) : ℝ) - 1) = 0 := by
  norm_num [default, Fin.sum_univ_two]

end TwistedNarainAndGlideKlein

end InfoGeometry.Canonical.NarainTDualityCapstone
