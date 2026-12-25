/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.NarainTDualityCapstone
import InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare
import InfoGeometry.Quantum.SuperPoincareCasimir
import InfoGeometry.Physics.ChiralPoincareSouriauBridge
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Module.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Glide–Klein–Plabic–Hodge Bridge and Super-Poincaré Lightcone Positivity

Canonical owner of crystallographic glide reflections `GlideReflection` and Klein-bottle
orbit quotients `KleinBottleRel`, composing:
- `NarainTDualityCapstone`: twisted-sector tachyon-free bounds and symmetric-lattice
  criticality (`IsSymmetricNarainLattice` linked to `rightMoverKreinFlip`);
- `SuperPoincareCasimir` and `FiveGradedSplit55TripotentAndSuperPoincare`: operator-algebraic
  `{Q, Q†} = 2P` lightcone positivity `m² = 4 P₊ P₋ ≥ 0`, joint-eigenstate BPS saturation,
  5-mode `Fock32` / `ℤ` CAR witnesses, and a 2-mode `Matrix (Fin 4) (Fin 4) ℝ` CAR carrier;
- `ChiralPoincareSouriauBridge`: 4D Pauli-soldered mass-shell lightcone positivity derived
  directly from `{Q, Qᴴ} = 2P` via 2×2 Hermitian Cauchy–Schwarz.
-/

namespace InfoGeometry.Topology.GlideKleinPlabicHodgeBridge

section GlideKleinAndPlabic

/-- Glide reflection `g(L, L̃) = (L + δL, -L̃ + δR)` on `V_L × V_R`. -/
structure GlideReflection (V_L V_R : Type*) [AddCommGroup V_L] [AddCommGroup V_R] where
  δL : V_L
  δR : V_R

/-- Constructive inhabitant of `GlideReflection ℝ ℝ`. -/
instance : Inhabited (GlideReflection ℝ ℝ) :=
  ⟨⟨0, 0⟩⟩

def GlideReflection.act {V_L V_R : Type*} [AddCommGroup V_L] [AddCommGroup V_R]
    (g : GlideReflection V_L V_R) (x : V_L × V_R) : V_L × V_R :=
  (x.1 + g.δL, -x.2 + g.δR)

/-- Pure right-mover reflection `J_K(L, L̃) = (L, -L̃)` (Hodge–Klein / Krein involution). -/
def rightMoverKreinFlip {V_L V_R : Type*} [AddCommGroup V_L] [AddCommGroup V_R]
    (x : V_L × V_R) : V_L × V_R :=
  (x.1, -x.2)

/-- **Hodge–Klein Involution Law:** `J_K ∘ J_K = id`. -/
theorem rightMoverKreinFlip_involutive {V_L V_R : Type*} [AddCommGroup V_L] [AddCommGroup V_R]
    (x : V_L × V_R) :
    rightMoverKreinFlip (rightMoverKreinFlip x) = x := by
  simp [rightMoverKreinFlip]

/-- **Glide Decomposition into Krein Flip + Half-Lattice Shift:**
    `g(x) = J_K(x) + (δL, δR)`. -/
theorem glide_eq_kreinFlip_add_shift {V_L V_R : Type*} [AddCommGroup V_L] [AddCommGroup V_R]
    (g : GlideReflection V_L V_R) (x : V_L × V_R) :
    g.act x = rightMoverKreinFlip x + (g.δL, g.δR) := by
  simp [GlideReflection.act, rightMoverKreinFlip]

/-- **Double Glide = Pure Lattice Translation (`g² = T_{2δL}`):** -/
theorem glide_sq_eq_translation {V_L V_R : Type*} [AddCommGroup V_L] [AddCommGroup V_R]
    (g : GlideReflection V_L V_R) (x : V_L × V_R) :
    g.act (g.act x) = (x.1 + (g.δL + g.δL), x.2) := by
  simp only [GlideReflection.act]
  ext
  · exact add_assoc x.1 g.δL g.δL
  · simp [add_comm]

/-- **Glide-Reflection Coset Preservation:**
    If `Γ` is closed under right-mover reflection `(L, R) ↦ (L, -R)`, then
    `g(x) - (δL, δR) ∈ Γ` for every `x ∈ Γ`. -/
theorem glide_preserves_shifted_lattice {V_L V_R : Type*} [AddCommGroup V_L] [AddCommGroup V_R]
    (g : GlideReflection V_L V_R) (Γ : AddSubgroup (V_L × V_R))
    (h_sym : ∀ L R, (L, R) ∈ Γ → (L, -R) ∈ Γ)
    (x : V_L × V_R) (hx : x ∈ Γ) :
    g.act x - (g.δL, g.δR) ∈ Γ := by
  have hx' : (x.1, -x.2) ∈ Γ := h_sym x.1 x.2 hx
  have heq : g.act x - (g.δL, g.δR) = (x.1, -x.2) := by
    simp [GlideReflection.act]
  rw [heq]
  exact hx'

/-- Compatibility between `NarainTDualityCapstone.IsSymmetricNarainLattice` and
    closure under `rightMoverKreinFlip`. -/
theorem isSymmetricNarainLattice_iff_kreinFlip
    {p q : Type*} (Γ : AddSubgroup ((p → ℝ) × (q → ℝ))) :
    InfoGeometry.Canonical.NarainTDualityCapstone.IsSymmetricNarainLattice
        (Γ : Set ((p → ℝ) × (q → ℝ))) ↔
      ∀ u ∈ Γ, rightMoverKreinFlip u ∈ Γ := by
  constructor
  · intro h_sym u hu
    rcases u with ⟨L, R⟩
    exact (h_sym L R).mp hu
  · intro h_flip L R
    constructor
    · intro hLR
      exact h_flip (L, R) hLR
    · intro hLmR
      have h := h_flip (L, -R) hLmR
      simpa [rightMoverKreinFlip] using h

/-- Klein bottle orbit relation modulo lattice `Γ` and glide reflection `g`. -/
def KleinBottleRel {V_L V_R : Type*} [AddCommGroup V_L] [AddCommGroup V_R]
    (g : GlideReflection V_L V_R) (Γ : AddSubgroup (V_L × V_R)) (x y : V_L × V_R) : Prop :=
  (y - x) ∈ Γ ∨ (y - g.act x) ∈ Γ

/-- **Klein Bottle Quotient Equivalence Theorem:**
    When `Γ` is symmetric (`J_K(Γ) ⊆ Γ`) and contains `(2δL, 0)`,
    `KleinBottleRel g Γ` is a genuine equivalence relation (`Equivalence`). -/
theorem kleinBottleRel_equivalence {V_L V_R : Type*} [AddCommGroup V_L] [AddCommGroup V_R]
    (g : GlideReflection V_L V_R) (Γ : AddSubgroup (V_L × V_R))
    (h_sym : ∀ u : V_L × V_R, u ∈ Γ → rightMoverKreinFlip u ∈ Γ)
    (h_2δL : (g.δL + g.δL, (0 : V_R)) ∈ Γ) :
    Equivalence (KleinBottleRel g Γ) := by
  have h_shift_in : ∀ u : V_L × V_R, g.act (g.act u) - u ∈ Γ := by
    intro u
    have heq : g.act (g.act u) - u = (g.δL + g.δL, (0 : V_R)) := by
      rw [glide_sq_eq_translation]
      ext <;> simp
    rw [heq]
    exact h_2δL
  refine ⟨?_, ?_, ?_⟩
  · intro x
    left
    rw [sub_self]
    exact Γ.zero_mem
  · intro x y hxy
    rcases hxy with h1 | h2
    · left
      have : x - y = -(y - x) := by abel
      rw [this]
      exact Γ.neg_mem h1
    · right
      have hgy : g.act y - g.act (g.act x) ∈ Γ := by
        have hid : g.act y - g.act (g.act x) = rightMoverKreinFlip (y - g.act x) := by
          ext <;> dsimp [GlideReflection.act, rightMoverKreinFlip] <;> abel
        rw [hid]
        exact h_sym _ h2
      have htrans : g.act (g.act x) - x ∈ Γ := h_shift_in x
      have hsum : (g.act y - g.act (g.act x)) + (g.act (g.act x) - x) ∈ Γ :=
        Γ.add_mem hgy htrans
      have hcancel : (g.act y - g.act (g.act x)) + (g.act (g.act x) - x) = -(x - g.act y) := by
        abel
      rw [hcancel] at hsum
      simpa using Γ.neg_mem hsum
  · intro x y z hxy hyz
    rcases hxy with h1 | h2 <;> rcases hyz with h3 | h4
    · left
      have heq : z - x = (z - y) + (y - x) := by abel
      rw [heq]
      exact Γ.add_mem h3 h1
    · right
      have heq : z - g.act x = (z - g.act y) + rightMoverKreinFlip (y - x) := by
        ext <;> dsimp [GlideReflection.act, rightMoverKreinFlip] <;> abel
      rw [heq]
      exact Γ.add_mem h4 (h_sym _ h1)
    · right
      have heq : z - g.act x = (z - y) + (y - g.act x) := by abel
      rw [heq]
      exact Γ.add_mem h3 h2
    · left
      have hz_ggx : z - g.act (g.act x) ∈ Γ := by
        have hid : z - g.act (g.act x) = (z - g.act y) + rightMoverKreinFlip (y - g.act x) := by
          ext <;> dsimp [GlideReflection.act, rightMoverKreinFlip] <;> abel
        rw [hid]
        exact Γ.add_mem h4 (h_sym _ h2)
      have heq : z - x = (z - g.act (g.act x)) + (g.act (g.act x) - x) := by abel
      rw [heq]
      exact Γ.add_mem hz_ggx (h_shift_in x)

/-- **Twisted Plabic Crosscap Holonomy Law:**
    A face weight sign `ε ∈ R` with `ε^2 = 1` (Kasteleyn / Krein sign around a crosscap)
    trivializes on the torus double cover (`ε * (ε * x) = x`). -/
theorem plabic_crosscap_double_cover_trivial {R : Type*} [Ring R]
    (ε x : R) (hε : ε * ε = 1) :
    ε * (ε * x) = x := by
  rw [← mul_assoc, hε, one_mul]

/-- Constructive non-degenerate witness for `GlideReflection ℝ ℝ` (`δL = 1, δR = 0`). -/
def unitHalfShiftGlide : GlideReflection ℝ ℝ := ⟨1, 0⟩

theorem unitHalfShiftGlide_sq :
    unitHalfShiftGlide.act (unitHalfShiftGlide.act (0, 0)) = (2, 0) := by
  rw [glide_sq_eq_translation]
  simp [unitHalfShiftGlide]
  norm_num

end GlideKleinAndPlabic

section SuperPoincareLightcone

open Matrix

/-- Rayleigh expectation functional `⟨ψ, A ψ⟩` on `Fin n → ℝ`. -/
def expectOp {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (ψ : Fin n → ℝ) : ℝ :=
  dotProduct ψ (A *ᵥ ψ)

/-- Operator-algebraic identity `2 ⟨ψ, P ψ⟩ = ‖Qᵀ ψ‖² + ‖Q ψ‖²` from `{Q, Qᵀ} = 2 P`. -/
theorem two_mul_expectOp_of_anticomm {n : ℕ}
    (Q P : Matrix (Fin n) (Fin n) ℝ)
    (hQP : Q * Qᵀ + Qᵀ * Q = (2 : ℝ) • P)
    (ψ : Fin n → ℝ) :
    2 * expectOp P ψ =
      dotProduct (Qᵀ *ᵥ ψ) (Qᵀ *ᵥ ψ) + dotProduct (Q *ᵥ ψ) (Q *ᵥ ψ) := by
  have h1 : 2 * expectOp P ψ = dotProduct ψ ((Q * Qᵀ + Qᵀ * Q) *ᵥ ψ) := by
    rw [hQP, expectOp, smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [h1, add_mulVec, dotProduct_add]
  have hA : dotProduct ψ ((Q * Qᵀ) *ᵥ ψ) = dotProduct (Qᵀ *ᵥ ψ) (Qᵀ *ᵥ ψ) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  have hB : dotProduct ψ ((Qᵀ * Q) *ᵥ ψ) = dotProduct (Q *ᵥ ψ) (Q *ᵥ ψ) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  rw [hA, hB]

/-- Positivity of lightcone momentum expectation `0 ≤ ⟨ψ, P ψ⟩` from `{Q, Qᵀ} = 2 P`. -/
theorem lightcone_momentum_expect_nonneg {n : ℕ}
    (Q P : Matrix (Fin n) (Fin n) ℝ)
    (hQP : Q * Qᵀ + Qᵀ * Q = (2 : ℝ) • P)
    (ψ : Fin n → ℝ) :
    0 ≤ expectOp P ψ := by
  have h2 := two_mul_expectOp_of_anticomm Q P hQP ψ
  have hq1 : 0 ≤ dotProduct (Qᵀ *ᵥ ψ) (Qᵀ *ᵥ ψ) :=
    Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hq2 : 0 ≤ dotProduct (Q *ᵥ ψ) (Q *ᵥ ψ) :=
    Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  exact le_of_mul_le_mul_left (by rw [mul_zero, h2]; exact add_nonneg hq1 hq2)
    (by norm_num : (0 : ℝ) < 2)

/-- **Super-Poincaré Lightcone Mass-Squared Positivity (`m² = 4 ⟨P₊⟩ ⟨P₋⟩ ≥ 0`):**
    Derived directly from `{Q₊, Q₊ᵀ} = 2 P₊` and `{Q₋, Q₋ᵀ} = 2 P₋` using
    `SuperPoincareCasimir.superPoincareCasimir`. -/
theorem superPoincare_lightcone_mass_sq_nonneg {n : ℕ}
    (Q_p Q_m P_p P_m : Matrix (Fin n) (Fin n) ℝ)
    (hQp : Q_p * Q_pᵀ + Q_pᵀ * Q_p = (2 : ℝ) • P_p)
    (hQm : Q_m * Q_mᵀ + Q_mᵀ * Q_m = (2 : ℝ) • P_m)
    (ψ : Fin n → ℝ) :
    0 ≤ InfoGeometry.Quantum.SuperPoincareCasimir.superPoincareCasimir
          (expectOp P_p ψ) (expectOp P_m ψ) := by
  have hp : 0 ≤ expectOp P_p ψ := lightcone_momentum_expect_nonneg Q_p P_p hQp ψ
  have hm : 0 ≤ expectOp P_m ψ := lightcone_momentum_expect_nonneg Q_m P_m hQm ψ
  unfold InfoGeometry.Quantum.SuperPoincareCasimir.superPoincareCasimir
  positivity

/-- When `[P_p, P_m] = 0`, `superPoincareCasimir P_p P_m` commutes with both `P_p` and `P_m`. -/
theorem superPoincare_lightcone_casimir_commutes {n : ℕ}
    (P_p P_m : Matrix (Fin n) (Fin n) ℝ)
    (h_comm : P_p * P_m = P_m * P_p) :
    InfoGeometry.Quantum.SuperPoincareCasimir.commutator
        (InfoGeometry.Quantum.SuperPoincareCasimir.superPoincareCasimir P_p P_m) P_p = 0 ∧
      InfoGeometry.Quantum.SuperPoincareCasimir.commutator
        (InfoGeometry.Quantum.SuperPoincareCasimir.superPoincareCasimir P_p P_m) P_m = 0 :=
  ⟨InfoGeometry.Quantum.SuperPoincareCasimir.casimir_commutes_with_Pu P_p P_m h_comm,
   InfoGeometry.Quantum.SuperPoincareCasimir.casimir_commutes_with_Pv P_p P_m h_comm⟩

/-- **Joint-Eigenstate Lightcone Casimir Positivity and BPS Saturation:**
    For any nonzero joint eigenstate `ψ ≠ 0` of `(P_p, P_m)` with `{Q_p, Q_pᵀ} = 2 P_p`
    and `{Q_m, Q_mᵀ} = 2 P_m`:
    1. `(superPoincareCasimir P_p P_m) *ᵥ ψ = (4 * p_plus * p_minus) • ψ`;
    2. `0 ≤ 4 * p_plus * p_minus` (`m² ≥ 0`);
    3. `4 * p_plus * p_minus = 0 ↔ p_plus = 0 ∨ p_minus = 0`;
    4. `p_plus = 0 ↔ Q_p *ᵥ ψ = 0 ∧ Q_pᵀ *ᵥ ψ = 0` (chiral BPS annihilation). -/
theorem superPoincare_lightcone_casimir_eigen_nonneg {n : ℕ}
    (Q_p Q_m P_p P_m : Matrix (Fin n) (Fin n) ℝ)
    (hQp : Q_p * Q_pᵀ + Q_pᵀ * Q_p = (2 : ℝ) • P_p)
    (hQm : Q_m * Q_mᵀ + Q_mᵀ * Q_m = (2 : ℝ) • P_m)
    (ψ : Fin n → ℝ) (hψ : ψ ≠ 0) (p_plus p_minus : ℝ)
    (hp_eig : P_p *ᵥ ψ = p_plus • ψ) (hm_eig : P_m *ᵥ ψ = p_minus • ψ) :
    (InfoGeometry.Quantum.SuperPoincareCasimir.superPoincareCasimir P_p P_m) *ᵥ ψ =
        (4 * p_plus * p_minus) • ψ ∧
      0 ≤ 4 * p_plus * p_minus ∧
      (4 * p_plus * p_minus = 0 ↔ p_plus = 0 ∨ p_minus = 0) ∧
      (p_plus = 0 ↔ Q_p *ᵥ ψ = 0 ∧ Q_pᵀ *ᵥ ψ = 0) := by
  have hnorm_pos : 0 < dotProduct ψ ψ := by
    have hnn : 0 ≤ dotProduct ψ ψ := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have hne : dotProduct ψ ψ ≠ 0 := mt dotProduct_self_eq_zero.mp hψ
    exact lt_of_le_of_ne hnn hne.symm
  have hexp_p : expectOp P_p ψ = p_plus * dotProduct ψ ψ := by
    rw [expectOp, hp_eig, dotProduct_smul, smul_eq_mul]
  have hexp_m : expectOp P_m ψ = p_minus * dotProduct ψ ψ := by
    rw [expectOp, hm_eig, dotProduct_smul, smul_eq_mul]
  have hp_nn : 0 ≤ p_plus := by
    have h0 : 0 ≤ p_plus * dotProduct ψ ψ := by
      rw [← hexp_p]
      exact lightcone_momentum_expect_nonneg Q_p P_p hQp ψ
    nlinarith
  have hm_nn : 0 ≤ p_minus := by
    have h0 : 0 ≤ p_minus * dotProduct ψ ψ := by
      rw [← hexp_m]
      exact lightcone_momentum_expect_nonneg Q_m P_m hQm ψ
    nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold InfoGeometry.Quantum.SuperPoincareCasimir.superPoincareCasimir
    rw [← mulVec_mulVec, ← mulVec_mulVec, hm_eig, mulVec_smul, hp_eig, smul_smul, ofNat_mulVec,
      smul_smul]
    congr 1
    rw [mul_comm p_minus p_plus, mul_assoc]
  · positivity
  · constructor
    · intro h0
      have hprod : p_plus * p_minus = 0 := by
        rw [mul_assoc] at h0
        exact (mul_eq_zero.mp h0).resolve_left (by norm_num)
      exact mul_eq_zero.mp hprod
    · intro hdisj
      rcases hdisj with rfl | rfl <;> simp
  · have h2 := two_mul_expectOp_of_anticomm Q_p P_p hQp ψ
    rw [hexp_p] at h2
    have hq1 : 0 ≤ dotProduct (Q_pᵀ *ᵥ ψ) (Q_pᵀ *ᵥ ψ) :=
      Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have hq2 : 0 ≤ dotProduct (Q_p *ᵥ ψ) (Q_p *ᵥ ψ) :=
      Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    constructor
    · intro hp0
      rw [hp0] at h2
      have hd1 : dotProduct (Q_pᵀ *ᵥ ψ) (Q_pᵀ *ᵥ ψ) = 0 := by linarith
      have hd2 : dotProduct (Q_p *ᵥ ψ) (Q_p *ᵥ ψ) = 0 := by linarith
      exact ⟨dotProduct_self_eq_zero.mp hd2, dotProduct_self_eq_zero.mp hd1⟩
    · rintro ⟨hQ0, hQT0⟩
      rw [hQ0, hQT0, dotProduct_zero, add_zero] at h2
      have hmul : p_plus * dotProduct ψ ψ = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_right (ne_of_gt hnorm_pos)

end SuperPoincareLightcone

section PauliLightcone4D

open Matrix
open InfoGeometry.Physics.ChiralPoincareSouriauBridge

/-- Embed real 4-momentum `(E, px, py, pz)` into `ChiralPoincareSouriauBridge.FourMomentum`. -/
def realFourMomentum (E px py pz : ℝ) : FourMomentum :=
  ⟨(E : ℂ), (px : ℂ), (py : ℂ), (pz : ℂ)⟩

/-- Lightcone `P₊ := E + pz`. -/
def lcPlus (E pz : ℝ) : ℝ := E + pz

/-- Lightcone `P₋ := E - pz`. -/
def lcMinus (E pz : ℝ) : ℝ := E - pz

/-- Exact 4D mass-shell lightcone factorization `E² - px² - py² - pz² = P₊ P₋ - (px² + py²)`. -/
theorem real_minkowskiSq_lightcone_factor (E px py pz : ℝ) :
    E ^ 2 - px ^ 2 - py ^ 2 - pz ^ 2 =
      lcPlus E pz * lcMinus E pz - (px ^ 2 + py ^ 2) := by
  unfold lcPlus lcMinus
  ring

/-- The determinant of `pauliMomentum (realFourMomentum E px py pz)` equals the real
    Minkowski mass-squared `E² - px² - py² - pz²`. -/
theorem realFourMomentum_det_eq (E px py pz : ℝ) :
    (pauliMomentum (realFourMomentum E px py pz)).det =
      ((E ^ 2 - px ^ 2 - py ^ 2 - pz ^ 2 : ℝ) : ℂ) := by
  rw [det_pauliMomentum, minkowskiSq, realFourMomentum]
  push_cast
  ring

/-- Record a supplied matrix anticommutator factorization as Pauli relation
data. The single matrix `A` here is not a pair of Weyl supercharge operators. -/
def pauliRelationWitnessOfMatrix (A : M2C) (E px py pz : ℝ)
    (hA : A * Aᴴ + Aᴴ * A =
      (2 : ℂ) • pauliMomentum (realFourMomentum E px py pz)) :
    ChiralSUSYRelationWitness where
  P := realFourMomentum E px py pz
  antiQQbar := A * Aᴴ + Aᴴ * A
  relation_holds := hA

private theorem complex_lagrange_identity {ι : Type*} [Fintype ι] (x y : ι → ℂ) :
    (∑ i : ι, ∑ j : ι, Complex.normSq (x i * y j - x j * y i)) =
      2 * ((∑ i : ι, Complex.normSq (x i)) * (∑ j : ι, Complex.normSq (y j)) -
        Complex.normSq (∑ i : ι, x i * star (y i))) := by
  have hterm : ∀ i j : ι,
      (x i * y j - x j * y i) * star (x i * y j - x j * y i) =
        (x i * star (x i)) * (y j * star (y j)) +
          (x j * star (x j)) * (y i * star (y i)) -
          (x i * star (y i)) * star (x j * star (y j)) -
          star (x i * star (y i)) * (x j * star (y j)) := by
    intro i j
    simp only [star_sub, star_mul, star_star]
    ring
  have hsum :
      (∑ i : ι, ∑ j : ι, (x i * y j - x j * y i) * star (x i * y j - x j * y i)) =
        2 * ((∑ i : ι, x i * star (x i)) * (∑ j : ι, y j * star (y j)) -
          (∑ i : ι, x i * star (y i)) * star (∑ j : ι, x j * star (y j))) := by
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : (∑ i : ι, ∑ j : ι, (x i * star (x i)) * (y j * star (y j))) =
        (∑ i : ι, x i * star (x i)) * (∑ j : ι, y j * star (y j)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
    have h2 : (∑ i : ι, ∑ j : ι, (x j * star (x j)) * (y i * star (y i))) =
        (∑ i : ι, x i * star (x i)) * (∑ j : ι, y j * star (y j)) := by
      rw [Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
    have h3 : (∑ i : ι, ∑ j : ι, (x i * star (y i)) * star (x j * star (y j))) =
        (∑ i : ι, x i * star (y i)) * star (∑ j : ι, x j * star (y j)) := by
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
    have h4 : (∑ i : ι, ∑ j : ι, star (x i * star (y i)) * (x j * star (y j))) =
        (∑ i : ι, x i * star (y i)) * star (∑ j : ι, x j * star (y j)) := by
      rw [star_sum, Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [h1, h2, h3, h4]
    ring
  have hnorm : ∀ z : ℂ, (z * star z).re = Complex.normSq z := by
    intro z
    rw [Complex.star_def, Complex.mul_conj]
    simp
  have him_norm : ∀ z : ℂ, (z * star z).im = 0 := by
    intro z
    rw [Complex.star_def, Complex.mul_conj]
    simp
  have him_sum_norm : ∀ f : ι → ℂ, (∑ i : ι, f i * star (f i)).im = 0 := by
    intro f
    rw [Complex.im_sum]
    exact Finset.sum_eq_zero fun i _ => him_norm (f i)
  have hre_two : ∀ z : ℂ, ((2 : ℂ) * z).re = 2 * z.re := by
    intro z
    simp
  have hre_mul_im0 : ∀ a b : ℂ, a.im = 0 → b.im = 0 → (a * b).re = a.re * b.re := by
    intro a b ha hb
    simp [Complex.mul_re, ha, hb]
  have hre := congrArg Complex.re hsum
  rw [Complex.re_sum] at hre
  simp_rw [Complex.re_sum, hnorm] at hre
  rw [hre_two, Complex.sub_re, hre_mul_im0 _ _ (him_sum_norm x) (him_sum_norm y),
    hnorm] at hre
  simpa only [Complex.re_sum, hnorm] using hre

private theorem complex_cauchy_schwarz {ι : Type*} [Fintype ι] (x y : ι → ℂ) :
    Complex.normSq (∑ i : ι, x i * star (y i)) ≤
      (∑ i : ι, Complex.normSq (x i)) * (∑ j : ι, Complex.normSq (y j)) := by
  have h := complex_lagrange_identity x y
  have hnn : 0 ≤ ∑ i : ι, ∑ j : ι, Complex.normSq (x i * y j - x j * y i) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  linarith

/-- **4D Pauli-Soldered Lightcone Positivity from `{Q, Qᴴ} = 2 P`:**
    Without assuming positivity as an input, any `Q : M2C` solving
    `Q * Qᴴ + Qᴴ * Q = (2 : ℂ) • pauliMomentum (realFourMomentum E px py pz)` forces:
    1. `0 ≤ E + pz` (`0 ≤ lcPlus E pz`) and `0 ≤ E - pz` (`0 ≤ lcMinus E pz`);
    2. `0 ≤ E`;
    3. `px² + py² ≤ (E + pz) * (E - pz)`;
    4. `0 ≤ E² - px² - py² - pz²` (`m² ≥ 0`). -/
theorem pauli_lightcone_mass_sq_nonneg
    (Q : M2C) (E px py pz : ℝ)
    (hQ : Q * Qᴴ + Qᴴ * Q = (2 : ℂ) • pauliMomentum (realFourMomentum E px py pz)) :
    0 ≤ lcPlus E pz ∧
      0 ≤ lcMinus E pz ∧
      0 ≤ E ∧
      px ^ 2 + py ^ 2 ≤ lcPlus E pz * lcMinus E pz ∧
      0 ≤ E ^ 2 - px ^ 2 - py ^ 2 - pz ^ 2 := by
  let x : Fin 4 → ℂ := ![Q 0 0, Q 0 1, star (Q 0 0), star (Q 1 0)]
  let y : Fin 4 → ℂ := ![Q 1 0, Q 1 1, star (Q 0 1), star (Q 1 1)]
  have hnorm_re : ∀ z : ℂ, (z * (starRingEnd ℂ) z).re = Complex.normSq z := by
    intro z
    rw [Complex.mul_conj]
    simp
  have hnorm_re' : ∀ z : ℂ, ((starRingEnd ℂ) z * z).re = Complex.normSq z := by
    intro z
    rw [mul_comm]
    exact hnorm_re z
  have h00_LHS : ((Q * Qᴴ + Qᴴ * Q) 0 0).re = ∑ i : Fin 4, Complex.normSq (x i) := by
    simp only [x, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_four, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Complex.add_re, hnorm_re, hnorm_re', Complex.star_def, Complex.normSq_conj]
    ring
  have h11_LHS : ((Q * Qᴴ + Qᴴ * Q) 1 1).re = ∑ i : Fin 4, Complex.normSq (y i) := by
    simp only [y, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_four, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Complex.add_re, hnorm_re, hnorm_re', Complex.star_def, Complex.normSq_conj]
    ring
  have h01_LHS : (Q * Qᴴ + Qᴴ * Q) 0 1 = ∑ i : Fin 4, x i * star (y i) := by
    simp only [x, y, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_four, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, star_star]
    ring
  have h00_RHS : ((Q * Qᴴ + Qᴴ * Q) 0 0).re = 2 * lcPlus E pz := by
    rw [hQ]
    simp [pauliMomentum, realFourMomentum, lcPlus]
  have h11_RHS : ((Q * Qᴴ + Qᴴ * Q) 1 1).re = 2 * lcMinus E pz := by
    rw [hQ]
    simp [pauliMomentum, realFourMomentum, lcMinus]
  have h01_RHS :
      Complex.normSq ((Q * Qᴴ + Qᴴ * Q) 0 1) = 4 * (px ^ 2 + py ^ 2) := by
    rw [hQ]
    simp [pauliMomentum, realFourMomentum, Complex.normSq_apply]
    ring
  have hplus_nonneg : 0 ≤ lcPlus E pz := by
    have hnn : 0 ≤ ∑ i : Fin 4, Complex.normSq (x i) :=
      Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    linarith [h00_LHS, h00_RHS]
  have hminus_nonneg : 0 ≤ lcMinus E pz := by
    have hnn : 0 ≤ ∑ i : Fin 4, Complex.normSq (y i) :=
      Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    linarith [h11_LHS, h11_RHS]
  have hE_nonneg : 0 ≤ E := by
    unfold lcPlus at hplus_nonneg
    unfold lcMinus at hminus_nonneg
    linarith
  have hcs := complex_cauchy_schwarz x y
  rw [← h00_LHS, ← h11_LHS, ← h01_LHS, h00_RHS, h11_RHS, h01_RHS] at hcs
  have hperp : px ^ 2 + py ^ 2 ≤ lcPlus E pz * lcMinus E pz := by linarith
  have hm2 : 0 ≤ E ^ 2 - px ^ 2 - py ^ 2 - pz ^ 2 := by
    rw [real_minkowskiSq_lightcone_factor]
    linarith
  exact ⟨hplus_nonneg, hminus_nonneg, hE_nonneg, hperp, hm2⟩

/-- Concrete non-diagonal `2 × 2` supercharge witness `Q = !![1, 1; 0, 0]`. -/
def pauliQWitness : M2C := !![1, 1; 0, 0]

/-- `pauliQWitness` solves `{Q, Qᴴ} = 2 P` for `(E, px, py, pz) = (1, 1/2, 0, 1/2)`
    with strictly positive mass-squared `m² = 1/2 > 0`. -/
theorem pauliQWitness_mass_sq_pos :
    pauliQWitness * pauliQWitnessᴴ + pauliQWitnessᴴ * pauliQWitness =
        (2 : ℂ) • pauliMomentum (realFourMomentum 1 (1 / 2) 0 (1 / 2)) ∧
      (1 : ℝ) ^ 2 - (1 / 2 : ℝ) ^ 2 - (0 : ℝ) ^ 2 - (1 / 2 : ℝ) ^ 2 = 1 / 2 ∧
      (0 : ℝ) < (1 : ℝ) ^ 2 - (1 / 2 : ℝ) ^ 2 - (0 : ℝ) ^ 2 - (1 / 2 : ℝ) ^ 2 := by
  refine ⟨?_, by norm_num, by norm_num⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [pauliQWitness, pauliMomentum, realFourMomentum, Matrix.add_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two, smul_eq_mul] <;> norm_num

end PauliLightcone4D

section ConcreteCARWitnesses

open InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare
open InfoGeometry.Quantum.SuperPoincareCasimir
open Matrix

/-- Positive-signature modes `μ ∈ {0, 1}` of `concreteLightconeCAR5` satisfy
    `{plusGen μ, minusGen μ} = 1` over `ℤ` in `Module.End ℤ Fock32`. -/
theorem concreteLightconeCAR5_pos_mode_anticomm (μ : Fin 5) (hμ : μ = 0 ∨ μ = 1) :
    concreteLightconeCAR5.plusGen μ * concreteLightconeCAR5.minusGen μ +
      concreteLightconeCAR5.minusGen μ * concreteLightconeCAR5.plusGen μ = 1 := by
  have h := concreteLightconeCAR5.plus_minus_anticomm μ μ
  simp only [↓reduceIte] at h
  have hsign : splitLightconeSign μ = 1 := by
    rcases hμ with rfl | rfl <;> rfl
  simpa [concreteLightconeCAR5, hsign] using h

/-- 2-mode Jordan–Wigner creation/annihilation matrix `a₀ := σ₊ ⊗ I₂` in `M₄(ℝ)`. -/
def carA0 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 1, 0;
     0, 0, 0, 1;
     0, 0, 0, 0;
     0, 0, 0, 0]

/-- 2-mode Jordan–Wigner creation/annihilation matrix `a₁ := σ_z ⊗ σ₊` in `M₄(ℝ)`. -/
def carA1 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 1, 0, 0;
     0, 0, 0, 0;
     0, 0, 0, -1;
     0, 0, 0, 0]

/-- Lightcone supercharge `Q₊ := a₀`. -/
def carQp : Matrix (Fin 4) (Fin 4) ℝ := carA0

/-- Lightcone supercharge `Q₋ := 2 a₁` with distinct coupling. -/
def carQm : Matrix (Fin 4) (Fin 4) ℝ := (2 : ℝ) • carA1

/-- Lightcone momentum `P₊ := (1/2) I₄`. -/
noncomputable def carPp : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / 2 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)

/-- Lightcone momentum `P₋ := 2 I₄`. -/
def carPm : Matrix (Fin 4) (Fin 4) ℝ := (2 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)

/-- Non-degenerate 2-mode CAR realization of the Super-Poincaré lightcone algebra with
    `P₊ ≠ P₋` and strictly positive mass-squared `m² = 4 > 0`. -/
theorem car_two_mode_massive_witness :
    carQp * carQpᵀ + carQpᵀ * carQp = (2 : ℝ) • carPp ∧
      carQm * carQmᵀ + carQmᵀ * carQm = (2 : ℝ) • carPm ∧
      carQp * carQm + carQm * carQp = 0 ∧
      carQp * carQmᵀ + carQmᵀ * carQp = 0 ∧
      carQp * carQp = 0 ∧
      carQm * carQm = 0 ∧
      carPp ≠ carPm ∧
      superPoincareCasimir carPp carPm = (4 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) ∧
      superPoincareCasimir (expectOp carPp ![1, 0, 0, 0]) (expectOp carPm ![1, 0, 0, 0]) = 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.sum_univ_four, carPp] <;>
      simp [carQp, carA0]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.sum_univ_four, carPm] <;>
      simp [carQm, carA1]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [carQp, carQm, carA0, carA1]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.zero_apply, Fin.sum_univ_four] <;>
      simp [carQp, carQm, carA0, carA1]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [carQp, carA0, Matrix.mul_apply, Fin.sum_univ_four]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [carQm, carA1, Matrix.mul_apply, Fin.sum_univ_four]
  · intro h
    have h00 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 0 0) h
    simp [carPp, carPm] at h00
    norm_num at h00
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [superPoincareCasimir, carPp, carPm, Matrix.mul_apply, Matrix.ofNat_apply] <;>
      norm_num
  · simp [superPoincareCasimir, expectOp, carPp, carPm, dotProduct, mulVec,
      Fin.sum_univ_four]

/-- BPS massless witness (`Q₋ = 0`, `P₋ = 0`, `m² = 0`) on the 2-mode CAR carrier. -/
theorem car_two_mode_bps_massless_witness :
    carQp * carQpᵀ + carQpᵀ * carQp = (2 : ℝ) • carPp ∧
      (0 : Matrix (Fin 4) (Fin 4) ℝ) * (0 : Matrix (Fin 4) (Fin 4) ℝ)ᵀ +
          (0 : Matrix (Fin 4) (Fin 4) ℝ)ᵀ * (0 : Matrix (Fin 4) (Fin 4) ℝ) =
        (2 : ℝ) • (0 : Matrix (Fin 4) (Fin 4) ℝ) ∧
      superPoincareCasimir carPp (0 : Matrix (Fin 4) (Fin 4) ℝ) = 0 ∧
      superPoincareCasimir (expectOp carPp ![1, 0, 0, 0])
        (expectOp (0 : Matrix (Fin 4) (Fin 4) ℝ) ![1, 0, 0, 0]) = 0 := by
  refine ⟨car_two_mode_massive_witness.1, ?_, ?_, ?_⟩
  · simp
  · simp [superPoincareCasimir]
  · simp [superPoincareCasimir, expectOp, dotProduct, mulVec, Fin.sum_univ_four]

end ConcreteCARWitnesses

section UnifiedBridgeSynthesis

open InfoGeometry.Canonical.NarainTDualityCapstone
open InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare
open InfoGeometry.Quantum.SuperPoincareCasimir
open Matrix

/-- **Unified Glide–Klein–Plabic–Narain–Super-Poincaré Synthesis:**
    Composes:
    1. Klein bottle orbit equivalence (`kleinBottleRel_equivalence`);
    2. Plabic crosscap double-cover trivialization (`plabic_crosscap_double_cover_trivial`);
    3. Twisted-sector tachyon-free mass bound (`twisted_sector_tachyon_free` and
       `twisted_sector_tachyon_free_zero_momentum`);
    4. Symmetric Narain lattice criticality (`symmetric_lattice_extremum`);
    5. Super-Poincaré lightcone mass-squared positivity (`superPoincare_lightcone_mass_sq_nonneg`);
    6. Five-graded tripotent `{Q₁, Q₂} ∈ gradeP2` law (`five_grade_multiplication_laws`). -/
theorem glide_klein_narain_superPoincare_synthesis
    {V_L V_R : Type*} [AddCommGroup V_L] [AddCommGroup V_R]
    (g : GlideReflection V_L V_R) (Γ : AddSubgroup (V_L × V_R))
    (h_sym : ∀ u : V_L × V_R, u ∈ Γ → rightMoverKreinFlip u ∈ Γ)
    (h_2δL : (g.δL + g.δL, (0 : V_R)) ∈ Γ)
    {R : Type*} [Ring R] (ε x : R) (hε : ε * ε = 1)
    {p q : Type*} [Fintype p] [Fintype q]
    (t : TachyonFreeTwist p q)
    (L_shifted_sq : ℝ) (N : ℕ) (h_min : 2 ≤ L_shifted_sq)
    (Λ : ℝ → ℝ) (h_duality : ∀ β : ℝ, Λ (-β) = Λ β) (h_diff : DifferentiableAt ℝ Λ 0)
    {n : ℕ} (Q_p Q_m P_p P_m : Matrix (Fin n) (Fin n) ℝ)
    (hQp : Q_p * Q_pᵀ + Q_pᵀ * Q_p = (2 : ℝ) • P_p)
    (hQm : Q_m * Q_mᵀ + Q_mᵀ * Q_m = (2 : ℝ) • P_m)
    (ψ : Fin n → ℝ)
    {A : Type*} [Ring A] (F : TripotentFrame A) (X Y : A) :
    Equivalence (KleinBottleRel g Γ) ∧
      (ε * (ε * x) = x) ∧
      (0 ≤ 2 * L_shifted_sq + 4 * ((N : ℝ) - 1)) ∧
      (0 ≤ 2 * (∑ i : p, ((0 : p → ℝ) i + t.δL i) ^ 2) + 4 * ((N : ℝ) - 1)) ∧
      (deriv Λ 0 = 0) ∧
      (0 ≤ superPoincareCasimir (expectOp P_p ψ) (expectOp P_m ψ)) ∧
      (F.gradeP1 X * F.gradeP1 Y = F.gradeP2 (X * F.P0 * Y)) :=
  ⟨kleinBottleRel_equivalence g Γ h_sym h_2δL,
   plabic_crosscap_double_cover_trivial ε x hε,
   twisted_sector_tachyon_free L_shifted_sq N h_min,
   twisted_sector_tachyon_free_zero_momentum t N,
   symmetric_lattice_extremum Λ h_duality h_diff,
   superPoincare_lightcone_mass_sq_nonneg Q_p Q_m P_p P_m hQp hQm ψ,
   (F.five_grade_multiplication_laws X Y).1⟩

/-- Concrete non-vacuous inhabitant of `glide_klein_narain_superPoincare_synthesis`. -/
theorem glide_klein_narain_superPoincare_concrete_witness :
    Equivalence (KleinBottleRel unitHalfShiftGlide (⊤ : AddSubgroup (ℝ × ℝ))) ∧
      ((-1 : ℝ) * ((-1 : ℝ) * (1 : ℝ)) = 1) ∧
      (0 ≤ 2 * (2 : ℝ) + 4 * (((0 : ℕ) : ℝ) - 1)) ∧
      (0 ≤ 2 * (∑ i : Fin 2,
        ((0 : Fin 2 → ℝ) i + (default : TachyonFreeTwist (Fin 2) (Fin 1)).δL i) ^ 2) +
        4 * (((0 : ℕ) : ℝ) - 1)) ∧
      (deriv (fun β : ℝ => β ^ 2) 0 = 0) ∧
      (0 ≤ superPoincareCasimir
        (expectOp carPp ![1, 0, 0, 0]) (expectOp carPm ![1, 0, 0, 0])) ∧
      (mat3TripotentFrame.gradeP1 1 * mat3TripotentFrame.gradeP1 1 =
        mat3TripotentFrame.gradeP2 (1 * mat3TripotentFrame.P0 * 1)) := by
  refine glide_klein_narain_superPoincare_synthesis unitHalfShiftGlide ⊤
    (fun _ _ => trivial) trivial (-1) 1 (by norm_num)
    (default : TachyonFreeTwist (Fin 2) (Fin 1)) 2 0 (by norm_num)
    (fun β : ℝ => β ^ 2) (fun β => neg_sq β) (differentiableAt_id.pow 2)
    carQp carQm carPp carPm car_two_mode_massive_witness.1 car_two_mode_massive_witness.2.1
    ![1, 0, 0, 0] mat3TripotentFrame 1 1

end UnifiedBridgeSynthesis

end InfoGeometry.Topology.GlideKleinPlabicHodgeBridge
