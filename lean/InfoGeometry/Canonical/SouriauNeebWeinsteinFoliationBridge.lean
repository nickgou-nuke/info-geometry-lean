/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Algebraic.CartanSouriauActionGroupoid
import InfoGeometry.Canonical.SU11MetriplecticCoadjointOrbit
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-!
# Souriau–Neeb–Barbaresco–Weinstein Metriplectic Foliation & Coadjoint Groupoid Bridge

Wires Barbaresco's transverse symplectic–metric bifoliation, Neeb's Gibbs coadjoint
classification (`arXiv:2601.04934v1`), and Weinstein's cocycle-twisted coadjoint groupoid
to the existing repository owner `InfoGeometry.Algebraic.CartanSouriauAffineCocycle`:

1. Packages any linear coadjoint action `AdStar : G → (V →+ V)` + Souriau 1-cocycle `θ`
   into a native `CartanSouriauAffineCocycle.Datum`, connecting directly to the repository's
   `AffineActionGroupoid`, orbit characterization, and Casimir invariance along arrows.
2. Formalizes Neeb's central extension `ℝ × g`, Souriau's Casimir–entropy equivalence, and
   the algebraic left-trivialized KKS + cocycle 2-form (`leftTrivSymplecticForm` — strictly
   algebraic skew-symmetry and vertical/coadjoint reduction, without claiming smooth `dΩ = 0`).
3. Proves Fisher–Souriau Hessian variance positivity, strict finite-support Gibbs maximum-entropy
   optimality (`p ≠ q → Sp < Sq`), midpoint concavity of `Φ = -log Z` with the sign-corrected
   `θ(g⁻¹)` Massieu transformation law, Nakamura's dual-coordinate linearization & Liouville
   Hamiltonians, and Barbaresco's `SU(1,1)` Poincaré-disk hyperboloid moment map + GENERIC
   bifoliation orthogonality.
-/

noncomputable section

open scoped BigOperators
open Matrix
open InfoGeometry.Algebraic.CartanSouriauAffineCocycle

namespace InfoGeometry.Canonical.SouriauNeebWeinsteinFoliationBridge

/-! ### Part 1: Wiring to CartanSouriauActionGroupoid, Neeb Central Extension & Souriau Casimir -/

/-- Package any group coadjoint action `AdStar : G → V →+ V` and Souriau 1-cocycle `θ` into
the repository's canonical `CartanSouriauAffineCocycle.Datum`. -/
def datumOfCocycle {G V : Type*} [Group G] [AddCommGroup V]
    (AdStar : G → V →+ V)
    (hAd_one : ∀ ξ : V, AdStar 1 ξ = ξ)
    (hAd_mul : ∀ s t : G, ∀ ξ : V, AdStar (s * t) ξ = AdStar s (AdStar t ξ))
    (θ : G → V) (hCoc : ∀ s t : G, θ (s * t) = θ s + AdStar s (θ t)) :
    Datum (G := G) (M := V) where
  dualAction := AdStar
  dualAction_one := AddMonoidHom.ext hAd_one
  dualAction_mul s t := AddMonoidHom.ext (hAd_mul s t)
  theta := θ
  theta_one := by
    have h := hCoc 1 1
    rw [mul_one, hAd_one] at h
    have h0 := congrArg (fun x => x - θ 1) h
    simpa [sub_self] using h0.symm
  theta_mul := hCoc

/-- **Souriau Affine Coadjoint Action & Native `AffineActionGroupoid` Orbit–Casimir Laws**:
Connects the inverse-cocycle, left-action, orbit–fiber equivalence, and invariant-entropy laws
directly through `CartanSouriauAffineCocycle.AffineActionGroupoid`. -/
theorem souriau_affine_coadjoint_action_and_groupoid
    {G V : Type*} [Group G] [AddCommGroup V]
    (AdStar : G → V →+ V)
    (hAd_one : ∀ ξ : V, AdStar 1 ξ = ξ)
    (hAd_mul : ∀ s t : G, ∀ ξ : V, AdStar (s * t) ξ = AdStar s (AdStar t ξ))
    (θ : G → V) (hCoc : ∀ s t : G, θ (s * t) = θ s + AdStar s (θ t)) :
    let D := datumOfCocycle AdStar hAd_one hAd_mul θ hCoc
    (θ 1 = 0) ∧
    (∀ g : G, θ g⁻¹ = -(AdStar g⁻¹ (θ g))) ∧
    (∀ ξ : V, affineAction D 1 ξ = ξ) ∧
    (∀ s t : G, ∀ ξ : V, affineAction D (s * t) ξ = affineAction D s (affineAction D t ξ)) ∧
    (∀ lam α : V,
      Nonempty (affineActionObject D lam ⟶ affineActionObject D α) ↔
        ∃ g : G, affineAction D g lam = α) ∧
    (∀ (S : V → ℝ), (∀ g ξ, S (affineAction D g ξ) = S ξ) →
      ∀ {μ ν : V}, (affineActionObject D μ ⟶ affineActionObject D ν) → S ν = S μ) := by
  dsimp
  set D := datumOfCocycle AdStar hAd_one hAd_mul θ hCoc
  refine ⟨D.theta_one, theta_inv D, affineAction_one D, affineAction_mul D,
    affineActionGroupoid_nonempty_hom_iff D, ?_⟩
  intro S hS μ ν f
  exact invariant_eq_of_affineActionArrow D S hS f

/-- Bracket on Neeb's central extension `g# = ℝ × g` (`Neeb §9, p. 43`):
`[(t₁, x₁), (t₂, x₂)] = (β x₁ x₂, bracket x₁ x₂)`. -/
def centralExtBracket {g : Type*} (bracket : g → g → g) (β : g → g → ℝ)
    (a b : ℝ × g) : ℝ × g :=
  (β a.2 b.2, bracket a.2 b.2)

/-- **Neeb's Central Extension Lie Algebra & Souriau Casimir–Entropy Equivalence**:
1. Skew-symmetry and Jacobi hold on `ℝ × g` for any skew 2-cocycle `β`.
2. `(∀ dH, dotProduct Q (B.mulVec dH) + dotProduct thetaS dH = 0) ↔ Bᵀ.mulVec Q + thetaS = 0`. -/
theorem neeb_central_extension_and_souriau_casimir
    {g : Type*} [AddCommGroup g]
    (bracket : g → g → g)
    (hBr_skew : ∀ x y, bracket x y = -bracket y x)
    (hBr_jac : ∀ x y z,
      bracket (bracket x y) z + bracket (bracket y z) x + bracket (bracket z x) y = 0)
    (β : g → g → ℝ)
    (hβ_skew : ∀ x y, β x y = -β y x)
    (hβ_coc : ∀ x y z,
      β (bracket x y) z + β (bracket y z) x + β (bracket z x) y = 0) :
    (∀ a b : ℝ × g, centralExtBracket bracket β a b = -centralExtBracket bracket β b a) ∧
    (∀ a b c : ℝ × g,
      centralExtBracket bracket β (centralExtBracket bracket β a b) c +
      centralExtBracket bracket β (centralExtBracket bracket β b c) a +
      centralExtBracket bracket β (centralExtBracket bracket β c a) b = 0) ∧
    (∀ {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (Q thetaS : Fin n → ℝ),
      (∀ dH : Fin n → ℝ, dotProduct Q (B.mulVec dH) + dotProduct thetaS dH = 0) ↔
      Bᵀ.mulVec Q + thetaS = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b
    apply Prod.ext
    · change β a.2 b.2 = -β b.2 a.2; exact hβ_skew a.2 b.2
    · change bracket a.2 b.2 = -bracket b.2 a.2; exact hBr_skew a.2 b.2
  · intro a b c
    apply Prod.ext
    · change β (bracket a.2 b.2) c.2 + β (bracket b.2 c.2) a.2 + β (bracket c.2 a.2) b.2 = 0
      exact hβ_coc a.2 b.2 c.2
    · change bracket (bracket a.2 b.2) c.2 + bracket (bracket b.2 c.2) a.2 +
        bracket (bracket c.2 a.2) b.2 = 0
      exact hBr_jac a.2 b.2 c.2
  · intro n B Q thetaS
    have hAdj : ∀ dH : Fin n → ℝ,
        dotProduct Q (B.mulVec dH) = dotProduct (Bᵀ.mulVec Q) dH := fun dH => by
      rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.transpose_transpose]
    simp_rw [hAdj, ← add_dotProduct]
    constructor
    · intro hAll
      ext i
      have hi := hAll (fun j => if j = i then 1 else 0)
      simpa [dotProduct] using hi
    · intro hZero dH
      rw [hZero, zero_dotProduct]

/-- Algebraic left-trivialized 2-form on `g × (g →+ ℝ)` twisted by a 2-cocycle `Θ`:
`Ω_α((ξ₁, ν₁), (ξ₂, ν₂)) = ν₂(ξ₁) - ν₁(ξ₂) + α([ξ₁, ξ₂]) + Θ(ξ₁, ξ₂)`.
No smooth manifold structure or closedness `dΩ = 0` on `T*G` is claimed here. -/
def leftTrivSymplecticForm {g : Type*} [AddCommGroup g]
    (bracket : g → g → g) (Θ : g → g → ℝ) (α : g →+ ℝ)
    (v₁ v₂ : g × (g →+ ℝ)) : ℝ :=
  v₂.2 v₁.1 - v₁.2 v₂.1 + α (bracket v₁.1 v₂.1) + Θ v₁.1 v₂.1

/-- **Algebraic Skew-Symmetry & Vertical KKS+Cocycle Reduction**:
Along coadjoint/target tangents `ν_i(η) = α([ξ_i, η]) + Θ(ξ_i, η)`, `leftTrivSymplecticForm`
reduces directly to `-(α([ξ₁, ξ₂]) + Θ(ξ₁, ξ₂))`. -/
theorem leftTrivSymplecticForm_skew_and_kks
    {g : Type*} [AddCommGroup g]
    (bracket : g → g → g) (hBr_skew : ∀ x y, bracket x y = -bracket y x)
    (Θ : g → g → ℝ) (hΘ_skew : ∀ x y, Θ x y = -Θ y x)
    (α : g →+ ℝ) (v₁ v₂ : g × (g →+ ℝ)) :
    (leftTrivSymplecticForm bracket Θ α v₁ v₂ = -leftTrivSymplecticForm bracket Θ α v₂ v₁) ∧
    ((∀ η : g, v₁.2 η = α (bracket v₁.1 η) + Θ v₁.1 η) →
     (∀ η : g, v₂.2 η = α (bracket v₂.1 η) + Θ v₂.1 η) →
     leftTrivSymplecticForm bracket Θ α v₁ v₂ = -(α (bracket v₁.1 v₂.1) + Θ v₁.1 v₂.1)) := by
  constructor
  · unfold leftTrivSymplecticForm
    rw [hBr_skew v₁.1 v₂.1, map_neg, hΘ_skew v₁.1 v₂.1]
    ring
  · intro h1 h2
    unfold leftTrivSymplecticForm
    rw [h2 v₁.1, h1 v₂.1, hBr_skew v₂.1 v₁.1, map_neg, hΘ_skew v₂.1 v₁.1]
    ring

/-! ### Part 2: Souriau–Koszul–Fisher Metric, Strict Gibbs Max-Entropy & Sign-Corrected Concavity -/

/-- **Souriau–Koszul–Fisher Metric Positivity (`Neeb Eq. 6`, `Barbaresco slide 76`)**. -/
theorem souriau_fisher_variance_nonneg {m : ℕ} (q h : Fin m → ℝ)
    (hq_nn : ∀ i, 0 ≤ q i) (hq_sum : ∑ i : Fin m, q i = 1) :
    let hBar := ∑ i : Fin m, q i * h i
    (∑ i : Fin m, q i * (h i - hBar) ^ 2 = (∑ i : Fin m, q i * h i ^ 2) - hBar ^ 2) ∧
    (0 ≤ (∑ i : Fin m, q i * h i ^ 2) - hBar ^ 2) ∧
    ((∑ i : Fin m, q i * h i ^ 2) - hBar ^ 2 = 0 ↔ ∀ i : Fin m, q i ≠ 0 → h i = hBar) := by
  dsimp
  set hBar := ∑ i : Fin m, q i * h i
  have hId : ∑ i : Fin m, q i * (h i - hBar) ^ 2 = (∑ i : Fin m, q i * h i ^ 2) - hBar ^ 2 := by
    have hExp : ∀ i : Fin m,
        q i * (h i - hBar) ^ 2 = q i * h i ^ 2 - 2 * hBar * (q i * h i) + hBar ^ 2 * q i :=
      fun i => by ring
    simp_rw [hExp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hq_sum]
    change (∑ i : Fin m, q i * h i ^ 2) - 2 * hBar * hBar + hBar ^ 2 * 1 =
      (∑ i : Fin m, q i * h i ^ 2) - hBar ^ 2
    ring
  have hNN : 0 ≤ ∑ i : Fin m, q i * (h i - hBar) ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hq_nn i) (sq_nonneg _)
  refine ⟨hId, by linarith, ?_⟩
  rw [← hId]
  constructor
  · intro hZero i hi
    have hAll := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => mul_nonneg (hq_nn j) (sq_nonneg _))).mp hZero
    have hi0 := mul_eq_zero.mp (hAll i (Finset.mem_univ i))
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hi0.resolve_left hi))
  · intro hConst
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hqi : q i = 0
    · simp [hqi]
    · simp [hConst i hqi]

/-- **Strict Finite-Support Gibbs Maximum Entropy (`Neeb Thm. 2.8`, `Barbaresco slide 80`)**:
Among distributions `p` with the same expected energy as `q_i = exp(-z - a_i)`, `S(p) ≤ S(q)`
and `p ≠ q → S(p) < S(q)`. -/
theorem souriau_gibbs_maximum_entropy {m : ℕ} (p q a : Fin m → ℝ) (z : ℝ)
    (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin m, p i = 1)
    (hq_def : ∀ i, q i = Real.exp (-z - a i)) (hq_sum : ∑ i : Fin m, q i = 1)
    (hMean : ∑ i : Fin m, p i * a i = ∑ i : Fin m, q i * a i) :
    let Sp := -∑ i : Fin m, p i * Real.log (p i)
    let Sq := z + ∑ i : Fin m, q i * a i
    (-∑ i : Fin m, q i * Real.log (q i) = Sq) ∧
    (Sp ≤ Sq) ∧
    (p ≠ q → Sp < Sq) := by
  dsimp
  have hq_pos : ∀ i : Fin m, 0 < q i := fun i => by rw [hq_def i]; exact Real.exp_pos _
  have hSq_eq : -∑ i : Fin m, q i * Real.log (q i) = z + ∑ i : Fin m, q i * a i := by
    have hTerm : ∀ i : Fin m, q i * Real.log (q i) = -(z * q i + q i * a i) := fun i => by
      nth_rw 2 [hq_def i]; rw [Real.log_exp]; ring
    simp_rw [hTerm, Finset.sum_neg_distrib, neg_neg, Finset.sum_add_distrib,
      ← Finset.mul_sum, hq_sum, mul_one]
  have hDiff_term : ∀ i : Fin m,
      p i * (-z - a i) - p i * Real.log (p i) ≤ q i - p i := by
    intro i
    by_cases hpi : p i = 0
    · simp only [hpi, zero_mul, sub_zero]
      exact (hq_pos i).le
    · have hpi_pos : 0 < p i := lt_of_le_of_ne (hp_nn i) (Ne.symm hpi)
      have hLog : Real.log (q i / p i) ≤ q i / p i - 1 :=
        Real.log_le_sub_one_of_pos (div_pos (hq_pos i) hpi_pos)
      have hMul := mul_le_mul_of_nonneg_left hLog hpi_pos.le
      rw [mul_sub, mul_one, mul_div_cancel₀ _ hpi,
        Real.log_div (ne_of_gt (hq_pos i)) hpi, mul_sub] at hMul
      nth_rw 1 [hq_def i] at hMul
      rw [Real.log_exp] at hMul
      exact hMul
  have hSum_le : ∑ i : Fin m, (p i * (-z - a i) - p i * Real.log (p i)) ≤ 0 := by
    calc ∑ i : Fin m, (p i * (-z - a i) - p i * Real.log (p i))
        ≤ ∑ i : Fin m, (q i - p i) := Finset.sum_le_sum fun i _ => hDiff_term i
      _ = (∑ i : Fin m, q i) - (∑ i : Fin m, p i) := Finset.sum_sub_distrib (f := q) (g := p)
      _ = 0 := by rw [hq_sum, hp_sum, sub_self]
  have hLHS_eq : ∑ i : Fin m, (p i * (-z - a i) - p i * Real.log (p i)) =
      -(z + ∑ i : Fin m, q i * a i) - ∑ i : Fin m, p i * Real.log (p i) := by
    have h1 : ∀ i : Fin m, p i * (-z - a i) = -(z * p i + p i * a i) := fun i => by ring
    rw [Finset.sum_sub_distrib]
    simp_rw [h1, Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hp_sum,
      mul_one, hMean]
  refine ⟨hSq_eq, by linarith, fun hne => ?_⟩
  have hex : ∃ i₀ : Fin m, p i₀ ≠ q i₀ := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  obtain ⟨i₀, hi₀⟩ := hex
  have hStrict_i0 : p i₀ * (-z - a i₀) - p i₀ * Real.log (p i₀) < q i₀ - p i₀ := by
    by_cases hpi : p i₀ = 0
    · simp only [hpi, zero_mul, sub_zero]
      exact hq_pos i₀
    · have hpi_pos : 0 < p i₀ := lt_of_le_of_ne (hp_nn i₀) (Ne.symm hpi)
      have hdiv_ne : q i₀ / p i₀ ≠ 1 := by
        intro h1
        exact hi₀ ((div_eq_one_iff_eq hpi).mp h1).symm
      have hLog := Real.log_lt_sub_one_of_pos (div_pos (hq_pos i₀) hpi_pos) hdiv_ne
      have hMul := mul_lt_mul_of_pos_left hLog hpi_pos
      rw [mul_sub, mul_one, mul_div_cancel₀ _ hpi,
        Real.log_div (ne_of_gt (hq_pos i₀)) hpi, mul_sub] at hMul
      nth_rw 1 [hq_def i₀] at hMul
      rw [Real.log_exp] at hMul
      exact hMul
  have hSum_lt : ∑ i : Fin m, (p i * (-z - a i) - p i * Real.log (p i)) < 0 := by
    calc ∑ i : Fin m, (p i * (-z - a i) - p i * Real.log (p i))
        < ∑ i : Fin m, (q i - p i) :=
          Finset.sum_lt_sum (fun i _ => hDiff_term i) ⟨i₀, Finset.mem_univ i₀, hStrict_i0⟩
      _ = (∑ i : Fin m, q i) - (∑ i : Fin m, p i) := Finset.sum_sub_distrib (f := q) (g := p)
      _ = 0 := by rw [hq_sum, hp_sum, sub_self]
  linarith

/-- Souriau Massieu potential `Φ(β) = -log(∑_i exp(-α_i(β)))`. -/
def souriauMassieu {m : ℕ} {V : Type*} (α : Fin m → V → ℝ) (β : V) : ℝ :=
  -Real.log (∑ i : Fin m, Real.exp (-α i β))

/-- **Sign-Corrected Midpoint Concavity of `Φ = -log Z` & `θ(g⁻¹)` Transformation Law**:
`Φ = -log Z` is concave (whereas `+log Z` is convex) and shifts by `-⟨θ(g⁻¹), β⟩`. -/
theorem souriau_massieu_concave_and_inv_cocycle
    {m : ℕ} (hm : 0 < m) {V : Type*} [AddCommGroup V] [Module ℝ V]
    (α : Fin m → V →ₗ[ℝ] ℝ) (β₁ β₂ : V) :
    ((souriauMassieu (fun i => α i) β₁ + souriauMassieu (fun i => α i) β₂) / 2 ≤
      souriauMassieu (fun i => α i) ((1 / 2 : ℝ) • (β₁ + β₂))) ∧
    (∀ (σ : Equiv.Perm (Fin m)) (Ad_g_β β : V) (θ_g_inv : ℝ),
      (∀ i : Fin m, α i Ad_g_β = α (σ i) β - θ_g_inv) →
      souriauMassieu (fun i => α i) Ad_g_β =
        souriauMassieu (fun i => α i) β - θ_g_inv) := by
  have hZpos : ∀ β : V, 0 < ∑ i : Fin m, Real.exp (-α i β) := fun β =>
    Finset.sum_pos (fun i _ => Real.exp_pos _) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  constructor
  · unfold souriauMassieu
    let f : Fin m → ℝ := fun i => Real.exp (-(α i β₁) / 2)
    let g : Fin m → ℝ := fun i => Real.exp (-(α i β₂) / 2)
    have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
    have hMid : ∑ i : Fin m, f i * g i =
        ∑ i : Fin m, Real.exp (-α i ((1 / 2 : ℝ) • (β₁ + β₂))) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [f, g]
      rw [← Real.exp_add, map_smul, map_add, smul_eq_mul]
      congr 1; ring
    have hSq1 : ∑ i : Fin m, f i ^ 2 = ∑ i : Fin m, Real.exp (-α i β₁) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [f]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hSq2 : ∑ i : Fin m, g i ^ 2 = ∑ i : Fin m, Real.exp (-α i β₂) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [g]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [hMid, hSq1, hSq2] at hCS
    have hLog := Real.log_le_log (pow_pos (hZpos _) 2) hCS
    rw [Real.log_pow, Real.log_mul (ne_of_gt (hZpos β₁)) (ne_of_gt (hZpos β₂))] at hLog
    push_cast at hLog
    linarith
  · intro σ Ad_g_β β θ_g_inv hShift
    unfold souriauMassieu
    have hSum : (∑ i : Fin m, Real.exp (-α i Ad_g_β)) =
        Real.exp θ_g_inv * (∑ i : Fin m, Real.exp (-α i β)) := by
      have hTerm : ∀ i : Fin m,
          Real.exp (-α i Ad_g_β) = Real.exp θ_g_inv * Real.exp (-α (σ i) β) := fun i => by
        rw [hShift i, neg_sub, sub_eq_add_neg, add_comm, Real.exp_add, mul_comm]
      simp_rw [hTerm, ← Finset.mul_sum]
      congr 1
      exact Fintype.sum_equiv σ (fun i => Real.exp (-α (σ i) β))
        (fun j => Real.exp (-α j β)) (fun _ => rfl)
    rw [hSum, Real.log_mul (Real.exp_ne_zero _) (ne_of_gt (hZpos β)), Real.log_exp]
    ring

/-! ### Part 3: Nakamura Dual Linearization, SU(1,1) Hyperboloid & Metriplectic Bifoliation -/

/-- **Nakamura Dual-Coordinate Linearization & Liouville Integrability (`Barbaresco slides 180–181`)**. -/
theorem nakamura_gradient_linearization_and_liouville (m : ℕ) (η₀ : Fin (2 * m) → ℝ)
    (hη₀ : ∀ k, η₀ k ≠ 0) (j : Fin m) (t : ℝ) :
    let j₁ : Fin (2 * m) := ⟨j.val, by omega⟩
    let j₂ : Fin (2 * m) := ⟨m + j.val, by omega⟩
    let η : Fin (2 * m) → ℝ → ℝ := fun k τ => Real.exp (-τ) * η₀ k
    let P : ℝ → ℝ := fun τ => (η j₁ τ)⁻¹
    let Q : ℝ → ℝ := fun τ => η j₂ τ
    HasDerivAt (η j₁) (-η j₁ t) t ∧
    HasDerivAt P (P t) t ∧
    HasDerivAt Q (-Q t) t ∧
    HasDerivAt (fun τ => P τ * Q τ) 0 t := by
  dsimp
  have hDerivExp : ∀ k : Fin (2 * m),
      HasDerivAt (fun τ => Real.exp (-τ) * η₀ k) (-(Real.exp (-t) * η₀ k)) t := fun k => by
    have hneg : HasDerivAt (fun τ : ℝ => -τ) (-1) t := (hasDerivAt_id t).neg
    have hexp : HasDerivAt (fun τ : ℝ => Real.exp (-τ)) (Real.exp (-t) * (-1)) t := hneg.exp
    simpa [mul_comm, mul_assoc] using hexp.mul_const (η₀ k)
  have h1 := hDerivExp ⟨j.val, by omega⟩
  have h2 := hDerivExp ⟨m + j.val, by omega⟩
  have hne : Real.exp (-t) * η₀ ⟨j.val, by omega⟩ ≠ 0 :=
    mul_ne_zero (Real.exp_ne_zero _) (hη₀ _)
  have hP : HasDerivAt (fun τ => (Real.exp (-τ) * η₀ ⟨j.val, by omega⟩)⁻¹)
      ((Real.exp (-t) * η₀ ⟨j.val, by omega⟩)⁻¹) t := by
    have hInv := h1.inv hne
    have hEq : -(-(Real.exp (-t) * η₀ ⟨j.val, by omega⟩)) /
        (Real.exp (-t) * η₀ ⟨j.val, by omega⟩) ^ 2 =
        (Real.exp (-t) * η₀ ⟨j.val, by omega⟩)⁻¹ := by
      field_simp [hne]
    rwa [hEq] at hInv
  have hProd := hP.mul h2
  have hZero : (Real.exp (-t) * η₀ ⟨j.val, by omega⟩)⁻¹ * (Real.exp (-t) * η₀ ⟨m + j.val, by omega⟩) +
      (Real.exp (-t) * η₀ ⟨j.val, by omega⟩)⁻¹ * -(Real.exp (-t) * η₀ ⟨m + j.val, by omega⟩) = 0 := by
    ring
  rw [hZero] at hProd
  exact ⟨h1, hP, h2, hProd⟩

/-- The spatial `x` coordinate in the Lorentz-coordinate ordering used by the
hyperboloid equation below.  Relative to the paper's dual-basis coordinates,
`(x,y,t) = (-J₃,J₂,J₁)`; these are deliberately not named `(J₁,J₂,J₃)`. -/
def su11DiskOrbitX (ρ : ℝ) (z : ℂ) : ℝ :=
  ρ * (z + starRingEnd ℂ z).re / (1 - Complex.normSq z)

/-- The spatial `y` coordinate in the Lorentz-coordinate ordering used below. -/
def su11DiskOrbitY (ρ : ℝ) (z : ℂ) : ℝ :=
  ρ * ((z - starRingEnd ℂ z) / Complex.I).re / (1 - Complex.normSq z)

/-- The positive Lorentz coordinate in the ordering used by the hyperboloid theorem. -/
def su11DiskOrbitTime (ρ : ℝ) (z : ℂ) : ℝ :=
  ρ * (1 + Complex.normSq z) / (1 - Complex.normSq z)

/-- Explicit real-coordinate formulas for the disk orbit.  The convention is
`(x,y,t) = (-J₃,J₂,J₁)` relative to `SU11MetriplecticCoadjointOrbit`'s
dual-basis components. -/
theorem su11DiskOrbitCoordinates_explicit (ρ : ℝ) (z : ℂ) :
    su11DiskOrbitX ρ z = 2 * ρ * z.re / (1 - Complex.normSq z) ∧
    su11DiskOrbitY ρ z = 2 * ρ * z.im / (1 - Complex.normSq z) ∧
    su11DiskOrbitTime ρ z = ρ * (1 + Complex.normSq z) / (1 - Complex.normSq z) := by
  have hX : su11DiskOrbitX ρ z = 2 * ρ * z.re / (1 - Complex.normSq z) := by
    unfold su11DiskOrbitX
    have hre : (z + starRingEnd ℂ z).re = 2 * z.re := by simp; ring
    rw [hre]
    ring
  have hY : su11DiskOrbitY ρ z = 2 * ρ * z.im / (1 - Complex.normSq z) := by
    unfold su11DiskOrbitY
    have him : ((z - starRingEnd ℂ z) / Complex.I).re = 2 * z.im := by
      have hdiv : (z - starRingEnd ℂ z) / Complex.I = ((2 * z.im : ℝ) : ℂ) := by
        apply Complex.ext
        · simp
          ring
        · simp
      rw [hdiv, Complex.ofReal_re]
    rw [him]
    ring
  exact ⟨hX, hY, rfl⟩

/-- The coordinates used here are the paper's dual-basis coordinates after the
explicit Lorentz-coordinate permutation `(x,y,t)=(-J₃,J₂,J₁)`. -/
theorem su11DiskOrbitCoordinates_eq_dualBasisComponents (ρ : ℝ) (z : ℂ) :
    su11DiskOrbitTime ρ z = (SU11MetriplecticCoadjointOrbit.J1 ρ z).re ∧
    su11DiskOrbitY ρ z = (SU11MetriplecticCoadjointOrbit.J2 ρ z).re ∧
    su11DiskOrbitX ρ z = -(SU11MetriplecticCoadjointOrbit.J3 ρ z).re := by
  have hExplicit := su11DiskOrbitCoordinates_explicit ρ z
  have hJ1 : (SU11MetriplecticCoadjointOrbit.J1 ρ z).re =
      ρ * (1 + Complex.normSq z) / (1 - Complex.normSq z) := by
    have hcomplex : SU11MetriplecticCoadjointOrbit.J1 ρ z =
        ((ρ * (1 + Complex.normSq z) / (1 - Complex.normSq z) : ℝ) : ℂ) := by
      unfold SU11MetriplecticCoadjointOrbit.J1
      push_cast
      ring
    rw [hcomplex, Complex.ofReal_re]
  have hJ2 : (SU11MetriplecticCoadjointOrbit.J2 ρ z).re =
      2 * ρ * z.im / (1 - Complex.normSq z) := by
    have hdiff : (starRingEnd ℂ) z - z = ((-2 * z.im : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext
      · simp
      · simp
        ring
    have hcomplex : SU11MetriplecticCoadjointOrbit.J2 ρ z =
        ((2 * ρ * z.im / (1 - Complex.normSq z) : ℝ) : ℂ) := by
      unfold SU11MetriplecticCoadjointOrbit.J2
      change Complex.I * (ρ : ℂ) * ((starRingEnd ℂ) z - z) /
        (1 - (Complex.normSq z : ℂ)) = _
      rw [hdiff]
      push_cast
      have hIprod : Complex.I * (-2 * (z.im : ℂ) * Complex.I) = 2 * (z.im : ℂ) := by
        calc
          Complex.I * (-2 * (z.im : ℂ) * Complex.I)
              = -2 * (z.im : ℂ) * (Complex.I * Complex.I) := by ring
          _ = 2 * (z.im : ℂ) := by rw [show Complex.I * Complex.I = -1 by
            rw [← pow_two, Complex.I_sq]]; ring
      have hproduct : Complex.I * (ρ : ℂ) * (-2 * (z.im : ℂ) * Complex.I) =
          2 * (ρ : ℂ) * (z.im : ℂ) := by
        calc
          Complex.I * (ρ : ℂ) * (-2 * (z.im : ℂ) * Complex.I)
              = (ρ : ℂ) * (Complex.I * (-2 * (z.im : ℂ) * Complex.I)) := by ring
          _ = (ρ : ℂ) * (2 * (z.im : ℂ)) := by rw [hIprod]
          _ = 2 * (ρ : ℂ) * (z.im : ℂ) := by ring
      rw [hproduct]
    rw [hcomplex, Complex.ofReal_re]
  have hJ3 : (SU11MetriplecticCoadjointOrbit.J3 ρ z).re =
      -(2 * ρ * z.re / (1 - Complex.normSq z)) := by
    have hsum : z + starRingEnd ℂ z = ((2 * z.re : ℝ) : ℂ) := by
      apply Complex.ext
      · simp
        ring
      · simp
    have hcomplex : SU11MetriplecticCoadjointOrbit.J3 ρ z =
        ((-(2 * ρ * z.re / (1 - Complex.normSq z)) : ℝ) : ℂ) := by
      unfold SU11MetriplecticCoadjointOrbit.J3
      change -(ρ : ℂ) * (z + (starRingEnd ℂ) z) /
        (1 - (Complex.normSq z : ℂ)) = _
      rw [hsum]
      push_cast
      ring
    rw [hcomplex, Complex.ofReal_re]
  refine ⟨?_, ?_, ?_⟩
  · rw [hExplicit.2.2, hJ1]
  · rw [hExplicit.2.1, hJ2]
  · rw [hExplicit.1, hJ3]
    ring

/-- **`SU(1,1)` Hyperboloid Coadjoint Orbit & Metriplectic Bifoliation Orthogonality
(`Barbaresco slides 18, 110–114, 125, 146`)**. -/
theorem su11_hyperboloid_and_bifoliation_orthogonality (ρ : ℝ) (hρ : 0 < ρ)
    (z : ℂ) (hz : Complex.normSq z < 1) :
    (su11DiskOrbitTime ρ z ^ 2 - su11DiskOrbitX ρ z ^ 2 - su11DiskOrbitY ρ z ^ 2 = ρ ^ 2) ∧
    (ρ ≤ su11DiskOrbitTime ρ z) ∧
    (∀ {n : ℕ} (L M : Matrix (Fin n) (Fin n) ℝ) (gradH gradS : Fin n → ℝ),
      Lᵀ = -L → Mᵀ = M → (∀ x, 0 ≤ dotProduct x (M.mulVec x)) →
      M.mulVec gradH = 0 → L.mulVec gradS = 0 →
      let vSymp := L.mulVec gradH
      let vMet := M.mulVec gradS
      dotProduct gradS vSymp = 0 ∧ dotProduct gradH vSymp = 0 ∧
      dotProduct gradH vMet = 0 ∧ 0 ≤ dotProduct gradS vMet) := by
  have hDen : 1 - Complex.normSq z ≠ 0 := by linarith
  have hDenPos : 0 < 1 - Complex.normSq z := by linarith
  obtain ⟨hX, hY, hTime⟩ := su11DiskOrbitCoordinates_explicit ρ z
  have hHyp : su11DiskOrbitTime ρ z ^ 2 - su11DiskOrbitX ρ z ^ 2 -
      su11DiskOrbitY ρ z ^ 2 = ρ ^ 2 := by
    rw [hTime, hX, hY]
    have hN : Complex.normSq z = z.re ^ 2 + z.im ^ 2 := by
      rw [Complex.normSq_apply]; ring
    rw [hN]
    have hDen' : 1 - (z.re ^ 2 + z.im ^ 2) ≠ 0 := by rw [← hN]; exact hDen
    field_simp [hDen']
    ring
  have hGe : ρ ≤ su11DiskOrbitTime ρ z := by
    rw [hTime]
    rw [le_div_iff₀ hDenPos]
    have hnn : 0 ≤ Complex.normSq z := Complex.normSq_nonneg z
    nlinarith
  refine ⟨hHyp, hGe, ?_⟩
  intro n L M gradH gradS hL hM hMpsd hDegH hDegS
  have hAdj : ∀ (A : Matrix (Fin n) (Fin n) ℝ) (x y : Fin n → ℝ),
      dotProduct x (A.mulVec y) = dotProduct (Aᵀ.mulVec x) y := fun A x y => by
    rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.transpose_transpose]
  have hSvS : dotProduct gradS (L.mulVec gradH) = 0 := by
    rw [hAdj L gradS gradH, hL, Matrix.neg_mulVec, neg_dotProduct, hDegS, zero_dotProduct, neg_zero]
  have hHvS : dotProduct gradH (L.mulVec gradH) = 0 := by
    have h1 : dotProduct gradH (L.mulVec gradH) = -dotProduct (L.mulVec gradH) gradH := by
      rw [hAdj L gradH gradH, hL, Matrix.neg_mulVec, neg_dotProduct]
    have hcomm : dotProduct (L.mulVec gradH) gradH = dotProduct gradH (L.mulVec gradH) :=
      dotProduct_comm _ _
    rw [hcomm] at h1
    linarith
  have hHvM : dotProduct gradH (M.mulVec gradS) = 0 := by
    rw [hAdj M gradH gradS, hM, hDegH, zero_dotProduct]
  exact ⟨hSvS, hHvS, hHvM, hMpsd gradS⟩

end InfoGeometry.Canonical.SouriauNeebWeinsteinFoliationBridge
