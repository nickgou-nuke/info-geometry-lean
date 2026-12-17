/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Algebra.Star.Basic
public import Mathlib.Algebra.Star.Module
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Real.Star
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Hilbert–Cayley–Klein Projective Cone Metric & Birkhoff–Hopf Peirce Pinching Contraction

Formalizes the projective geometry on the Weyl quotient `P(P_+(n)) = P_+(n) / ℝ_{>0}`:

1. **Conic Order, Hilbert Brackets, & Weyl Scale Invariance**:
   - `coneLE K x y := K (y - x)` and `hilbertBracket K ρ σ m M := coneLE K (m • ρ) σ ∧ coneLE K σ (M • ρ)`.
   - `hilbertDist m M := Real.log (M / m)` is strictly Weyl-invariant under independent positive
     rescalings `ρ ↦ c₁ • ρ`, `σ ↦ c₂ • σ`.
   - Symmetry (`M⁻¹`, `m⁻¹`), triangle/multiplicative subadditivity (`m₁ * m₂`, `M₁ * M₂`), and
     monotonicity under bracket tightening.
2. **Birkhoff–Hopf Linear Cone Contraction & Peirce Pinching**:
   - Every cone-preserving `ℝ`-linear map `Φ` preserves `hilbertBracket K ρ σ m M`.
   - Every star-self-adjoint Peirce pinching `peircePinch s P X = ∑ i ∈ s, P i * X * P i`
     preserves star-congruence cones and therefore contracts Hilbert projective brackets.
3. **Cayley–Klein `ℍ³` Rapidity & Cross-Ratio Identity**:
   - `hilbertDist (exp (-χ)) (exp χ) = 2 * χ`, with Weyl invariance under `c • ·`.
   - Exact Cayley–Klein cross-ratio identity `(1 / 2) * log ((1 + tanh χ) / (1 - tanh χ)) = χ`.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.OperatorAlgebra.HilbertProjectiveBirkhoffPinching

/-! ## Section 1: Conic Order, Hilbert Brackets, & Birkhoff–Hopf Contraction -/

section HilbertCone

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Cone order relation induced by a cone predicate `K`: `x ≤_K y ↔ K (y - x)`. -/
def coneLE (K : V → Prop) (x y : V) : Prop :=
  K (y - x)

/-- Hilbert–Birkhoff spectral bracket `m • ρ ≤_K σ ≤_K M • ρ`. -/
def hilbertBracket (K : V → Prop) (ρ σ : V) (m M : ℝ) : Prop :=
  coneLE K (m • ρ) σ ∧ coneLE K σ (M • ρ)

/-- Hilbert–Cayley–Klein projective metric associated with a bracket `(m, M)`: `log (M / m)`. -/
def hilbertDist (m M : ℝ) : ℝ :=
  Real.log (M / m)

/-- Exact Weyl rescaling of Hilbert brackets under `ρ ↦ c₁ • ρ`, `σ ↦ c₂ • σ`. -/
theorem hilbertBracket_weyl_scale (K : V → Prop)
    (hsmul : ∀ {c : ℝ} {x : V}, 0 ≤ c → K x → K (c • x))
    {ρ σ : V} {m M c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (h : hilbertBracket K ρ σ m M) :
    hilbertBracket K (c₁ • ρ) (c₂ • σ) ((c₂ / c₁) * m) ((c₂ / c₁) * M) := by
  have hc₁_ne : c₁ ≠ 0 := hc₁.ne'
  have hm_eq : c₂ • σ - ((c₂ / c₁) * m) • (c₁ • ρ) = c₂ • (σ - m • ρ) := by
    have hcoeff : ((c₂ / c₁) * m) * c₁ = c₂ * m := by
      field_simp [hc₁_ne]
    rw [smul_smul, hcoeff, ← smul_smul, ← smul_sub]
  have hM_eq : ((c₂ / c₁) * M) • (c₁ • ρ) - c₂ • σ = c₂ • (M • ρ - σ) := by
    have hcoeff : ((c₂ / c₁) * M) * c₁ = c₂ * M := by
      field_simp [hc₁_ne]
    rw [smul_smul, hcoeff, ← smul_smul, ← smul_sub]
  refine ⟨?_, ?_⟩
  · dsimp only [coneLE]
    rw [hm_eq]
    exact hsmul hc₂.le h.1
  · dsimp only [coneLE]
    rw [hM_eq]
    exact hsmul hc₂.le h.2

/-- Exact Weyl scale invariance of `hilbertDist` under independent rescalings `c₁, c₂ ≠ 0`. -/
theorem hilbertDist_weyl_invariant {m M c₁ c₂ : ℝ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    hilbertDist ((c₂ / c₁) * m) ((c₂ / c₁) * M) = hilbertDist m M := by
  dsimp only [hilbertDist]
  rw [mul_div_mul_left M m (div_ne_zero hc₂ hc₁)]

/-- Symmetry of Hilbert brackets: `m • ρ ≤_K σ ≤_K M • ρ → M⁻¹ • σ ≤_K ρ ≤_K m⁻¹ • σ`. -/
theorem hilbertBracket_symm (K : V → Prop)
    (hsmul : ∀ {c : ℝ} {x : V}, 0 ≤ c → K x → K (c • x))
    {ρ σ : V} {m M : ℝ} (hm : 0 < m) (hM : 0 < M)
    (h : hilbertBracket K ρ σ m M) :
    hilbertBracket K σ ρ M⁻¹ m⁻¹ := by
  have hm_eq : m⁻¹ • σ - ρ = m⁻¹ • (σ - m • ρ) := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hm.ne', one_smul]
  have hM_eq : ρ - M⁻¹ • σ = M⁻¹ • (M • ρ - σ) := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hM.ne', one_smul]
  refine ⟨?_, ?_⟩
  · dsimp only [coneLE]
    rw [hM_eq]
    exact hsmul (inv_pos.mpr hM).le h.2
  · dsimp only [coneLE]
    rw [hm_eq]
    exact hsmul (inv_pos.mpr hm).le h.1

/-- Transitivity / triangle bracket composition for positive cones. -/
theorem hilbertBracket_trans (K : V → Prop)
    (hadd : ∀ {x y : V}, K x → K y → K (x + y))
    (hsmul : ∀ {c : ℝ} {x : V}, 0 ≤ c → K x → K (c • x))
    {ρ σ τ : V} {m₁ M₁ m₂ M₂ : ℝ} (hm₂ : 0 ≤ m₂) (hM₂ : 0 ≤ M₂)
    (h₁ : hilbertBracket K ρ σ m₁ M₁) (h₂ : hilbertBracket K σ τ m₂ M₂) :
    hilbertBracket K ρ τ (m₁ * m₂) (M₁ * M₂) := by
  have hm_eq : τ - (m₁ * m₂) • ρ = (τ - m₂ • σ) + m₂ • (σ - m₁ • ρ) := by
    rw [smul_sub, smul_smul, mul_comm m₂ m₁]
    abel
  have hM_eq : (M₁ * M₂) • ρ - τ = M₂ • (M₁ • ρ - σ) + (M₂ • σ - τ) := by
    rw [smul_sub, smul_smul, mul_comm M₂ M₁]
    abel
  refine ⟨?_, ?_⟩
  · dsimp only [coneLE]
    rw [hm_eq]
    exact hadd h₂.1 (hsmul hm₂ h₁.1)
  · dsimp only [coneLE]
    rw [hM_eq]
    exact hadd (hsmul hM₂ h₁.2) h₂.2

/-- Every cone-preserving `ℝ`-linear map is monotone with respect to `coneLE`. -/
theorem coneLE_map_linear (K : V → Prop) (Φ : V →ₗ[ℝ] V)
    (hΦ : ∀ {x : V}, K x → K (Φ x)) {x y : V} (h : coneLE K x y) :
    coneLE K (Φ x) (Φ y) := by
  dsimp only [coneLE] at h ⊢
  rw [← map_sub]
  exact hΦ h

/-- **Birkhoff–Hopf Linear Contraction**: every cone-preserving `ℝ`-linear map preserves
Hilbert brackets without widening `(m, M)`. -/
theorem hilbertBracket_map_linear (K : V → Prop) (Φ : V →ₗ[ℝ] V)
    (hΦ : ∀ {x : V}, K x → K (Φ x)) {ρ σ : V} {m M : ℝ}
    (h : hilbertBracket K ρ σ m M) :
    hilbertBracket K (Φ ρ) (Φ σ) m M := by
  refine ⟨?_, ?_⟩
  · rw [← map_smul]
    exact coneLE_map_linear K Φ hΦ h.1
  · rw [← map_smul]
    exact coneLE_map_linear K Φ hΦ h.2

/-- Non-negativity of `hilbertDist` whenever `0 < m ≤ M`. -/
theorem hilbertDist_nonneg {m M : ℝ} (hm : 0 < m) (hmM : m ≤ M) :
    0 ≤ hilbertDist m M :=
  Real.log_nonneg ((one_le_div hm).mpr hmM)

/-- Vanishing of `hilbertDist` on the projective ray `M = m > 0`. -/
theorem hilbertDist_self {m : ℝ} (hm : 0 < m) :
    hilbertDist m m = 0 := by
  simp [hilbertDist, div_self hm.ne']

/-- Symmetry of `hilbertDist` under bracket inversion `(m, M) ↦ (M⁻¹, m⁻¹)`. -/
theorem hilbertDist_symm {m M : ℝ} (hm : 0 < m) (hM : 0 < M) :
    hilbertDist M⁻¹ m⁻¹ = hilbertDist m M := by
  dsimp only [hilbertDist]
  have hdiv : m⁻¹ / M⁻¹ = M / m := by
    field_simp [hm.ne', hM.ne']
  rw [hdiv]

/-- Additivity of `hilbertDist` along composed brackets (triangle inequality source). -/
theorem hilbertDist_mul {m₁ M₁ m₂ M₂ : ℝ}
    (hm₁ : 0 < m₁) (hM₁ : 0 < M₁) (hm₂ : 0 < m₂) (hM₂ : 0 < M₂) :
    hilbertDist (m₁ * m₂) (M₁ * M₂) = hilbertDist m₁ M₁ + hilbertDist m₂ M₂ := by
  dsimp only [hilbertDist]
  have hdiv : (M₁ * M₂) / (m₁ * m₂) = (M₁ / m₁) * (M₂ / m₂) := by
    field_simp [hm₁.ne', hm₂.ne']
  rw [hdiv, Real.log_mul (div_pos hM₁ hm₁).ne' (div_pos hM₂ hm₂).ne']

/-- Bracket tightening yields smaller or equal Hilbert projective distance. -/
theorem hilbertDist_mono_bracket {m M m' M' : ℝ}
    (hm : 0 < m) (hm' : 0 < m') (hM' : 0 < M') (hl : m ≤ m') (hu : M' ≤ M) :
    hilbertDist m' M' ≤ hilbertDist m M := by
  dsimp only [hilbertDist]
  have hpos : 0 < M' / m' := div_pos hM' hm'
  have hle : M' / m' ≤ M / m := div_le_div₀ (le_trans (le_of_lt hM') hu) hu hm hl
  exact Real.log_le_log hpos hle

end HilbertCone

/-! ## Section 2: Peirce Pinching Contraction on Star-Congruence Cones -/

section PeircePinching

/-- Linear Peirce pinching map `X ↦ ∑ i ∈ s, P i * X * P i`. -/
def peircePinch {A : Type*} [Ring A] [Algebra ℝ A] {ι : Type*}
    (s : Finset ι) (P : ι → A) : A →ₗ[ℝ] A where
  toFun X := ∑ i ∈ s, P i * X * P i
  map_add' X Y := by
    simp only [mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' c X := by
    simp only [mul_smul_comm, smul_mul_assoc, Finset.smul_sum, RingHom.id_apply]

/-- Every star-self-adjoint family `P i` induces a Peirce pinching that preserves any additive
star-congruence cone `K`. -/
theorem peircePinch_preserves_cone {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    {ι : Type*} (K : A → Prop) (hzero : K 0)
    (hadd : ∀ {x y : A}, K x → K y → K (x + y))
    (hcong : ∀ T X : A, K X → K (star T * X * T))
    (s : Finset ι) (P : ι → A) (hP : ∀ i ∈ s, star (P i) = P i)
    {X : A} (hX : K X) :
    K (peircePinch s P X) := by
  dsimp only [peircePinch, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_induction (fun i => P i * X * P i) K (fun _ _ hx hy => hadd hx hy) hzero ?_
  intro i hi
  rw [show P i * X * P i = star (P i) * X * P i by rw [hP i hi]]
  exact hcong (P i) X hX

/-- **Peirce Pinching Birkhoff–Hopf Theorem**: Peirce pinching preserves Hilbert projective
brackets, guaranteeing `d_H(E_P ρ, E_P σ) ≤ d_H(ρ, σ)` for optimal spectral bounds. -/
theorem peircePinch_hilbertBracket {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    {ι : Type*} (K : A → Prop) (hzero : K 0)
    (hadd : ∀ {x y : A}, K x → K y → K (x + y))
    (hcong : ∀ T X : A, K X → K (star T * X * T))
    (s : Finset ι) (P : ι → A) (hP : ∀ i ∈ s, star (P i) = P i)
    {ρ σ : A} {m M : ℝ} (h : hilbertBracket K ρ σ m M) :
    hilbertBracket K (peircePinch s P ρ) (peircePinch s P σ) m M :=
  hilbertBracket_map_linear K (peircePinch s P)
    (fun hX => peircePinch_preserves_cone K hzero hadd hcong s P hP hX) h

end PeircePinching

/-! ## Section 3: Cayley–Klein `ℍ³` Rapidity & Cross-Ratio Identity -/

section CayleyKleinRapidity

/-- Spectral bracket `[exp (-χ), exp χ]` on `ℍ³` yields exact Hilbert distance `2 * χ`. -/
theorem hilbertDist_rapidity_eq_two_chi (χ : ℝ) :
    hilbertDist (Real.exp (-χ)) (Real.exp χ) = 2 * χ := by
  dsimp only [hilbertDist]
  rw [← Real.exp_sub, sub_neg_eq_add, Real.log_exp]
  ring

/-- Weyl-scaled `ℍ³` spectral bracket `[c * exp (-χ), c * exp χ]` (`c ≠ 0`) keeps exact
Hilbert distance `2 * χ`. -/
theorem hilbertDist_weyl_rapidity (c χ : ℝ) (hc : c ≠ 0) :
    hilbertDist (c * Real.exp (-χ)) (c * Real.exp χ) = 2 * χ := by
  dsimp only [hilbertDist]
  rw [mul_div_mul_left _ _ hc, ← Real.exp_sub, sub_neg_eq_add, Real.log_exp]
  ring

/-- Exact Cayley–Klein cross-ratio rapidity formula on `(-1, 1)`:
`(1 / 2) * log ((1 + tanh χ) / (1 - tanh χ)) = χ`. -/
theorem cayleyKlein_crossRatio_eq_rapidity (χ : ℝ) :
    (1 / 2 : ℝ) * Real.log ((1 + Real.tanh χ) / (1 - Real.tanh χ)) = χ := by
  have hx : Real.tanh χ ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨(Real.neg_one_lt_tanh χ).le, (Real.tanh_lt_one χ).le⟩
  rw [← Real.artanh_eq_half_log hx, Real.artanh_tanh]

end CayleyKleinRapidity

/-! ## Section 4: Non-Vacuity Witnesses -/

section NonVacuity

private def nnCone (x : ℝ) : Prop := 0 ≤ x

example : hilbertBracket nnCone (2 : ℝ) (6 : ℝ) (1 : ℝ) (4 : ℝ) := by
  refine ⟨?_, ?_⟩
  · dsimp [coneLE, nnCone]; norm_num
  · dsimp [coneLE, nnCone]; norm_num

example :
    hilbertDist (((5 : ℝ) / 3) * (1 : ℝ)) (((5 : ℝ) / 3) * (4 : ℝ)) =
      hilbertDist (1 : ℝ) (4 : ℝ) :=
  hilbertDist_weyl_invariant (by norm_num) (by norm_num)

example :
    hilbertBracket nnCone
      (peircePinch ({0, 1} : Finset (Fin 2)) (fun _ => (1 / 2 : ℝ)) (2 : ℝ))
      (peircePinch ({0, 1} : Finset (Fin 2)) (fun _ => (1 / 2 : ℝ)) (6 : ℝ))
      (1 : ℝ) (4 : ℝ) := by
  refine peircePinch_hilbertBracket nnCone (le_refl (0 : ℝ))
    (fun hx hy => add_nonneg hx hy)
    (fun T X hX => by
      dsimp only [nnCone] at hX ⊢
      rw [star_trivial, mul_right_comm]
      exact mul_nonneg (mul_self_nonneg T) hX)
    ({0, 1} : Finset (Fin 2)) (fun _ => (1 / 2 : ℝ)) (fun _ _ => star_trivial _) ?_
  refine ⟨?_, ?_⟩
  · dsimp [coneLE, nnCone]; norm_num
  · dsimp [coneLE, nnCone]; norm_num

example : hilbertDist (Real.exp (-(1 : ℝ))) (Real.exp 1) = 2 * 1 :=
  hilbertDist_rapidity_eq_two_chi 1

example : (1 / 2 : ℝ) * Real.log ((1 + Real.tanh 1) / (1 - Real.tanh 1)) = 1 :=
  cayleyKlein_crossRatio_eq_rapidity 1

end NonVacuity

end InfoGeometry.OperatorAlgebra.HilbertProjectiveBirkhoffPinching
