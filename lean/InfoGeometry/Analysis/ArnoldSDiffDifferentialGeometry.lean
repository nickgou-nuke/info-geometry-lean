/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Analysis.ArnoldSDiff
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Analysis.ArnoldSDiffDifferentialGeometry

open InfoGeometry.Analysis.ArnoldSDiff

section ContinuityDensity

/-- Pointwise differential data for the continuity equation and divergence
    product rule. This abstract interface does not construct a manifold or a
    space of smooth vector fields. -/
structure ContinuityCalculus (Point V : Type*)
    [AddCommGroup V] [Module ℝ V] where
  divergence : (Point → V) → Point → ℝ
  gradient : (Point → ℝ) → Point → V
  gradient_congr : ∀ (ρ σ : Point → ℝ), ρ = σ → ∀ x,
    gradient ρ x = gradient σ x
  gradient_const : ∀ c x, gradient (fun _ => c) x = 0
  pairing : V → V → ℝ
  pairing_zero_left : ∀ v, pairing 0 v = 0
  divergence_product_rule : ∀ (ρ : Point → ℝ) (u : Point → V) (x : Point),
    divergence (fun y => ρ y • u y) x =
      ρ x * divergence u x + pairing (gradient ρ x) (u x)

/-- The continuity equation implies div u = 0 at a point when density is
    positive, stationary, spatially uniform, and has zero gradient there.
    A finite incompressibility modulus alone does not provide these exact
    hypotheses. -/
theorem divergence_free_of_stationary_uniform_density
    {Point V : Type*} [AddCommGroup V] [Module ℝ V]
    (C : ContinuityCalculus Point V)
    (ρ : ℝ → Point → ℝ) (u : ℝ → Point → V) (t : ℝ) (x : Point)
    (ρ₀ : ℝ)
    (hρ_uniform : ∀ y, ρ t y = ρ₀)
    (hρ_positive : 0 < ρ₀)
    (hρ_stationary : HasDerivAt (fun s : ℝ => ρ s x) 0 t)
    (hcontinuity :
      deriv (fun s : ℝ => ρ s x) t +
        C.divergence (fun y => ρ t y • u t y) x = 0) :
    C.divergence (u t) x = 0 := by
  have hρ_eq : ρ t = fun _ => ρ₀ := funext hρ_uniform
  have hgradρ : C.gradient (ρ t) x = 0 := by
    calc C.gradient (ρ t) x = C.gradient (fun _ => ρ₀) x :=
          C.gradient_congr (ρ t) (fun _ => ρ₀) hρ_eq x
      _ = 0 := C.gradient_const ρ₀ x
  have hpair : C.pairing (C.gradient (ρ t) x) (u t x) = 0 := by
    rw [hgradρ, C.pairing_zero_left]
  have hproduct :
      deriv (fun s : ℝ => ρ s x) t +
        (ρ t x * C.divergence (u t) x +
          C.pairing (C.gradient (ρ t) x) (u t x)) = 0 := by
    rw [← C.divergence_product_rule (ρ t) (u t) x]
    exact hcontinuity
  rw [hρ_stationary.deriv, hρ_uniform x, hpair] at hproduct
  have hmul : ρ₀ * C.divergence (u t) x = 0 := by simpa using hproduct
  rcases mul_eq_zero.mp hmul with hzero | hdiv
  · exact False.elim ((ne_of_gt hρ_positive) hzero)
  · exact hdiv

end ContinuityDensity

section LerayEulerArnold

/-- Leray-projected Euler–Arnold system on divergence-free vector fields `ker(div)`
    with Helmholtz–Hodge decomposition `V = ker(div) ⊕ im(grad)`. -/
structure SDiffLeraySystem (V W : Type*)
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W] where
  g : V → V → ℝ
  g_symm : ∀ u v, g u v = g v u
  g_add_left : ∀ u₁ u₂ v, g (u₁ + u₂) v = g u₁ v + g u₂ v
  g_smul_left : ∀ (c : ℝ) u v, g (c • u) v = c * g u v
  g_nonneg : ∀ u, 0 ≤ g u u
  g_nondeg : ∀ x, (∀ w, g x w = 0) → x = 0
  div : V →ₗ[ℝ] W
  grad : W →ₗ[ℝ] V
  hodge_orth : ∀ v p, div v = 0 → g (grad p) v = 0
  hodge_decomp : ∀ x : V, ∃ v : V, ∃ p : W, div v = 0 ∧ x = v + grad p
  leray : V →ₗ[ℝ] V
  leray_div_free : ∀ x, div (leray x) = 0
  leray_eq_self : ∀ v, div v = 0 → leray v = v
  leray_grad_zero : ∀ p, leray (grad p) = 0
  bracket : V → V → V
  bracket_antisymm : ∀ u v, bracket u v = -bracket v u
  bracket_div_free : ∀ u v, div u = 0 → div v = 0 → div (bracket u v) = 0
  B : V → V → V
  B_spec : ∀ u v w, div u = 0 → div v = 0 → div w = 0 → g (B u v) w = g v (bracket u w)
  B_div_free : ∀ u v, div (B u v) = 0

namespace SDiffLeraySystem

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  (L : SDiffLeraySystem V W)

lemma g_zero_left (v : V) : L.g 0 v = 0 := by
  calc L.g 0 v = L.g ((0 : ℝ) • (0 : V)) v := by rw [zero_smul]
    _ = 0 * L.g 0 v := L.g_smul_left 0 0 v
    _ = 0 := zero_mul _

lemma g_zero_right (u : V) : L.g u 0 = 0 := by
  rw [L.g_symm]; exact L.g_zero_left u

lemma g_neg_left (u v : V) : L.g (-u) v = -L.g u v := by
  calc L.g (-u) v = L.g ((-1 : ℝ) • u) v := by rw [neg_one_smul]
    _ = (-1 : ℝ) * L.g u v := L.g_smul_left (-1) u v
    _ = -L.g u v := neg_one_mul _

lemma g_neg_right (u v : V) : L.g u (-v) = -L.g u v := by
  rw [L.g_symm, L.g_neg_left, L.g_symm]

lemma g_sub_left (u₁ u₂ v : V) : L.g (u₁ - u₂) v = L.g u₁ v - L.g u₂ v := by
  rw [sub_eq_add_neg, L.g_add_left, L.g_neg_left, sub_eq_add_neg]

lemma g_add_right (u v₁ v₂ : V) : L.g u (v₁ + v₂) = L.g u v₁ + L.g u v₂ := by
  rw [L.g_symm, L.g_add_left, L.g_symm v₁ u, L.g_symm v₂ u]

lemma g_sub_right (u v₁ v₂ : V) : L.g u (v₁ - v₂) = L.g u v₁ - L.g u v₂ := by
  rw [L.g_symm, L.g_sub_left, L.g_symm v₁ u, L.g_symm v₂ u]

lemma g_smul_right (c : ℝ) (u v : V) : L.g u (c • v) = c * L.g u v := by
  rw [L.g_symm, L.g_smul_left, L.g_symm v u]

lemma bracket_self (u : V) : L.bracket u u = 0 := by
  have hsum : L.bracket u u + L.bracket u u = 0 := by
    calc L.bracket u u + L.bracket u u
        = L.bracket u u + (-L.bracket u u) := by rw [← L.bracket_antisymm u u]
      _ = 0 := add_neg_cancel _
  calc L.bracket u u
      = (1 / 2 : ℝ) • ((2 : ℝ) • L.bracket u u) := by
          rw [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by ring, one_smul]
    _ = (1 / 2 : ℝ) • (L.bracket u u + L.bracket u u) := by rw [two_smul]
    _ = (1 / 2 : ℝ) • (0 : V) := by rw [hsum]
    _ = 0 := smul_zero _

theorem leray_idem (x : V) : L.leray (L.leray x) = L.leray x :=
  L.leray_eq_self (L.leray x) (L.leray_div_free x)

theorem leray_self_adjoint (x y : V) : L.g (L.leray x) y = L.g x (L.leray y) := by
  obtain ⟨vx, px, hvx, hx⟩ := L.hodge_decomp x
  obtain ⟨vy, py, hvy, hy⟩ := L.hodge_decomp y
  have hlx : L.leray x = vx := by
    rw [hx, map_add, L.leray_eq_self vx hvx, L.leray_grad_zero px, add_zero]
  have hly : L.leray y = vy := by
    rw [hy, map_add, L.leray_eq_self vy hvy, L.leray_grad_zero py, add_zero]
  rw [hlx, hly, hx, hy]
  simp only [L.g_add_left, L.g_add_right, L.g_symm vx (L.grad py),
    L.hodge_orth vx py hvx, L.hodge_orth vy px hvy, add_zero]

theorem leray_eq_zero_iff_grad (x : V) :
    L.leray x = 0 ↔ ∃ p : W, x = -L.grad p := by
  constructor
  · intro h
    obtain ⟨v, p, hv, hx⟩ := L.hodge_decomp x
    have hv0 : v = 0 := by
      rw [hx, map_add, L.leray_eq_self v hv, L.leray_grad_zero p, add_zero] at h
      exact h
    refine ⟨-p, ?_⟩
    rw [hx, hv0, zero_add, map_neg, neg_neg]
  · rintro ⟨p, rfl⟩
    rw [map_neg, L.leray_grad_zero, neg_zero]

theorem euler_iff_leray_zero (u_dot adv : V) :
    L.leray (u_dot + adv) = 0 ↔ ∃ p : W, u_dot + adv = -L.grad p :=
  L.leray_eq_zero_iff_grad (u_dot + adv)

theorem B_eq_leray_of_adj (u adv : V) (hu : L.div u = 0)
    (h_adj : ∀ w, L.div w = 0 → L.g u (L.bracket u w) = L.g adv w) :
    L.B u u = L.leray adv := by
  have hdiff : L.B u u - L.leray adv = 0 := by
    apply L.g_nondeg
    intro x
    obtain ⟨v, p, hv, hx⟩ := L.hodge_decomp x
    rw [hx, L.g_add_right]
    have hgrad_orth : L.g (L.B u u - L.leray adv) (L.grad p) = 0 := by
      rw [L.g_symm, L.g_sub_right,
          L.hodge_orth (L.B u u) p (L.B_div_free u u),
          L.hodge_orth (L.leray adv) p (L.leray_div_free adv), sub_zero]
    have hdiv_orth : L.g (L.B u u - L.leray adv) v = 0 := by
      rw [L.g_sub_left, L.B_spec u u v hu hu hv, h_adj v hv,
          L.leray_self_adjoint adv v, L.leray_eq_self v hv, sub_self]
    rw [hdiv_orth, hgrad_orth, add_zero]
  exact sub_eq_zero.mp hdiff

theorem euler_arnold_iff_incompressible_euler
    (u u_dot adv : V) (hu : L.div u = 0) (hu_dot : L.div u_dot = 0)
    (h_adj : ∀ w, L.div w = 0 → L.g u (L.bracket u w) = L.g adv w) :
    u_dot + L.B u u = 0 ↔ ∃ p : W, u_dot + adv = -L.grad p ∧ L.div u = 0 := by
  rw [L.B_eq_leray_of_adj u adv hu h_adj, ← L.leray_eq_self u_dot hu_dot, ← map_add,
      L.euler_iff_leray_zero, L.leray_eq_self u_dot hu_dot]
  exact ⟨fun ⟨p, hp⟩ => ⟨p, hp, hu⟩, fun ⟨p, hp, _⟩ => ⟨p, hp⟩⟩

theorem sdiff_energy_deriv_zero
    {u : ℝ → V} {u_dot : V} {t : ℝ}
    (hu : L.div (u t) = 0)
    (h_eom : u_dot + L.B (u t) (u t) = 0)
    (h_chain : HasDerivAt (fun s => (1 / 2 : ℝ) * L.g (u s) (u s)) (L.g (u t) u_dot) t) :
    HasDerivAt (fun s => (1 / 2 : ℝ) * L.g (u s) (u s)) 0 t := by
  refine h_chain.congr_deriv ?_
  have h1 : u_dot = -L.B (u t) (u t) := by
    calc u_dot = (u_dot + L.B (u t) (u t)) - L.B (u t) (u t) := by abel
      _ = -L.B (u t) (u t) := by rw [h_eom, zero_sub]
  rw [h1, L.g_neg_right, L.g_symm, L.B_spec (u t) (u t) (u t) hu hu hu,
      L.bracket_self, L.g_zero_right, neg_zero]

end SDiffLeraySystem

/-- Constructive `SDiffLeraySystem` witness on `ℝ³` with `xy`-projection divergence
    and Leray projection onto the `z`-axis. -/
def planarSDiffLeraySystem : SDiffLeraySystem (Fin 3 → ℝ) (Fin 2 → ℝ) where
  g := dot3
  g_symm u v := by unfold dot3; ring
  g_add_left u₁ u₂ v := by unfold dot3; simp only [Pi.add_apply]; ring
  g_smul_left c u v := by unfold dot3; simp only [Pi.smul_apply, smul_eq_mul]; ring
  g_nonneg u := by
    unfold dot3
    have hsq : u 0 * u 0 + u 1 * u 1 + u 2 * u 2 = (u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 := by ring
    rw [hsq]
    positivity
  g_nondeg x hx := by
    ext i
    fin_cases i
    · have h0 := hx (fun | 0 => 1 | _ => 0); unfold dot3 at h0; simp at h0; exact h0
    · have h1 := hx (fun | 1 => 1 | _ => 0); unfold dot3 at h1; simp at h1; exact h1
    · have h2 := hx (fun | 2 => 1 | _ => 0); unfold dot3 at h2; simp at h2; exact h2
  div :=
    { toFun := fun u => fun | 0 => u 0 | 1 => u 1
      map_add' := by intro u v; ext i; fin_cases i <;> rfl
      map_smul' := by intro c u; ext i; fin_cases i <;> rfl }
  grad :=
    { toFun := fun p => fun | 0 => p 0 | 1 => p 1 | 2 => 0
      map_add' := by intro p q; ext i; fin_cases i <;> simp
      map_smul' := by intro c p; ext i; fin_cases i <;> simp }
  hodge_orth v p hv := by
    have hv0 : v 0 = 0 := congr_fun hv 0
    have hv1 : v 1 = 0 := congr_fun hv 1
    unfold dot3
    simp [hv0, hv1]
  hodge_decomp x := by
    refine ⟨(fun | 0 => 0 | 1 => 0 | 2 => x 2), (fun | 0 => x 0 | 1 => x 1), ?_, ?_⟩
    · ext i; fin_cases i <;> rfl
    · ext i; fin_cases i <;> simp
  leray :=
    { toFun := fun u => fun | 0 => 0 | 1 => 0 | 2 => u 2
      map_add' := by intro u v; ext i; fin_cases i <;> simp
      map_smul' := by intro c u; ext i; fin_cases i <;> simp }
  leray_div_free x := by ext i; fin_cases i <;> rfl
  leray_eq_self v hv := by
    have hv0 : v 0 = 0 := congr_fun hv 0
    have hv1 : v 1 = 0 := congr_fun hv 1
    ext i; fin_cases i <;> simp [hv0, hv1]
  leray_grad_zero p := by ext i; fin_cases i <;> simp
  bracket := cross3
  bracket_antisymm u v := by ext i; fin_cases i <;> simp [cross3] <;> ring
  bracket_div_free u v hu hv := by
    have hu0 : u 0 = 0 := congr_fun hu 0
    have hu1 : u 1 = 0 := congr_fun hu 1
    have hv0 : v 0 = 0 := congr_fun hv 0
    have hv1 : v 1 = 0 := congr_fun hv 1
    ext i; fin_cases i <;> simp [cross3, hu0, hu1, hv0, hv1]
  B _ _ := 0
  B_spec u v w hu hv hw := by
    have hu0 : u 0 = 0 := congr_fun hu 0
    have hu1 : u 1 = 0 := congr_fun hu 1
    have hv0 : v 0 = 0 := congr_fun hv 0
    have hv1 : v 1 = 0 := congr_fun hv 1
    have hw0 : w 0 = 0 := congr_fun hw 0
    have hw1 : w 1 = 0 := congr_fun hw 1
    unfold dot3 cross3
    simp [hu0, hu1, hv0, hv1, hw0, hw1]
  B_div_free _ _ := by ext i; fin_cases i <;> rfl

instance : Inhabited (SDiffLeraySystem (Fin 3 → ℝ) (Fin 2 → ℝ)) :=
  ⟨planarSDiffLeraySystem⟩

end LerayEulerArnold

section CartanKelvinClean

structure CartanKelvinSystem (V Ω0 Ω1 Ω2 Ω3 C1 C2 : Type*)
    [AddCommGroup V] [AddCommGroup Ω0] [AddCommGroup Ω1]
    [AddCommGroup Ω2] [AddCommGroup Ω3] where
  d0 : Ω0 →+ Ω1
  d1 : Ω1 →+ Ω2
  d2 : Ω2 →+ Ω3
  d1_d0 : ∀ f, d1 (d0 f) = 0
  d2_d1 : ∀ α, d2 (d1 α) = 0
  iota2 : V → Ω2 →+ Ω1
  iota3 : V → Ω3 →+ Ω2
  lie2 : V → Ω2 →+ Ω2
  cartan_magic_2 : ∀ u ω, lie2 u ω = d1 (iota2 u ω) + iota3 u (d2 ω)
  circ : C1 → Ω1 →+ ℝ
  flux : C2 → Ω2 →+ ℝ
  bdry : C2 → C1
  stokes : ∀ surf α, flux surf (d1 α) = circ (bdry surf) α

theorem exact_vorticity_lie_formula
    {V Ω0 Ω1 Ω2 Ω3 C1 C2 : Type*}
    [AddCommGroup V] [AddCommGroup Ω0] [AddCommGroup Ω1]
    [AddCommGroup Ω2] [AddCommGroup Ω3]
    (K : CartanKelvinSystem V Ω0 Ω1 Ω2 Ω3 C1 C2)
    (u : V) (uFlat : Ω1) :
    K.lie2 u (K.d1 uFlat) = K.d1 (K.iota2 u (K.d1 uFlat)) := by
  rw [K.cartan_magic_2, K.d2_d1, map_zero, add_zero]

theorem kelvin_helmholtz_flux_conservation
    {V Ω0 Ω1 Ω2 Ω3 C1 C2 : Type*}
    [AddCommGroup V] [AddCommGroup Ω0] [AddCommGroup Ω1]
    [AddCommGroup Ω2] [AddCommGroup Ω3]
    (K : CartanKelvinSystem V Ω0 Ω1 Ω2 Ω3 C1 C2)
    (u : V) (uFlat : Ω1) (ω_dot : Ω2) (surf : C2)
    (h_vort_eq : ω_dot + K.lie2 u (K.d1 uFlat) = 0) :
    K.flux surf ω_dot + K.circ (K.bdry surf) (K.iota2 u (K.d1 uFlat)) = 0 := by
  rw [← K.stokes, ← exact_vorticity_lie_formula K u uFlat, ← map_add, h_vort_eq, map_zero]

theorem kelvin_circulation_pressure_invariant
    {V Ω0 Ω1 Ω2 Ω3 C1 C2 : Type*}
    [AddCommGroup V] [AddCommGroup Ω0] [AddCommGroup Ω1]
    [AddCommGroup Ω2] [AddCommGroup Ω3]
    (K : CartanKelvinSystem V Ω0 Ω1 Ω2 Ω3 C1 C2)
    (u : V) (uFlat uFlat_dot : Ω1) (p : Ω0) (surf : C2)
    (h_euler : uFlat_dot + K.iota2 u (K.d1 uFlat) = -K.d0 p) :
    K.circ (K.bdry surf) (uFlat_dot + K.iota2 u (K.d1 uFlat)) = 0 := by
  rw [h_euler, ← K.stokes, map_neg, K.d1_d0, neg_zero, map_zero]

def trivialCartanKelvinSystem : CartanKelvinSystem ℝ ℝ ℝ ℝ ℝ Unit Unit where
  d0 := 0
  d1 := 0
  d2 := 0
  d1_d0 _ := rfl
  d2_d1 _ := rfl
  iota2 _ := 0
  iota3 _ := 0
  lie2 _ := 0
  cartan_magic_2 _ _ := by simp
  circ _ := 0
  flux _ := 0
  bdry _ := ()
  stokes _ _ := by simp

instance : Inhabited (CartanKelvinSystem ℝ ℝ ℝ ℝ ℝ Unit Unit) :=
  ⟨trivialCartanKelvinSystem⟩

end CartanKelvinClean

section JacobiGeodesicDeviation

theorem jacobi_deviation_exp_solution (lam c₁ c₂ t : ℝ) :
    let j : ℝ → ℝ := fun s => c₁ * Real.exp (lam * s) + c₂ * Real.exp (-lam * s)
    let j' : ℝ → ℝ := fun s => c₁ * lam * Real.exp (lam * s) - c₂ * lam * Real.exp (-lam * s)
    let K : ℝ := -(lam ^ 2)
    HasDerivAt j (j' t) t ∧
    HasDerivAt j' (lam ^ 2 * j t) t ∧
    (lam ^ 2 * j t) + K * j t = 0 := by
  intro j j' K
  have h1p : ∀ s, HasDerivAt (fun x => Real.exp (lam * x)) (lam * Real.exp (lam * s)) s := by
    intro s
    refine ((Real.hasDerivAt_exp (lam * s)).comp s ((hasDerivAt_id s).const_mul lam)).congr_deriv ?_
    ring
  have h1m : ∀ s, HasDerivAt (fun x => Real.exp (-lam * x)) (-lam * Real.exp (-lam * s)) s := by
    intro s
    refine ((Real.hasDerivAt_exp (-lam * s)).comp s ((hasDerivAt_id s).const_mul (-lam))).congr_deriv ?_
    ring
  have hd1 : HasDerivAt j (j' t) t := by
    refine (((h1p t).const_mul c₁).add ((h1m t).const_mul c₂)).congr_deriv ?_
    dsimp [j']
    ring
  have hd2 : HasDerivAt j' (lam ^ 2 * j t) t := by
    refine (((h1p t).const_mul (c₁ * lam)).sub ((h1m t).const_mul (c₂ * lam))).congr_deriv ?_
    dsimp [j]
    ring
  refine ⟨hd1, hd2, ?_⟩
  dsimp [K]
  ring

end JacobiGeodesicDeviation

section MerminHoSpinorVorticity

def blochVec (θ φ : ℝ) : Fin 3 → ℝ
  | 0 => Real.sin θ * Real.cos φ
  | 1 => Real.sin θ * Real.sin φ
  | 2 => Real.cos θ

def blochDeriv (θ φ dθ dφ : ℝ) : Fin 3 → ℝ
  | 0 => Real.cos θ * Real.cos φ * dθ - Real.sin θ * Real.sin φ * dφ
  | 1 => Real.cos θ * Real.sin φ * dθ + Real.sin θ * Real.cos φ * dφ
  | 2 => -Real.sin θ * dθ

def berryConn (θ dφ : ℝ) : ℝ :=
  Real.sin (θ / 2) ^ 2 * dφ

theorem blochVec_unit (θ φ : ℝ) : dot3 (blochVec θ φ) (blochVec θ φ) = 1 := by
  unfold dot3 blochVec
  have hφ : Real.sin φ ^ 2 + Real.cos φ ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
  have hθ : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  calc Real.sin θ * Real.cos φ * (Real.sin θ * Real.cos φ) +
       Real.sin θ * Real.sin φ * (Real.sin θ * Real.sin φ) +
       Real.cos θ * Real.cos θ
      = Real.sin θ ^ 2 * (Real.sin φ ^ 2 + Real.cos φ ^ 2) + Real.cos θ ^ 2 := by ring
    _ = 1 := by rw [hφ, mul_one, hθ]

theorem blochVec_spinor_match (θ φ : ℝ) :
    let c := Real.cos (θ / 2)
    let s := Real.sin (θ / 2)
    c ^ 2 + s ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) = 1 ∧
    2 * c * (s * Real.cos φ) = blochVec θ φ 0 ∧
    2 * c * (s * Real.sin φ) = blochVec θ φ 1 ∧
    c ^ 2 - s ^ 2 = blochVec θ φ 2 := by
  intro c s
  have hcs : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq (θ / 2)
  have hφ : Real.sin φ ^ 2 + Real.cos φ ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
  have hsin2 : 2 * s * c = Real.sin θ := by
    have h := Real.sin_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h
    linarith
  have hcos2 : c ^ 2 - s ^ 2 = Real.cos θ := by
    have h := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h
    linarith
  refine ⟨?_, ?_, ?_, hcos2⟩
  · rw [add_comm (Real.cos φ ^ 2), hφ, mul_one]; linarith
  · unfold blochVec; simp only
    calc 2 * c * (s * Real.cos φ) = (2 * s * c) * Real.cos φ := by ring
      _ = Real.sin θ * Real.cos φ := by rw [hsin2]
  · unfold blochVec; simp only
    calc 2 * c * (s * Real.sin φ) = (2 * s * c) * Real.sin φ := by ring
      _ = Real.sin θ * Real.sin φ := by rw [hsin2]

theorem berryConn_eq_half_one_sub_cos (θ dφ : ℝ) :
    berryConn θ dφ = (1 / 2 : ℝ) * (1 - Real.cos θ) * dφ := by
  unfold berryConn
  have hcs : Real.sin (θ / 2) ^ 2 + Real.cos (θ / 2) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq (θ / 2)
  have hcos2 : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
    have h := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h
    exact h
  have hs : Real.sin (θ / 2) ^ 2 = (1 / 2 : ℝ) * (1 - Real.cos θ) := by linarith
  rw [hs]

theorem mermin_ho_identity (θ φ dθx dφx dθy dφy : ℝ) :
    let Ω_xy := (1 / 2 : ℝ) * Real.sin θ * (dθx * dφy - dθy * dφx)
    Ω_xy = (1 / 2 : ℝ) *
      dot3 (blochVec θ φ) (cross3 (blochDeriv θ φ dθx dφx) (blochDeriv θ φ dθy dφy)) := by
  intro Ω_xy
  dsimp [Ω_xy]
  unfold dot3 cross3 blochVec blochDeriv
  have hφ : Real.sin φ ^ 2 + Real.cos φ ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
  have hθ : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have hexp :
      Real.sin θ * Real.cos φ *
          ((Real.cos θ * Real.sin φ * dθx + Real.sin θ * Real.cos φ * dφx) * (-Real.sin θ * dθy) -
           (-Real.sin θ * dθx) * (Real.cos θ * Real.sin φ * dθy + Real.sin θ * Real.cos φ * dφy)) +
      Real.sin θ * Real.sin φ *
          ((-Real.sin θ * dθx) * (Real.cos θ * Real.cos φ * dθy - Real.sin θ * Real.sin φ * dφy) -
           (Real.cos θ * Real.cos φ * dθx - Real.sin θ * Real.sin φ * dφx) * (-Real.sin θ * dθy)) +
      Real.cos θ *
          ((Real.cos θ * Real.cos φ * dθx - Real.sin θ * Real.sin φ * dφx) *
           (Real.cos θ * Real.sin φ * dθy + Real.sin θ * Real.cos φ * dφy) -
           (Real.cos θ * Real.sin φ * dθx + Real.sin θ * Real.cos φ * dφx) *
           (Real.cos θ * Real.cos φ * dθy - Real.sin θ * Real.sin φ * dφy)) =
      Real.sin θ * (Real.sin φ ^ 2 + Real.cos φ ^ 2) * (Real.sin θ ^ 2 + Real.cos θ ^ 2) *
        (dθx * dφy - dθy * dφx) := by ring
  rw [hexp, hφ, hθ]
  ring

theorem mermin_ho_scaled (ħ m θ φ dθx dφx dθy dφy : ℝ) :
    (ħ / m) * ((1 / 2 : ℝ) * Real.sin θ * (dθx * dφy - dθy * dφx)) =
      (ħ / (2 * m)) *
        dot3 (blochVec θ φ) (cross3 (blochDeriv θ φ dθx dφx) (blochDeriv θ φ dθy dφy)) := by
  have h := mermin_ho_identity θ φ dθx dφx dθy dφy
  dsimp only at h
  calc (ħ / m) * ((1 / 2 : ℝ) * Real.sin θ * (dθx * dφy - dθy * dφx))
      = (ħ / m) * ((1 / 2 : ℝ) *
          dot3 (blochVec θ φ) (cross3 (blochDeriv θ φ dθx dφx) (blochDeriv θ φ dθy dφy))) := by
          rw [h]
    _ = (ħ / (2 * m)) *
          dot3 (blochVec θ φ) (cross3 (blochDeriv θ φ dθx dφx) (blochDeriv θ φ dθy dφy)) := by
          ring

end MerminHoSpinorVorticity

section MetriplecticSDiff

structure MetriplecticBracket (Obs : Type*) where
  poisson : Obs → Obs → ℝ
  metric : Obs → Obs → ℝ
  poisson_antisymm : ∀ F G, poisson F G = -poisson G F
  metric_symm : ∀ F G, metric F G = metric G F
  metric_psd : ∀ F, 0 ≤ metric F F
  H : Obs
  S : Obs
  degen_poisson : poisson S H = 0
  degen_metric : metric H S = 0

namespace MetriplecticBracket

variable {Obs : Type*} (M : MetriplecticBracket Obs)

lemma poisson_self (F : Obs) : M.poisson F F = 0 := by
  have h := M.poisson_antisymm F F
  linarith

def entropyProductionFlow (F : Obs) : ℝ :=
  M.poisson F M.H + M.metric F M.S

def energyCoolingFlow (F : Obs) : ℝ :=
  M.poisson F M.H - M.metric F M.H

theorem entropyProductionFlow_laws :
    M.entropyProductionFlow M.H = 0 ∧ 0 ≤ M.entropyProductionFlow M.S := by
  unfold entropyProductionFlow
  rw [M.poisson_self M.H, M.degen_metric, M.degen_poisson, add_zero, zero_add]
  exact ⟨rfl, M.metric_psd M.S⟩

theorem energyCoolingFlow_laws :
    M.energyCoolingFlow M.H ≤ 0 ∧ M.energyCoolingFlow M.S = 0 := by
  unfold energyCoolingFlow
  have hms : M.metric M.S M.H = 0 := by rw [M.metric_symm, M.degen_metric]
  rw [M.poisson_self M.H, M.degen_poisson, hms, zero_sub, sub_zero]
  exact ⟨neg_nonpos.mpr (M.metric_psd M.H), rfl⟩

end MetriplecticBracket

def trivialMetriplecticBracket : MetriplecticBracket ℝ where
  poisson _ _ := 0
  metric x y := x * y
  poisson_antisymm _ _ := by ring
  metric_symm x y := mul_comm x y
  metric_psd x := mul_self_nonneg x
  H := 0
  S := 1
  degen_poisson := rfl
  degen_metric := zero_mul 1

instance : Inhabited (MetriplecticBracket ℝ) := ⟨trivialMetriplecticBracket⟩

end MetriplecticSDiff

end InfoGeometry.Analysis.ArnoldSDiffDifferentialGeometry
