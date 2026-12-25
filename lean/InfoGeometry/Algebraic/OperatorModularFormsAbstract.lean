/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Star.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic
import InfoGeometry.Algebraic.OperatorModularForms

set_option autoImplicit false

/-!
# Abstract Algebraic Operator Modular Forms (`Sp₂(A)`, `E₂ₖ(D)`, Narain Theta, & Rankin–Cohen)

Purely algebraic / ring-theoretic formalization of the five operator modular forms pillars
over noncommutative rings `[Ring A]` and star rings `[Ring A] [StarRing A]` without norm
or `C*`-algebra assumptions (beyond `OperatorModularForms` for `Sp2` and `opIm`):

1. **Topic 1 — Operator Siegel Upper Half-Space `ℍ(𝒜)` (`OperatorSiegelCone`):**
   Ordered-star-ring positive cone `StarPositiveCone A` closed under `1` and star congruence
   `v ↦ star v * x * v`. Defines both a purely `[Ring A] [StarRing A]` cone
   `OperatorSiegelConeAlg` (with central skew-unit `halfInvI`) and the `[Algebra ℂ A]`
   cone `OperatorSiegelCone C := {Z | C.mem (opIm Z)}`, proving `Sp2 A` invariance by
   pure algebraic congruence (`operatorSiegelCone_sp2_invariant`) without any norm topology.
2. **Topic 2 — Automorphy Potential Cocycle `Ψ(Im(γ·Z))`:**
   Log-volume homomorphism `LogVolHom A` (`Aˣ →+ (ℝ, +)` with `LogVol (star u) = LogVol u`),
   proving `Ψ(Im(γ·Z)) = Ψ(Im Z) + 2 * LogVol(j(γ, Z))` and the additive 1-cocycle law.
3. **Topic 3 — Abstract Operator Eisenstein Series `E₂ₖ(D)` (`OpEisenstein`):**
   Central weight-`2k` modular law `E₂ₖ(γ·D) = (c D + d)^(2k) * E₂ₖ(D)`, noncommutative
   bimodule covariance `(c D + d)^k * E₂ₖ(D) * (c D + d)^k` (and star-bimodule composition),
   and the `k = 1` quasi-modular anomaly + exact algebraic 1-cocycle identity
   `c₁₂ * j₂ = j₁ * j₂ * c₂ + c₁` (in the central-entry `SL₂` slice).
4. **Topic 4 — Abstract Narain–Siegel Theta (`AbstractNarainTheta`):**
   Lattice pair `(L, Q)` (`LatticePair L`) with orthogonal group `OrthogonalLatticeGroup Λ`
   (`O(L, Q)`), proving `O(L, Q)` invariance via `Equiv.tsum_eq`, even-lattice shift
   invariance `Z ↦ Z + S` for `∀ v, Even (Q v v)`, and algebraic `S`-inversion covariance
   (both on self-dual Poisson pairs and finite Weil `ZMod` discriminant quotients).
5. **Topic 5 — Weight-Graded Rankin–Cohen & Connes–Moscovici Star Product:**
   Weight-graded jet carrier `ℤ × (ℕ → A)` with central scalar weights `[CommRing R]`
   `[Algebra ℚ R] [Algebra R A]`, Zagier's binomial-normalized `rcBracket`, `rc_1` modular
   anomaly cancellation, Connes–Moscovici `ℋ₁` `aff(1)` relation `[Y, X] = X` + Hopf
   antipode identities on `(Y, X, δ₁)` (distinct from the `sl₂` triple
   `[H, X] = 2X`, `[H, Y] = -2Y`, `[X, Y] = H`), and the truncated associative star product
   `f ⋆_ℏ g = ∑_{n≤2} ℏ^n rc_n(f, g)` (no `1/n!`), matching `rc1_assoc_order1` and
   `rc2_assoc_order2` over noncommutative `A`.

## Epistemic Quarantine (Bucket 1/2 vs. Bucket 3)
* **Bucket 1/2 (kernel-checked scope):** All theorems below are exact algebraic/ring-theoretic
  identities over `[Ring A]` / `[StarRing A]`.
* **Bucket 3 quarantine:**
  - Ozaki-II CRT modular matrix decomposition is strictly a finite-arithmetic numerical
    representation and is NOT a Narain lattice or Cantor fractal; we keep CRT completely
    separate from Narain lattice-pair structures here.
  - Infinite-dimensional Fredholm determinants (`I + L¹`) and analytic convergence of matrix
    series lie outside the raw `[Ring A]` layer (analytic matrix convergence is proved in
    `InfoGeometry.Modular.OperatorModularFormsMatrix`).
-/

noncomputable section

namespace InfoGeometry.Algebraic.OperatorModularFormsAbstract

open scoped BigOperators
open InfoGeometry.Algebraic.OperatorModularForms

/-! ## 1. Ordered-Star-Ring `OperatorSiegelCone` (`ℍ(𝒜)`) without Norm Assumptions -/

section OperatorSiegelCone

/-- Abstract positive cone in a `[Ring A] [StarRing A]` without any norm or metric topology:
contains `1`, closed under addition, and closed under two-sided star congruence `x ↦ v* x v`. -/
structure StarPositiveCone (A : Type*) [Ring A] [StarRing A] where
  mem : A → Prop
  one_mem : mem 1
  add_mem : ∀ {x y : A}, mem x → mem y → mem (x + y)
  congr_mem : ∀ {x : A} (v : A), mem x → mem (star v * x * v)

/-- Purely `[Ring A] [StarRing A]` algebraic imaginary part parameterized by a central
element `halfInvI` (modeling `(2i)⁻¹`). -/
def opImAlg {A : Type*} [Ring A] [StarRing A] (halfInvI Z : A) : A :=
  halfInvI * (Z - star Z)

/-- Purely `[Ring A] [StarRing A]` operator Siegel cone `ℍ_alg(A, C, halfInvI)`. -/
def OperatorSiegelConeAlg {A : Type*} [Ring A] [StarRing A]
    (C : StarPositiveCone A) (halfInvI : A) : Set A :=
  {Z : A | C.mem (opImAlg halfInvI Z)}

/-- In any `[Ring A] [StarRing A]`, `opImAlg` transforms by exact algebraic star congruence
under `Sp2 A` whenever `halfInvI` is central. -/
theorem opImAlg_mobius_eq {A : Type*} [Ring A] [StarRing A]
    (halfInvI : A) (hCent : ∀ x : A, halfInvI * x = x * halfInvI)
    (g : Sp2 A) (Z : A) (u : Aˣ) (hu : Sp2.j g Z = u) :
    opImAlg halfInvI (Sp2.mobius g Z u) =
      star (↑u⁻¹ : A) * opImAlg halfInvI Z * (↑u⁻¹ : A) := by
  have hDiff :
      Sp2.mobius g Z u - star (Sp2.mobius g Z u) =
        star (↑u⁻¹ : A) * (Z - star Z) * (↑u⁻¹ : A) :=
    Sp2.polarized_diff_mobius_eq g Z Z u u hu hu
  unfold opImAlg
  rw [hDiff]
  calc halfInvI * (star (↑u⁻¹ : A) * (Z - star Z) * (↑u⁻¹ : A))
      = (halfInvI * star (↑u⁻¹ : A)) * (Z - star Z) * (↑u⁻¹ : A) := by noncomm_ring
    _ = (star (↑u⁻¹ : A) * halfInvI) * (Z - star Z) * (↑u⁻¹ : A) := by
        rw [hCent (star (↑u⁻¹ : A))]
    _ = star (↑u⁻¹ : A) * (halfInvI * (Z - star Z)) * (↑u⁻¹ : A) := by noncomm_ring

/-- Purely algebraic `Sp2 A` invariance of `OperatorSiegelConeAlg` over `[Ring A] [StarRing A]`
without any norm or `C*` assumptions. -/
theorem operatorSiegelConeAlg_sp2_invariant {A : Type*} [Ring A] [StarRing A]
    (C : StarPositiveCone A) (halfInvI : A) (hCent : ∀ x : A, halfInvI * x = x * halfInvI)
    {g : Sp2 A} {Z : A} {u : Aˣ} (hu : Sp2.j g Z = u)
    (hZ : Z ∈ OperatorSiegelConeAlg C halfInvI) :
    Sp2.mobius g Z u ∈ OperatorSiegelConeAlg C halfInvI := by
  change C.mem (opImAlg halfInvI (Sp2.mobius g Z u))
  rw [opImAlg_mobius_eq halfInvI hCent g Z u hu]
  exact C.congr_mem (↑u⁻¹ : A) hZ

/-- Over `[Ring A] [StarRing A] [Algebra ℂ A]`, the operator Siegel cone
`OperatorSiegelCone C := {Z | C.mem (opIm Z)}`. -/
def OperatorSiegelCone {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    (C : StarPositiveCone A) : Set A :=
  {Z : A | C.mem (opIm Z)}

/-- Algebraic `Sp2 A` invariance of `OperatorSiegelCone C` by star congruence `im_mobius_eq`,
requiring no norm or `C*` assumptions. -/
theorem operatorSiegelCone_sp2_invariant {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    (C : StarPositiveCone A) {g : Sp2 A} {Z : A} {u : Aˣ} (hu : Sp2.j g Z = u)
    (hZ : Z ∈ OperatorSiegelCone C) :
    Sp2.mobius g Z u ∈ OperatorSiegelCone C := by
  change C.mem (opIm (Sp2.mobius g Z u))
  rw [im_mobius_eq g Z u hu]
  exact C.congr_mem (↑u⁻¹ : A) hZ

/-- Canonical algebraic positive cone `∑_{k} a_k^* a_k` (finite sums of star squares)
exists in EVERY `[Ring A] [StarRing A]`. -/
def sumStarSquaresCone (A : Type*) [Ring A] [StarRing A] : StarPositiveCone A where
  mem x := ∃ (m : ℕ) (f : Fin m → A), x = ∑ i : Fin m, star (f i) * f i
  one_mem := ⟨1, fun _ => 1, by simp⟩
  add_mem := by
    rintro x y ⟨m, f, rfl⟩ ⟨k, g, rfl⟩
    refine ⟨m + k, Fin.append f g, ?_⟩
    rw [Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_; simp [Fin.append_left]
    · refine Finset.sum_congr rfl fun i _ => ?_; simp [Fin.append_right]
  congr_mem := by
    rintro x v ⟨m, f, rfl⟩
    refine ⟨m, fun i => f i * v, ?_⟩
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [star_mul]
    noncomm_ring

end OperatorSiegelCone

/-! ## 2. Log-Volume Homomorphism `LogVol : Aˣ →+ (ℝ, +)` & `Ψ(Im(γ·Z))` 1-Cocycle -/

section LogVolCocycle

/-- Star-involution on units `Aˣ` of a `[Ring A] [StarRing A]`. -/
def starUnit {A : Type*} [Ring A] [StarRing A] (u : Aˣ) : Aˣ where
  val := star (u : A)
  inv := star (↑u⁻¹ : A)
  val_inv := by rw [← star_mul, Units.inv_mul, star_one]
  inv_val := by rw [← star_mul, Units.mul_inv, star_one]

@[simp]
theorem starUnit_val {A : Type*} [Ring A] [StarRing A] (u : Aˣ) :
    ((starUnit u : Aˣ) : A) = star (u : A) := rfl

/-- Additive log-volume homomorphism `LogVol : Aˣ →+ (ℝ, +)` invariant under `star`. -/
structure LogVolHom (A : Type*) [Ring A] [StarRing A] where
  toFun : Aˣ → ℝ
  map_one' : toFun 1 = 0
  map_mul' : ∀ u v : Aˣ, toFun (u * v) = toFun u + toFun v
  map_star' : ∀ u : Aˣ, toFun (starUnit u) = toFun u

instance {A : Type*} [Ring A] [StarRing A] : CoeFun (LogVolHom A) (fun _ => Aˣ → ℝ) :=
  ⟨LogVolHom.toFun⟩

namespace LogVolHom

variable {A : Type*} [Ring A] [StarRing A]

@[simp]
theorem map_one (L : LogVolHom A) : L 1 = 0 := L.map_one'

@[simp]
theorem map_mul (L : LogVolHom A) (u v : Aˣ) : L (u * v) = L u + L v := L.map_mul' u v

@[simp]
theorem map_star (L : LogVolHom A) (u : Aˣ) : L (starUnit u) = L u := L.map_star' u

@[simp]
theorem map_inv (L : LogVolHom A) (u : Aˣ) : L u⁻¹ = -L u := by
  have h := L.map_mul u u⁻¹
  rw [mul_inv_cancel, L.map_one] at h
  linarith

/-- Package `LogVolHom A` as a genuine additive monoid homomorphism `Additive Aˣ →+ ℝ`. -/
def toAddMonoidHom (L : LogVolHom A) : Additive Aˣ →+ ℝ where
  toFun u := L (Additive.toMul u)
  map_zero' := L.map_one
  map_add' u v := L.map_mul (Additive.toMul u) (Additive.toMul v)

end LogVolHom

/-- On invertible elements `B : Aˣ`, the canonical unit potential `Ψ_unit L B := -L B`
automatically satisfies the congruence scaling law `Ψ_unit L (v* B v) = Ψ_unit L B - 2 L v`. -/
theorem unitLogVol_congr {A : Type*} [Ring A] [StarRing A]
    (L : LogVolHom A) (B v : Aˣ) :
    (-L (starUnit v * B * v)) = (-L B) - 2 * L v := by
  rw [L.map_mul, L.map_mul, L.map_star]
  ring

/-- Abstract potential `Ψ : A → ℝ` compatible with `LogVolHom A` via star congruence:
`Ψ(star v * B * v) = Ψ(B) - 2 * L(v)`. -/
def IsCongruenceLogPotential {A : Type*} [Ring A] [StarRing A]
    (L : LogVolHom A) (Ψ : A → ℝ) : Prop :=
  ∀ (B : A) (v : Aˣ), Ψ (star (v : A) * B * (v : A)) = Ψ B - 2 * L v

/-- Exact potential transformation law for `opIm`:
`Ψ(Im(γ·Z)) = Ψ(Im Z) + 2 LogVol(j(γ, Z))`. -/
theorem psi_opIm_mobius {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    (L : LogVolHom A) (Ψ : A → ℝ) (hΨ : IsCongruenceLogPotential L Ψ)
    (g : Sp2 A) (Z : A) (u : Aˣ) (hu : Sp2.j g Z = u) :
    Ψ (opIm (Sp2.mobius g Z u)) = Ψ (opIm Z) + 2 * L u := by
  rw [im_mobius_eq g Z u hu, hΨ (opIm Z) u⁻¹, L.map_inv]
  ring

/-- Abstract 1-cocycle `c(g, Z) := 2 * L(u)` associated with `j(g, Z) = u`. -/
theorem logVol_automorphy_cocycle {A : Type*} [Ring A] [StarRing A]
    (L : LogVolHom A) (g₁ g₂ : Sp2 A) (Z : A) (u₂ u₁ u₁₂ : Aˣ)
    (hu₂ : Sp2.j g₂ Z = u₂)
    (hu₁ : Sp2.j g₁ (Sp2.mobius g₂ Z u₂) = u₁)
    (hu₁₂ : Sp2.j (g₁ * g₂) Z = u₁₂) :
    2 * L u₁₂ = 2 * L u₁ + 2 * L u₂ := by
  have hmul : (u₁₂ : A) = ((u₁ * u₂ : Aˣ) : A) := by
    rw [← hu₁₂]
    exact Sp2.automorphyCocycle_mul g₁ g₂ Z u₂ u₁ hu₂ hu₁
  have hunit : u₁₂ = u₁ * u₂ := Units.ext hmul
  rw [hunit, L.map_mul]
  ring

/-- Exact 1-cocycle law for the potential shift `Ψ(Im(γ·Z)) - Ψ(Im Z)` under `Sp2 A`. -/
theorem psi_opIm_cocycle {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    (L : LogVolHom A) (Ψ : A → ℝ) (hΨ : IsCongruenceLogPotential L Ψ)
    (g₁ g₂ : Sp2 A) (Z : A) (u₂ u₁ : Aˣ)
    (hu₂ : Sp2.j g₂ Z = u₂)
    (hu₁ : Sp2.j g₁ (Sp2.mobius g₂ Z u₂) = u₁) :
    Ψ (opIm (Sp2.mobius (g₁ * g₂) Z (u₁ * u₂))) - Ψ (opIm Z) =
      (Ψ (opIm (Sp2.mobius g₁ (Sp2.mobius g₂ Z u₂) u₁)) -
        Ψ (opIm (Sp2.mobius g₂ Z u₂))) +
      (Ψ (opIm (Sp2.mobius g₂ Z u₂)) - Ψ (opIm Z)) := by
  have hu₁₂ : Sp2.j (g₁ * g₂) Z = u₁ * u₂ :=
    Sp2.automorphyCocycle_mul g₁ g₂ Z u₂ u₁ hu₂ hu₁
  rw [psi_opIm_mobius L Ψ hΨ (g₁ * g₂) Z (u₁ * u₂) hu₁₂]
  rw [psi_opIm_mobius L Ψ hΨ g₁ (Sp2.mobius g₂ Z u₂) u₁ hu₁]
  rw [psi_opIm_mobius L Ψ hΨ g₂ Z u₂ hu₂]
  rw [L.map_mul]
  ring

end LogVolCocycle

/-! ## 3. Abstract Operator Eisenstein `OpEisenstein` over `[Ring A]` -/

section OpEisenstein

/-- Simple algebraic `SL₂`-like 2×2 transformation record over `[Ring A]` with commuting
scalar/central entries `(a, b, c, d)` satisfying `a d - b c = 1`. -/
structure CentralSL2 (A : Type*) [Ring A] where
  a : A
  b : A
  c : A
  d : A
  ha_cent : ∀ x : A, a * x = x * a
  hb_cent : ∀ x : A, b * x = x * b
  hc_cent : ∀ x : A, c * x = x * c
  hd_cent : ∀ x : A, d * x = x * d
  det_one : a * d - b * c = 1

namespace CentralSL2

variable {A : Type*} [Ring A]

def mul (g₁ g₂ : CentralSL2 A) : CentralSL2 A where
  a := g₁.a * g₂.a + g₁.b * g₂.c
  b := g₁.a * g₂.b + g₁.b * g₂.d
  c := g₁.c * g₂.a + g₁.d * g₂.c
  d := g₁.c * g₂.b + g₁.d * g₂.d
  ha_cent x := by
    simp only [add_mul, mul_add]
    rw [mul_assoc g₁.a, g₂.ha_cent, ← mul_assoc g₁.a, g₁.ha_cent, mul_assoc]
    rw [mul_assoc g₁.b, g₂.hc_cent, ← mul_assoc g₁.b, g₁.hb_cent, mul_assoc]
  hb_cent x := by
    simp only [add_mul, mul_add]
    rw [mul_assoc g₁.a, g₂.hb_cent, ← mul_assoc g₁.a, g₁.ha_cent, mul_assoc]
    rw [mul_assoc g₁.b, g₂.hd_cent, ← mul_assoc g₁.b, g₁.hb_cent, mul_assoc]
  hc_cent x := by
    simp only [add_mul, mul_add]
    rw [mul_assoc g₁.c, g₂.ha_cent, ← mul_assoc g₁.c, g₁.hc_cent, mul_assoc]
    rw [mul_assoc g₁.d, g₂.hc_cent, ← mul_assoc g₁.d, g₁.hd_cent, mul_assoc]
  hd_cent x := by
    simp only [add_mul, mul_add]
    rw [mul_assoc g₁.c, g₂.hb_cent, ← mul_assoc g₁.c, g₁.hc_cent, mul_assoc]
    rw [mul_assoc g₁.d, g₂.hd_cent, ← mul_assoc g₁.d, g₁.hd_cent, mul_assoc]
  det_one := by
    have h1 : g₂.a * g₁.c * g₂.b = g₁.c * (g₂.a * g₂.b) := by
      rw [← g₁.hc_cent g₂.a, mul_assoc]
    have h2 : g₂.c * g₁.c * g₂.b = g₁.c * (g₂.c * g₂.b) := by
      rw [← g₁.hc_cent g₂.c, mul_assoc]
    have h3 : g₂.a * g₁.d * g₂.d = g₁.d * (g₂.a * g₂.d) := by
      rw [← g₁.hd_cent g₂.a, mul_assoc]
    have h4 : g₂.c * g₁.d * g₂.d = g₁.d * (g₂.c * g₂.d) := by
      rw [← g₁.hd_cent g₂.c, mul_assoc]
    have h5 : g₂.b * g₁.c * g₂.a = g₁.c * (g₂.b * g₂.a) := by
      rw [← g₁.hc_cent g₂.b, mul_assoc]
    have h6 : g₂.d * g₁.c * g₂.a = g₁.c * (g₂.d * g₂.a) := by
      rw [← g₁.hc_cent g₂.d, mul_assoc]
    have h7 : g₂.b * g₁.d * g₂.c = g₁.d * (g₂.b * g₂.c) := by
      rw [← g₁.hd_cent g₂.b, mul_assoc]
    have h8 : g₂.d * g₁.d * g₂.c = g₁.d * (g₂.d * g₂.c) := by
      rw [← g₁.hd_cent g₂.d, mul_assoc]
    have hab : g₂.a * g₂.b = g₂.b * g₂.a := g₂.ha_cent g₂.b
    have hcd : g₂.c * g₂.d = g₂.d * g₂.c := g₂.hc_cent g₂.d
    have hbc : g₂.c * g₂.b = g₂.b * g₂.c := g₂.hc_cent g₂.b
    have had : g₂.d * g₂.a = g₂.a * g₂.d := (g₂.ha_cent g₂.d).symm
    have h1c : g₁.b * g₁.c = g₁.c * g₁.b := g₁.hb_cent g₁.c
    calc (g₁.a * g₂.a + g₁.b * g₂.c) * (g₁.c * g₂.b + g₁.d * g₂.d) -
          (g₁.a * g₂.b + g₁.b * g₂.d) * (g₁.c * g₂.a + g₁.d * g₂.c)
        = g₁.a * (g₂.a * g₁.c * g₂.b) + g₁.b * (g₂.c * g₁.c * g₂.b) +
            g₁.a * (g₂.a * g₁.d * g₂.d) + g₁.b * (g₂.c * g₁.d * g₂.d) -
          (g₁.a * (g₂.b * g₁.c * g₂.a) + g₁.b * (g₂.d * g₁.c * g₂.a) +
            g₁.a * (g₂.b * g₁.d * g₂.c) + g₁.b * (g₂.d * g₁.d * g₂.c)) := by noncomm_ring
      _ = g₁.a * g₁.c * (g₂.a * g₂.b - g₂.b * g₂.a) +
            g₁.b * g₁.d * (g₂.c * g₂.d - g₂.d * g₂.c) +
            g₁.a * g₁.d * (g₂.a * g₂.d - g₂.b * g₂.c) -
            g₁.b * g₁.c * (g₂.d * g₂.a - g₂.c * g₂.b) := by
          rw [h1, h2, h3, h4, h5, h6, h7, h8]; noncomm_ring
      _ = (g₁.a * g₁.d - g₁.b * g₁.c) * (g₂.a * g₂.d - g₂.b * g₂.c) := by
          rw [hab, hcd, had, hbc, sub_self, mul_zero, sub_self, mul_zero, zero_add, zero_add]
          noncomm_ring
      _ = 1 := by rw [g₁.det_one, g₂.det_one, mul_one]

def j (g : CentralSL2 A) (D : A) : A := g.c * D + g.d

def mobius (g : CentralSL2 A) (D : A) (u : Aˣ) : A := (g.a * D + g.b) * (↑u⁻¹ : A)

theorem j_comm_D (g : CentralSL2 A) (D : A) : j g D * D = D * j g D := by
  unfold j
  calc (g.c * D + g.d) * D = (g.c * D) * D + g.d * D := by noncomm_ring
    _ = (D * g.c) * D + D * g.d := by rw [g.hc_cent D, g.hd_cent D]
    _ = D * (g.c * D + g.d) := by noncomm_ring

theorem j_mul (g₁ g₂ : CentralSL2 A) (D : A) (u₂ : Aˣ) (hu₂ : j g₂ D = u₂) :
    j (mul g₁ g₂) D = j g₁ (mobius g₂ D u₂) * (u₂ : A) := by
  calc j (mul g₁ g₂) D
      = (g₁.c * g₂.a + g₁.d * g₂.c) * D + (g₁.c * g₂.b + g₁.d * g₂.d) := rfl
    _ = g₁.c * (g₂.a * D + g₂.b) + g₁.d * (g₂.c * D + g₂.d) := by noncomm_ring
    _ = g₁.c * ((g₂.a * D + g₂.b) * ((↑u₂⁻¹ : A) * (u₂ : A))) + g₁.d * (u₂ : A) := by
          rw [Units.inv_mul, mul_one, ← hu₂]; rfl
    _ = (g₁.c * mobius g₂ D u₂ + g₁.d) * (u₂ : A) := by unfold mobius; noncomm_ring
    _ = j g₁ (mobius g₂ D u₂) * (u₂ : A) := rfl

/-- Exact algebraic quasi-modular anomaly 1-cocycle identity in `[Ring A]` for `CentralSL2`:
`c₁₂ * j₂ = j₁ * j₂ * c₂ + c₁`. -/
theorem quasiModular_c_cocycle (g₁ g₂ : CentralSL2 A) (D : A) (u₂ u₁ : Aˣ)
    (hu₂ : j g₂ D = u₂) (hu₁ : j g₁ (mobius g₂ D u₂) = u₁) :
    (mul g₁ g₂).c * (u₂ : A) = (u₁ : A) * (u₂ : A) * g₂.c + g₁.c := by
  have hc2 : g₁.c * g₂.a * g₂.d = g₁.c * (1 + g₂.b * g₂.c) := by
    have h := congrArg (· + g₂.b * g₂.c) g₂.det_one
    simp only [sub_add_cancel] at h
    rw [mul_assoc, h]
  have hL : (mul g₁ g₂).c * (u₂ : A) =
      g₁.c * (g₂.a * D + g₂.b) * g₂.c + g₁.d * g₂.c * (g₂.c * D + g₂.d) + g₁.c := by
    rw [← hu₂]
    change (g₁.c * g₂.a + g₁.d * g₂.c) * (g₂.c * D + g₂.d) = _
    calc (g₁.c * g₂.a + g₁.d * g₂.c) * (g₂.c * D + g₂.d)
        = g₁.c * (g₂.a * (g₂.c * D)) + g₁.c * g₂.a * g₂.d +
            g₁.d * g₂.c * (g₂.c * D + g₂.d) := by noncomm_ring
      _ = g₁.c * (g₂.a * (D * g₂.c)) + g₁.c * (1 + g₂.b * g₂.c) +
            g₁.d * g₂.c * (g₂.c * D + g₂.d) := by rw [g₂.hc_cent D, hc2]
      _ = g₁.c * (g₂.a * D + g₂.b) * g₂.c + g₁.d * g₂.c * (g₂.c * D + g₂.d) + g₁.c := by
          noncomm_ring
  have hR : (u₁ : A) * (u₂ : A) * g₂.c + g₁.c =
      g₁.c * (g₂.a * D + g₂.b) * g₂.c + g₁.d * g₂.c * (g₂.c * D + g₂.d) + g₁.c := by
    rw [← hu₁]
    change (g₁.c * ((g₂.a * D + g₂.b) * (↑u₂⁻¹ : A)) + g₁.d) * (u₂ : A) * g₂.c + g₁.c = _
    calc (g₁.c * ((g₂.a * D + g₂.b) * (↑u₂⁻¹ : A)) + g₁.d) * (u₂ : A) * g₂.c + g₁.c
        = (g₁.c * (g₂.a * D + g₂.b) * ((↑u₂⁻¹ : A) * (u₂ : A)) + g₁.d * (u₂ : A)) * g₂.c +
            g₁.c := by noncomm_ring
      _ = (g₁.c * (g₂.a * D + g₂.b) + g₁.d * (g₂.c * D + g₂.d)) * g₂.c + g₁.c := by
          rw [Units.inv_mul, mul_one, ← hu₂]; rfl
      _ = g₁.c * (g₂.a * D + g₂.b) * g₂.c + g₁.d * ((g₂.c * D + g₂.d) * g₂.c) + g₁.c := by
          noncomm_ring
      _ = g₁.c * (g₂.a * D + g₂.b) * g₂.c + g₁.d * g₂.c * (g₂.c * D + g₂.d) + g₁.c := by
          rw [← g₂.hc_cent (g₂.c * D + g₂.d)]; noncomm_ring
  rw [hL, hR]

end CentralSL2

/-- Abstract operator Eisenstein family `OpEisenstein A` over `[Ring A]`:
- `E k D` (`k ≥ 2`) transforms by central weight-`2k` modular law `(c D + d)^(2k) * E k D`
  AND symmetric noncommutative bimodule covariance `(c D + d)^k * E k D * (c D + d)^k`;
- `E₂` (`E1 D`, weight `2`, `k = 1`) satisfies the quasi-modular anomaly law
  `E1 (γ·D) = (c D + d) * E1 D * (c D + d) + κ * c * (c D + d)`. -/
structure OpEisenstein (A : Type*) [Ring A] where
  E : ℕ → A → A
  E1 : A → A
  kappa : A
  hkappa_cent : ∀ x : A, kappa * x = x * kappa
  modular_bimodule : ∀ (k : ℕ), 2 ≤ k → ∀ (g : CentralSL2 A) (D : A) (u : Aˣ),
    CentralSL2.j g D = u →
    E k (CentralSL2.mobius g D u) = (u : A) ^ k * E k D * (u : A) ^ k
  comm_with_j : ∀ (k : ℕ), 2 ≤ k → ∀ (g : CentralSL2 A) (D : A),
    E k D * CentralSL2.j g D = CentralSL2.j g D * E k D
  quasimodular_E1 : ∀ (g : CentralSL2 A) (D : A) (u : Aˣ),
    CentralSL2.j g D = u →
    E1 (CentralSL2.mobius g D u) =
      (u : A) * E1 D * (u : A) + kappa * g.c * (u : A)

namespace OpEisenstein

variable {A : Type*} [Ring A]

/-- Weight-`2k` central modular transformation law `E_{2k}(γ·D) = (c D + d)^{2k} * E_{2k}(D)`
derived from bimodule covariance and commutation with `c D + d`. -/
theorem modular_central_pow (OE : OpEisenstein A) {k : ℕ} (hk : 2 ≤ k)
    (g : CentralSL2 A) (D : A) (u : Aˣ) (hu : CentralSL2.j g D = u) :
    OE.E k (CentralSL2.mobius g D u) = (u : A) ^ (2 * k) * OE.E k D := by
  rw [OE.modular_bimodule k hk g D u hu]
  have hcomm_pow : ∀ m : ℕ, OE.E k D * (u : A) ^ m = (u : A) ^ m * OE.E k D := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      calc OE.E k D * (u : A) ^ (m + 1)
          = (OE.E k D * (u : A) ^ m) * (u : A) := by rw [pow_succ, mul_assoc]
        _ = ((u : A) ^ m * OE.E k D) * (u : A) := by rw [ih]
        _ = (u : A) ^ m * (OE.E k D * (u : A)) := by rw [mul_assoc]
        _ = (u : A) ^ m * ((u : A) * OE.E k D) := by
            rw [← hu, OE.comm_with_j k hk g D]
        _ = (u : A) ^ (m + 1) * OE.E k D := by rw [pow_succ, ← mul_assoc]
  rw [mul_assoc, hcomm_pow k, ← mul_assoc, ← pow_add, show k + k = 2 * k by omega]

/-- Two-step composition law for noncommutative bimodule covariance in `OpEisenstein`:
`E_{2k}(g₁·(g₂·D)) = u₁^k u₂^k E_{2k}(D) u₂^k u₁^k`. -/
theorem bimodule_comp (OE : OpEisenstein A) {k : ℕ} (hk : 2 ≤ k)
    (g₁ g₂ : CentralSL2 A) (D : A) (u₂ u₁ : Aˣ)
    (hu₂ : CentralSL2.j g₂ D = u₂) (hu₁ : CentralSL2.j g₁ (CentralSL2.mobius g₂ D u₂) = u₁) :
    OE.E k (CentralSL2.mobius g₁ (CentralSL2.mobius g₂ D u₂) u₁) =
      (u₁ : A) ^ k * (u₂ : A) ^ k * OE.E k D * (u₂ : A) ^ k * (u₁ : A) ^ k := by
  rw [OE.modular_bimodule k hk g₁ _ u₁ hu₁, OE.modular_bimodule k hk g₂ D u₂ hu₂]
  simp only [mul_assoc]

/-- Exact `k = 1` quasi-modular anomaly composition law for `E1` under `g₁ * g₂`. -/
theorem quasimodular_E1_comp (OE : OpEisenstein A)
    (g₁ g₂ : CentralSL2 A) (D : A) (u₂ u₁ : Aˣ)
    (hu₂ : CentralSL2.j g₂ D = u₂) (hu₁ : CentralSL2.j g₁ (CentralSL2.mobius g₂ D u₂) = u₁)
    (hE1_comm : OE.E1 D * (u₂ : A) = (u₂ : A) * OE.E1 D) :
    OE.E1 (CentralSL2.mobius g₁ (CentralSL2.mobius g₂ D u₂) u₁) =
      ((u₁ : A) * (u₂ : A)) * OE.E1 D * ((u₁ : A) * (u₂ : A)) +
        OE.kappa * (CentralSL2.mul g₁ g₂).c * ((u₁ : A) * (u₂ : A)) := by
  rw [OE.quasimodular_E1 g₁ _ u₁ hu₁, OE.quasimodular_E1 g₂ D u₂ hu₂]
  have hcoc := CentralSL2.quasiModular_c_cocycle g₁ g₂ D u₂ u₁ hu₂ hu₁
  have hj2_a : (u₂ : A) * (g₂.a * D + g₂.b) = (g₂.a * D + g₂.b) * (u₂ : A) := by
    rw [← hu₂]
    change (g₂.c * D + g₂.d) * (g₂.a * D + g₂.b) = (g₂.a * D + g₂.b) * (g₂.c * D + g₂.d)
    calc (g₂.c * D + g₂.d) * (g₂.a * D + g₂.b)
        = (g₂.c * D) * (g₂.a * D) + (g₂.c * D) * g₂.b +
            g₂.d * (g₂.a * D) + g₂.d * g₂.b := by noncomm_ring
      _ = g₂.a * (g₂.c * (D * D)) + g₂.b * (g₂.c * D) +
            g₂.a * (g₂.d * D) + g₂.b * g₂.d := by
          rw [← mul_assoc (g₂.c * D) g₂.a D, ← g₂.ha_cent (g₂.c * D)]
          rw [← g₂.hb_cent (g₂.c * D)]
          rw [← mul_assoc g₂.d g₂.a D, ← g₂.ha_cent g₂.d, mul_assoc g₂.a g₂.d D]
          rw [← g₂.hb_cent g₂.d]
          simp only [mul_assoc]
      _ = (g₂.a * D) * (g₂.c * D) + g₂.b * (g₂.c * D) +
            (g₂.a * D) * g₂.d + g₂.b * g₂.d := by
          calc g₂.a * (g₂.c * (D * D)) + g₂.b * (g₂.c * D) + g₂.a * (g₂.d * D) + g₂.b * g₂.d
              = g₂.a * ((g₂.c * D) * D) + g₂.b * (g₂.c * D) + g₂.a * (D * g₂.d) + g₂.b * g₂.d := by
                rw [g₂.hd_cent D]; noncomm_ring
            _ = g₂.a * ((D * g₂.c) * D) + g₂.b * (g₂.c * D) + g₂.a * (D * g₂.d) + g₂.b * g₂.d := by
                rw [← g₂.hc_cent D]
            _ = (g₂.a * D) * (g₂.c * D) + g₂.b * (g₂.c * D) + (g₂.a * D) * g₂.d + g₂.b * g₂.d := by
                noncomm_ring
      _ = (g₂.a * D + g₂.b) * (g₂.c * D + g₂.d) := by noncomm_ring
  have hj2_mob : (u₂ : A) * CentralSL2.mobius g₂ D u₂ =
      CentralSL2.mobius g₂ D u₂ * (u₂ : A) := by
    unfold CentralSL2.mobius
    calc (u₂ : A) * ((g₂.a * D + g₂.b) * (↑u₂⁻¹ : A))
        = ((u₂ : A) * (g₂.a * D + g₂.b)) * (↑u₂⁻¹ : A) := by rw [mul_assoc]
      _ = ((g₂.a * D + g₂.b) * (u₂ : A)) * (↑u₂⁻¹ : A) := by rw [hj2_a]
      _ = (g₂.a * D + g₂.b) * ((u₂ : A) * (↑u₂⁻¹ : A)) := by rw [mul_assoc]
      _ = (g₂.a * D + g₂.b) * ((↑u₂⁻¹ : A) * (u₂ : A)) := by
          rw [Units.mul_inv, Units.inv_mul]
      _ = ((g₂.a * D + g₂.b) * (↑u₂⁻¹ : A)) * (u₂ : A) := by rw [mul_assoc]
  have hu₂_comm : (u₂ : A) * (u₁ : A) = (u₁ : A) * (u₂ : A) := by
    rw [← hu₁]
    change (u₂ : A) * (g₁.c * CentralSL2.mobius g₂ D u₂ + g₁.d) =
      (g₁.c * CentralSL2.mobius g₂ D u₂ + g₁.d) * (u₂ : A)
    calc (u₂ : A) * (g₁.c * CentralSL2.mobius g₂ D u₂ + g₁.d)
        = ((u₂ : A) * g₁.c) * CentralSL2.mobius g₂ D u₂ + (u₂ : A) * g₁.d := by noncomm_ring
      _ = (g₁.c * (u₂ : A)) * CentralSL2.mobius g₂ D u₂ + g₁.d * (u₂ : A) := by
          rw [← g₁.hc_cent (u₂ : A), ← g₁.hd_cent (u₂ : A)]
      _ = g₁.c * ((u₂ : A) * CentralSL2.mobius g₂ D u₂) + g₁.d * (u₂ : A) := by noncomm_ring
      _ = g₁.c * (CentralSL2.mobius g₂ D u₂ * (u₂ : A)) + g₁.d * (u₂ : A) := by rw [hj2_mob]
      _ = (g₁.c * CentralSL2.mobius g₂ D u₂ + g₁.d) * (u₂ : A) := by noncomm_ring
  have hk_shift : (u₁ : A) * (OE.kappa * g₂.c * (u₂ : A)) * (u₁ : A) =
      OE.kappa * ((u₁ : A) * (u₂ : A) * g₂.c * (u₁ : A)) := by
    calc (u₁ : A) * (OE.kappa * g₂.c * (u₂ : A)) * (u₁ : A)
        = ((u₁ : A) * OE.kappa) * (g₂.c * (u₂ : A)) * (u₁ : A) := by noncomm_ring
      _ = (OE.kappa * (u₁ : A)) * ((u₂ : A) * g₂.c) * (u₁ : A) := by
          rw [← OE.hkappa_cent (u₁ : A), g₂.hc_cent (u₂ : A)]
      _ = OE.kappa * ((u₁ : A) * (u₂ : A) * g₂.c * (u₁ : A)) := by noncomm_ring
  have hE1_shift : (u₁ : A) * ((u₂ : A) * OE.E1 D * (u₂ : A)) * (u₁ : A) =
      ((u₁ : A) * (u₂ : A)) * OE.E1 D * ((u₁ : A) * (u₂ : A)) := by
    calc (u₁ : A) * ((u₂ : A) * OE.E1 D * (u₂ : A)) * (u₁ : A)
        = (u₁ : A) * (u₂ : A) * (OE.E1 D * (u₂ : A)) * (u₁ : A) := by noncomm_ring
      _ = (u₁ : A) * (u₂ : A) * ((u₂ : A) * OE.E1 D) * (u₁ : A) := by rw [hE1_comm]
      _ = (u₁ : A) * ((u₂ : A) * (u₂ : A)) * OE.E1 D * (u₁ : A) := by noncomm_ring
      _ = (u₁ : A) * (u₂ : A) * ((u₂ : A) * OE.E1 D) * (u₁ : A) := by noncomm_ring
      _ = (u₁ : A) * (u₂ : A) * (OE.E1 D * (u₂ : A)) * (u₁ : A) := by rw [hE1_comm]
      _ = ((u₁ : A) * (u₂ : A)) * OE.E1 D * ((u₂ : A) * (u₁ : A)) := by noncomm_ring
      _ = ((u₁ : A) * (u₂ : A)) * OE.E1 D * ((u₁ : A) * (u₂ : A)) := by rw [hu₂_comm]
  have hAnom_shift : OE.kappa * ((u₁ : A) * (u₂ : A) * g₂.c * (u₁ : A)) + OE.kappa * g₁.c * (u₁ : A) =
      OE.kappa * (CentralSL2.mul g₁ g₂).c * ((u₁ : A) * (u₂ : A)) := by
    calc OE.kappa * ((u₁ : A) * (u₂ : A) * g₂.c * (u₁ : A)) + OE.kappa * g₁.c * (u₁ : A)
        = OE.kappa * (((u₁ : A) * (u₂ : A) * g₂.c + g₁.c) * (u₁ : A)) := by noncomm_ring
      _ = OE.kappa * (((CentralSL2.mul g₁ g₂).c * (u₂ : A)) * (u₁ : A)) := by rw [hcoc]
      _ = OE.kappa * (CentralSL2.mul g₁ g₂).c * ((u₂ : A) * (u₁ : A)) := by noncomm_ring
      _ = OE.kappa * (CentralSL2.mul g₁ g₂).c * ((u₁ : A) * (u₂ : A)) := by rw [hu₂_comm]
  calc (u₁ : A) * ((u₂ : A) * OE.E1 D * (u₂ : A) + OE.kappa * g₂.c * (u₂ : A)) * (u₁ : A) +
        OE.kappa * g₁.c * (u₁ : A)
      = (u₁ : A) * ((u₂ : A) * OE.E1 D * (u₂ : A)) * (u₁ : A) +
          (u₁ : A) * (OE.kappa * g₂.c * (u₂ : A)) * (u₁ : A) +
          OE.kappa * g₁.c * (u₁ : A) := by noncomm_ring
    _ = ((u₁ : A) * (u₂ : A)) * OE.E1 D * ((u₁ : A) * (u₂ : A)) +
          (OE.kappa * ((u₁ : A) * (u₂ : A) * g₂.c * (u₁ : A)) + OE.kappa * g₁.c * (u₁ : A)) := by
          rw [hE1_shift, hk_shift]; noncomm_ring
    _ = ((u₁ : A) * (u₂ : A)) * OE.E1 D * ((u₁ : A) * (u₂ : A)) +
          OE.kappa * (CentralSL2.mul g₁ g₂).c * ((u₁ : A) * (u₂ : A)) := by
          rw [hAnom_shift]

/-- Noncommutative bimodule Eisenstein operator law for general `Sp2 A` (when `j` does not
necessarily commute with `E`). -/
def IsSp2BimoduleModularForm {A : Type*} [Ring A] [StarRing A] (k : ℕ) (F : A → A) : Prop :=
  ∀ (g : Sp2 A) (Z : A) (u : Aˣ), Sp2.j g Z = u →
    F (Sp2.mobius g Z u) = (u : A) ^ k * F Z * star (u : A) ^ k

theorem isSp2BimoduleModularForm_comp {A : Type*} [Ring A] [StarRing A] {k : ℕ} {F : A → A}
    (hF : IsSp2BimoduleModularForm k F) (g₁ g₂ : Sp2 A) (Z : A) (u₂ u₁ : Aˣ)
    (hu₂ : Sp2.j g₂ Z = u₂) (hu₁ : Sp2.j g₁ (Sp2.mobius g₂ Z u₂) = u₁) :
    F (Sp2.mobius (g₁ * g₂) Z (u₁ * u₂)) =
      (u₁ : A) ^ k * (u₂ : A) ^ k * F Z * star (u₂ : A) ^ k * star (u₁ : A) ^ k :=
  (Sp2.bimodule_covariance_mul F k k g₁ g₂ Z u₂ u₁ hu₂ hu₁
    (hF g₂ Z u₂ hu₂) (hF g₁ (Sp2.mobius g₂ Z u₂) u₁ hu₁)).1

end OpEisenstein

end OpEisenstein

/-! ## 4. Abstract Narain–Siegel Theta `(Λ, Q)` (Strictly Separate from Ozaki-II CRT) -/

section AbstractNarainTheta

/-- Abstract integral lattice pair `(L, Q)` where `L` is an additive abelian group and
`Q : L →+ (L →+ ℤ)` is a symmetric bilinear pairing. -/
structure LatticePair (L : Type*) [AddCommGroup L] where
  pairing : L →+ (L →+ ℤ)
  symm : ∀ u v : L, pairing u v = pairing v u

/-- Associated quadratic form `q(v) = Q(v, v)` on a lattice pair `(L, Q)`. -/
def LatticePair.quad {L : Type*} [AddCommGroup L] (Λ : LatticePair L) (v : L) : ℤ :=
  Λ.pairing v v

/-- Evenness predicate on a lattice pair: `∀ v, Even (Q(v, v))`. -/
def LatticePair.IsEven {L : Type*} [AddCommGroup L] (Λ : LatticePair L) : Prop :=
  ∀ v : L, Even (Λ.quad v)

/-- Lattice orthogonal group `O(L, Q)` of automorphisms preserving `Q`. -/
@[ext]
structure OrthogonalLatticeGroup {L : Type*} [AddCommGroup L] (Λ : LatticePair L) where
  toAddEquiv : L ≃+ L
  preserves : ∀ u v : L, Λ.pairing (toAddEquiv u) (toAddEquiv v) = Λ.pairing u v

namespace OrthogonalLatticeGroup

variable {L : Type*} [AddCommGroup L] {Λ : LatticePair L}

instance : Group (OrthogonalLatticeGroup Λ) where
  mul g₁ g₂ :=
    { toAddEquiv := g₂.toAddEquiv.trans g₁.toAddEquiv
      preserves := fun u v => by
        simp only [AddEquiv.trans_apply]
        rw [g₁.preserves, g₂.preserves] }
  one :=
    { toAddEquiv := AddEquiv.refl L
      preserves := fun _ _ => rfl }
  inv g :=
    { toAddEquiv := g.toAddEquiv.symm
      preserves := fun u v => by
        have h := g.preserves (g.toAddEquiv.symm u) (g.toAddEquiv.symm v)
        simpa using h.symm }
  mul_assoc g₁ g₂ g₃ := by ext x; rfl
  one_mul g := by ext x; rfl
  mul_one g := by ext x; rfl
  inv_mul_cancel g := by
    ext x
    change g.toAddEquiv.symm (g.toAddEquiv x) = x
    simp

theorem preserves_quad (g : OrthogonalLatticeGroup Λ) (v : L) :
    Λ.quad (g.toAddEquiv v) = Λ.quad v :=
  g.preserves v v

end OrthogonalLatticeGroup

/-- Abstract Narain–Siegel theta functional over any topological ring `M` (`ℂ`, formal
completion, etc.) parameterized by a phase factor `phase : M → ℤ → M` and damping
`damping : L → M`:
`Θ_{Λ}(Z; w) = ∑' v : L, phase Z (Q(v, v)) * w v`. -/
def AbstractNarainTheta {L : Type*} [AddCommGroup L] (Λ : LatticePair L)
    {M : Type*} [Ring M] [TopologicalSpace M]
    (phase : M → ℤ → M) (damping : L → M) (Z : M) : M :=
  ∑' v : L, phase Z (Λ.quad v) * damping v

/-- **`O(Λ, Q)` Invariance of `AbstractNarainTheta`:**
Any `g ∈ O(Λ, Q)` that preserves the damping functional (`damping (g v) = damping v`)
leaves `AbstractNarainTheta` strictly invariant (by `Equiv.tsum_eq`, without norm). -/
theorem abstractNarainTheta_orthogonal_invariant
    {L : Type*} [AddCommGroup L] (Λ : LatticePair L)
    {M : Type*} [Ring M] [TopologicalSpace M]
    (phase : M → ℤ → M) (damping : L → M) (Z : M)
    (g : OrthogonalLatticeGroup Λ)
    (hdamp : ∀ v : L, damping (g.toAddEquiv v) = damping v) :
    (∑' v : L, phase Z (Λ.quad (g.toAddEquiv v)) * damping (g.toAddEquiv v)) =
      AbstractNarainTheta Λ phase damping Z := by
  unfold AbstractNarainTheta
  refine tsum_congr fun v => ?_
  rw [g.preserves_quad v, hdamp v]

theorem abstractNarainTheta_orthogonal_equiv
    {L : Type*} [AddCommGroup L] (Λ : LatticePair L)
    {M : Type*} [Ring M] [TopologicalSpace M]
    (phase : M → ℤ → M) (damping : L → M) (Z : M)
    (g : OrthogonalLatticeGroup Λ) :
    AbstractNarainTheta Λ phase damping Z =
      ∑' v : L, phase Z (Λ.quad (g.toAddEquiv v)) * damping (g.toAddEquiv v) := by
  unfold AbstractNarainTheta
  exact (g.toAddEquiv.toEquiv.tsum_eq (fun v => phase Z (Λ.quad v) * damping v)).symm

/-- **Even-Lattice Shift Invariance (`Z ↦ Z + S`) of `AbstractNarainTheta`:**
If `Λ` is even (`∀ v, Even (Q(v, v))`) and `phase` is invariant on even integers under
shifting `Z ↦ Z + S`, then `AbstractNarainTheta` is strictly `S`-shift invariant. -/
theorem abstractNarainTheta_even_shift_invariant
    {L : Type*} [AddCommGroup L] (Λ : LatticePair L) (hEven : Λ.IsEven)
    {M : Type*} [Ring M] [TopologicalSpace M]
    (phase : M → ℤ → M) (damping : L → M) (Z S : M)
    (hShift : ∀ q : ℤ, Even q → phase (Z + S) q = phase Z q) :
    AbstractNarainTheta Λ phase damping (Z + S) = AbstractNarainTheta Λ phase damping Z := by
  unfold AbstractNarainTheta
  refine tsum_congr fun v => ?_
  rw [hShift (Λ.quad v) (hEven v)]

/-- Algebraic `S`-inversion covariance datum (Poisson self-duality pairing):
captures the abstract Poisson transformation law `Θ(-u⁻¹) = factor(u) * Θ_dual(u)`
and self-dual covariance `Θ(-u⁻¹) = factor(u) * Θ(u)` when `Θ_dual = Θ`. -/
structure AlgebraicPoissonDualPair (A : Type*) [Ring A] where
  theta : A → A
  thetaDual : A → A
  weightFactor : A → A
  s_inversion : ∀ u : Aˣ, theta (-(↑u⁻¹ : A)) = weightFactor (u : A) * thetaDual (u : A)
  selfDual : Prop
  selfDual_eq : selfDual → thetaDual = theta

theorem AlgebraicPoissonDualPair.selfDual_s_inversion {A : Type*} [Ring A]
    (P : AlgebraicPoissonDualPair A) (hSD : P.selfDual) (u : Aˣ) :
    P.theta (-(↑u⁻¹ : A)) = P.weightFactor (u : A) * P.theta (u : A) := by
  rw [P.s_inversion u, P.selfDual_eq hSD]

/-- Concrete finite Weil `S`-inversion covariance on a discriminant lattice quotient `ZMod (2*k+1)`
reusing `OperatorModularForms.weilS` and `zmod_weilST_cubed` (distinct from Ozaki-II CRT). -/
theorem abstract_discriminant_weil_S_inversion (k : ℕ) (f : ZMod (2 * k + 1) → ℂ)
    (x : ZMod (2 * k + 1)) :
    weilS AddChar.zmodAddEquiv (weilS AddChar.zmodAddEquiv f) x = weilP f x := by
  let ι : ZMod (2 * k + 1) ≃+ AddChar (ZMod (2 * k + 1)) ℂ := AddChar.zmodAddEquiv
  exact weilS_sq ι (zmodAddEquiv_symm (2 * k + 1)) f x

end AbstractNarainTheta

/-! ## 5. Weight-Graded Rankin–Cohen Brackets, Connes–Moscovici `ℋ₁`, & Star Product -/

section RankinCohenAndConnesMoscovici

/-- Weight-graded jet carrier `ℤ × (ℕ → A)` over `[Ring A]` with central scalar weight `k : ℤ`. -/
abbrev GradedJet (A : Type*) := ℤ × (ℕ → A)

/-- Falling Pochhammer polynomial divided by `m!` over any `[CommRing R] [Algebra ℚ R]`:
`descBinom x m = (∏_{i < m} (x - i)) / m!`. -/
def descBinom {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) (m : ℕ) : R :=
  ((Nat.factorial m : ℚ)⁻¹ • (∏ i ∈ Finset.range m, (x - (i : R))))

@[simp]
theorem descBinom_zero {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) :
    descBinom x 0 = 1 := by
  simp [descBinom]

@[simp]
theorem descBinom_one {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) :
    descBinom x 1 = x := by
  simp [descBinom]

theorem descBinom_two {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) :
    descBinom x 2 = ((2 : ℚ)⁻¹ : ℚ) • (x * (x - 1)) := by
  simp [descBinom, Finset.prod_range_succ, Nat.factorial]

/-- Zagier binomial-normalized `n`-th Rankin–Cohen bracket `[f, g]_n` on infinite jets `ℕ → A`
at central scalar weights `k, l : R` over a noncommutative ring `[Ring A]` (`[Algebra R A]`):
`rcBracket k l n f g = ∑_{r=0}^n (-1)^r C(k + n - 1, n - r) C(l + n - 1, r) • (f r * g (n - r))`. -/
def rcBracket {R A : Type*} [CommRing R] [Algebra ℚ R] [Ring A] [Algebra R A]
    (k l : R) (n : ℕ) (f g : ℕ → A) : A :=
  ∑ r ∈ Finset.range (n + 1),
    ((-1 : R) ^ r * descBinom (k + (n : R) - 1) (n - r) *
      descBinom (l + (n : R) - 1) r) • (f r * g (n - r))

/-- Graded jet multiplication via Leibniz rule `(f * g)_m = ∑_{i=0}^m C(m, i) f_i g_{m-i}`. -/
def jetSeqMul {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (f g : ℕ → A) : ℕ → A :=
  fun m => ∑ i ∈ Finset.range (m + 1), ((Nat.choose m i : R)) • (f i * g (m - i))

/-- Jet multiplication on the weight-graded carrier `ℤ × (ℕ → A)` adds weights. -/
def gradedJetMul {A : Type*} [Ring A] (f g : GradedJet A) : GradedJet A :=
  (f.1 + g.1, jetSeqMul (R := ℤ) f.2 g.2)

@[simp]
theorem jetSeqMul_zero {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (f g : ℕ → A) :
    jetSeqMul (R := R) f g 0 = f 0 * g 0 := by
  simp [jetSeqMul]

@[simp]
theorem jetSeqMul_one {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (f g : ℕ → A) :
    jetSeqMul (R := R) f g 1 = f 0 * g 1 + f 1 * g 0 := by
  simp [jetSeqMul, Finset.sum_range_succ]

@[simp]
theorem jetSeqMul_two {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (f g : ℕ → A) :
    jetSeqMul (R := R) f g 2 = f 0 * g 2 + (2 : R) • (f 1 * g 1) + f 2 * g 0 := by
  simp [jetSeqMul, Finset.sum_range_succ, Nat.choose, add_assoc]

@[simp]
theorem rcBracket_zero {R A : Type*} [CommRing R] [Algebra ℚ R] [Ring A] [Algebra R A]
    (k l : R) (f g : ℕ → A) :
    rcBracket k l 0 f g = f 0 * g 0 := by
  simp [rcBracket]

@[simp]
theorem rcBracket_one {R A : Type*} [CommRing R] [Algebra ℚ R] [Ring A] [Algebra R A]
    (k l : R) (f g : ℕ → A) :
    rcBracket k l 1 f g = k • (f 0 * g 1) - l • (f 1 * g 0) := by
  simp [rcBracket, Finset.sum_range_succ, sub_eq_add_neg]

theorem rcBracket_two {R A : Type*} [CommRing R] [Algebra ℚ R] [Ring A] [Algebra R A]
    (k l : R) (f g : ℕ → A) :
    rcBracket k l 2 f g =
      (((2 : ℚ)⁻¹ : ℚ) • ((k + 1) * k)) • (f 0 * g 2) -
        ((k + 1) * (l + 1)) • (f 1 * g 1) +
        (((2 : ℚ)⁻¹ : ℚ) • ((l + 1) * l)) • (f 2 * g 0) := by
  simp only [rcBracket, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.cast_ofNat, pow_zero, one_mul, pow_one, mul_neg, neg_mul, pow_two, neg_neg]
  have hk2 : k + 2 - 1 = k + 1 := by ring
  have hl2 : l + 2 - 1 = l + 1 := by ring
  rw [hk2, hl2]
  change (descBinom (k + 1) 2 * descBinom (l + 1) 0) • (f 0 * g 2) +
      -(descBinom (k + 1) 1 * descBinom (l + 1) 1) • (f 1 * g 1) +
      (descBinom (k + 1) 0 * descBinom (l + 1) 2) • (f 2 * g 0) = _
  simp only [descBinom_zero, descBinom_one, descBinom_two, mul_one, one_mul, neg_smul,
    sub_eq_add_neg]
  have hL : (2 : ℚ)⁻¹ • ((l + 1) * (l + 1 + -1)) = (2 : ℚ)⁻¹ • ((l + 1) * l) := by
    congr 2; ring
  have hK : (2 : ℚ)⁻¹ • ((k + 1) * (k + 1 + -1)) = (2 : ℚ)⁻¹ • ((k + 1) * k) := by
    congr 2; ring
  rw [hL, hK]

/-- First-derivative lift of `[f, g]_1` as an infinite jet `ℕ → A` (exact order-1 derivative
`(rc1Jet k l f g)_1 = (k - l) • (f 1 * g 1) + k • (f 0 * g 2) - l • (f 2 * g 0)`). -/
def rc1JetSeq {R A : Type*} [CommRing R] [Algebra ℚ R] [Ring A] [Algebra R A]
    (k l : R) (f g : ℕ → A) : ℕ → A
  | 0 => rcBracket k l 1 f g
  | 1 => (k - l) • (f 1 * g 1) + k • (f 0 * g 2) - l • (f 2 * g 0)
  | _ + 2 => 0

/-- Modular anomaly cancellation for `rcBracket ... 1` over ANY noncommutative ring `A`
with central scalar weights `k, l : ℤ` and unit automorphy factor `u : Aˣ`:
all anomalous `c` terms cancel identically. -/
theorem rcBracket_one_anomaly_cancel {A : Type*} [Ring A] [Algebra ℚ A]
    (k l : ℤ) (c f0 f1 g0 g1 : A) (u : Aˣ)
    (hc : ∀ x : A, c * x = x * c)
    (hu_comm : ∀ x : A, (u : A) * x = x * (u : A)) :
    let jp : ℤ → A := fun m => ((u ^ m : Aˣ) : A)
    (k : A) * (jp k * f0) * (jp (l + 2) * g1 + (l : A) * c * jp (l + 1) * g0) -
      (l : A) * (jp (k + 2) * f1 + (k : A) * c * jp (k + 1) * f0) * (jp l * g0) =
    jp (k + l + 2) * ((k : A) * f0 * g1 - (l : A) * f1 * g0) := by
  intro jp
  have hjp_add : ∀ m n : ℤ, jp m * jp n = jp (m + n) := fun m n => by
    dsimp [jp]
    rw [← Units.val_mul, ← zpow_add]
  have h1 : jp k * jp (l + 2) = jp (k + l + 2) := by
    rw [hjp_add]; congr 1; ring
  have h2 : jp k * jp (l + 1) = jp (k + l + 1) := by
    rw [hjp_add]; congr 1; ring
  have h3 : jp (k + 2) * jp l = jp (k + l + 2) := by
    rw [hjp_add]; congr 1; ring
  have h4 : jp (k + 1) * jp l = jp (k + l + 1) := by
    rw [hjp_add]; congr 1; ring
  have hk_cent : ∀ x : A, (k : A) * x = x * (k : A) := fun x => by
    simp [Int.cast_comm]
  have hl_cent : ∀ x : A, (l : A) * x = x * (l : A) := fun x => by
    simp [Int.cast_comm]
  have huinv_comm : ∀ x : A, (↑u⁻¹ : A) * x = x * (↑u⁻¹ : A) := fun x => by
    calc (↑u⁻¹ : A) * x = (↑u⁻¹ : A) * x * ((u : A) * (↑u⁻¹ : A)) := by rw [Units.mul_inv, mul_one]
      _ = (↑u⁻¹ : A) * (x * (u : A)) * (↑u⁻¹ : A) := by noncomm_ring
      _ = ((↑u⁻¹ : A) * (u : A)) * x * (↑u⁻¹ : A) := by rw [← hu_comm x]; noncomm_ring
      _ = x * (↑u⁻¹ : A) := by rw [Units.inv_mul, one_mul]
  have hzp_comm : ∀ (m : ℤ) (x : A), jp m * x = x * jp m := by
    intro m x
    induction m using Int.induction_on with
    | zero => simp [jp]
    | succ m ih =>
      have hsm : jp (m + 1) = jp m * (u : A) := by
        dsimp [jp]; rw [zpow_add, zpow_one, Units.val_mul]
      rw [hsm, mul_assoc, hu_comm x, ← mul_assoc, ih, mul_assoc]
    | pred m ih =>
      have hpm : jp (-(m : ℤ) - 1) = jp (-(m : ℤ)) * (↑u⁻¹ : A) := by
        dsimp [jp]; rw [zpow_sub, zpow_one, Units.val_mul]
      rw [hpm, mul_assoc, huinv_comm x, ← mul_assoc, ih, mul_assoc]
  have hf01 : f0 * jp (l + 2) * g1 = jp (l + 2) * (f0 * g1) := by
    rw [← hzp_comm (l + 2) f0, mul_assoc]
  have hf00 : f0 * (l : A) * c * jp (l + 1) * g0 =
      (l : A) * c * jp (l + 1) * (f0 * g0) := by
    rw [← hl_cent f0, mul_assoc (l : A) f0 c, ← hc f0, ← mul_assoc (l : A) c f0,
      mul_assoc ((l : A) * c) f0 (jp (l + 1)), ← hzp_comm (l + 1) f0,
      ← mul_assoc ((l : A) * c) (jp (l + 1)) f0, mul_assoc ((l : A) * c * jp (l + 1)) f0 g0]
  have hf10 : f1 * jp l * g0 = jp l * (f1 * g0) := by
    rw [← hzp_comm l f1, mul_assoc]
  have hf00' : f0 * jp l * g0 = jp l * (f0 * g0) := by
    rw [← hzp_comm l f0, mul_assoc]
  calc (k : A) * (jp k * f0) * (jp (l + 2) * g1 + (l : A) * c * jp (l + 1) * g0) -
        (l : A) * (jp (k + 2) * f1 + (k : A) * c * jp (k + 1) * f0) * (jp l * g0)
      = (k : A) * jp k * (f0 * jp (l + 2) * g1) +
          (k : A) * jp k * (f0 * (l : A) * c * jp (l + 1) * g0) -
          (l : A) * jp (k + 2) * (f1 * jp l * g0) -
          (l : A) * (k : A) * c * jp (k + 1) * (f0 * jp l * g0) := by noncomm_ring
    _ = (k : A) * jp k * (jp (l + 2) * (f0 * g1)) +
          (k : A) * jp k * ((l : A) * c * jp (l + 1) * (f0 * g0)) -
          (l : A) * jp (k + 2) * (jp l * (f1 * g0)) -
          (l : A) * (k : A) * c * jp (k + 1) * (jp l * (f0 * g0)) := by
          rw [hf01, hf00, hf10, hf00']
    _ = (k : A) * (jp k * jp (l + 2)) * (f0 * g1) +
          (k : A) * (l : A) * c * (jp k * jp (l + 1)) * (f0 * g0) -
          (l : A) * (jp (k + 2) * jp l) * (f1 * g0) -
          (l : A) * (k : A) * c * (jp (k + 1) * jp l) * (f0 * g0) := by
          have hkl : jp k * ((l : A) * c * jp (l + 1) * (f0 * g0)) =
              (l : A) * c * (jp k * jp (l + 1)) * (f0 * g0) := by
            calc jp k * ((l : A) * c * jp (l + 1) * (f0 * g0))
                = (jp k * (l : A)) * c * jp (l + 1) * (f0 * g0) := by noncomm_ring
              _ = ((l : A) * jp k) * c * jp (l + 1) * (f0 * g0) := by rw [← hl_cent (jp k)]
              _ = (l : A) * (jp k * c) * jp (l + 1) * (f0 * g0) := by noncomm_ring
              _ = (l : A) * (c * jp k) * jp (l + 1) * (f0 * g0) := by rw [← hc (jp k)]
              _ = (l : A) * c * (jp k * jp (l + 1)) * (f0 * g0) := by noncomm_ring
          have hkl2 : (k : A) * jp k * ((l : A) * c * jp (l + 1) * (f0 * g0)) =
              (k : A) * (l : A) * c * (jp k * jp (l + 1)) * (f0 * g0) := by
            calc (k : A) * jp k * ((l : A) * c * jp (l + 1) * (f0 * g0))
                = (k : A) * (jp k * ((l : A) * c * jp (l + 1) * (f0 * g0))) := by noncomm_ring
              _ = (k : A) * ((l : A) * c * (jp k * jp (l + 1)) * (f0 * g0)) := by rw [hkl]
              _ = (k : A) * (l : A) * c * (jp k * jp (l + 1)) * (f0 * g0) := by noncomm_ring
          rw [hkl2]; noncomm_ring
    _ = jp (k + l + 2) * ((k : A) * f0 * g1 - (l : A) * f1 * g0) := by
          rw [h1, h2, h3, h4, hk_cent (jp (k + l + 2)), hl_cent (jp (k + l + 2)),
            hk_cent (l : A)]
          noncomm_ring

/-- Order-`ℏ¹` associativity of the binomial-normalized Rankin–Cohen star product over ANY
noncommutative ring `[Ring A]` with central scalar weights `k, l, m : R`:
`[f g, h]_1 + [f, g]_1 h = [f, g h]_1 + f [g, h]_1`. -/
theorem rcBracket_assoc_order1 {R A : Type*} [CommRing R] [Algebra ℚ R] [Ring A] [Algebra R A]
    (k l m : R) (f g h : ℕ → A) :
    rcBracket (k + l) m 1 (jetSeqMul (R := R) f g) h + rcBracket k l 1 f g * h 0 =
      rcBracket k (l + m) 1 f (jetSeqMul (R := R) g h) + f 0 * rcBracket l m 1 g h := by
  simp only [rcBracket_one, jetSeqMul_zero, jetSeqMul_one, smul_add, add_smul,
    Algebra.smul_mul_assoc, Algebra.mul_smul_comm, mul_add, add_mul, mul_sub, sub_mul, mul_assoc]
  abel

/-- Order-`ℏ²` associativity of the binomial-normalized Rankin–Cohen star product over ANY
noncommutative ring `[Ring A]` with central scalar weights `k, l, m : R` (NO `1/n!` factor):
`[f g, h]_2 + [[f, g]_1, h]_1 + [f, g]_2 h = [f, g h]_2 + [f, [g, h]_1]_1 + f [g, h]_2`. -/
theorem rcBracket_assoc_order2 {R A : Type*} [CommRing R] [Algebra ℚ R] [Ring A] [Algebra R A]
    (k l m : R) (f g h : ℕ → A) :
    rcBracket (k + l) m 2 (jetSeqMul (R := R) f g) h +
        rcBracket (k + l + 2) m 1 (rc1JetSeq k l f g) h +
        rcBracket k l 2 f g * h 0 =
      rcBracket k (l + m) 2 f (jetSeqMul (R := R) g h) +
        rcBracket k (l + m + 2) 1 f (rc1JetSeq l m g h) +
        f 0 * rcBracket l m 2 g h := by
  let m002 : A := f 0 * (g 0 * h 2)
  let m020 : A := f 0 * (g 2 * h 0)
  let m200 : A := f 2 * (g 0 * h 0)
  let m011 : A := f 0 * (g 1 * h 1)
  let m101 : A := f 1 * (g 0 * h 1)
  let m110 : A := f 1 * (g 1 * h 0)
  let half : R := (2 : ℚ)⁻¹ • (1 : R)
  have hhalf_mul : ∀ x : R, ((2 : ℚ)⁻¹ : ℚ) • x = half * x := fun x => by
    simp only [half, Algebra.smul_def, mul_one]
  have hhalf2 : half * 2 = 1 := by
    simp only [half, Algebra.smul_def, mul_one]
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]
    norm_num
  have hLHS :
      rcBracket (k + l) m 2 (jetSeqMul (R := R) f g) h +
          rcBracket (k + l + 2) m 1 (rc1JetSeq k l f g) h +
          rcBracket k l 2 f g * h 0 =
        (half * ((k + l + 1) * (k + l))) • m002 +
        (half * ((m + 1) * m) - m * k + half * ((k + 1) * k)) • m020 +
        (half * ((m + 1) * m) + m * l + half * ((l + 1) * l)) • m200 +
        (-((k + l + 1) * (m + 1)) + (k + l + 2) * k) • m011 +
        (-((k + l + 1) * (m + 1)) - (k + l + 2) * l) • m101 +
        (half * ((m + 1) * m) * 2 - m * (k - l) - (k + 1) * (l + 1)) • m110 := by
    simp only [rcBracket_two, rcBracket_one, rc1JetSeq, jetSeqMul_zero, jetSeqMul_one, jetSeqMul_two,
      hhalf_mul]
    simp only [mul_add, add_mul, mul_sub, sub_mul, smul_add, smul_sub, Algebra.smul_mul_assoc,
      smul_smul, mul_assoc]
    dsimp only [m002, m020, m200, m011, m101, m110]
    simp only [add_smul, sub_smul, neg_smul]
    abel
  have hRHS :
      rcBracket k (l + m) 2 f (jetSeqMul (R := R) g h) +
          rcBracket k (l + m + 2) 1 f (rc1JetSeq l m g h) +
          f 0 * rcBracket l m 2 g h =
        (half * ((k + 1) * k) + k * l + half * ((l + 1) * l)) • m002 +
        (half * ((k + 1) * k) - k * m + half * ((m + 1) * m)) • m020 +
        (half * ((l + m + 1) * (l + m))) • m200 +
        (half * ((k + 1) * k) * 2 + k * (l - m) - (l + 1) * (m + 1)) • m011 +
        (-((k + 1) * (l + m + 1)) - (l + m + 2) * l) • m101 +
        (-((k + 1) * (l + m + 1)) + (l + m + 2) * m) • m110 := by
    simp only [rcBracket_two, rcBracket_one, rc1JetSeq, jetSeqMul_zero, jetSeqMul_one, jetSeqMul_two,
      hhalf_mul]
    simp only [mul_add, add_mul, mul_sub, smul_add, smul_sub, Algebra.mul_smul_comm,
      smul_smul, mul_assoc]
    dsimp only [m002, m020, m200, m011, m101, m110]
    simp only [add_smul, sub_smul, neg_smul]
    abel
  rw [hLHS, hRHS]
  have e002 : half * ((k + l + 1) * (k + l)) =
      half * ((k + 1) * k) + k * l + half * ((l + 1) * l) := by
    calc half * ((k + l + 1) * (k + l))
        = half * ((k + 1) * k + (l + 1) * l + 2 * (k * l)) := by ring
      _ = half * ((k + 1) * k) + (half * 2) * (k * l) + half * ((l + 1) * l) := by ring
      _ = half * ((k + 1) * k) + k * l + half * ((l + 1) * l) := by rw [hhalf2, one_mul]
  have e020 : half * ((m + 1) * m) - m * k + half * ((k + 1) * k) =
      half * ((k + 1) * k) - k * m + half * ((m + 1) * m) := by ring
  have e200 : half * ((m + 1) * m) + m * l + half * ((l + 1) * l) =
      half * ((l + m + 1) * (l + m)) := by
    calc half * ((m + 1) * m) + m * l + half * ((l + 1) * l)
        = half * ((m + 1) * m) + (half * 2) * (m * l) + half * ((l + 1) * l) := by
          rw [hhalf2, one_mul]
      _ = half * ((l + m + 1) * (l + m)) := by ring
  have e011 : -((k + l + 1) * (m + 1)) + (k + l + 2) * k =
      half * ((k + 1) * k) * 2 + k * (l - m) - (l + 1) * (m + 1) := by
    calc -((k + l + 1) * (m + 1)) + (k + l + 2) * k
        = (k + 1) * k + k * (l - m) - (l + 1) * (m + 1) := by ring
      _ = (half * 2) * ((k + 1) * k) + k * (l - m) - (l + 1) * (m + 1) := by rw [hhalf2, one_mul]
      _ = half * ((k + 1) * k) * 2 + k * (l - m) - (l + 1) * (m + 1) := by ring
  have e101 : -((k + l + 1) * (m + 1)) - (k + l + 2) * l =
      -((k + 1) * (l + m + 1)) - (l + m + 2) * l := by ring
  have e110 : half * ((m + 1) * m) * 2 - m * (k - l) - (k + 1) * (l + 1) =
      -((k + 1) * (l + m + 1)) + (l + m + 2) * m := by
    calc half * ((m + 1) * m) * 2 - m * (k - l) - (k + 1) * (l + 1)
        = (half * 2) * ((m + 1) * m) - m * (k - l) - (k + 1) * (l + 1) := by ring
      _ = (m + 1) * m - m * (k - l) - (k + 1) * (l + 1) := by rw [hhalf2, one_mul]
      _ = -((k + 1) * (l + m + 1)) + (l + m + 2) * m := by ring
  rw [e002, e020, e200, e011, e101, e110]

/-- Truncated Zagier–Rankin–Cohen star product up to order `N` (without `1 / n!` factorial):
`f ⋆_ℏ g = ∑_{n ≤ N} ℏ^n [f, g]_n`. -/
def rcStarTrunc {R A : Type*} [CommRing R] [Algebra ℚ R] [Ring A] [Algebra R A]
    (N : ℕ) (ℏ k l : R) (f g : ℕ → A) : A :=
  ∑ n ∈ Finset.range (N + 1), (ℏ ^ n) • rcBracket k l n f g

theorem rcStarTrunc_two_eq {R A : Type*} [CommRing R] [Algebra ℚ R] [Ring A] [Algebra R A]
    (ℏ k l : R) (f g : ℕ → A) :
    rcStarTrunc 2 ℏ k l f g =
      rcBracket k l 0 f g + ℏ • rcBracket k l 1 f g + (ℏ ^ 2) • rcBracket k l 2 f g := by
  simp [rcStarTrunc, Finset.sum_range_succ, add_assoc]

/-- Jet-level truncated star product up to order `2` (modulo `O(ℏ³)`) preserving associativity
at orders `ℏ⁰`, `ℏ¹`, and `ℏ²`:
`(f ⋆_ℏ g) ⋆_ℏ h ≡ f ⋆_ℏ (g ⋆_ℏ h) (mod ℏ³)`. -/
theorem rcStarTrunc_two_assoc_coeffs {R A : Type*} [CommRing R] [Algebra ℚ R] [Ring A] [Algebra R A]
    (k l m : R) (f g h : ℕ → A) :
    (rcBracket (k + l) m 0 (jetSeqMul (R := R) f g) h =
      rcBracket k (l + m) 0 f (jetSeqMul (R := R) g h)) ∧
    (rcBracket (k + l) m 1 (jetSeqMul (R := R) f g) h + rcBracket k l 1 f g * h 0 =
      rcBracket k (l + m) 1 f (jetSeqMul (R := R) g h) + f 0 * rcBracket l m 1 g h) ∧
    (rcBracket (k + l) m 2 (jetSeqMul (R := R) f g) h +
        rcBracket (k + l + 2) m 1 (rc1JetSeq k l f g) h + rcBracket k l 2 f g * h 0 =
      rcBracket k (l + m) 2 f (jetSeqMul (R := R) g h) +
        rcBracket k (l + m + 2) 1 f (rc1JetSeq l m g h) + f 0 * rcBracket l m 2 g h) := by
  refine ⟨?_, rcBracket_assoc_order1 k l m f g h, rcBracket_assoc_order2 k l m f g h⟩
  simp [rcBracket_zero, jetSeqMul_zero, mul_assoc]

/-! ### Connes–Moscovici `ℋ₁` Operators and `sl₂` Lie Algebra on Jets -/

/-- Connes–Moscovici weight-grading operator `Y` on `ℕ → A`: `(Y a) n = n • a n`. -/
def jetCM_Y (R A : Type*) [CommRing R] [Ring A] [Algebra R A] :
    (ℕ → A) →ₗ[R] (ℕ → A) where
  toFun a n := (n : R) • a n
  map_add' a b := by
    ext n
    dsimp only [Pi.add_apply]
    rw [smul_add]
  map_smul' c a := by
    ext n
    dsimp only [Pi.smul_apply, RingHom.id_apply]
    rw [smul_comm]

/-- Connes–Moscovici shift operator `X` on `ℕ → A`: `(X a) 0 = 0`, `(X a) (n + 1) = a n`. -/
def jetCM_X (R A : Type*) [CommRing R] [Ring A] [Algebra R A] :
    (ℕ → A) →ₗ[R] (ℕ → A) where
  toFun a n := if n = 0 then 0 else a (n - 1)
  map_add' a b := by ext n; by_cases h : n = 0 <;> simp [h]
  map_smul' c a := by ext n; by_cases h : n = 0 <;> simp [h]

/-- Exact Connes–Moscovici `aff(1)` Lie relation `[Y, X] = X` on `ℕ → A` over any `[Ring A]`. -/
theorem jetCM_Y_X_comm (R A : Type*) [CommRing R] [Ring A] [Algebra R A] :
    jetCM_Y R A ∘ₗ jetCM_X R A - jetCM_X R A ∘ₗ jetCM_Y R A = jetCM_X R A := by
  ext a n
  cases n with
  | zero => simp [jetCM_Y, jetCM_X]
  | succ m =>
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, jetCM_Y, jetCM_X, LinearMap.coe_mk,
      AddHom.coe_mk, Pi.sub_apply, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
      Nat.cast_add, Nat.cast_one, add_smul, one_smul]
    abel

/-- `sl₂` Cartan generator `H` on `ℕ → A`: `(H a) n = (2 n) • a n`. -/
def jetSL2_H (R A : Type*) [CommRing R] [Ring A] [Algebra R A] :
    (ℕ → A) →ₗ[R] (ℕ → A) where
  toFun a n := ((2 : R) * (n : R)) • a n
  map_add' a b := by
    ext n
    dsimp only [Pi.add_apply]
    rw [smul_add]
  map_smul' c a := by
    ext n
    dsimp only [Pi.smul_apply, RingHom.id_apply]
    rw [smul_comm]

/-- `sl₂` lowering generator `Y_sl` on `ℕ → A`: `(Y_sl a) n = -(n * (n + 1)) • a (n + 1)`. -/
def jetSL2_Y (R A : Type*) [CommRing R] [Ring A] [Algebra R A] :
    (ℕ → A) →ₗ[R] (ℕ → A) where
  toFun a n := -(((n : R) * ((n : R) + 1)) • a (n + 1))
  map_add' a b := by
    ext n
    dsimp only [Pi.add_apply]
    rw [smul_add, neg_add]
  map_smul' c a := by
    ext n
    dsimp only [Pi.smul_apply, RingHom.id_apply]
    rw [smul_neg, smul_comm]

/-- Exact `sl₂` Lie bracket relations on `ℕ → A` (`[H, X] = 2X`, `[H, Y_sl] = -2 Y_sl`,
`[X, Y_sl] = H`). Note: this `sl₂` triple is distinct from `aff(1)` (`[cmY, cmX] = cmX`),
since combining `[Y, X] = X`, `[H, X] = 2X`, `[H, Y] = -2Y` on the same triple would
violate the Jacobi identity (`2X = [H, [Y, X]] = [[H, Y], X] + [Y, [H, X]] = 0`). -/
theorem jetSL2_relations (R A : Type*) [CommRing R] [Ring A] [Algebra R A] :
    (jetSL2_H R A ∘ₗ jetCM_X R A - jetCM_X R A ∘ₗ jetSL2_H R A = (2 : R) • jetCM_X R A) ∧
    (jetSL2_H R A ∘ₗ jetSL2_Y R A - jetSL2_Y R A ∘ₗ jetSL2_H R A = (-2 : R) • jetSL2_Y R A) ∧
    (jetCM_X R A ∘ₗ jetSL2_Y R A - jetSL2_Y R A ∘ₗ jetCM_X R A = jetSL2_H R A) := by
  refine ⟨?_, ?_, ?_⟩
  · ext a n
    cases n with
    | zero => simp [jetSL2_H, jetCM_X]
    | succ m =>
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, jetSL2_H,
        jetCM_X, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, Pi.smul_apply,
        Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [← sub_smul]
      congr 1
      push_cast
      ring
  · ext a n
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, jetSL2_H,
      jetSL2_Y, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, Pi.smul_apply]
    simp only [smul_neg, sub_neg_eq_add, smul_smul]
    rw [neg_add_eq_sub, ← sub_smul, ← neg_smul]
    congr 1
    push_cast
    ring
  · ext a n
    cases n with
    | zero => simp [jetCM_X, jetSL2_Y, jetSL2_H]
    | succ m =>
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, jetCM_X, jetSL2_Y, jetSL2_H,
        LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, Nat.succ_ne_zero, ↓reduceIte,
        Nat.add_sub_cancel]
      rw [sub_neg_eq_add, neg_add_eq_sub, ← sub_smul]
      congr 1
      push_cast
      ring

/-- Formal Connes–Moscovici `ℋ₁` Hopf-algebra generator relation for the Schwarzian `δ₁`:
in the `ℋ₁` coproduct `Δ(Y) = Y ⊗ 1 + 1 ⊗ Y + δ₁ ⊗ X`, `Δ(X) = X ⊗ 1 + 1 ⊗ X`,
`Δ(δ₁) = δ₁ ⊗ 1 + 1 ⊗ δ₁`, the antipode `S(Y) = -Y + δ₁ X`, `S(X) = -X`, `S(δ₁) = -δ₁`
satisfies the exact Hopf antipode axioms `m (S ⊗ id) Δ(g) = 0` (`ε(g) = 0`) over any
noncommutative `[Ring A]`. -/
theorem connesMoscovici_H1_antipode {A : Type*} [Ring A] (Y X δ₁ : A) :
    ((-Y + δ₁ * X) * 1 + 1 * Y + (-δ₁) * X = 0) ∧
    ((-X) * 1 + 1 * X = 0) ∧
    ((-δ₁) * 1 + 1 * δ₁ = 0) := by
  refine ⟨?_, ?_, ?_⟩ <;> noncomm_ring

end RankinCohenAndConnesMoscovici

/-! ## 6. Trap T16 Explicit Noncommutativity Witnesses (`ℝ` and `ℂ`) -/

section TrapT16Witnesses

/-- Trap T16 witness over `ℝ`: `M₂(ℝ)` is noncommutative. -/
theorem trapT16_noncomm_real :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A := by
  refine ⟨!![0, 1; 0, 0], !![0, 0; 1, 0], ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
  norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- Trap T16 witness over `ℂ`: `M₂(ℂ)` is noncommutative. -/
theorem trapT16_noncomm_complex :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A := by
  refine ⟨!![0, 1; 0, 0], !![0, 0; 1, 0], ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
  norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h00

end TrapT16Witnesses

#print axioms operatorSiegelConeAlg_sp2_invariant
#print axioms operatorSiegelCone_sp2_invariant
#print axioms psi_opIm_mobius
#print axioms psi_opIm_cocycle
#print axioms OpEisenstein.modular_central_pow
#print axioms OpEisenstein.bimodule_comp
#print axioms OpEisenstein.quasimodular_E1_comp
#print axioms abstractNarainTheta_orthogonal_invariant
#print axioms abstractNarainTheta_even_shift_invariant
#print axioms rcBracket_one_anomaly_cancel
#print axioms rcBracket_assoc_order1
#print axioms rcBracket_assoc_order2
#print axioms jetCM_Y_X_comm
#print axioms jetSL2_relations
#print axioms connesMoscovici_H1_antipode
#print axioms trapT16_noncomm_real
#print axioms trapT16_noncomm_complex

end InfoGeometry.Algebraic.OperatorModularFormsAbstract

end
