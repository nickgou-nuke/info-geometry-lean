/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Günaydin & Gürsey (1973) and Gürsey (1974): Color Quarks, Octonions & Parafermions

Formalizes the core equations from:
- M. Günaydin & F. Gürsey, *"An Octonionic Representation of the Poincaré Group"*,
  Lett. Nuovo Cim. **6** (1973), 401–406 (`BF02745009.pdf`).
- F. Gürsey, *"Color Quarks and Octonions"*, Johns Hopkins Workshop (Jan 18–19, 1974),
  Yale Report `COO-3075-70` (`4196307 (2).pdf`).

Specifically proves (zero `sorry`, zero custom axioms):
1. **Split-Basis Multiplication Table (1973 Eq. 2–3; 1974 Eq. 2.9–2.10a–c)** in `ℂ ⊗ 𝕆`
   with Fano cycle `(1243657)` (`(123), (246), (435), (367), (651), (572), (714)`).
2. **Triple-Product Charge Conjugation (1974 Eq. 2.16 & 3.16)**:
   `-e₁ (e₂ (e₃ u₀)) = u₀*`, `-e₁ (e₂ (e₃ uₙ)) = uₙ*`, and `Γ_H² = id` on all of `ℂ ⊗ 𝕆`.
3. **Associated Complex Octonion Idempotency (1973 Eqs. 5 & 10)**:
   `ω = c₀ u₀* + ∑ cₙ uₙ*` satisfies `ω² = c₀ ω` and `2 ω₀ = c₀`.
4. **Longitudinal Singlet Projections (1974 Eqs. 5.1 & 5.2)**:
   `q q̄` meson trace contraction and `q q q` baryon Levi-Civita determinant.
5. **Left-Without-Right Unitarity (1974 Eq. 4.16a–b)**:
   `V = !![e₁, e₂; e₄, e₅]` satisfies `V† V = 2 I₂` while `(V V†)₀₁ = -2 e₇ ≠ 0`.
6. **Quark/Baryon Number `U(1)` Action (1973 Eq. 29a–b)**:
   `exp(β/2 e₇) x exp(-β/2 e₇)` fixes `u₀` and rotates `u₁` by `exp(-i β)`.
7. **Order-3 Parafermions (1974 Eq. 6.4)**:
   `q = u₁ ⊗ a₁ + u₂ ⊗ a₂ + u₃ ⊗ a₃` satisfies `q³ ≠ 0` and `q⁴ = 0`.
-/

noncomputable section

namespace InfoGeometry.Superalgebra.GurseyGunaydin1973_1974

/-- Complexified octonions `ℂ ⊗ 𝕆` represented on the 8 basis units `e₀=1, e₁..e₇`. -/
abbrev COct := Fin 8 → ℂ

namespace COct

def basis (k : Fin 8) : COct := fun i => if i = k then 1 else 0

def e0 : COct := basis 0
def e1 : COct := basis 1
def e2 : COct := basis 2
def e3 : COct := basis 3
def e4 : COct := basis 4
def e5 : COct := basis 5
def e6 : COct := basis 6
def e7 : COct := basis 7

/-- Explicit octonion multiplication for Gürsey–Günaydin's Fano cycle `(1243657)`
    with positive oriented triples `(123), (246), (435), (367), (651), (572), (714)`. -/
def mul (x y : COct) : COct
  | 0 => x 0 * y 0 - x 1 * y 1 - x 2 * y 2 - x 3 * y 3 -
         x 4 * y 4 - x 5 * y 5 - x 6 * y 6 - x 7 * y 7
  | 1 => x 0 * y 1 + x 1 * y 0 + (x 2 * y 3 - x 3 * y 2) +
         (x 6 * y 5 - x 5 * y 6) + (x 4 * y 7 - x 7 * y 4)
  | 2 => x 0 * y 2 + x 2 * y 0 + (x 3 * y 1 - x 1 * y 3) +
         (x 4 * y 6 - x 6 * y 4) + (x 5 * y 7 - x 7 * y 5)
  | 3 => x 0 * y 3 + x 3 * y 0 + (x 1 * y 2 - x 2 * y 1) +
         (x 5 * y 4 - x 4 * y 5) + (x 6 * y 7 - x 7 * y 6)
  | 4 => x 0 * y 4 + x 4 * y 0 + (x 6 * y 2 - x 2 * y 6) +
         (x 3 * y 5 - x 5 * y 3) + (x 7 * y 1 - x 1 * y 7)
  | 5 => x 0 * y 5 + x 5 * y 0 + (x 4 * y 3 - x 3 * y 4) +
         (x 1 * y 6 - x 6 * y 1) + (x 7 * y 2 - x 2 * y 7)
  | 6 => x 0 * y 6 + x 6 * y 0 + (x 2 * y 4 - x 4 * y 2) +
         (x 7 * y 3 - x 3 * y 7) + (x 5 * y 1 - x 1 * y 5)
  | 7 => x 0 * y 7 + x 7 * y 0 + (x 3 * y 6 - x 6 * y 3) +
         (x 2 * y 5 - x 5 * y 2) + (x 1 * y 4 - x 4 * y 1)

scoped instance : Mul COct := ⟨mul⟩
scoped instance : One COct := ⟨e0⟩

/-- Octonion conjugation `w ↦ w₀ - ∑ e_A w_A` (fixes `ℂ`-scalars, negates `e₁..e₇`). -/
def octConj (x : COct) : COct :=
  fun i => if i = 0 then x 0 else -x i

/-- Split-basis longitudinal idempotents `u₀ = ½(1 + i e₇)`, `u₀* = ½(1 - i e₇)`. -/
def u0 : COct := (1 / 2 : ℂ) • (e0 + Complex.I • e7)
def u0Star : COct := (1 / 2 : ℂ) • (e0 - Complex.I • e7)

/-- Split-basis transverse quark/antiquark units `uₙ = ½(eₙ + i eₙ₊₃)`, `uₙ* = ½(eₙ - i eₙ₊₃)`. -/
def u1 : COct := (1 / 2 : ℂ) • (e1 + Complex.I • e4)
def u2 : COct := (1 / 2 : ℂ) • (e2 + Complex.I • e5)
def u3 : COct := (1 / 2 : ℂ) • (e3 + Complex.I • e6)

def u1Star : COct := (1 / 2 : ℂ) • (e1 - Complex.I • e4)
def u2Star : COct := (1 / 2 : ℂ) • (e2 - Complex.I • e5)
def u3Star : COct := (1 / 2 : ℂ) • (e3 - Complex.I • e6)

private lemma mul_def (x y : COct) : x * y = mul x y := rfl
private lemma one_def : (1 : COct) = e0 := rfl

/-! ### 1. Gürsey–Günaydin Split-Basis Algebra (1973 Eq. 3, 1974 Eq. 2.10a–c) -/

theorem split_idempotents :
    u0 * u0 = u0 ∧ u0Star * u0Star = u0Star ∧
    u0 * u0Star = 0 ∧ u0Star * u0 = 0 ∧
    u0 + u0Star = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · ext k; fin_cases k <;>
      simp [mul_def, one_def, mul, u0, u0Star, e0, e7, basis] <;>
      ring_nf <;> simp [Complex.I_sq] <;> ring

theorem split_peirce_u1 :
    u0 * u1 = u1 ∧ u1 * u0Star = u1 ∧ u1 * u0 = 0 ∧ u0Star * u1 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · ext k; fin_cases k <;>
      simp [mul_def, mul, u0, u0Star, u1, e0, e1, e4, e7, basis] <;>
      ring_nf <;> simp [Complex.I_sq] <;> ring

theorem split_peirce_u2 :
    u0 * u2 = u2 ∧ u2 * u0Star = u2 ∧ u2 * u0 = 0 ∧ u0Star * u2 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · ext k; fin_cases k <;>
      simp [mul_def, mul, u0, u0Star, u2, e0, e2, e5, e7, basis] <;>
      ring_nf <;> simp [Complex.I_sq] <;> ring

theorem split_peirce_u3 :
    u0 * u3 = u3 ∧ u3 * u0Star = u3 ∧ u3 * u0 = 0 ∧ u0Star * u3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · ext k; fin_cases k <;>
      simp [mul_def, mul, u0, u0Star, u3, e0, e3, e6, e7, basis] <;>
      ring_nf <;> simp [Complex.I_sq] <;> ring

theorem split_cross_products :
    u1 * u2 = u3Star ∧ u2 * u3 = u1Star ∧ u3 * u1 = u2Star ∧
    u1 * u1 = 0 ∧ u2 * u2 = 0 ∧ u3 * u3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · ext k; fin_cases k <;>
      simp [mul_def, mul, u1, u2, u3, u1Star, u2Star, u3Star,
        e1, e2, e3, e4, e5, e6, basis] <;>
      ring_nf <;> simp [Complex.I_sq] <;> ring

theorem split_car_relations :
    u1 * u1Star = -u0 ∧ u2 * u2Star = -u0 ∧ u3 * u3Star = -u0 ∧
    u1Star * u1 = -u0Star ∧ u2Star * u2 = -u0Star ∧ u3Star * u3 = -u0Star ∧
    u1 * u2Star = 0 ∧ u2 * u3Star = 0 ∧ u3 * u1Star = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · ext k; fin_cases k <;>
      simp [mul_def, mul, u0, u0Star, u1, u2, u3, u1Star, u2Star, u3Star,
        e0, e1, e2, e3, e4, e5, e6, e7, basis] <;>
      ring_nf <;> simp [Complex.I_sq] <;> ring

/-! ### 2. Gürsey Triple-Product Charge Conjugation (1974 Eq. 2.16 & 3.16) -/

/-- Nested triple-product involution `Γ_H(x) = -e₁ * (e₂ * (e₃ * x))`. -/
def gammaH (x : COct) : COct := -(e1 * (e2 * (e3 * x)))

/-- Exact component formula: `Γ_H` fixes `e₀..e₃` and negates `e₄..e₇`. -/
theorem gammaH_eq_eta44 (x : COct) (k : Fin 8) :
    gammaH x k = if k.val < 4 then x k else -x k := by
  fin_cases k <;> simp [gammaH, mul_def, mul, e1, e2, e3, basis]

/-- `Γ_H(x) = -e₁ (e₂ (e₃ x))` is an exact involution on all of `ℂ ⊗ 𝕆` (Gürsey 1974 Eq. 2.16). -/
theorem gammaH_involutive (x : COct) : gammaH (gammaH x) = x := by
  ext k
  rw [gammaH_eq_eta44, gammaH_eq_eta44]
  split_ifs <;> simp

theorem gammaH_on_split_basis :
    gammaH u0 = u0Star ∧ gammaH u1 = u1Star ∧ gammaH u2 = u2Star ∧ gammaH u3 = u3Star := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · ext k; rw [gammaH_eq_eta44]; fin_cases k <;>
      simp [u0, u0Star, u1, u1Star, u2, u2Star, u3, u3Star,
        e0, e1, e2, e3, e4, e5, e6, e7, basis] <;> ring

/-! ### 3. Associated Complex Octonion & Color-Singlet Projections (1973 Eqs. 5, 10; 1974 Eqs. 5.1, 5.2) -/

/-- Associated complex octonion `ω = c₀ u₀* + ∑ cₙ uₙ*` satisfies `ω² = c₀ ω`
    and `2 ω₀ = c₀` (Günaydin–Gürsey 1973 Eqs. 5 & 10). -/
theorem assoc_complex_oct_sq_and_scalar (c0 c1 c2 c3 : ℂ) :
    (c0 • u0Star + c1 • u1Star + c2 • u2Star + c3 • u3Star) *
    (c0 • u0Star + c1 • u1Star + c2 • u2Star + c3 • u3Star) =
      c0 • (c0 • u0Star + c1 • u1Star + c2 • u2Star + c3 • u3Star) ∧
    2 * (c0 • u0Star + c1 • u1Star + c2 • u2Star + c3 • u3Star) 0 = c0 := by
  constructor
  · ext k; fin_cases k <;>
      simp [mul_def, mul, u0Star, u1Star, u2Star, u3Star,
        e0, e1, e2, e3, e4, e5, e6, e7, basis] <;>
      ring_nf <;> simp [Complex.I_sq] <;> ring
  · simp [u0Star, u1Star, u2Star, u3Star, e0, e1, e2, e3, e4, e5, e6, e7, basis]
    ring

/-- Longitudinal `q q̄` meson color-singlet projection (Gürsey 1974 Eq. 5.1):
    `-(u₀ (Q Q̄)) = (a₁ b₁ + a₂ b₂ + a₃ b₃) u₀`. -/
theorem meson_singlet_projection (a1 a2 a3 b1 b2 b3 : ℂ) :
    -(u0 * ((a1 • u1 + a2 • u2 + a3 • u3) * (b1 • u1Star + b2 • u2Star + b3 • u3Star))) =
      (a1 * b1 + a2 * b2 + a3 * b3) • u0 := by
  ext k; fin_cases k <;>
    simp [mul_def, mul, u0, u1, u2, u3, u1Star, u2Star, u3Star,
      e0, e1, e2, e3, e4, e5, e6, e7, basis] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

/-- Longitudinal `q q q` baryon color-singlet projection via the exact Levi-Civita
    determinant `ε_{nmℓ}` (Gürsey 1974 Eq. 5.2, on the `u₀*` sheet for `uₙ` triplets). -/
theorem baryon_singlet_projection (a1 a2 a3 b1 b2 b3 c1 c2 c3 : ℂ) :
    -(u0Star * (((a1 • u1 + a2 • u2 + a3 • u3) * (b1 • u1 + b2 • u2 + b3 • u3)) *
                (c1 • u1 + c2 • u2 + c3 • u3))) =
      (a1 * (b2 * c3 - b3 * c2) + a2 * (b3 * c1 - b1 * c3) + a3 * (b1 * c2 - b2 * c1)) • u0Star := by
  ext k; fin_cases k <;>
    simp [mul_def, mul, u0Star, u1, u2, u3,
      e0, e1, e2, e3, e4, e5, e6, e7, basis] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

/-! ### 4. Left-Without-Right Unitarity (Gürsey 1974 Eq. 4.16a–b) -/

/-- Gürsey's `2×2` octonionic matrix `V = !![e₁, e₂; e₄, e₅]` (scaled by `√2`). -/
def gurseyV (i j : Fin 2) : COct :=
  match i.val, j.val with
  | 0, 0 => e1
  | 0, 1 => e2
  | 1, 0 => e4
  | _, _ => e5

theorem gurseyV_left_unitary :
    (∑ k : Fin 2, octConj (gurseyV k 0) * gurseyV k 0) = (2 : ℂ) • e0 ∧
    (∑ k : Fin 2, octConj (gurseyV k 1) * gurseyV k 1) = (2 : ℂ) • e0 ∧
    (∑ k : Fin 2, octConj (gurseyV k 0) * gurseyV k 1) = 0 ∧
    (∑ k : Fin 2, octConj (gurseyV k 1) * gurseyV k 0) = 0 := by
  simp only [Fin.sum_univ_two, gurseyV]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext m; fin_cases m <;>
      simp [mul_def, mul, octConj, e0, e1, e4, basis] <;> ring
  · ext m; fin_cases m <;>
      simp [mul_def, mul, octConj, e0, e2, e5, basis] <;> ring
  · ext m; fin_cases m <;>
      simp [mul_def, mul, octConj, e1, e2, e4, e5, basis]
  · ext m; fin_cases m <;>
      simp [mul_def, mul, octConj, e1, e2, e4, e5, basis]

theorem gurseyV_right_nonunitary :
    (∑ k : Fin 2, gurseyV 0 k * octConj (gurseyV 1 k)) = (-2 : ℂ) • e7 ∧
    (∑ k : Fin 2, gurseyV 0 k * octConj (gurseyV 1 k)) ≠ 0 := by
  have heq : (∑ k : Fin 2, gurseyV 0 k * octConj (gurseyV 1 k)) = (-2 : ℂ) • e7 := by
    ext m; fin_cases m <;>
      simp [mul_def, mul, gurseyV, octConj, e1, e2, e4, e5, e7, basis, Fin.sum_univ_two];
      ring
  refine ⟨heq, ?_⟩
  intro h0
  rw [heq] at h0
  have h7 := congrFun h0 7
  simp [e7, basis] at h7

/-! ### 5. Quark/Baryon Number `U(1)` Action (Günaydin–Gürsey 1973 Eq. 29a–b) -/

/-- `U(1)` rotation in the `(e₀, e₇)` plane: `c(β) = cos(β/2) e₀ + sin(β/2) e₇`. -/
def u1Rotor (β : ℝ) : COct :=
  (Real.cos (β / 2) : ℂ) • e0 + (Real.sin (β / 2) : ℂ) • e7

theorem u1_baryon_action (β : ℝ) :
    (u1Rotor β * u0) * octConj (u1Rotor β) = u0 ∧
    (u1Rotor β * u1) * octConj (u1Rotor β) =
      Complex.exp (-Complex.I * (β : ℂ)) • u1 := by
  have hsc : Complex.cos ((β : ℂ) / 2) ^ 2 + Complex.sin ((β : ℂ) / 2) ^ 2 = 1 :=
    Complex.cos_sq_add_sin_sq ((β : ℂ) / 2)
  have hcos2 : Complex.cos ((β : ℂ) / 2) ^ 2 - Complex.sin ((β : ℂ) / 2) ^ 2 =
      Complex.cos (β : ℂ) := by
    have h1 := Complex.cos_two_mul ((β : ℂ) / 2)
    rw [show (2 : ℂ) * ((β : ℂ) / 2) = (β : ℂ) by ring] at h1
    linear_combination -h1 - hsc
  have hsin2 : 2 * Complex.sin ((β : ℂ) / 2) * Complex.cos ((β : ℂ) / 2) =
      Complex.sin (β : ℂ) := by
    have h1 := Complex.sin_two_mul ((β : ℂ) / 2)
    rw [show (2 : ℂ) * ((β : ℂ) / 2) = (β : ℂ) by ring] at h1
    exact h1.symm
  ring_nf at hsc hcos2 hsin2
  constructor
  · ext k; fin_cases k <;>
      simp [mul_def, mul, u1Rotor, octConj, u0, e0, e7, basis] <;>
      ring_nf
    all_goals
      try linear_combination (1 / 2 : ℂ) * hsc
      try linear_combination (1 / 2 : ℂ) * Complex.I * hsc
  · have hexp : Complex.exp (-Complex.I * (β : ℂ)) =
        Complex.cos (β : ℂ) - Complex.I * Complex.sin (β : ℂ) := by
      rw [show -Complex.I * (β : ℂ) = (-(β : ℂ)) * Complex.I by ring,
          Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
      ring
    rw [hexp]
    ext k; fin_cases k <;>
      simp [mul_def, mul, u1Rotor, octConj, u1, e0, e1, e4, e7, basis] <;>
      ring_nf <;> simp [Complex.I_sq]
    all_goals
      try ring
      try linear_combination (1 / 2 : ℂ) * hcos2 - (1 / 2 : ℂ) * Complex.I * hsin2
      try linear_combination (1 / 2 : ℂ) * Complex.I * hcos2 + (1 / 2 : ℂ) * hsin2

end COct

section
open scoped COct

/-! ### 6. Order-3 Parafermions (`q⁴ = 0`, Gürsey 1974 Eq. 6.4) -/

/-- Tensor product `ℂ ⊗ 𝕆 ⊗ Λ(ℂ³)` indexed by the 8 Grassmann monomials
    `0: 1, 1: a₁, 2: a₂, 3: a₁∧a₂, 4: a₃, 5: a₁∧a₃, 6: a₂∧a₃, 7: a₁∧a₂∧a₃`. -/
abbrev OctGrass := Fin 8 → COct

/-- Explicit multiplication on `ℂ ⊗ 𝕆 ⊗ Λ(ℂ³)` combining `COct.mul` with
    the exterior product on `a₁, a₂, a₃`. -/
def ogMul (x y : OctGrass) : OctGrass
  | 0 => x 0 * y 0
  | 1 => x 0 * y 1 + x 1 * y 0
  | 2 => x 0 * y 2 + x 2 * y 0
  | 3 => x 0 * y 3 + x 3 * y 0 + x 1 * y 2 - x 2 * y 1
  | 4 => x 0 * y 4 + x 4 * y 0
  | 5 => x 0 * y 5 + x 5 * y 0 + x 1 * y 4 - x 4 * y 1
  | 6 => x 0 * y 6 + x 6 * y 0 + x 2 * y 4 - x 4 * y 2
  | 7 => x 0 * y 7 + x 7 * y 0 + x 1 * y 6 + x 6 * y 1 -
         x 2 * y 5 - x 5 * y 2 + x 3 * y 4 + x 4 * y 3

/-- Gürsey's parafermi field `q = u₁ ⊗ a₁ + u₂ ⊗ a₂ + u₃ ⊗ a₃`. -/
def paraQuark : OctGrass
  | 1 => COct.u1
  | 2 => COct.u2
  | 4 => COct.u3
  | _ => 0

/-- **Order-3 Parafermion Theorem (Gürsey 1974 Eq. 6.4)**:
    `q³ ≠ 0` (color-singlet baryon amplitude `-3 u₀* ⊗ a₁∧a₂∧a₃`), while `q⁴ = 0`. -/
theorem paraQuark_order3_nilpotent :
    let q2 := ogMul paraQuark paraQuark
    let q3 := ogMul q2 paraQuark
    let q4 := ogMul q3 paraQuark
    q3 ≠ 0 ∧ q4 = 0 := by
  intro q2 q3 q4
  constructor
  · intro h0
    have h70 : q3 7 0 = 0 := congrFun (congrFun h0 7) 0
    simp [q3, q2, ogMul, paraQuark, COct.mul_def, COct.mul,
      COct.u1, COct.u2, COct.u3, COct.e1, COct.e2, COct.e3,
      COct.e4, COct.e5, COct.e6, COct.basis] at h70
    have hval : (-3 : ℂ) = 0 := by
      have h' := h70
      ring_nf at h'
      simp [Complex.I_sq] at h'
      linear_combination h'
    norm_num at hval
  · ext kg ko
    fin_cases kg <;>
      (simp [q4, q3, q2, ogMul, paraQuark, COct.mul_def, COct.mul];
       try (fin_cases ko <;> simp))

end

#print axioms COct.split_idempotents
#print axioms COct.split_peirce_u1
#print axioms COct.split_peirce_u2
#print axioms COct.split_peirce_u3
#print axioms COct.split_cross_products
#print axioms COct.split_car_relations
#print axioms COct.gammaH_on_split_basis
#print axioms COct.gammaH_eq_eta44
#print axioms COct.gammaH_involutive
#print axioms COct.assoc_complex_oct_sq_and_scalar
#print axioms COct.meson_singlet_projection
#print axioms COct.baryon_singlet_projection
#print axioms COct.gurseyV_left_unitary
#print axioms COct.gurseyV_right_nonunitary
#print axioms COct.u1_baryon_action
#print axioms paraQuark_order3_nilpotent

end InfoGeometry.Superalgebra.GurseyGunaydin1973_1974
