/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Physics.FMDWeylHeisenbergSymplectic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Jacobi `Sp(2, ℝ) ⋉ H₃` Semidirect Action and Siegel Right Half-Plane on FMD Gaussians

This module formalizes the squeezing and canonical transformation group `Sp(2, ℝ) ≅ SL(2, ℝ)`
acting simultaneously on 3D phase space `(r, p)` inside `WeylHeisenberg3D` and on the complex
FMD Gaussian width parameter `a` in the Siegel right half-plane `{a : ℂ | 0 < a.re}`:

1. **`Sp(2, ℝ) ≅ SL(2, ℝ)` Canonical Phase-Space Action (`Sp2Mat`, `whSp2Action`)**:
   - Linear symplectic maps `(r, p) ↦ (α r + β p, γ r + δ p)` transform `symplecticOmega`
     by `g.det = α δ - β γ`.
   - When `g.det = 1`, `whSp2Action g` is an exact group automorphism of `WeylHeisenberg3D`
     forming the Jacobi group `Sp(2, ℝ) ⋉ H₃`, and the diagonal exponential `sp2DiagExp lam`
     coincides identically with `whSqueeze lam` (`scaleGaussian`).
2. **Siegel Right Half-Plane Action (`siegelAction`)**:
   - Fractional linear transformation `a ↦ (α a + i β) / (-i γ a + δ)` preserves `0 < a.re`
     whenever `g.det = 1`, satisfies `(siegelAction g a).re = a.re / Complex.normSq (siegelDenom g a)`,
     and restricts on `sp2DiagExp lam` to `a ↦ exp(2 lam) * a`.
3. **Complex Overlap Algebraic Core (Honest Scope)**:
   - Establishes `0 < (fmdOverlapDenom a₁ a₂).re` (`fmdOverlapDenom a₁ a₂ = star a₁ + a₂ ≠ 0`)
     and Hermitian conjugation symmetry of `fmdOverlapExponent`. Evaluation of general distinct
     complex 3D Lebesgue overlap integrals remains a separate analytic target.
-/

set_option autoImplicit false

namespace InfoGeometry.Physics.FMDJacobiSp2SiegelAction

open scoped BigOperators
open InfoGeometry.Physics.FMDWeylHeisenbergSymplectic

noncomputable section

/-- Real `2×2` symplectic matrix `[[α, β], [γ, δ]]` acting on `(r, p)` pairs. -/
@[ext]
structure Sp2Mat where
  α : ℝ
  β : ℝ
  γ : ℝ
  δ : ℝ

/-- Determinant `α δ - β γ` of `Sp2Mat`. -/
def Sp2Mat.det (g : Sp2Mat) : ℝ :=
  g.α * g.δ - g.β * g.γ

/-- Identity `2×2` symplectic matrix. -/
def sp2One : Sp2Mat :=
  ⟨1, 0, 0, 1⟩

/-- Multiplication of `2×2` symplectic matrices. -/
def sp2Mul (g₁ g₂ : Sp2Mat) : Sp2Mat :=
  ⟨g₁.α * g₂.α + g₁.β * g₂.γ,
   g₁.α * g₂.β + g₁.β * g₂.δ,
   g₁.γ * g₂.α + g₁.δ * g₂.γ,
   g₁.γ * g₂.β + g₁.δ * g₂.δ⟩

/-- Diagonal Cartan squeezing element `diag(e^λ, e^{-λ})` (`scaleGaussian`). -/
def sp2DiagExp (lam : ℝ) : Sp2Mat :=
  ⟨Real.exp lam, 0, 0, Real.exp (-lam)⟩

@[simp]
theorem sp2One_det : sp2One.det = 1 := by
  simp [Sp2Mat.det, sp2One]

theorem sp2Mul_det (g₁ g₂ : Sp2Mat) : (sp2Mul g₁ g₂).det = g₁.det * g₂.det := by
  dsimp [Sp2Mat.det, sp2Mul]
  ring

@[simp]
theorem sp2DiagExp_det (lam : ℝ) : (sp2DiagExp lam).det = 1 := by
  dsimp [Sp2Mat.det, sp2DiagExp]
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  ring

/-- Transformed position vector `g.α • r + g.β • p`. -/
def sp2PhaseR (g : Sp2Mat) (r p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => g.α * r i + g.β * p i

/-- Transformed momentum vector `g.γ • r + g.δ • p`. -/
def sp2PhaseP (g : Sp2Mat) (r p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => g.γ * r i + g.δ * p i

theorem symplecticOmega_sp2 (g : Sp2Mat) (r₁ p₁ r₂ p₂ : Fin 3 → ℝ) :
    symplecticOmega (sp2PhaseR g r₁ p₁) (sp2PhaseP g r₁ p₁)
      (sp2PhaseR g r₂ p₂) (sp2PhaseP g r₂ p₂) =
      g.det * symplecticOmega r₁ p₁ r₂ p₂ := by
  unfold symplecticOmega sp2PhaseR sp2PhaseP Sp2Mat.det
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- Semidirect action of `Sp2Mat` on `WeylHeisenberg3D`. -/
def whSp2Action (g : Sp2Mat) (x : WeylHeisenberg3D) : WeylHeisenberg3D :=
  ⟨sp2PhaseR g x.r x.p, sp2PhaseP g x.r x.p, x.θ⟩

theorem whSp2Action_mul_action (g₁ g₂ : Sp2Mat) (x : WeylHeisenberg3D) :
    whSp2Action (sp2Mul g₁ g₂) x = whSp2Action g₁ (whSp2Action g₂ x) := by
  refine WeylHeisenberg3D.ext ?_ ?_ rfl <;> funext i <;>
    dsimp [whSp2Action, sp2Mul, sp2PhaseR, sp2PhaseP] <;> ring

theorem whSp2Action_mul (g : Sp2Mat) (hdet : g.det = 1) (x y : WeylHeisenberg3D) :
    whSp2Action g (whMul x y) = whMul (whSp2Action g x) (whSp2Action g y) := by
  refine WeylHeisenberg3D.ext ?_ ?_ ?_
  · funext i
    dsimp [whSp2Action, whMul, sp2PhaseR]
    change g.α * (x.r i + y.r i) + g.β * (x.p i + y.p i) =
      (g.α * x.r i + g.β * x.p i) + (g.α * y.r i + g.β * y.p i)
    ring
  · funext i
    dsimp [whSp2Action, whMul, sp2PhaseP]
    change g.γ * (x.r i + y.r i) + g.δ * (x.p i + y.p i) =
      (g.γ * x.r i + g.δ * x.p i) + (g.γ * y.r i + g.δ * y.p i)
    ring
  · dsimp [whSp2Action, whMul]
    rw [symplecticOmega_sp2, hdet, one_mul]

theorem whSp2Action_diagExp (lam : ℝ) (x : WeylHeisenberg3D) :
    whSp2Action (sp2DiagExp lam) x = whSqueeze lam x := by
  refine WeylHeisenberg3D.ext ?_ ?_ rfl <;> funext i <;>
    simp [whSp2Action, whSqueeze, sp2DiagExp, sp2PhaseR, sp2PhaseP]

/-- Denominator `-i γ a + δ` of the Siegel right half-plane fractional linear action. -/
def siegelDenom (g : Sp2Mat) (a : ℂ) : ℂ :=
  -Complex.I * (g.γ : ℂ) * a + (g.δ : ℂ)

/-- Siegel right half-plane action `a ↦ (α a + i β) / (-i γ a + δ)`. -/
def siegelAction (g : Sp2Mat) (a : ℂ) : ℂ :=
  ((g.α : ℂ) * a + Complex.I * (g.β : ℂ)) / siegelDenom g a

@[simp]
theorem siegelDenom_re (g : Sp2Mat) (a : ℂ) :
    (siegelDenom g a).re = g.γ * a.im + g.δ := by
  simp [siegelDenom, Complex.mul_re, Complex.mul_im]

@[simp]
theorem siegelDenom_im (g : Sp2Mat) (a : ℂ) :
    (siegelDenom g a).im = -(g.γ * a.re) := by
  simp [siegelDenom, Complex.mul_re, Complex.mul_im]

theorem siegelDenom_normSq_pos {g : Sp2Mat} (hdet : g.det = 1) {a : ℂ} (ha : 0 < a.re) :
    0 < Complex.normSq (siegelDenom g a) := by
  rw [Complex.normSq_apply, siegelDenom_re, siegelDenom_im,
    show (g.γ * a.im + g.δ) * (g.γ * a.im + g.δ) + -(g.γ * a.re) * -(g.γ * a.re) =
      (g.γ * a.im + g.δ) ^ 2 + (g.γ * a.re) ^ 2 by ring]
  have hsq : 0 ≤ (g.γ * a.im + g.δ) ^ 2 + (g.γ * a.re) ^ 2 := by positivity
  rcases lt_or_eq_of_le hsq with hpos | hzero
  · exact hpos
  · exfalso
    have ha1 : 0 ≤ (g.γ * a.im + g.δ) ^ 2 := sq_nonneg _
    have ha2 : 0 ≤ (g.γ * a.re) ^ 2 := sq_nonneg _
    have h1 : (g.γ * a.im + g.δ) ^ 2 = 0 := by linarith
    have h2 : (g.γ * a.re) ^ 2 = 0 := by linarith
    have hγa : g.γ * a.re = 0 := sq_eq_zero_iff.mp h2
    have hγ : g.γ = 0 := (mul_eq_zero.mp hγa).resolve_right (ne_of_gt ha)
    have hδ0 : g.γ * a.im + g.δ = 0 := sq_eq_zero_iff.mp h1
    rw [hγ, zero_mul, zero_add] at hδ0
    dsimp [Sp2Mat.det] at hdet
    rw [hγ, hδ0, mul_zero, mul_zero, sub_zero] at hdet
    exact zero_ne_one hdet

theorem siegelDenom_ne_zero {g : Sp2Mat} (hdet : g.det = 1) {a : ℂ} (ha : 0 < a.re) :
    siegelDenom g a ≠ 0 :=
  Complex.normSq_pos.mp (siegelDenom_normSq_pos hdet ha)

theorem siegelAction_re {g : Sp2Mat} (hdet : g.det = 1) {a : ℂ} (_ha : 0 < a.re) :
    (siegelAction g a).re = a.re / Complex.normSq (siegelDenom g a) := by
  have hnumRe : ((g.α : ℂ) * a + Complex.I * (g.β : ℂ)).re = g.α * a.re := by
    simp [Complex.mul_re]
  have hnumIm : ((g.α : ℂ) * a + Complex.I * (g.β : ℂ)).im = g.α * a.im + g.β := by
    simp [Complex.mul_im]
  unfold siegelAction
  rw [Complex.div_re, hnumRe, hnumIm, siegelDenom_re, siegelDenom_im]
  have hcross : g.α * a.re * (g.γ * a.im + g.δ) + (g.α * a.im + g.β) * -(g.γ * a.re) =
      g.det * a.re := by
    dsimp [Sp2Mat.det]
    ring
  rw [← add_div, hcross, hdet, one_mul]

/-- The Siegel right half-plane `{a : ℂ | 0 < a.re}` is invariant under `Sp(2, ℝ)`. -/
theorem siegelAction_re_pos {g : Sp2Mat} (hdet : g.det = 1) {a : ℂ} (ha : 0 < a.re) :
    0 < (siegelAction g a).re := by
  rw [siegelAction_re hdet ha]
  exact div_pos ha (siegelDenom_normSq_pos hdet ha)

/-- On the diagonal Cartan element `diag(e^λ, e^{-λ})`, the Siegel action reproduces exact
    FMD width scaling `a ↦ exp(2λ) a`. -/
theorem siegelAction_diagExp (lam : ℝ) (a : ℂ) :
    siegelAction (sp2DiagExp lam) a = ((Real.exp (2 * lam) : ℝ) : ℂ) * a := by
  have hExp : Real.exp lam / Real.exp (-lam) = Real.exp (2 * lam) := by
    rw [div_eq_iff (Real.exp_ne_zero (-lam)), ← Real.exp_add]
    congr 1
    ring
  have hExpC : ((Real.exp lam : ℝ) : ℂ) / ((Real.exp (-lam) : ℝ) : ℂ) =
      ((Real.exp (2 * lam) : ℝ) : ℂ) := by
    exact_mod_cast hExp
  unfold siegelAction siegelDenom sp2DiagExp
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, add_zero, zero_add]
  rw [mul_div_right_comm, hExpC]

/-- Overlap width denominator `star a₁ + a₂` appearing in Gaussian wavepacket inner products. -/
def fmdOverlapDenom (a₁ a₂ : ℂ) : ℂ :=
  star a₁ + a₂

@[simp]
theorem fmdOverlapDenom_re (a₁ a₂ : ℂ) :
    (fmdOverlapDenom a₁ a₂).re = a₁.re + a₂.re := by
  simp [fmdOverlapDenom]

theorem fmdOverlapDenom_re_pos {a₁ a₂ : ℂ} (ha₁ : 0 < a₁.re) (ha₂ : 0 < a₂.re) :
    0 < (fmdOverlapDenom a₁ a₂).re := by
  rw [fmdOverlapDenom_re]
  linarith

theorem fmdOverlapDenom_ne_zero {a₁ a₂ : ℂ} (ha₁ : 0 < a₁.re) (ha₂ : 0 < a₂.re) :
    fmdOverlapDenom a₁ a₂ ≠ 0 := by
  intro h
  have hre : (fmdOverlapDenom a₁ a₂).re = 0 := by rw [h]; simp
  linarith [fmdOverlapDenom_re_pos ha₁ ha₂]

/-- Complex Gaussian overlap exponent `-(∑ᵢ (star b₁ᵢ - b₂ᵢ)²) / (2 (star a₁ + a₂))`. -/
def fmdOverlapExponent (a₁ : ℂ) (b₁ : Fin 3 → ℂ) (a₂ : ℂ) (b₂ : Fin 3 → ℂ) : ℂ :=
  -(∑ i : Fin 3, (star (b₁ i) - b₂ i) ^ 2) / (2 * fmdOverlapDenom a₁ a₂)

theorem fmdOverlapExponent_conj_symm (a₁ : ℂ) (b₁ : Fin 3 → ℂ) (a₂ : ℂ) (b₂ : Fin 3 → ℂ) :
    star (fmdOverlapExponent a₁ b₁ a₂ b₂) = fmdOverlapExponent a₂ b₂ a₁ b₁ := by
  unfold fmdOverlapExponent fmdOverlapDenom
  have hnum : star (-(∑ i : Fin 3, (star (b₁ i) - b₂ i) ^ 2)) =
      -(∑ i : Fin 3, (star (b₂ i) - b₁ i) ^ 2) := by
    rw [star_neg, star_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [star_pow, star_sub, star_star]
    ring
  have hden : star ((2 : ℂ) * (star a₁ + a₂)) = 2 * (star a₂ + a₁) := by
    rw [star_mul, star_add, star_star]
    norm_num
    ring
  rw [star_div₀, hnum, hden]

end

end InfoGeometry.Physics.FMDJacobiSp2SiegelAction
