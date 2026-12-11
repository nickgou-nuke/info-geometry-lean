/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic
import InfoGeometry.Canonical.RelativisticFMD5Graded
import InfoGeometry.OperatorAlgebra.WeylWeightBalance

set_option autoImplicit false

/-!
# Dilaton Mass Closure: Dimensional Guard & Strong Weight-0 Casimir

This module combines the finite matrix weight-grading results from the Relativistic
FMD audit with independent dimensional and mass-shell calculations:

1. **Dimensional Separation (`dim_ℝ g_{+2} = 4 < 5`) & Bosonic 5D Null-Cone Lift:**
   * No linear injection maps `ℝ⁵ →ₗ[ℝ] ℝ⁴`, blocking naive 5-momentum lifts inside the
     4-dimensional translation grade `g_{+2}` of `4D` superconformal algebras `su(2,2|𝒩)`;
   * Embedding `(p, m₀ e^{-φ})` into `ℝ^{1,4}` equates the 5D null condition
     `minkEta5 P P = 0` directly to the weak constraint `weakDilatonMassShell p φ m₀ = 0`
     and equivalently to the strong Casimir `strongDilatonCasimir p φ m₀ = 0`.
2. **Differential Verification of Strong Weight-0 Casimir vs. Weak Weight-`-2` Shell:**
   * Along the 1-parameter dilaton orbit `λ ↦ (e^{-λ} p, φ + λ)`,
     `strongDilatonCasimir` has identically zero derivative `0` everywhere off-shell, whereas
     `weakDilatonMassShell` has derivative `-2 * weakDilatonMassShell p φ m₀` (non-zero at
     `p = 0, φ = 0, m₀ = 1` where `deriv = 2 ≠ 0`).
3. **Four-Dimensional Abelian Blocks Inside the Finite 5-Graded `M₆(ℝ)` Carrier:**
   * Embeds `M₂(ℝ) ≅ ℝ⁴` faithfully into `g_{+2}` (`blockP2`) and `g_{-2}` (`blockK2`),
     proving abelian bracket closure, algebraic grade-reversing conjugation by `invOp6`, and
     injectivity. This does not identify those blocks with generators of a standard conformal
     Lie algebra or identify `invOp6` with spacetime `conformalInv`.
-/

noncomputable section

namespace InfoGeometry.Canonical.FiveGradedDilatonMassClosure

open Matrix
open InfoGeometry.Canonical.RelativisticFMD5Graded
open InfoGeometry.OperatorAlgebra.WeylWeightBalance

/-! ## 1. Dimensional Separation (`dim g_{+2} = 4 < 5`) & 5D Null-Cone Bridge -/

/-- No injective `ℝ`-linear map embeds 5D momentum space into 4D translation space `ℝ⁴`. -/
theorem no_linear_inj_fin5_to_fin4 :
    ¬ ∃ f : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ), Function.Injective f := by
  rintro ⟨f, hf⟩
  have hle := LinearMap.finrank_le_finrank_of_injective hf
  simp at hle

/-- 5D `(+, -, -, -, -)` Minkowski pairing on `Fin 5 → ℝ`. -/
def minkEta5 (P Q : Fin 5 → ℝ) : ℝ :=
  P 0 * Q 0 - P 1 * Q 1 - P 2 * Q 2 - P 3 * Q 3 - P 4 * Q 4

/-- Bosonic `5D` lift `(p₀, p₁, p₂, p₃, m₀ e^{-φ})` separating `so(2,5)` null rays from
`4D` Stückelberg mass. -/
def lift4Dto5D (p : Fin 4 → ℝ) (φ m₀ : ℝ) : Fin 5 → ℝ :=
  ![p 0, p 1, p 2, p 3, m₀ * Real.exp (-φ)]

theorem minkEta5_lift4Dto5D_eq_weak (p : Fin 4 → ℝ) (φ m₀ : ℝ) :
    minkEta5 (lift4Dto5D p φ m₀) (lift4Dto5D p φ m₀) =
      weakDilatonMassShell p φ m₀ := by
  dsimp [minkEta5, lift4Dto5D, weakDilatonMassShell, minkEta]
  have he : Real.exp (-φ) * Real.exp (-φ) = Real.exp (-2 * φ) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    p 0 * p 0 - p 1 * p 1 - p 2 * p 2 - p 3 * p 3 -
        m₀ * Real.exp (-φ) * (m₀ * Real.exp (-φ))
        = (p 0 * p 0 - p 1 * p 1 - p 2 * p 2 - p 3 * p 3) -
            m₀ ^ 2 * (Real.exp (-φ) * Real.exp (-φ)) := by ring
    _ = _ := by rw [he]

theorem minkEta5_lift4Dto5D_zero_iff_strong (p : Fin 4 → ℝ) (φ m₀ : ℝ) :
    minkEta5 (lift4Dto5D p φ m₀) (lift4Dto5D p φ m₀) = 0 ↔
      strongDilatonCasimir p φ m₀ = 0 := by
  rw [minkEta5_lift4Dto5D_eq_weak, strongDilatonCasimir_zero_iff_weak_zero]

/-! ## 2. Infinitesimal Dilaton Commutator: Strong Weight-0 vs. Weak Weight-`-2` -/

/-- Exact strong weight-0 Casimir invariance along the dilaton orbit (`D(C₀) = 0` off-shell). -/
theorem strongDilatonCasimir_hasDerivAt_zero (p : Fin 4 → ℝ) (φ m₀ : ℝ) :
    HasDerivAt
      (fun lam => strongDilatonCasimir (dilatonScaleX (-lam) p) (φ + lam) m₀) 0 0 := by
  have hfn :
      (fun lam => strongDilatonCasimir (dilatonScaleX (-lam) p) (φ + lam) m₀) =
        fun _ => strongDilatonCasimir p φ m₀ := by
    funext lam
    exact strongDilatonCasimir_dilaton_invariant lam φ m₀ p
  rw [hfn]
  exact hasDerivAt_const 0 (strongDilatonCasimir p φ m₀)

/-- Infinitesimal scaling of the weak mass-shell constraint (`D(W) = -2 W`), vanishing only
on-shell. -/
theorem weakDilatonMassShell_hasDerivAt (p : Fin 4 → ℝ) (φ m₀ : ℝ) :
    HasDerivAt
      (fun lam => weakDilatonMassShell (dilatonScaleX (-lam) p) (φ + lam) m₀)
      (-2 * weakDilatonMassShell p φ m₀) 0 := by
  have hfn :
      (fun lam => weakDilatonMassShell (dilatonScaleX (-lam) p) (φ + lam) m₀) =
        fun lam => Real.exp (-2 * lam) * weakDilatonMassShell p φ m₀ := by
    funext lam
    exact weakDilatonMassShell_dilaton_weight lam φ m₀ p
  rw [hfn]
  have hlin : HasDerivAt (fun lam : ℝ => (-2 : ℝ) * lam) ((-2 : ℝ) * 1) 0 :=
    (hasDerivAt_id (0 : ℝ)).const_mul (-2 : ℝ)
  have hexp : HasDerivAt (fun lam : ℝ => Real.exp ((-2 : ℝ) * lam))
      (Real.exp ((-2 : ℝ) * 0) * ((-2 : ℝ) * 1)) 0 :=
    (Real.hasDerivAt_exp ((-2 : ℝ) * 0)).comp 0 hlin
  have hmul := hexp.mul_const (weakDilatonMassShell p φ m₀)
  convert hmul using 1
  simp only [mul_zero, Real.exp_zero, one_mul, mul_one]

/-- Off-shell counterexample proving `D(P² - m₀² e^{-2φ}) ≠ 0` at `p = 0, φ = 0, m₀ = 1`. -/
theorem weakDilatonMassShell_offShell_deriv_ne_zero :
    deriv (fun lam => weakDilatonMassShell (dilatonScaleX (-lam) 0) (0 + lam) 1) 0 = 2 ∧
    deriv (fun lam => weakDilatonMassShell (dilatonScaleX (-lam) 0) (0 + lam) 1) 0 ≠ 0 := by
  have hweak : weakDilatonMassShell (0 : Fin 4 → ℝ) 0 1 = -1 := by
    simp [weakDilatonMassShell, minkEta]
  have hd := (weakDilatonMassShell_hasDerivAt (0 : Fin 4 → ℝ) 0 1).deriv
  rw [hweak] at hd
  have hval : deriv (fun lam => weakDilatonMassShell (dilatonScaleX (-lam) 0) (0 + lam) 1) 0 = 2 := by
    linarith [hd]
  exact ⟨hval, by rw [hval]; norm_num⟩

/-! ## 3. Full 4D Translation & Special-Conformal Blocks in 5-Graded `M₆(ℝ)` -/

/-- Faithful embedding of `M₂(ℝ) ≅ ℝ⁴` into the `g_{+2}` translation block (rows `{0,1}`, cols `{4,5}`). -/
def blockP2 (A : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 4 => A 0 0
    | 0, 5 => A 0 1
    | 1, 4 => A 1 0
    | 1, 5 => A 1 1
    | _, _ => 0

/-- Faithful embedding of `M₂(ℝ) ≅ ℝ⁴` into the `g_{-2}` special-conformal block (rows `{4,5}`, cols `{0,1}`). -/
def blockK2 (B : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 4, 0 => B 0 0
    | 4, 1 => B 0 1
    | 5, 0 => B 1 0
    | 5, 1 => B 1 1
    | _, _ => 0

theorem blockP2_hasGrade (A : Matrix (Fin 2) (Fin 2) ℝ) :
    HasFiveGrade FiveGrade.p2 (blockP2 A) := by
  dsimp [HasFiveGrade, lieBracket6, dilatonOp6, blockP2, FiveGrade.weight]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

theorem blockK2_hasGrade (B : Matrix (Fin 2) (Fin 2) ℝ) :
    HasFiveGrade FiveGrade.m2 (blockK2 B) := by
  dsimp [HasFiveGrade, lieBracket6, dilatonOp6, blockK2, FiveGrade.weight]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

theorem blockP2_comm_zero (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ) :
    lieBracket6 (blockP2 A₁) (blockP2 A₂) = 0 :=
  hasFiveGrade_p2_comm_zero (blockP2_hasGrade A₁) (blockP2_hasGrade A₂)

theorem blockK2_comm_zero (B₁ B₂ : Matrix (Fin 2) (Fin 2) ℝ) :
    lieBracket6 (blockK2 B₁) (blockK2 B₂) = 0 :=
  hasFiveGrade_m2_comm_zero (blockK2_hasGrade B₁) (blockK2_hasGrade B₂)

theorem invOp6_conj_blockP2 (A : Matrix (Fin 2) (Fin 2) ℝ) :
    invOp6 * blockP2 A * invOp6 = blockK2 A := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [invOp6, blockP2, blockK2, Matrix.mul_apply, Fin.sum_univ_six]

theorem blockP2_injective : Function.Injective blockP2 := by
  intro A B h
  ext i j
  fin_cases i <;> fin_cases j
  · exact congrArg (fun M : Matrix (Fin 6) (Fin 6) ℝ => M 0 4) h
  · exact congrArg (fun M : Matrix (Fin 6) (Fin 6) ℝ => M 0 5) h
  · exact congrArg (fun M : Matrix (Fin 6) (Fin 6) ℝ => M 1 4) h
  · exact congrArg (fun M : Matrix (Fin 6) (Fin 6) ℝ => M 1 5) h

private def fgMatA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => if i = 0 ∧ j = 0 then 1 else 0

private def fgMatB : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0

theorem fgMat_noncomm : fgMatA * fgMatB ≠ fgMatB * fgMatA := by
  intro h
  have h01 := congr_fun (congr_fun h 0) 1
  simp [fgMatA, fgMatB, Matrix.mul_apply, Fin.sum_univ_two] at h01

end InfoGeometry.Canonical.FiveGradedDilatonMassClosure
