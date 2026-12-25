/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Canonical.DeterminantLineBundleBridge

open Matrix

section QuillenPatchingMetricAndBismutFreedConnection

def spectralZetaAbove {N : ℕ} (lam : Fin N → ℝ) (a s : ℝ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => a < lam i), (lam i) ^ (-s)

def spectralZetaDerivZero {N : ℕ} (lam : Fin N → ℝ) (a : ℝ) : ℝ :=
  -∑ i ∈ Finset.univ.filter (fun i => a < lam i), Real.log (lam i)

def regDetAbove {N : ℕ} (lam : Fin N → ℝ) (a : ℝ) : ℝ :=
  Real.exp (-spectralZetaDerivZero lam a)

theorem spectralZetaAbove_hasDerivAt_zero {N : ℕ} (lam : Fin N → ℝ)
    (hpos : ∀ i : Fin N, 0 < lam i) (a : ℝ) :
    HasDerivAt (spectralZetaAbove lam a) (spectralZetaDerivZero lam a) 0 := by
  unfold spectralZetaAbove spectralZetaDerivZero
  rw [← Finset.sum_neg_distrib]
  refine HasDerivAt.fun_sum fun i _ => ?_
  have hfun : (fun s : ℝ => (lam i) ^ (-s)) =
      fun s : ℝ => Real.exp (Real.log (lam i) * (-s)) := by
    funext s
    rw [Real.rpow_def_of_pos (hpos i)]
  rw [hfun]
  have hlin : HasDerivAt (fun s : ℝ => Real.log (lam i) * (-s)) (-Real.log (lam i)) 0 := by
    simpa [mul_neg, mul_one] using (hasDerivAt_neg (0 : ℝ)).const_mul (Real.log (lam i))
  have hexp := hlin.exp
  simpa [mul_zero, Real.exp_zero, one_mul] using hexp

theorem regDetAbove_eq_prod {N : ℕ} (lam : Fin N → ℝ)
    (hpos : ∀ i : Fin N, 0 < lam i) (a : ℝ) :
    regDetAbove lam a = ∏ i ∈ Finset.univ.filter (fun i => a < lam i), lam i := by
  unfold regDetAbove spectralZetaDerivZero
  rw [neg_neg, Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ => Real.exp_log (hpos i)

theorem regDetAbove_cutoff_split {N : ℕ} (lam : Fin N → ℝ)
    (hpos : ∀ i : Fin N, 0 < lam i) {a b : ℝ} (hab : a ≤ b) :
    regDetAbove lam a =
      regDetAbove lam b *
        ∏ i ∈ Finset.univ.filter (fun i => a < lam i ∧ lam i ≤ b), lam i := by
  rw [regDetAbove_eq_prod lam hpos a, regDetAbove_eq_prod lam hpos b]
  let Sb := Finset.univ.filter (fun i : Fin N => b < lam i)
  let Sab := Finset.univ.filter (fun i : Fin N => a < lam i ∧ lam i ≤ b)
  have hdisj : Disjoint Sb Sab := by
    rw [Finset.disjoint_filter]
    intro i _ h1 h2
    linarith [h2.2]
  have hunion : Sb ∪ Sab = Finset.univ.filter (fun i : Fin N => a < lam i) := by
    ext i
    simp only [Sb, Sab, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (h1 | ⟨h1, _⟩)
      · exact lt_of_le_of_lt hab h1
      · exact h1
    · intro ha
      rcases lt_or_ge b (lam i) with hb | hb
      · exact Or.inl hb
      · exact Or.inr ⟨ha, hb⟩
  rw [← Finset.prod_union hdisj, hunion]

theorem quillenMetric_cutoff_invariant {N : ℕ} (lam : Fin N → ℝ)
    (hpos : ∀ i : Fin N, 0 < lam i) {a b : ℝ} (hab : a ≤ b)
    {ga gb : ℝ}
    (hmetric_ratio : gb = ga * ∏ i ∈ Finset.univ.filter (fun i => a < lam i ∧ lam i ≤ b), lam i) :
    ga * regDetAbove lam a = gb * regDetAbove lam b := by
  rw [regDetAbove_cutoff_split lam hpos hab, hmetric_ratio]
  ring

def bismutFreedOmega {N : ℕ} (lam dlam : Fin N → ℝ) (a s : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i ∈ Finset.univ.filter (fun i => a < lam i),
    (lam i) ^ (-(s + 1)) * dlam i

theorem bismutFreed_zeta_variation {N : ℕ} (lam dlam : Fin N → ℝ)
    (a s : ℝ) :
    (-s * ∑ i ∈ Finset.univ.filter (fun i => a < lam i), (lam i) ^ (-(s + 1)) * dlam i) =
      -2 * s * bismutFreedOmega lam dlam a s := by
  unfold bismutFreedOmega
  ring

theorem bismutFreed_unitarity_deriv_zero {N : ℕ} (lam dlam : Fin N → ℝ)
    (hpos : ∀ i : Fin N, 0 < lam i) (a : ℝ) :
    HasDerivAt (fun s : ℝ => s * bismutFreedOmega lam dlam a s)
      ((1 / 2 : ℝ) * ∑ i ∈ Finset.univ.filter (fun i => a < lam i), (lam i)⁻¹ * dlam i) 0 := by
  unfold bismutFreedOmega
  have hfun : (fun s : ℝ => s * ((1 / 2 : ℝ) * ∑ i ∈ Finset.univ.filter (fun i => a < lam i),
        (lam i) ^ (-(s + 1)) * dlam i)) =
      fun s : ℝ => ∑ i ∈ Finset.univ.filter (fun i => a < lam i),
        s * ((1 / 2 : ℝ) * (Real.exp (Real.log (lam i) * (-(s + 1))) * dlam i)) := by
    funext s
    rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.rpow_def_of_pos (hpos i)]
    ring
  rw [hfun, Finset.mul_sum]
  refine HasDerivAt.fun_sum fun i _ => ?_
  let f : ℝ → ℝ := fun s => (1 / 2 : ℝ) * (Real.exp (Real.log (lam i) * (-(s + 1))) * dlam i)
  have hf0 : f 0 = (1 / 2 : ℝ) * ((lam i)⁻¹ * dlam i) := by
    dsimp [f]
    rw [zero_add, mul_neg_one, Real.exp_neg, Real.exp_log (hpos i)]
  have hf_deriv : DifferentiableAt ℝ f 0 := by
    dsimp [f]
    fun_prop
  have hid : HasDerivAt (fun s : ℝ => s) (1 : ℝ) 0 := hasDerivAt_id (0 : ℝ)
  have hprod : HasDerivAt (fun s : ℝ => s * f s) (1 * f 0 + 0 * deriv f 0) 0 :=
    hid.mul hf_deriv.hasDerivAt
  rw [zero_mul, one_mul, add_zero, hf0] at hprod
  exact hprod

theorem bismutFreedConnection_cutoff_invariant {N : ℕ} (trWindow : Fin N → ℝ)
    {a b : ℝ} (hab : a ≤ b) (lam : Fin N → ℝ) {connA connB : ℝ}
    (hconn_diff : connB = connA +
      ∑ i ∈ Finset.univ.filter (fun i => a < lam i ∧ lam i ≤ b), trWindow i) :
    connA + (∑ i ∈ Finset.univ.filter (fun i => a < lam i), trWindow i) =
      connB + (∑ i ∈ Finset.univ.filter (fun i => b < lam i), trWindow i) := by
  let Sb := Finset.univ.filter (fun i : Fin N => b < lam i)
  let Sab := Finset.univ.filter (fun i : Fin N => a < lam i ∧ lam i ≤ b)
  have hdisj : Disjoint Sb Sab := by
    rw [Finset.disjoint_filter]
    intro i _ h1 h2
    linarith [h2.2]
  have hunion : Sb ∪ Sab = Finset.univ.filter (fun i : Fin N => a < lam i) := by
    ext i
    simp only [Sb, Sab, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (h1 | ⟨h1, _⟩)
      · exact lt_of_le_of_lt hab h1
      · exact h1
    · intro ha
      rcases lt_or_ge b (lam i) with hb | hb
      · exact Or.inl hb
      · exact Or.inr ⟨ha, hb⟩
  rw [← hunion, Finset.sum_union hdisj, hconn_diff]
  dsimp [Sb, Sab]
  ring

end QuillenPatchingMetricAndBismutFreedConnection

section CollapsedComplexAndAnalyticTorsion

def collapsedTwoTerm {m₁ m₂ : ℕ}
    (T₀ : Matrix (Fin m₁) (Fin m₁) ℂ) (T₁ : Matrix (Fin m₂) (Fin m₂) ℂ) :
    Matrix (Fin m₁ ⊕ Fin m₂) (Fin m₁ ⊕ Fin m₂) ℂ :=
  Matrix.fromBlocks T₀ 0 0 (T₁ᴴ)

theorem collapsedTwoTerm_torsion_factorization {m₁ m₂ : ℕ}
    (T₀ : Matrix (Fin m₁) (Fin m₁) ℂ) (T₁ : Matrix (Fin m₂) (Fin m₂) ℂ) :
    (collapsedTwoTerm T₀ T₁).det = T₀.det * star (T₁.det) ∧
      ((collapsedTwoTerm T₀ T₁)ᴴ * collapsedTwoTerm T₀ T₁).det =
        (T₀ᴴ * T₀).det * (T₁ * T₁ᴴ).det := by
  unfold collapsedTwoTerm
  refine ⟨?_, ?_⟩
  · rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_conjTranspose]
  · rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
    simp only [Matrix.conjTranspose_zero, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    rw [Matrix.det_fromBlocks_zero₁₂]

end CollapsedComplexAndAnalyticTorsion

section PfaffianSquareRootAndWittenHolonomy

def skew2Pfaffian (A : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  A 0 1

def skew4Pfaffian (A : Matrix (Fin 4) (Fin 4) ℂ) : ℂ :=
  A 0 1 * A 2 3 - A 0 2 * A 1 3 + A 0 3 * A 1 2

theorem skew2_pfaffian_sq_eq_det {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : Aᵀ = -A) :
    skew2Pfaffian A ^ 2 = A.det := by
  have h00 : A 0 0 = 0 := by
    have h := congrFun (congrFun hA 0) 0
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
    have h2 : (2 : ℂ) * A 0 0 = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have h11 : A 1 1 = 0 := by
    have h := congrFun (congrFun hA 1) 1
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
    have h2 : (2 : ℂ) * A 1 1 = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have h10 : A 1 0 = -A 0 1 := by
    have h := congrFun (congrFun hA 0) 1
    simpa [Matrix.transpose_apply, Matrix.neg_apply] using h
  rw [Matrix.det_fin_two, h00, h11, h10]
  unfold skew2Pfaffian
  ring

def blockDiag4 (T₁ T₂ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![T₁ 0 0, T₁ 0 1, 0, 0;
     T₁ 1 0, T₁ 1 1, 0, 0;
     0, 0, T₂ 0 0, T₂ 0 1;
     0, 0, T₂ 1 0, T₂ 1 1]

theorem skew4Pfaffian_blockDiag_mul (T₁ T₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    skew4Pfaffian (blockDiag4 T₁ T₂) = skew2Pfaffian T₁ * skew2Pfaffian T₂ := by
  unfold skew4Pfaffian skew2Pfaffian blockDiag4
  simp

def apsXi (η : ℝ) (h : ℕ) : ℝ :=
  (η + (h : ℝ)) / 2

def detHolonomy (ξ : ℝ) : ℂ :=
  Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ))

def pfaffHolonomy (ξ : ℝ) : ℂ :=
  Complex.exp (-Real.pi * Complex.I * (ξ : ℂ))

theorem pfaffHolonomy_sq_eq_detHolonomy (ξ : ℝ) :
    pfaffHolonomy ξ ^ 2 = detHolonomy ξ := by
  unfold pfaffHolonomy detHolonomy
  rw [sq, ← Complex.exp_add]
  congr 1
  ring

theorem holonomy_unitary (ξ : ℝ) :
    ‖detHolonomy ξ‖ = 1 ∧ ‖pfaffHolonomy ξ‖ = 1 := by
  unfold detHolonomy pfaffHolonomy
  refine ⟨?_, ?_⟩
  · rw [show -2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) =
        ((-2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  · rw [show -(Real.pi : ℂ) * Complex.I * (ξ : ℂ) =
        ((-Real.pi * ξ : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _

theorem witten_global_anomaly_holonomy (ξ : ℝ) (k : ℤ) :
    detHolonomy (ξ + (k : ℝ)) = detHolonomy ξ ∧
      pfaffHolonomy (ξ + 2 * (k : ℝ)) = pfaffHolonomy ξ ∧
      pfaffHolonomy (ξ + 1) = -pfaffHolonomy ξ := by
  refine ⟨?_, ?_, ?_⟩
  · unfold detHolonomy
    rw [Complex.ofReal_add, mul_add, Complex.exp_add,
      show -2 * (Real.pi : ℂ) * Complex.I * ((k : ℝ) : ℂ) =
        ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · unfold pfaffHolonomy
    rw [show ((ξ + 2 * (k : ℝ) : ℝ) : ℂ) = (ξ : ℂ) + 2 * ((k : ℝ) : ℂ) by push_cast; ring,
      mul_add, Complex.exp_add,
      show -(Real.pi : ℂ) * Complex.I * (2 * ((k : ℝ) : ℂ)) =
        ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · unfold pfaffHolonomy
    rw [Complex.ofReal_add, Complex.ofReal_one, mul_add, mul_one, Complex.exp_add,
      show -(Real.pi : ℂ) * Complex.I = -(Real.pi * Complex.I) by ring,
      Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one, mul_neg_one]

end PfaffianSquareRootAndWittenHolonomy

section RiemannSurfacesConformalAnomalyAndSpinStructures

def bostJolicoeurCoeff (n : ℚ) : ℚ :=
  6 * n * (n - 1) + 1

theorem bostJolicoeur_serre_duality (n : ℚ) :
    bostJolicoeurCoeff (1 - n) = bostJolicoeurCoeff n := by
  unfold bostJolicoeurCoeff
  ring

theorem bostJolicoeur_special_weights :
    bostJolicoeurCoeff 0 = 1 ∧
      bostJolicoeurCoeff (1 / 2) = -(1 / 2) ∧
      bostJolicoeurCoeff 2 = 13 ∧
      bostJolicoeurCoeff (-1) = 13 ∧
      bostJolicoeurCoeff (3 / 2) = 11 / 2 := by
  unfold bostJolicoeurCoeff
  norm_num

theorem bosonic_string_critical_dimension (D : ℕ) :
    (D : ℚ) * bostJolicoeurCoeff 0 - 2 * bostJolicoeurCoeff 2 = 0 ↔ D = 26 := by
  unfold bostJolicoeurCoeff
  norm_num
  constructor
  · intro h
    have hQ : (D : ℚ) = 26 := by linarith
    exact_mod_cast hQ
  · rintro rfl
    norm_num

theorem superstring_critical_dimension (D : ℕ) :
    (D : ℚ) * bostJolicoeurCoeff 0 - (D : ℚ) * bostJolicoeurCoeff (1 / 2) -
        2 * bostJolicoeurCoeff 2 + 2 * bostJolicoeurCoeff (3 / 2) = 0 ↔
      D = 10 := by
  unfold bostJolicoeurCoeff
  constructor
  · intro h
    have hQ : (D : ℚ) = 10 := by linarith
    exact_mod_cast hQ
  · rintro rfl
    norm_num

abbrev H1TorusMod2 := ZMod 2 × ZMod 2

def sympMod2 (x y : H1TorusMod2) : ZMod 2 :=
  x.1 * y.2 + x.2 * y.1

def spinQ_PP (x : H1TorusMod2) : ZMod 2 :=
  x.1 + x.2 + x.1 * x.2

def spinQ_PA (x : H1TorusMod2) : ZMod 2 :=
  x.1 + x.1 * x.2

def spinQ_AP (x : H1TorusMod2) : ZMod 2 :=
  x.2 + x.1 * x.2

def spinQ_AA (x : H1TorusMod2) : ZMod 2 :=
  x.1 * x.2

def arfGenus1 (q : H1TorusMod2 → ZMod 2) : ZMod 2 :=
  q (1, 0) * q (0, 1)

theorem torus_spinStructures_quadratic_refinement :
    (∀ x y : H1TorusMod2, spinQ_PP (x + y) - spinQ_PP x - spinQ_PP y = sympMod2 x y) ∧
      (∀ x y : H1TorusMod2, spinQ_PA (x + y) - spinQ_PA x - spinQ_PA y = sympMod2 x y) ∧
      (∀ x y : H1TorusMod2, spinQ_AP (x + y) - spinQ_AP x - spinQ_AP y = sympMod2 x y) ∧
      (∀ x y : H1TorusMod2, spinQ_AA (x + y) - spinQ_AA x - spinQ_AA y = sympMod2 x y) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (rintro ⟨x1, x2⟩ ⟨y1, y2⟩;
      fin_cases x1 <;> fin_cases x2 <;> fin_cases y1 <;> fin_cases y2 <;> rfl)

theorem torus_spinStructures_arf_classification :
    arfGenus1 spinQ_PP = 1 ∧
      arfGenus1 spinQ_PA = 0 ∧
      arfGenus1 spinQ_AP = 0 ∧
      arfGenus1 spinQ_AA = 0 := by
  refine ⟨rfl, rfl, rfl, rfl⟩

def modS_Mod2 (x : H1TorusMod2) : H1TorusMod2 :=
  (x.2, x.1)

def modT_Mod2 (x : H1TorusMod2) : H1TorusMod2 :=
  (x.1 + x.2, x.2)

theorem torus_spinStructures_modular_orbits :
    (∀ x : H1TorusMod2, spinQ_PP (modS_Mod2 x) = spinQ_PP x ∧
        spinQ_PP (modT_Mod2 x) = spinQ_PP x) ∧
      (∀ x : H1TorusMod2, spinQ_PA (modS_Mod2 x) = spinQ_AP x) ∧
      (∀ x : H1TorusMod2, spinQ_AA (modT_Mod2 x) = spinQ_AP x) ∧
      (∀ x : H1TorusMod2, spinQ_PA (modT_Mod2 x) = spinQ_PA x) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (rintro ⟨x1, x2⟩; fin_cases x1 <;> fin_cases x2 <;> first | rfl | exact ⟨rfl, rfl⟩)

theorem modular_differential_fourth_power_invariance
    {a b c d : ℤ} (hSL : a * d - b * c = 1) {τ : ℂ}
    (hcd : (c : ℂ) * τ + (d : ℂ) ≠ 0) :
    HasDerivAt (fun z : ℂ => ((a : ℂ) * z + (b : ℂ)) / ((c : ℂ) * z + (d : ℂ)))
      (1 / ((c : ℂ) * τ + (d : ℂ)) ^ 2) τ ∧
      (((1 / ((c : ℂ) * τ + (d : ℂ))) ^ 2) ^ 2) /
        (1 / ((c : ℂ) * τ + (d : ℂ)) ^ 2) ^ 2 = 1 := by
  have hnum : HasDerivAt (fun z : ℂ => (a : ℂ) * z + (b : ℂ)) (a : ℂ) τ := by
    simpa using ((hasDerivAt_id τ).const_mul (a : ℂ)).add_const (b : ℂ)
  have hden : HasDerivAt (fun z : ℂ => (c : ℂ) * z + (d : ℂ)) (c : ℂ) τ := by
    simpa using ((hasDerivAt_id τ).const_mul (c : ℂ)).add_const (d : ℂ)
  have hquot := hnum.div hden hcd
  have hdetC : (a : ℂ) * (d : ℂ) - (b : ℂ) * (c : ℂ) = 1 := by
    exact_mod_cast hSL
  refine ⟨?_, ?_⟩
  · convert hquot using 1
    field_simp [hcd]
    linear_combination -hdetC
  · field_simp [hcd]

def flatBundleHolonomyPhase (s t : ℤ) (u v : ℝ) : ℂ :=
  (-1 : ℂ) ^ (s + t + s * t) *
    Complex.exp (Real.pi * Complex.I * ((s : ℝ) * v - (t : ℝ) * u))

theorem flatBundleHolonomyPhase_root_of_unity {N : ℕ} (hN : N ≠ 0)
    (s t p q : ℤ) :
    let u : ℝ := (p : ℝ) / (N : ℝ)
    let v : ℝ := (q : ℝ) / (N : ℝ)
    flatBundleHolonomyPhase s t u v ^ (2 * N) = 1 := by
  intro u v
  unfold flatBundleHolonomyPhase
  rw [mul_pow]
  have hsign : ((-1 : ℂ) ^ (s + t + s * t)) ^ (2 * N) = 1 := by
    rw [← zpow_natCast, ← zpow_mul,
      show (s + t + s * t) * ((2 * N : ℕ) : ℤ) =
        (2 : ℤ) * ((s + t + s * t) * (N : ℤ)) by push_cast; ring,
      zpow_mul]
    norm_num
  have hexp : Complex.exp (Real.pi * Complex.I * ((s : ℝ) * v - (t : ℝ) * u)) ^ (2 * N) = 1 := by
    rw [← Complex.exp_nat_mul]
    have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    have harg : ((2 * N : ℕ) : ℂ) *
        (Real.pi * Complex.I * ((s : ℝ) * v - (t : ℝ) * u)) =
        ((s * q - t * p : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      dsimp [u, v]
      push_cast
      field_simp [hNC]
    rw [harg]
    exact Complex.exp_int_mul_two_pi_mul_I (s * q - t * p)
  rw [hsign, hexp, one_mul]

theorem spinStructure_holonomy_ratio_order_four (s t p q : ℤ) :
    let u : ℝ := (p : ℝ) / 2
    let v : ℝ := (q : ℝ) / 2
    flatBundleHolonomyPhase s t u v ^ 4 = 1 := by
  simpa using flatBundleHolonomyPhase_root_of_unity (N := 2) (by norm_num) s t p q

end RiemannSurfacesConformalAnomalyAndSpinStructures

section StringOrientationAndPontryaginLambda

theorem doubleBundle_chern_from_spinLambda
    {c1Pfaff_V c1Pfaff_0 lamV p1V : ℤ} (dimV : ℤ)
    (hp1 : p1V = 2 * lamV)
    (hpfaff : 2 * c1Pfaff_V - dimV * c1Pfaff_0 = 2 * lamV) :
    let c1Det_V := 2 * c1Pfaff_V
    let c1Det_0 := 2 * c1Pfaff_0
    c1Det_V - dimV * c1Det_0 / 2 = p1V := by
  intro c1Det_V c1Det_0
  have hdiv : dimV * (2 * c1Pfaff_0) / 2 = dimV * c1Pfaff_0 := by
    rw [show dimV * (2 * c1Pfaff_0) = (dimV * c1Pfaff_0) * 2 by ring]
    exact Int.mul_ediv_cancel _ (by norm_num)
  dsimp [c1Det_V, c1Det_0]
  rw [hdiv]
  linarith [hp1, hpfaff]

end StringOrientationAndPontryaginLambda

section NoncommWitnesses

theorem mat2C_detLine_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A := by
  refine ⟨!![0, 1; 1, 0], !![1, 0; 0, -1], ?_⟩
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h01
  norm_num at h01

theorem mat4C_detLine_noncomm_witness :
    ∃ A B : Matrix (Fin 4) (Fin 4) ℂ, A * B ≠ B * A := by
  refine ⟨Matrix.of (fun i j => if i = 0 ∧ j = 1 then 1 else 0),
    Matrix.of (fun i j => if i = 1 ∧ j = 0 then 1 else 0), ?_⟩
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp [Matrix.mul_apply] at h00

theorem matSumC_detLine_noncomm_witness :
    ∃ A B : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ, A * B ≠ B * A := by
  refine ⟨Matrix.of (fun i j => match i, j with | .inl 0, .inl 1 => 1 | _, _ => 0),
    Matrix.of (fun i j => match i, j with | .inl 1, .inl 0 => 1 | _, _ => 0), ?_⟩
  intro h
  have h00 := congrFun (congrFun h (.inl 0)) (.inl 0)
  simp [Matrix.mul_apply, Fintype.sum_sum_type] at h00

end NoncommWitnesses

end InfoGeometry.Canonical.DeterminantLineBundleBridge
