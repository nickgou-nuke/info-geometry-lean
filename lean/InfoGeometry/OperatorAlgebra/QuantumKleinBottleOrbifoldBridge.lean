/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.OpCDCayleyDicksonCocycle
import InfoGeometry.OperatorAlgebra.ChiralKreinCayleyDicksonBridge
import InfoGeometry.OperatorAlgebra.TomitaMobiusKreinR3Bridge
import InfoGeometry.Canonical.NoncommCyclotomicGaloisBridge
import InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Quantum Klein Bottle, Torus Orbifolds, `SL(2, ℤ)` Metaplectic Braid, & `Pin⁺`/`Pin⁻` Duality (F21–F22)

This module formalizes **F21–F22** while deduplicating shared primitives against
`SplitAtomDoubling.Basic` (`Block2`), `TomitaMobiusKreinR3Bridge` (`gradeEps`, `bivectorK`),
`ChiralKreinCayleyDicksonBridge` (`sheetSwap`, `chiralDiag`),
`NoncommCyclotomicGaloisBridge` (`nilpUpper`, `invShear`, `CyclotomicData`,
`block2CyclotomicData2`, `invEpsUnit`, `sheetSwapUnit`, `opCyclotomic3OmegaUnit`),
`KleinCartanDeRhamArnoldBridge` (`weylMode`, `weylMode_mul_and_sdiff_bracket`,
`weylSymMode`, `weylSymMode_mul_and_sine_bracket`), and
`OpCDCayleyDicksonCocycle` (`mat2C_noncomm_witness`):

1. **Klein Bottle `π₁(K)` & `D_∞` Inside `Block2 A` and `(Block2 A)ˣ`**:
   - `glideMat u := chiralDiag u (-u)` (`glideMat_one_eq_gradeEps`),
     `transMat b := 1 + nilpUpper b` (`transMat_eq_matrix`),
     `invShear_eq_gradeEps_mul_transMat`.
   - Unit embeddings `glideUnit u` (`glideUnit_one_eq_invEpsUnit`) and `transUnit b` in `(Block2 A)ˣ`,
     with `kleinBottle_and_orbifold_in_block2`, `glideUnit_zpow`, `transUnit_zpow`, and
     exact injectivity criterion for the normal-form words `glideUnit u^m * transUnit b^k`
     in `kleinBottle_faithful_iff`.
2. **Quantum Torus Orbifolds, `SL(2, ℤ)` `S`/`T`, Metaplectic Braid (**F22**), & Falsification **F21**:**
   - `weyl_inv_right` and `quantumTorus_orbifolds_and_SL2Z` (`ℤ₂`, `S`, `T` preserve `g h = ζ h g`).
   - `sl2z_metaplectic_braid_iff` (**F22**): for `F_q(x, y) = (y⁻¹, q y x)` with central `q`,
     `F_q` preserves `x y = ζ y x`, `F_q³(g, h) = (q⁻² ζ g⁻¹, q² ζ⁻¹ h⁻¹)`, and `F_q³ = S² ↔ q² = ζ`,
     paired with `sl2z_bare_defect_eq_inner_gh` (`F₁³ = Ad_{gh} ∘ S²`).
   - `weylSymMode` (`KleinCartanDeRhamArnoldBridge.weylSymMode`) & `metaplecticT_pow_and_weylSymMode`
     (phase-free action of `T_q` on `q^{-m₁ m₂} g^{m₁} h^{m₂}`, bridging to
     `weylSymMode_mul_and_sine_bracket` via `weylSymMode_metaplecticT_sine_bracket`).
   - `signed_reflection_aut_iff_zeta_sq_one` & `signed_reflection_orientifold_and_phaseFlip`
     (generalized **F21** relation-preservation tests for any central sign `s`), specializing to `kleinBottle_aut_iff_zeta_sq_one`,
     `bare_det_neg_one_aut_iff_zeta_sq_one`, and `kleinBottle_orientifold_and_phaseFlip`.
3. **`Pin⁺` vs `Pin⁻` Reflection Duality (1D `Pin±(1)` vs 2D Cartan `𝔭 = span(S, K)`)**:
   - `pinPlus_vs_pinMinus_duality`, `pinPlus_vs_pinMinus_1D_and_2D`, and
     `pinPlus_vs_pinMinus_on_span_SK` over deduplicated `gradeEps`, `bivectorK`, and `sheetSwap`.
4. **Bridges to `weylMode` & `CyclotomicData` (`n = 2` vs `n = 3`)**:
   - `weylMode_sl2z_orbifold_preserve`, `weylMode_kleinBottle_aut_of_zeta_sq_one`,
     `weylMode_kleinBottle_orientifold_and_phaseFlip`, `weylMode_metaplectic_braid_preserve`.
   - `cyclotomicData2_kleinBottle_aut` & `block2_n2_kleinBottle_weylMode` (`n = 2`, `ζ² = 1` holds) vs
     `opCyclotomic3_omega_sq_ne_one`, `opCyclotomic3_kleinBottle_falsification`,
     `cyclotomicData3_kleinBottle_obstruction`, and `fin3OpCyclotomic3_f21_witness`
     (`n = 3`, `ω² ≠ 1` violates naive Klein-bottle generator-relation preservation **F21** unless the relation is reversed
     or phase-flipped).

### Scope Notes
- **Klein-bottle relation and normal words**: `kleinBottle_and_orbifold_in_block2` gives
  `glideUnit u * transUnit b * (glideUnit u)⁻¹ = (transUnit b)⁻¹` under `[u, b] = 0`, and
  `(transUnit b)⁻¹ = transUnit b ↔ (2 : ℤ) • b = 0`. Independently,
  `kleinBottle_faithful_iff` characterizes injectivity of `(m,k) ↦ glideUnit u^m * transUnit b^k`.
  Together these support a faithful Klein-bottle representation when the relation hypothesis and
  torsion conditions hold. This file does not formalize the group-presentation normal-form theorem
  or the induced homomorphism from `π₁(K)`. The quantum-torus F21 results check the image
  generators against the Weyl defining relation; they do not construct global
  automorphisms/anti-automorphisms of an arbitrary ambient ring `A`.
- **`det = -1` Torus Obstruction**: on `H₁(T²) = ℤ²`, both the bare orientation-reversing flip
  `(g, h⁻¹)` (`s = 1`) and the Klein-bottle glide-flip `(-g, h⁻¹)` (`s = -1`) act on the exponent
  lattice with `det = -1`, so both satisfy the same **F21** obstruction `(s g) h⁻¹ = ζ h⁻¹ (s g) ↔ ζ² = 1`,
  while `(-g = g) ↔ (2 : A) = 0` separates fixed `O`-planes (`s = 1`) from free Klein glides (`s = -1`).
- **`Ad_ε` vs `Ad_K` on `span(S, K)`**: `Ad_ε(X) = gradeEps * X * gradeEps` and
  `Ad_K(X) = bivectorK * X * (-bivectorK)` agree on the 1D subspace `sheetSwap` (`S ↦ -S`) but act
  with opposite signs on `bivectorK` (`K ↦ -K` vs `K ↦ +K`) across the full 2D Cartan subspace `span(S, K)`.
-/

noncomputable section

namespace InfoGeometry.OperatorAlgebra.QuantumKleinBottleOrbifoldBridge

open InfoGeometry.Algebra.FiniteSpin
open InfoGeometry.Clifford.SplitAtomDoubling
open InfoGeometry.Canonical.OpCDCayleyDicksonCocycle
open InfoGeometry.OperatorAlgebra.ChiralKreinCayleyDicksonBridge
open InfoGeometry.OperatorAlgebra.TomitaMobiusKreinR3Bridge
open InfoGeometry.Canonical.NoncommCyclotomicGaloisBridge
open InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge
open InfoGeometry.Canonical.AlbertCayleyDickson.SplitQuaternion (OpCyclotomic3)

open scoped InfoGeometry.Canonical.NoncommCyclotomicGaloisBridge

/-! ## T16 Non-Commutativity Witness on `Mat2C` & `Mat3C` -/

/-- Closed T16 non-commutativity witness for `Matrix (Fin 2) (Fin 2) ℂ` (`Mat2C`). -/
theorem mat2C_noncomm_witness :
    (J_plus : Matrix (Fin 2) (Fin 2) ℂ) * J_minus ≠ J_minus * J_plus :=
  InfoGeometry.Canonical.OpCDCayleyDicksonCocycle.mat2C_noncomm_witness

theorem mat2C_noncomm_exists :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A :=
  ⟨J_plus, J_minus, mat2C_noncomm_witness⟩

/-- Closed T16 non-commutativity witness for `Matrix (Fin 3) (Fin 3) ℂ` (`Mat3C`). -/
theorem mat3C_noncomm_exists :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℂ, A * B ≠ B * A := by
  refine ⟨!![(0 : ℂ), 1, 0; 0, 0, 0; 0, 0, 0], !![(0 : ℂ), 0, 0; 1, 0, 0; 0, 0, 0], ?_⟩
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_three] at h00

/-! ## Node 1: Klein Bottle `π₁(K)` & `D_∞` Inside `Block2 A` and `(Block2 A)ˣ` -/

section KleinBottleInBlock2

variable {A : Type*} [Ring A]

/-- Diagonal glide-reflection matrix `diag(u, -u)` on `Block2 A`, reusing `chiralDiag`. -/
def glideMat (u : A) : Block2 A := chiralDiag u (-u)

/-- Upper-triangular shear translation `1 + nilpUpper b = !![1, b; 0, 1]` on `Block2 A`. -/
def transMat (b : A) : Block2 A := 1 + nilpUpper b

@[simp] theorem glideMat_one_eq_gradeEps :
    (glideMat (1 : A) : Block2 A) = gradeEps := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [glideMat, chiralDiag, gradeEps, twisted]

theorem transMat_eq_matrix (b : A) :
    transMat b = !![(1 : A), b; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [transMat, nilpUpper]

theorem invShear_eq_gradeEps_mul_transMat (b : A) :
    invShear b = gradeEps * transMat b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [invShear, gradeEps, twisted, transMat, nilpUpper, Matrix.mul_apply, Fin.sum_univ_two]

@[simp] theorem invEps_mul_invShear_eq_transMat (b : A) :
    invEps * invShear b = transMat b := by
  rw [invEps_eq_gradeEps, invShear_eq_gradeEps_mul_transMat, ← Matrix.mul_assoc]
  have heps : (gradeEps : Block2 A) * gradeEps = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [gradeEps, twisted, Matrix.mul_apply, Fin.sum_univ_two]
  rw [heps, Matrix.one_mul]

/-- Glide reflection `glideMat (u : A)` as a unit in `(Block2 A)ˣ`. -/
def glideUnit (u : Aˣ) : (Block2 A)ˣ where
  val := glideMat (u : A)
  inv := glideMat (↑u⁻¹ : A)
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [glideMat, chiralDiag, Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [glideMat, chiralDiag, Matrix.mul_apply, Fin.sum_univ_two]

/-- Upper-triangular shear translation `transMat b` as a unit in `(Block2 A)ˣ`. -/
def transUnit (b : A) : (Block2 A)ˣ where
  val := transMat b
  inv := transMat (-b)
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [transMat, nilpUpper, Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [transMat, nilpUpper, Matrix.mul_apply, Fin.sum_univ_two]

@[simp] theorem glideUnit_val (u : Aˣ) :
    (glideUnit u : Block2 A) = glideMat (u : A) := rfl

@[simp] theorem glideUnit_inv_val (u : Aˣ) :
    ((glideUnit u)⁻¹ : (Block2 A)ˣ) = glideUnit u⁻¹ := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [glideUnit, glideMat, chiralDiag]

@[simp] theorem glideUnit_one_eq_invEpsUnit :
    (glideUnit (1 : Aˣ) : (Block2 A)ˣ) = invEpsUnit := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [glideUnit, glideMat, chiralDiag, invEpsUnit, invEps, gradeEps, twisted]

@[simp] theorem transUnit_val (b : A) :
    (transUnit b : Block2 A) = transMat b := rfl

@[simp] theorem transUnit_inv_eq (b : A) :
    (transUnit b)⁻¹ = transUnit (-b) :=
  Units.ext rfl

/-- Exact Klein-bottle and dihedral-orbifold laws in `(Block2 A)ˣ`:
1. Noncommutative conjugation `glideUnit u * transUnit b * (glideUnit u)⁻¹ = transUnit (-(u b u⁻¹))`.
2. Commutative `π₁(K)` specialization to `(transUnit b)⁻¹` when `[u, b] = 0`.
3. Involution criterion `glideUnit u * glideUnit u = 1 ↔ u * u = 1` (`D_∞` at `u = 1`).
4. Orientation-flip collapse `(transUnit b)⁻¹ = transUnit b ↔ (2 : ℤ) • b = 0`. -/
theorem kleinBottle_and_orbifold_in_block2 (u : Aˣ) (b : A) :
    (glideUnit u * transUnit b * (glideUnit u)⁻¹ : (Block2 A)ˣ) =
      transUnit (-((u : A) * b * (↑u⁻¹ : A))) ∧
    ((u : A) * b = b * (u : A) →
      glideUnit u * transUnit b * (glideUnit u)⁻¹ = (transUnit b)⁻¹) ∧
    (glideUnit u * glideUnit u = 1 ↔ u * u = 1) ∧
    ((transUnit b)⁻¹ = transUnit b ↔ (2 : ℤ) • b = 0) := by
  have hconj : glideUnit u * transUnit b * (glideUnit u)⁻¹ =
      transUnit (-((u : A) * b * (↑u⁻¹ : A))) := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [glideUnit, transUnit, glideMat, chiralDiag, transMat, nilpUpper,
        Matrix.mul_apply, Fin.sum_univ_two, mul_assoc]
  have hcomm : (u : A) * b = b * (u : A) →
      glideUnit u * transUnit b * (glideUnit u)⁻¹ = (transUnit b)⁻¹ := by
    intro hc
    apply Units.ext
    rw [hconj, hc, mul_assoc, Units.mul_inv, mul_one]
    rfl
  have hinv_iff : glideUnit u * glideUnit u = 1 ↔ u * u = 1 := by
    constructor
    · intro hEq
      apply Units.ext
      have h00 : ((glideUnit u * glideUnit u : (Block2 A)ˣ) : Block2 A) 0 0 =
          ((1 : (Block2 A)ˣ) : Block2 A) 0 0 :=
        congrArg (fun M : Block2 A => M 0 0) (congrArg Units.val hEq)
      simpa [glideUnit, glideMat, chiralDiag, Matrix.mul_apply, Fin.sum_univ_two] using h00
    · intro hu2
      have hu2' : (u : A) * (u : A) = 1 := by
        simpa [Units.val_mul] using congr_arg Units.val hu2
      apply Units.ext
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [glideUnit, glideMat, chiralDiag, Matrix.mul_apply, Fin.sum_univ_two, hu2']
  have h2b : (transUnit b)⁻¹ = transUnit b ↔ (2 : ℤ) • b = 0 := by
    have h2z : (2 : ℤ) • b = b + b := by
      rw [show (2 : ℤ) = 1 + 1 from rfl, add_zsmul, one_zsmul]
    constructor
    · intro hEq
      have h01 : (((transUnit b)⁻¹ : (Block2 A)ˣ) : Block2 A) 0 1 =
          ((transUnit b : (Block2 A)ˣ) : Block2 A) 0 1 :=
        congrArg (fun M : Block2 A => M 0 1) (congrArg Units.val hEq)
      simp only [transUnit_inv_eq, transUnit_val, transMat, nilpUpper,
        Matrix.add_apply, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
        zero_add, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h01
      rw [h2z]
      calc
        b + b = -b + b := by rw [h01]
        _ = 0 := neg_add_cancel b
    · intro h0
      rw [h2z] at h0
      have hb : -b = b := (eq_neg_of_add_eq_zero_left h0).symm
      apply Units.ext
      ext i j
      fin_cases i <;> fin_cases j <;> simp [transUnit, transMat, nilpUpper, hb]
  exact ⟨hconj, hcomm, hinv_iff, h2b⟩

theorem glideUnit_zpow (u : Aˣ) (m : ℤ) :
    ((glideUnit u ^ m : (Block2 A)ˣ) : Block2 A) =
      !![((u ^ m : Aˣ) : A), 0; 0, (((-u) ^ m : Aˣ) : A)] := by
  induction m using Int.induction_on with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
    rw [zpow_add_one, Units.val_mul, ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [glideUnit, glideMat, chiralDiag, zpow_add_one, Matrix.mul_apply, Fin.sum_univ_two]
  | pred n ih =>
    rw [zpow_sub_one, Units.val_mul, ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [glideUnit, glideMat, chiralDiag, zpow_sub_one,
        Matrix.mul_apply, Fin.sum_univ_two]

theorem transUnit_zpow (b : A) (k : ℤ) :
    ((transUnit b ^ k : (Block2 A)ˣ) : Block2 A) = !![(1 : A), k • b; 0, 1] := by
  induction k using Int.induction_on with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
    rw [zpow_add_one, Units.val_mul, ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [transUnit, transMat, nilpUpper, Matrix.mul_apply, Fin.sum_univ_two]
    noncomm_ring
  | pred n ih =>
    rw [zpow_sub_one, Units.val_mul, ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [transUnit, transMat, nilpUpper, sub_eq_add_neg,
        Matrix.mul_apply, Fin.sum_univ_two]
    noncomm_ring

/-- **Normal-word injectivity criterion**: the map `(m,k) ↦ glideUnit u^m * transUnit b^k`
from `ℤ × ℤ` into `(Block2 A)ˣ` is injective exactly under the stated torsion conditions.
When `[u,b] = 0`, `kleinBottle_and_orbifold_in_block2` supplies the Klein-bottle conjugation
relation; the group-presentation factorization is outside this theorem. -/
theorem kleinBottle_faithful_iff (u : Aˣ) (b : A) :
    (∀ m k : ℤ, glideUnit u ^ m * transUnit b ^ k = 1 → m = 0 ∧ k = 0) ↔
    ((∀ m : ℤ, u ^ m = 1 → (-u) ^ m = 1 → m = 0) ∧ (∀ k : ℤ, k • b = 0 → k = 0)) := by
  have hword : ∀ m k : ℤ,
      ((glideUnit u ^ m * transUnit b ^ k : (Block2 A)ˣ) : Block2 A) =
        !![((u ^ m : Aˣ) : A), ((u ^ m : Aˣ) : A) * (k • b); 0, (((-u) ^ m : Aˣ) : A)] := by
    intro m k
    rw [Units.val_mul, glideUnit_zpow, transUnit_zpow]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  constructor
  · intro hfaith
    refine ⟨fun m hu hnu => ?_, fun k hk => ?_⟩
    · have h1 : glideUnit u ^ m * transUnit b ^ (0 : ℤ) = 1 := by
        apply Units.ext
        rw [hword, hu, hnu]
        ext i j
        fin_cases i <;> fin_cases j <;> simp
      exact (hfaith m 0 h1).1
    · have h1 : glideUnit u ^ (0 : ℤ) * transUnit b ^ k = 1 := by
        apply Units.ext
        rw [hword, hk]
        ext i j
        fin_cases i <;> fin_cases j <;> simp
      exact (hfaith 0 k h1).2
  · rintro ⟨hu_tf, hb_tf⟩ m k hEq
    have hval := congr_arg Units.val hEq
    rw [hword] at hval
    have h00 : u ^ m = 1 :=
      Units.ext (by simpa using congrArg (fun M : Block2 A => M 0 0) hval)
    have h11 : (-u) ^ m = 1 :=
      Units.ext (by simpa using congrArg (fun M : Block2 A => M 1 1) hval)
    have h01 : ((u ^ m : Aˣ) : A) * (k • b) = 0 := by
      simpa using congrArg (fun M : Block2 A => M 0 1) hval
    have hm : m = 0 := hu_tf m h00 h11
    subst hm
    simp only [zpow_zero, Units.val_one, one_mul] at h01
    exact ⟨rfl, hb_tf k h01⟩

end KleinBottleInBlock2

/-! ## Node 2: Quantum Torus Orbifolds, `SL(2, ℤ)` Metaplectic Braid (**F22**), & Falsification **F21** -/

section QuantumTorusOrbifoldAndKlein

variable {A : Type*} [Ring A]

/-- Inverting the second Weyl generator `h ↦ h⁻¹` preserves `g h = ζ h g` in swapped form
`h⁻¹ g = ζ g h⁻¹` for any central `ζ`. -/
theorem weyl_inv_right {g h ζ : Aˣ}
    (hζ : ∀ x : A, (ζ : A) * x = x * (ζ : A))
    (hweyl : (g : A) * (h : A) = (ζ : A) * (h : A) * (g : A)) :
    (↑h⁻¹ : A) * (g : A) = (ζ : A) * (g : A) * (↑h⁻¹ : A) := by
  have h1 := congr_arg (fun t => (↑h⁻¹ : A) * t * (↑h⁻¹ : A)) hweyl
  have hl : (↑h⁻¹ : A) * ((g : A) * (h : A)) * (↑h⁻¹ : A) = (↑h⁻¹ : A) * (g : A) := by
    simp [mul_assoc]
  have hr : (↑h⁻¹ : A) * ((ζ : A) * (h : A) * (g : A)) * (↑h⁻¹ : A) =
      (ζ : A) * (g : A) * (↑h⁻¹ : A) := by
    calc
      (↑h⁻¹ : A) * ((ζ : A) * (h : A) * (g : A)) * (↑h⁻¹ : A)
          = ((↑h⁻¹ : A) * (ζ : A)) * (h : A) * (g : A) * (↑h⁻¹ : A) := by noncomm_ring
      _ = ((ζ : A) * (↑h⁻¹ : A)) * (h : A) * (g : A) * (↑h⁻¹ : A) := by rw [← hζ (↑h⁻¹ : A)]
      _ = (ζ : A) * ((↑h⁻¹ : A) * (h : A)) * (g : A) * (↑h⁻¹ : A) := by noncomm_ring
      _ = (ζ : A) * (g : A) * (↑h⁻¹ : A) := by rw [Units.inv_mul, mul_one]
  rw [hl, hr] at h1
  exact h1

/-- Orientation-preserving `ℤ₂` (`(g⁻¹, h⁻¹)`), `SL(2, ℤ)` `S` (`(h⁻¹, g)`), and `T` (`(g, g h)`)
transformations preserve `g h = ζ h g` unconditionally for all central `ζ`. -/
theorem quantumTorus_orbifolds_and_SL2Z {g h ζ : Aˣ}
    (hζ : ∀ x : A, (ζ : A) * x = x * (ζ : A))
    (hweyl : (g : A) * (h : A) = (ζ : A) * (h : A) * (g : A)) :
    ((↑g⁻¹ : A) * (↑h⁻¹ : A) = (ζ : A) * (↑h⁻¹ : A) * (↑g⁻¹ : A)) ∧
    ((↑h⁻¹ : A) * (g : A) = (ζ : A) * (g : A) * (↑h⁻¹ : A)) ∧
    ((g : A) * ((g : A) * (h : A)) = (ζ : A) * ((g : A) * (h : A)) * (g : A)) := by
  have hS := weyl_inv_right hζ hweyl
  have hZ2 : (↑g⁻¹ : A) * (↑h⁻¹ : A) = (ζ : A) * (↑h⁻¹ : A) * (↑g⁻¹ : A) := by
    have h1 := congr_arg (fun t => (↑g⁻¹ : A) * t * (↑g⁻¹ : A)) hS
    have hl : (↑g⁻¹ : A) * ((↑h⁻¹ : A) * (g : A)) * (↑g⁻¹ : A) = (↑g⁻¹ : A) * (↑h⁻¹ : A) := by
      simp [mul_assoc]
    have hr : (↑g⁻¹ : A) * ((ζ : A) * (g : A) * (↑h⁻¹ : A)) * (↑g⁻¹ : A) =
        (ζ : A) * (↑h⁻¹ : A) * (↑g⁻¹ : A) := by
      calc
        (↑g⁻¹ : A) * ((ζ : A) * (g : A) * (↑h⁻¹ : A)) * (↑g⁻¹ : A)
            = ((↑g⁻¹ : A) * (ζ : A)) * (g : A) * (↑h⁻¹ : A) * (↑g⁻¹ : A) := by noncomm_ring
        _ = ((ζ : A) * (↑g⁻¹ : A)) * (g : A) * (↑h⁻¹ : A) * (↑g⁻¹ : A) := by rw [← hζ (↑g⁻¹ : A)]
        _ = (ζ : A) * ((↑g⁻¹ : A) * (g : A)) * (↑h⁻¹ : A) * (↑g⁻¹ : A) := by noncomm_ring
        _ = (ζ : A) * (↑h⁻¹ : A) * (↑g⁻¹ : A) := by rw [Units.inv_mul, mul_one]
    rw [hl, hr] at h1
    exact h1
  have hT : (g : A) * ((g : A) * (h : A)) = (ζ : A) * ((g : A) * (h : A)) * (g : A) := by
    calc
      (g : A) * ((g : A) * (h : A))
          = (g : A) * ((ζ : A) * (h : A) * (g : A)) := by rw [hweyl]
      _ = ((g : A) * (ζ : A)) * (h : A) * (g : A) := by noncomm_ring
      _ = ((ζ : A) * (g : A)) * (h : A) * (g : A) := by rw [← hζ (g : A)]
      _ = (ζ : A) * ((g : A) * (h : A)) * (g : A) := by noncomm_ring
  exact ⟨hZ2, hS, hT⟩

/-- **Noncommutative Metaplectic Braid Relation (F22)**:
For `F_q = S ∘ T_q⁻¹` sending `(x, y) ↦ (y⁻¹, q y x)` (with central `q`):
1. The image pair after one step satisfies `x y = ζ y x`.
2. `F_q³(g, h) = (q⁻² ζ g⁻¹, q² ζ⁻¹ h⁻¹)`, so bare `q = 1` fails `(S T⁻¹)³ = S²`
   whenever `ζ ≠ 1` (yielding `Ad_{gh} ∘ S²` instead).
3. This braid relation on the generator pair holds on the nose iff `q² = ζ`.
This theorem checks the indicated generator relation; it does not construct a full group action
of `SL(2, ℤ)` on an arbitrary ambient ring. -/
theorem sl2z_metaplectic_braid_iff {g h ζ q : Aˣ}
    (hζ : ∀ x : A, (ζ : A) * x = x * (ζ : A))
    (hq : ∀ x : A, (q : A) * x = x * (q : A))
    (hweyl : (g : A) * (h : A) = (ζ : A) * (h : A) * (g : A)) :
    let step : Aˣ × Aˣ → Aˣ × Aˣ := fun p => (p.2⁻¹, q * p.2 * p.1)
    let p₁ := step (g, h)
    let p₃ := step (step p₁)
    ((p₁.1 : A) * (p₁.2 : A) = (ζ : A) * (p₁.2 : A) * (p₁.1 : A)) ∧
    (p₃ = (q⁻¹ * q⁻¹ * ζ * g⁻¹, q * q * ζ⁻¹ * h⁻¹)) ∧
    (p₃ = (g⁻¹, h⁻¹) ↔ q * q = ζ) := by
  have hζ_u : ∀ x : Aˣ, ζ * x = x * ζ := fun x => Units.ext (hζ (x : A))
  have hq_u : ∀ x : Aˣ, q * x = x * q := fun x => Units.ext (hq (x : A))
  have hq_inv : ∀ x : Aˣ, q⁻¹ * x = x * q⁻¹ := by
    intro x
    have := congr_arg (fun t => q⁻¹ * t * q⁻¹) (hq_u x)
    simpa [mul_assoc] using this.symm
  have hweyl_u : g * h = ζ * h * g := by
    apply Units.ext
    simpa [Units.val_mul] using hweyl
  have h_hg : h * g = ζ⁻¹ * g * h := by
    have := congr_arg (ζ⁻¹ * ·) hweyl_u
    simpa [mul_assoc] using this.symm
  have h_hghinv : h * g * h⁻¹ = ζ⁻¹ * g := by
    rw [h_hg, mul_assoc, mul_inv_cancel, mul_one]
  have hp1 : h⁻¹ * (q * h * g) = ζ * (q * h * g) * h⁻¹ := by
    have hq_hinv : h⁻¹ * q = q * h⁻¹ := (hq_u h⁻¹).symm
    calc
      h⁻¹ * (q * h * g) = (h⁻¹ * q) * h * g := by simp [mul_assoc]
      _ = q * (h⁻¹ * h) * g := by rw [hq_hinv]; simp [mul_assoc]
      _ = q * g := by rw [inv_mul_cancel, mul_one]
      _ = q * (ζ * (ζ⁻¹ * g)) := by simp
      _ = ζ * (q * (h * g * h⁻¹)) := by rw [← h_hghinv, ← mul_assoc, hq_u ζ, mul_assoc]
      _ = ζ * (q * h * g) * h⁻¹ := by simp [mul_assoc]
  have hp2_2 : q * (q * h * g) * h⁻¹ = q * q * ζ⁻¹ * g := by
    calc
      q * (q * h * g) * h⁻¹ = (q * q) * (h * g * h⁻¹) := by simp [mul_assoc]
      _ = q * q * ζ⁻¹ * g := by rw [h_hghinv]; simp [mul_assoc]
  have hp3_1 : (q * (q * h * g) * h⁻¹)⁻¹ = q⁻¹ * q⁻¹ * ζ * g⁻¹ := by
    rw [hp2_2]
    calc
      (q * q * ζ⁻¹ * g)⁻¹ = g⁻¹ * ζ * q⁻¹ * q⁻¹ := by simp [mul_inv_rev, mul_assoc]
      _ = ζ * g⁻¹ * q⁻¹ * q⁻¹ := by rw [← hζ_u g⁻¹]
      _ = ζ * (q⁻¹ * g⁻¹) * q⁻¹ := by rw [mul_assoc ζ g⁻¹ q⁻¹, ← hq_inv g⁻¹]
      _ = (ζ * q⁻¹) * (g⁻¹ * q⁻¹) := by simp [mul_assoc]
      _ = (q⁻¹ * ζ) * (q⁻¹ * g⁻¹) := by rw [hζ_u q⁻¹, ← hq_inv g⁻¹]
      _ = q⁻¹ * (ζ * q⁻¹) * g⁻¹ := by simp [mul_assoc]
      _ = q⁻¹ * (q⁻¹ * ζ) * g⁻¹ := by rw [hζ_u q⁻¹]
      _ = q⁻¹ * q⁻¹ * ζ * g⁻¹ := by simp [mul_assoc]
  have hp3_2 : q * (q * (q * h * g) * h⁻¹) * (q * h * g)⁻¹ = q * q * ζ⁻¹ * h⁻¹ := by
    rw [hp2_2]
    calc
      q * (q * q * ζ⁻¹ * g) * (q * h * g)⁻¹
          = q * (q * q * ζ⁻¹) * (h⁻¹ * q⁻¹) := by simp [mul_inv_rev, mul_assoc]
      _ = q * (q * q * ζ⁻¹) * (q⁻¹ * h⁻¹) := by rw [← hq_inv h⁻¹]
      _ = q * ((q * q * ζ⁻¹) * q⁻¹) * h⁻¹ := by simp [mul_assoc]
      _ = q * (q⁻¹ * (q * q * ζ⁻¹)) * h⁻¹ := by rw [← hq_inv (q * q * ζ⁻¹)]
      _ = q * q * ζ⁻¹ * h⁻¹ := by simp [mul_assoc]
  refine ⟨by simpa [Units.val_mul] using congr_arg Units.val hp1, Prod.ext hp3_1 hp3_2, ?_⟩
  constructor
  · intro hEq
    have h2 := congr_arg Prod.snd hEq
    dsimp only at h2
    rw [hp3_2] at h2
    have hmul := congr_arg (· * h) h2
    simp only [mul_assoc, inv_mul_cancel, mul_one] at hmul
    simpa [mul_assoc] using congr_arg (· * ζ) hmul
  · intro hqq
    apply Prod.ext
    · dsimp only
      rw [hp3_1, ← hqq]
      simp [mul_assoc]
    · dsimp only
      rw [hp3_2, hqq]
      simp

/-- At `q = 1`, `F₁³(g, h) = (ζ g⁻¹, ζ⁻¹ h⁻¹) = Ad_{g h}(g⁻¹, h⁻¹)` equals `S²` twisted by
inner conjugation by `g * h`. -/
theorem sl2z_bare_defect_eq_inner_gh {g h ζ : Aˣ}
    (hζ : ∀ x : A, (ζ : A) * x = x * (ζ : A))
    (hweyl : (g : A) * (h : A) = (ζ : A) * (h : A) * (g : A)) :
    (g * h) * g⁻¹ * (g * h)⁻¹ = ζ * g⁻¹ ∧
    (g * h) * h⁻¹ * (g * h)⁻¹ = ζ⁻¹ * h⁻¹ := by
  have hζ_u : ∀ x : Aˣ, ζ * x = x * ζ := fun x => Units.ext (hζ (x : A))
  have hweyl_u : g * h = ζ * h * g := Units.ext (by simpa [Units.val_mul] using hweyl)
  have h_hginv : h * g⁻¹ = ζ * g⁻¹ * h := by
    have := congr_arg (fun t => g⁻¹ * t * g⁻¹) hweyl_u
    simpa [mul_assoc, hζ_u g⁻¹] using this
  have h_hinvginv : h⁻¹ * g⁻¹ = ζ⁻¹ * g⁻¹ * h⁻¹ := by
    have hζ_inv : ∀ x : Aˣ, ζ⁻¹ * x = x * ζ⁻¹ := by
      intro x
      have := congr_arg (fun t => ζ⁻¹ * t * ζ⁻¹) (hζ_u x)
      simpa [mul_assoc] using this.symm
    have h1 := congr_arg Inv.inv hweyl_u
    simp only [mul_inv_rev, mul_assoc] at h1
    rw [h1, ← hζ_inv h⁻¹, ← mul_assoc g⁻¹ ζ⁻¹ h⁻¹, ← hζ_inv g⁻¹]
  constructor
  · calc
      (g * h) * g⁻¹ * (g * h)⁻¹ = g * (h * g⁻¹) * h⁻¹ * g⁻¹ := by simp [mul_inv_rev, mul_assoc]
      _ = g * (ζ * g⁻¹ * h) * h⁻¹ * g⁻¹ := by rw [h_hginv]
      _ = (g * ζ) * g⁻¹ * (h * h⁻¹) * g⁻¹ := by simp [mul_assoc]
      _ = ζ * g⁻¹ := by rw [← hζ_u g]; simp [mul_assoc]
  · calc
      (g * h) * h⁻¹ * (g * h)⁻¹ = g * (h⁻¹ * g⁻¹) := by simp [mul_inv_rev, mul_assoc]
      _ = g * (ζ⁻¹ * g⁻¹ * h⁻¹) := by rw [h_hinvginv]
      _ = (g * ζ⁻¹) * g⁻¹ * h⁻¹ := by simp [mul_assoc]
      _ = ζ⁻¹ * h⁻¹ := by
            have hζinv : ζ⁻¹ * g = g * ζ⁻¹ := by
              have := congr_arg (fun t => ζ⁻¹ * t * ζ⁻¹) (hζ_u g)
              simpa [mul_assoc] using this.symm
            rw [← hζinv]; simp [mul_assoc]

/-- Phase-free action of the metaplectic shear `T_q(g, h) = (g, q⁻¹ g h)` on
`KleinCartanDeRhamArnoldBridge.weylSymMode`: `(q⁻¹ g h)^{m₂} = q^{-m₂²} g^{m₂} h^{m₂}` and
`weylSymMode g (q⁻¹ g h) q m₁ m₂ = weylSymMode g h q (m₁ + m₂) m₂`. -/
theorem metaplecticT_pow_and_weylSymMode {g h q : Aˣ}
    (hq : ∀ u : Aˣ, q * u = u * q) (hweyl : g * h = (q * q) * h * g) (m₁ m₂ : ℤ) :
    (q⁻¹ * g * h) ^ m₂ = q ^ (-(m₂ * m₂)) * g ^ m₂ * h ^ m₂ ∧
    q ^ (-(m₁ * m₂)) * g ^ m₁ * (q⁻¹ * g * h) ^ m₂ =
      q ^ (-((m₁ + m₂) * m₂)) * g ^ (m₁ + m₂) * h ^ m₂ ∧
    weylSymMode g (q⁻¹ * g * h) q m₁ m₂ = weylSymMode g h q (m₁ + m₂) m₂ := by
  have hq_zpow : ∀ (r : ℤ) (u : Aˣ), q ^ r * u = u * q ^ r := by
    intro r u
    induction r using Int.induction_on with
    | zero => simp
    | succ n ih => rw [zpow_add_one, mul_assoc, hq u, ← mul_assoc, ih, mul_assoc]
    | pred n ih =>
      have hinv : q⁻¹ * u = u * q⁻¹ := by
        have := congr_arg (fun t => q⁻¹ * t * q⁻¹) (hq u)
        simpa [mul_assoc] using this.symm
      rw [zpow_sub_one, mul_assoc, hinv, ← mul_assoc, ih, mul_assoc]
  have hqinv_u : ∀ x : Aˣ, x * q⁻¹ = q⁻¹ * x := fun x => by
    simpa [zpow_neg_one] using (hq_zpow (-1) x).symm
  have h_hg : h * g = q ^ (-2 : ℤ) * g * h := by
    have hq2 : q * q = q ^ (2 : ℤ) := (zpow_two q).symm
    rw [hq2] at hweyl
    have := congr_arg (q ^ (-2 : ℤ) * ·) hweyl
    have hcancel : q ^ (-2 : ℤ) * q ^ (2 : ℤ) = 1 := by rw [← zpow_add]; simp
    simpa [mul_assoc, hcancel] using this.symm
  have h_hinvginv : h⁻¹ * g⁻¹ = q ^ (-2 : ℤ) * g⁻¹ * h⁻¹ := by
    have hq2 : q * q = q ^ (2 : ℤ) := (zpow_two q).symm
    rw [hq2] at hweyl
    have h1 := congr_arg Inv.inv hweyl
    simp only [mul_inv_rev, mul_assoc, ← zpow_neg] at h1
    rw [h1, ← mul_assoc g⁻¹ h⁻¹, ← hq_zpow (-2) (g⁻¹ * h⁻¹)]
    simp [mul_assoc]
  have h_hpow_g : ∀ n : ℕ, h ^ (n : ℤ) * g = q ^ (-(2 * (n : ℤ))) * g * h ^ (n : ℤ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hcast : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by omega
      rw [hcast, zpow_add_one, mul_assoc, h_hg]
      calc
        h ^ (n : ℤ) * (q ^ (-2 : ℤ) * g * h)
            = q ^ (-2 : ℤ) * (h ^ (n : ℤ) * g) * h := by
                rw [← mul_assoc, ← mul_assoc (h ^ (n : ℤ)) (q ^ (-2 : ℤ)),
                  ← hq_zpow (-2), mul_assoc]
                simp only [mul_assoc]
        _ = q ^ (-2 : ℤ) * (q ^ (-(2 * (n : ℤ))) * g * h ^ (n : ℤ)) * h := by rw [ih]
        _ = q ^ (-(2 * ((n : ℤ) + 1))) * g * (h ^ (n : ℤ) * h) := by
              have hexp : -(2 * ((n : ℤ) + 1)) = -2 + -(2 * (n : ℤ)) := by ring
              rw [hexp, zpow_add]; simp [mul_assoc]
  have h_hnpow_ginv :
      ∀ n : ℕ, h ^ (-(n : ℤ)) * g⁻¹ = q ^ (-(2 * (n : ℤ))) * g⁻¹ * h ^ (-(n : ℤ)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hcast : -((n + 1 : ℕ) : ℤ) = -(n : ℤ) - 1 := by omega
      rw [hcast, zpow_sub_one, mul_assoc, h_hinvginv]
      calc
        h ^ (-(n : ℤ)) * (q ^ (-2 : ℤ) * g⁻¹ * h⁻¹)
            = q ^ (-2 : ℤ) * (h ^ (-(n : ℤ)) * g⁻¹) * h⁻¹ := by
                rw [← mul_assoc, ← mul_assoc (h ^ (-(n : ℤ))) (q ^ (-2 : ℤ)),
                  ← hq_zpow (-2), mul_assoc]
                simp only [mul_assoc]
        _ = q ^ (-2 : ℤ) * (q ^ (-(2 * (n : ℤ))) * g⁻¹ * h ^ (-(n : ℤ))) * h⁻¹ := by rw [ih]
        _ = q ^ (-(2 * ((n : ℤ) + 1))) * g⁻¹ * (h ^ (-(n : ℤ)) * h⁻¹) := by
              have hexp : -(2 * ((n : ℤ) + 1)) = -2 + -(2 * (n : ℤ)) := by ring
              rw [hexp, zpow_add]; simp [mul_assoc]
  have hinv_T : (q⁻¹ * g * h)⁻¹ = q⁻¹ * g⁻¹ * h⁻¹ := by
    calc
      (q⁻¹ * g * h)⁻¹ = (h⁻¹ * g⁻¹) * q := by simp [mul_inv_rev, mul_assoc]
      _ = (q ^ (-2 : ℤ) * g⁻¹ * h⁻¹) * q := by rw [h_hinvginv]
      _ = (q ^ (1 : ℤ) * q ^ (-2 : ℤ)) * g⁻¹ * h⁻¹ := by
            rw [zpow_one, ← hq (q ^ (-2 : ℤ) * g⁻¹ * h⁻¹)]; simp [mul_assoc]
      _ = q⁻¹ * g⁻¹ * h⁻¹ := by
            rw [← zpow_add, show (1 : ℤ) + (-2 : ℤ) = -1 from rfl, zpow_neg_one]
  have hpow : (q⁻¹ * g * h) ^ m₂ = q ^ (-(m₂ * m₂)) * g ^ m₂ * h ^ m₂ := by
    induction m₂ using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [zpow_add_one, ih]
      have hexp : -(((n : ℤ) + 1) * ((n : ℤ) + 1)) =
          -((n : ℤ) * (n : ℤ)) + -1 + -(2 * (n : ℤ)) := by ring
      calc
        q ^ (-((n : ℤ) * (n : ℤ))) * g ^ (n : ℤ) * h ^ (n : ℤ) * (q⁻¹ * g * h)
            = q ^ (-((n : ℤ) * (n : ℤ))) * q ^ (-1 : ℤ) * g ^ (n : ℤ) * (h ^ (n : ℤ) * g) * h := by
                calc
                  q ^ (-((n : ℤ) * (n : ℤ))) * g ^ (n : ℤ) * h ^ (n : ℤ) *
                      (q⁻¹ * g * h)
                      = q ^ (-((n : ℤ) * (n : ℤ))) * g ^ (n : ℤ) *
                          (h ^ (n : ℤ) * q⁻¹) * g * h := by simp only [mul_assoc]
                  _ = q ^ (-((n : ℤ) * (n : ℤ))) * g ^ (n : ℤ) *
                        (q⁻¹ * h ^ (n : ℤ)) * g * h := by
                          rw [hqinv_u (h ^ (n : ℤ))]
                  _ = q ^ (-((n : ℤ) * (n : ℤ))) *
                        (g ^ (n : ℤ) * q⁻¹) * h ^ (n : ℤ) * g * h := by simp only [mul_assoc]
                  _ = q ^ (-((n : ℤ) * (n : ℤ))) *
                        (q⁻¹ * g ^ (n : ℤ)) * h ^ (n : ℤ) * g * h := by
                          rw [hqinv_u (g ^ (n : ℤ))]
                  _ = q ^ (-((n : ℤ) * (n : ℤ))) * q⁻¹ * g ^ (n : ℤ) *
                        (h ^ (n : ℤ) * g) * h := by simp only [mul_assoc]
                  _ = q ^ (-((n : ℤ) * (n : ℤ))) * q ^ (-1 : ℤ) *
                        g ^ (n : ℤ) * (h ^ (n : ℤ) * g) * h := by rw [zpow_neg_one]
        _ = q ^ (-((n : ℤ) * (n : ℤ))) * q ^ (-1 : ℤ) * g ^ (n : ℤ) *
              (q ^ (-(2 * (n : ℤ))) * g * h ^ (n : ℤ)) * h := by rw [h_hpow_g n]
        _ = q ^ (-(((n : ℤ) + 1) * ((n : ℤ) + 1))) * (g ^ (n : ℤ) * g) * (h ^ (n : ℤ) * h) := by
              rw [hexp, zpow_add, zpow_add]
              simp only [mul_assoc]
              rw [← mul_assoc (g ^ (n : ℤ)) (q ^ (-(2 * (n : ℤ)))), ← hq_zpow (-(2 * (n : ℤ)))]
              simp [mul_assoc]
        _ = q ^ (-(((n : ℤ) + 1) * ((n : ℤ) + 1))) * g ^ ((n : ℤ) + 1) * h ^ ((n : ℤ) + 1) := by
              rw [zpow_add_one, zpow_add_one]
    | pred n ih =>
      rw [zpow_sub_one, ih, hinv_T]
      have hexp : -((-(n : ℤ) - 1) * (-(n : ℤ) - 1)) =
          -(-(n : ℤ) * -(n : ℤ)) + -1 + -(2 * (n : ℤ)) := by ring
      calc
        q ^ (-(-(n : ℤ) * -(n : ℤ))) * g ^ (-(n : ℤ)) * h ^ (-(n : ℤ)) * (q⁻¹ * g⁻¹ * h⁻¹)
            = q ^ (-(-(n : ℤ) * -(n : ℤ))) * q ^ (-1 : ℤ) * g ^ (-(n : ℤ)) *
                (h ^ (-(n : ℤ)) * g⁻¹) * h⁻¹ := by
                calc
                  q ^ (-(-(n : ℤ) * -(n : ℤ))) * g ^ (-(n : ℤ)) * h ^ (-(n : ℤ)) *
                      (q⁻¹ * g⁻¹ * h⁻¹)
                      = q ^ (-(-(n : ℤ) * -(n : ℤ))) * g ^ (-(n : ℤ)) *
                          (h ^ (-(n : ℤ)) * q⁻¹) * g⁻¹ * h⁻¹ := by simp only [mul_assoc]
                  _ = q ^ (-(-(n : ℤ) * -(n : ℤ))) * g ^ (-(n : ℤ)) *
                        (q⁻¹ * h ^ (-(n : ℤ))) * g⁻¹ * h⁻¹ := by
                          rw [hqinv_u (h ^ (-(n : ℤ)))]
                  _ = q ^ (-(-(n : ℤ) * -(n : ℤ))) *
                        (g ^ (-(n : ℤ)) * q⁻¹) * h ^ (-(n : ℤ)) * g⁻¹ * h⁻¹ := by
                          simp only [mul_assoc]
                  _ = q ^ (-(-(n : ℤ) * -(n : ℤ))) *
                        (q⁻¹ * g ^ (-(n : ℤ))) * h ^ (-(n : ℤ)) * g⁻¹ * h⁻¹ := by
                          rw [hqinv_u (g ^ (-(n : ℤ)))]
                  _ = q ^ (-(-(n : ℤ) * -(n : ℤ))) * q⁻¹ * g ^ (-(n : ℤ)) *
                        (h ^ (-(n : ℤ)) * g⁻¹) * h⁻¹ := by simp only [mul_assoc]
                  _ = q ^ (-(-(n : ℤ) * -(n : ℤ))) * q ^ (-1 : ℤ) *
                        g ^ (-(n : ℤ)) * (h ^ (-(n : ℤ)) * g⁻¹) * h⁻¹ := by rw [zpow_neg_one]
        _ = q ^ (-(-(n : ℤ) * -(n : ℤ))) * q ^ (-1 : ℤ) * g ^ (-(n : ℤ)) *
              (q ^ (-(2 * (n : ℤ))) * g⁻¹ * h ^ (-(n : ℤ))) * h⁻¹ := by rw [h_hnpow_ginv n]
        _ = q ^ (-((-(n : ℤ) - 1) * (-(n : ℤ) - 1))) *
              (g ^ (-(n : ℤ)) * g⁻¹) * (h ^ (-(n : ℤ)) * h⁻¹) := by
              rw [hexp, zpow_add, zpow_add]
              simp only [mul_assoc]
              rw [← mul_assoc (g ^ (-(n : ℤ))) (q ^ (-(2 * (n : ℤ)))), ← hq_zpow (-(2 * (n : ℤ)))]
              simp [mul_assoc]
        _ = q ^ (-((-(n : ℤ) - 1) * (-(n : ℤ) - 1))) *
              g ^ (-(n : ℤ) - 1) * h ^ (-(n : ℤ) - 1) := by
              rw [zpow_sub_one, zpow_sub_one]
  have hunit : q ^ (-(m₁ * m₂)) * g ^ m₁ * (q⁻¹ * g * h) ^ m₂ =
      q ^ (-((m₁ + m₂) * m₂)) * g ^ (m₁ + m₂) * h ^ m₂ := by
    rw [hpow]
    have hexp : -(m₁ * m₂) + -(m₂ * m₂) = -((m₁ + m₂) * m₂) := by ring
    calc
      q ^ (-(m₁ * m₂)) * g ^ m₁ * (q ^ (-(m₂ * m₂)) * g ^ m₂ * h ^ m₂)
          = (q ^ (-(m₁ * m₂)) * q ^ (-(m₂ * m₂))) * (g ^ m₁ * g ^ m₂) * h ^ m₂ := by
              simp only [mul_assoc]
              rw [← mul_assoc (g ^ m₁) (q ^ (-(m₂ * m₂))), ← hq_zpow (-(m₂ * m₂))]
              simp [mul_assoc]
      _ = q ^ (-((m₁ + m₂) * m₂)) * g ^ (m₁ + m₂) * h ^ m₂ := by
            rw [← zpow_add, hexp, ← zpow_add]
  refine ⟨hpow, hunit, congr_arg Units.val hunit⟩

/-- Exact `sdiff(T²)` sine-bracket compatibility on `KleinCartanDeRhamArnoldBridge.weylSymMode`
under `T_q(g, h) = (g, q⁻¹ g h)`, bridging directly to
`KleinCartanDeRhamArnoldBridge.weylSymMode_mul_and_sine_bracket`. -/
theorem weylSymMode_metaplecticT_sine_bracket {g h q : Aˣ}
    (hq : ∀ u : Aˣ, q * u = u * q) (hweyl : g * h = (q * q) * h * g) (m₁ m₂ k₁ k₂ : ℤ) :
    weylSymMode g (q⁻¹ * g * h) q m₁ m₂ * weylSymMode g (q⁻¹ * g * h) q k₁ k₂ =
      ((q ^ (m₁ * k₂ - m₂ * k₁) : Aˣ) : A) *
        weylSymMode g (q⁻¹ * g * h) q (m₁ + k₁) (m₂ + k₂) ∧
    weylSymMode g (q⁻¹ * g * h) q m₁ m₂ * weylSymMode g (q⁻¹ * g * h) q k₁ k₂ -
        weylSymMode g (q⁻¹ * g * h) q k₁ k₂ * weylSymMode g (q⁻¹ * g * h) q m₁ m₂ =
      (((q ^ (m₁ * k₂ - m₂ * k₁) : Aˣ) : A) - ((q ^ (-(m₁ * k₂ - m₂ * k₁)) : Aˣ) : A)) *
        weylSymMode g (q⁻¹ * g * h) q (m₁ + k₁) (m₂ + k₂) := by
  have hqinv : g * q⁻¹ = q⁻¹ * g := by
    have := congr_arg (fun t => q⁻¹ * t * q⁻¹) (hq g)
    simpa [mul_assoc] using this
  have hqq_g : g * (q * q) = (q * q) * g := by
    rw [← mul_assoc, ← hq g, mul_assoc, ← hq g, mul_assoc]
  have hqinv_qq : q⁻¹ * (q * q) = (q * q) * q⁻¹ := by
    simp [mul_assoc]
  have hT_weyl : g * (q⁻¹ * g * h) = (q * q) * (q⁻¹ * g * h) * g := by
    calc
      g * (q⁻¹ * g * h) = (g * q⁻¹) * (g * h) := by simp [mul_assoc]
      _ = (q⁻¹ * g) * ((q * q) * h * g) := by rw [hqinv, hweyl]
      _ = q⁻¹ * (g * (q * q)) * h * g := by simp [mul_assoc]
      _ = q⁻¹ * ((q * q) * g) * h * g := by rw [hqq_g]
      _ = (q⁻¹ * (q * q)) * g * h * g := by simp [mul_assoc]
      _ = ((q * q) * q⁻¹) * g * h * g := by rw [hqinv_qq]
      _ = (q * q) * (q⁻¹ * g * h) * g := by simp [mul_assoc]
  exact weylSymMode_mul_and_sine_bracket hq hT_weyl m₁ m₂ k₁ k₂

/-- **Generalized Falsification F21 (Signed `det = -1` Generator-Relation Dichotomy)**:
for any central unit `s` (not necessarily a sign), the proposed image generators satisfy
`(s g) h⁻¹ = ζ h⁻¹ (s g)` iff `ζ² = 1`. Also `-g = g` iff `2 = 0` in `A`.
These are checks of the Weyl defining relation, not a construction of a global ring automorphism. -/
theorem signed_reflection_aut_iff_zeta_sq_one {g h ζ s : Aˣ}
    (hζ : ∀ x : A, (ζ : A) * x = x * (ζ : A))
    (hs : ∀ x : A, (s : A) * x = x * (s : A))
    (hweyl : (g : A) * (h : A) = (ζ : A) * (h : A) * (g : A)) :
    (((s : A) * (g : A)) * (↑h⁻¹ : A) = (ζ : A) * (↑h⁻¹ : A) * ((s : A) * (g : A)) ↔
      (ζ : A) * (ζ : A) = 1) ∧
    ((-(g : A) = (g : A)) ↔ (2 : A) = 0) := by
  have hS := weyl_inv_right hζ hweyl
  have hrhs : (ζ : A) * (↑h⁻¹ : A) * ((s : A) * (g : A)) =
      (s : A) * (((ζ : A) * (ζ : A)) * ((g : A) * (↑h⁻¹ : A))) := by
    calc
      (ζ : A) * (↑h⁻¹ : A) * ((s : A) * (g : A))
          = (ζ : A) * ((↑h⁻¹ : A) * (s : A)) * (g : A) := by noncomm_ring
      _ = (ζ : A) * ((s : A) * (↑h⁻¹ : A)) * (g : A) := by rw [← hs (↑h⁻¹ : A)]
      _ = ((ζ : A) * (s : A)) * ((↑h⁻¹ : A) * (g : A)) := by noncomm_ring
      _ = ((s : A) * (ζ : A)) * ((ζ : A) * (g : A) * (↑h⁻¹ : A)) := by rw [← hs (ζ : A), hS]
      _ = (s : A) * (((ζ : A) * (ζ : A)) * ((g : A) * (↑h⁻¹ : A))) := by noncomm_ring
  constructor
  · rw [hrhs, mul_assoc (s : A)]
    constructor
    · intro hEq
      have hpos : (g : A) * (↑h⁻¹ : A) = ((ζ : A) * (ζ : A)) * ((g : A) * (↑h⁻¹ : A)) := by
        simpa [mul_assoc] using congr_arg ((↑s⁻¹ : A) * ·) hEq
      have hmul := congr_arg (· * ((h : A) * (↑g⁻¹ : A))) hpos
      have hcancel : ((g : A) * (↑h⁻¹ : A)) * ((h : A) * (↑g⁻¹ : A)) = 1 := by
        calc
          ((g : A) * (↑h⁻¹ : A)) * ((h : A) * (↑g⁻¹ : A))
              = (g : A) * ((↑h⁻¹ : A) * (h : A)) * (↑g⁻¹ : A) := by noncomm_ring
          _ = 1 := by rw [Units.inv_mul, mul_one, Units.mul_inv]
      rw [hcancel, mul_assoc, hcancel, mul_one] at hmul
      exact hmul.symm
    · intro hζ2
      rw [hζ2, one_mul]
  · constructor
    · intro hneg
      have h2g : (2 : A) * (g : A) = 0 := by
        calc
          (2 : A) * (g : A) = (g : A) + (g : A) := by noncomm_ring
          _ = -(g : A) + (g : A) := by rw [hneg]
          _ = 0 := neg_add_cancel _
      simpa [mul_assoc] using congr_arg (· * (↑g⁻¹ : A)) h2g
    · intro h2
      have h2g : (g : A) + (g : A) = 0 := by
        calc
          (g : A) + (g : A) = (2 : A) * (g : A) := by noncomm_ring
          _ = 0 := by rw [h2, zero_mul]
      exact (eq_neg_of_add_eq_zero_left h2g).symm

/-- **Unconditional Signed-Reflection Generator Relations (for all central `ζ`, `s`)**:
(1) reversed-order relation `h⁻¹ (s g) = ζ (s g) h⁻¹`, and
(2) phase-inverted relation `(s g) h⁻¹ = ζ⁻¹ h⁻¹ (s g)`.
These are generator-level identities, not constructions of global anti-automorphisms. -/
theorem signed_reflection_orientifold_and_phaseFlip {g h ζ s : Aˣ}
    (hζ : ∀ x : A, (ζ : A) * x = x * (ζ : A))
    (hs : ∀ x : A, (s : A) * x = x * (s : A))
    (hweyl : (g : A) * (h : A) = (ζ : A) * (h : A) * (g : A)) :
    ((↑h⁻¹ : A) * ((s : A) * (g : A)) = (ζ : A) * ((s : A) * (g : A)) * (↑h⁻¹ : A)) ∧
    (((s : A) * (g : A)) * (↑h⁻¹ : A) = (↑ζ⁻¹ : A) * (↑h⁻¹ : A) * ((s : A) * (g : A))) := by
  have hS := weyl_inv_right hζ hweyl
  constructor
  · calc
      (↑h⁻¹ : A) * ((s : A) * (g : A))
          = ((↑h⁻¹ : A) * (s : A)) * (g : A) := by rw [← mul_assoc]
      _ = (s : A) * ((↑h⁻¹ : A) * (g : A)) := by rw [← hs (↑h⁻¹ : A), mul_assoc]
      _ = ((s : A) * (ζ : A)) * (g : A) * (↑h⁻¹ : A) := by rw [hS]; noncomm_ring
      _ = (ζ : A) * ((s : A) * (g : A)) * (↑h⁻¹ : A) := by rw [hs (ζ : A)]; noncomm_ring
  · calc
      ((s : A) * (g : A)) * (↑h⁻¹ : A)
          = (s : A) * (((↑ζ⁻¹ : A) * (ζ : A)) * (g : A) * (↑h⁻¹ : A)) := by
              rw [Units.inv_mul, one_mul, mul_assoc]
      _ = (s : A) * ((↑ζ⁻¹ : A) * ((ζ : A) * (g : A) * (↑h⁻¹ : A))) := by noncomm_ring
      _ = (s : A) * ((↑ζ⁻¹ : A) * ((↑h⁻¹ : A) * (g : A))) := by rw [← hS]
      _ = (↑ζ⁻¹ : A) * ((s : A) * (↑h⁻¹ : A)) * (g : A) := by
            have hζinv_s : (s : A) * (↑ζ⁻¹ : A) = (↑ζ⁻¹ : A) * (s : A) := hs (↑ζ⁻¹ : A)
            rw [← mul_assoc, hζinv_s]; noncomm_ring
      _ = (↑ζ⁻¹ : A) * (↑h⁻¹ : A) * ((s : A) * (g : A)) := by rw [hs (↑h⁻¹ : A)]; noncomm_ring

/-- **Falsification F21 (Klein-Bottle Weyl Automorphism Dichotomy, `s = -1`)**:
the Klein-bottle glide-flip `(g, h) ↦ (-g, h⁻¹)` preserves `g' h' = ζ h' g'` iff `ζ² = 1`. -/
theorem kleinBottle_aut_iff_zeta_sq_one {g h ζ : Aˣ}
    (hζ : ∀ x : A, (ζ : A) * x = x * (ζ : A))
    (hweyl : (g : A) * (h : A) = (ζ : A) * (h : A) * (g : A)) :
    (-(g : A)) * (↑h⁻¹ : A) = (ζ : A) * (↑h⁻¹ : A) * (-(g : A)) ↔ (ζ : A) * (ζ : A) = 1 := by
  have h := (signed_reflection_aut_iff_zeta_sq_one hζ (s := (-1 : Aˣ))
    (fun x => by simp) hweyl).1
  simpa using h

/-- Bare `det = -1` orientation-reversing torus flip `(g, h) ↦ (g, h⁻¹)` (`s = 1`) obeys the
exact same **F21** `ζ² = 1` obstruction. -/
theorem bare_det_neg_one_aut_iff_zeta_sq_one {g h ζ : Aˣ}
    (hζ : ∀ x : A, (ζ : A) * x = x * (ζ : A))
    (hweyl : (g : A) * (h : A) = (ζ : A) * (h : A) * (g : A)) :
    (g : A) * (↑h⁻¹ : A) = (ζ : A) * (↑h⁻¹ : A) * (g : A) ↔ (ζ : A) * (ζ : A) = 1 := by
  have h := (signed_reflection_aut_iff_zeta_sq_one hζ (s := (1 : Aˣ))
    (fun x => by simp) hweyl).1
  simpa using h

/-- **Unconditional Klein-Bottle Generator Relations (`s = -1`, for all central `ζ`)**:
(1) reversed-order relation `h⁻¹ (-g) = ζ (-g) h⁻¹`, and
(2) phase-inverted relation `(-g) h⁻¹ = ζ⁻¹ h⁻¹ (-g)`.
These identities do not by themselves define global maps on an arbitrary ambient ring. -/
theorem kleinBottle_orientifold_and_phaseFlip {g h ζ : Aˣ}
    (hζ : ∀ x : A, (ζ : A) * x = x * (ζ : A))
    (hweyl : (g : A) * (h : A) = (ζ : A) * (h : A) * (g : A)) :
    ((↑h⁻¹ : A) * (-(g : A)) = (ζ : A) * (-(g : A)) * (↑h⁻¹ : A)) ∧
    ((-(g : A)) * (↑h⁻¹ : A) = (↑ζ⁻¹ : A) * (↑h⁻¹ : A) * (-(g : A))) := by
  have h := signed_reflection_orientifold_and_phaseFlip hζ (s := (-1 : Aˣ))
    (fun x => by simp) hweyl
  simpa using h

end QuantumTorusOrbifoldAndKlein

/-! ## Node 3: `Pin⁺` vs `Pin⁻` Reflection Duality (1D `Pin±(1)` vs 2D Cartan `𝔭 = span(S, K)`) -/

section PinDuality

variable {A : Type*} [Ring A]

/-- **`Pin⁺` vs `Pin⁻` reflection duality** reusing `TomitaMobiusKreinR3Bridge.{gradeEps, bivectorK}`
and `ChiralKreinCayleyDicksonBridge.sheetSwap`:
`gradeEps² = 1` (`Pin⁺`) and `bivectorK² = -1` (`Pin⁻`) both conjugate `sheetSwap` to `-sheetSwap`. -/
theorem pinPlus_vs_pinMinus_duality :
    (gradeEps : Block2 A) * gradeEps = 1 ∧
    (bivectorK : Block2 A) * bivectorK = -1 ∧
    gradeEps * sheetSwap * gradeEps = -(sheetSwap : Block2 A) ∧
    bivectorK * sheetSwap * (-bivectorK) = -(sheetSwap : Block2 A) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (ext i j
     fin_cases i <;> fin_cases j <;>
       simp [gradeEps, bivectorK, sheetSwap, twisted, negative, Matrix.mul_apply,
         Fin.sum_univ_two])

/-- **1D `Pin±(1)` vs 2D Cartan `𝔭 = span(S, K)`**:
`Ad_ε` and `Ad_K` agree on `sheetSwap` (`S ↦ -S`) but diverge on `bivectorK` (`K ↦ -K` vs `K ↦ +K`),
while `sheetSwap` itself swaps `K ↦ -K`. -/
theorem pinPlus_vs_pinMinus_1D_and_2D :
    ((gradeEps : Block2 A) * gradeEps = 1 ∧ (bivectorK : Block2 A) * bivectorK = -1) ∧
    (gradeEps * sheetSwap * gradeEps = -(sheetSwap : Block2 A) ∧
      gradeEps * bivectorK * gradeEps = -(bivectorK : Block2 A)) ∧
    (bivectorK * sheetSwap * (-bivectorK) = -(sheetSwap : Block2 A) ∧
      bivectorK * bivectorK * (-bivectorK) = (bivectorK : Block2 A)) ∧
    (sheetSwap * sheetSwap * sheetSwap = (sheetSwap : Block2 A) ∧
      sheetSwap * bivectorK * sheetSwap = -(bivectorK : Block2 A) ∧
      sheetSwap * (-bivectorK) = (gradeEps : Block2 A)) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;>
    (ext i j
     fin_cases i <;> fin_cases j <;>
       simp [gradeEps, sheetSwap, bivectorK, twisted, negative, Matrix.mul_apply,
         Fin.sum_univ_two])

/-- **Scope Note (`Ad_ε` vs `Ad_K` on full 2D `span(S, K)`)**:
explicit linear-combination split `Ad_ε(a S + b K) = -a S - b K` vs `Ad_K(a S + b K) = -a S + b K`. -/
theorem pinPlus_vs_pinMinus_on_span_SK (a b : A) :
    let S := (sheetSwap : Block2 A)
    let K := (bivectorK : Block2 A)
    gradeEps * (a • S + b • K) * gradeEps = -(a • S) - b • K ∧
    K * (a • S + b • K) * (-K) = -(a • S) + b • K := by
  dsimp only
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [gradeEps, sheetSwap, bivectorK, twisted, negative, Matrix.mul_apply,
        Fin.sum_univ_two, smul_eq_mul] <;>
      abel
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sheetSwap, bivectorK, negative, Matrix.mul_apply,
        Fin.sum_univ_two, smul_eq_mul] <;>
      abel

end PinDuality

/-! ## Node 4: Bridges to `weylMode` (`sdiff(T²)`) & `CyclotomicData` (`n = 2` vs `n = 3`) -/

section WeylModeAndCyclotomicBridges

variable {A : Type*} [Ring A]

private theorem unit_central_of_ring_central {ζ : Aˣ}
    (hζ : ∀ x : A, (ζ : A) * x = x * (ζ : A)) (u : Aˣ) : ζ * u = u * ζ :=
  Units.ext (hζ (u : A))

private theorem unit_inv_central_of_ring_central {ζ : Aˣ}
    (hζ : ∀ x : A, (ζ : A) * x = x * (ζ : A)) (u : Aˣ) : ζ⁻¹ * u = u * ζ⁻¹ := by
  have h := congr_arg (fun t => ζ⁻¹ * t * ζ⁻¹) (unit_central_of_ring_central hζ u)
  simpa [mul_assoc] using h.symm

/-- Action of the orientation-preserving `ℤ₂`, `SL(2, ℤ)` `S`, and `SL(2, ℤ)` `T` orbifold
transformations on `KleinCartanDeRhamArnoldBridge.weylMode`: each preserves the Moyal
multiplication and `sdiff(T²)` sine-bracket with the same parameter `ζ`. -/
theorem weylMode_sl2z_orbifold_preserve {g h ζ : Aˣ}
    (hζ : ∀ x : A, (ζ : A) * x = x * (ζ : A))
    (hweyl : (g : A) * (h : A) = (ζ : A) * (h : A) * (g : A))
    (m₁ m₂ k₁ k₂ : ℤ) :
    weylMode g⁻¹ h⁻¹ m₁ m₂ = weylMode g h (-m₁) (-m₂) ∧
    (weylMode g⁻¹ h⁻¹ m₁ m₂ * weylMode g⁻¹ h⁻¹ k₁ k₂ =
        ((ζ ^ (-(k₁ * m₂)) : Aˣ) : A) * weylMode g⁻¹ h⁻¹ (m₁ + k₁) (m₂ + k₂) ∧
      weylMode g⁻¹ h⁻¹ m₁ m₂ * weylMode g⁻¹ h⁻¹ k₁ k₂ -
          weylMode g⁻¹ h⁻¹ k₁ k₂ * weylMode g⁻¹ h⁻¹ m₁ m₂ =
        (((ζ ^ (-(k₁ * m₂)) : Aˣ) : A) - ((ζ ^ (-(m₁ * k₂)) : Aˣ) : A)) *
          weylMode g⁻¹ h⁻¹ (m₁ + k₁) (m₂ + k₂)) ∧
    (weylMode h⁻¹ g m₁ m₂ * weylMode h⁻¹ g k₁ k₂ =
        ((ζ ^ (-(k₁ * m₂)) : Aˣ) : A) * weylMode h⁻¹ g (m₁ + k₁) (m₂ + k₂) ∧
      weylMode h⁻¹ g m₁ m₂ * weylMode h⁻¹ g k₁ k₂ -
          weylMode h⁻¹ g k₁ k₂ * weylMode h⁻¹ g m₁ m₂ =
        (((ζ ^ (-(k₁ * m₂)) : Aˣ) : A) - ((ζ ^ (-(m₁ * k₂)) : Aˣ) : A)) *
          weylMode h⁻¹ g (m₁ + k₁) (m₂ + k₂)) ∧
    (weylMode g (g * h) m₁ m₂ * weylMode g (g * h) k₁ k₂ =
        ((ζ ^ (-(k₁ * m₂)) : Aˣ) : A) * weylMode g (g * h) (m₁ + k₁) (m₂ + k₂) ∧
      weylMode g (g * h) m₁ m₂ * weylMode g (g * h) k₁ k₂ -
          weylMode g (g * h) k₁ k₂ * weylMode g (g * h) m₁ m₂ =
        (((ζ ^ (-(k₁ * m₂)) : Aˣ) : A) - ((ζ ^ (-(m₁ * k₂)) : Aˣ) : A)) *
          weylMode g (g * h) (m₁ + k₁) (m₂ + k₂)) := by
  have horb := quantumTorus_orbifolds_and_SL2Z hζ hweyl
  have hζ_u : ∀ u : Aˣ, ζ * u = u * ζ := unit_central_of_ring_central hζ
  have hZ2_u : g⁻¹ * h⁻¹ = ζ * h⁻¹ * g⁻¹ :=
    Units.ext (by simpa [Units.val_mul, mul_assoc] using horb.1)
  have hS_u : h⁻¹ * g = ζ * g * h⁻¹ :=
    Units.ext (by simpa [Units.val_mul, mul_assoc] using horb.2.1)
  have hT_u : g * (g * h) = ζ * (g * h) * g :=
    Units.ext (by simpa [Units.val_mul, mul_assoc] using horb.2.2)
  have hmode_inv : weylMode g⁻¹ h⁻¹ m₁ m₂ = weylMode g h (-m₁) (-m₂) := by
    simp [weylMode, zpow_neg]
  exact ⟨hmode_inv,
    weylMode_mul_and_sdiff_bracket hζ_u hZ2_u m₁ m₂ k₁ k₂,
    weylMode_mul_and_sdiff_bracket hζ_u hS_u m₁ m₂ k₁ k₂,
    weylMode_mul_and_sdiff_bracket hζ_u hT_u m₁ m₂ k₁ k₂⟩

/-- When `ζ² = 1`, the Klein-bottle glide-flip `((-1 : Aˣ) * g, h⁻¹)` preserves `weylMode`
multiplication and `sdiff(T²)` sine-bracket with the same parameter `ζ`. -/
theorem weylMode_kleinBottle_aut_of_zeta_sq_one {g h ζ : Aˣ}
    (hζ : ∀ x : A, (ζ : A) * x = x * (ζ : A))
    (hweyl : (g : A) * (h : A) = (ζ : A) * (h : A) * (g : A))
    (hζ2 : (ζ : A) * (ζ : A) = 1) (m₁ m₂ k₁ k₂ : ℤ) :
    weylMode ((-1 : Aˣ) * g) h⁻¹ m₁ m₂ * weylMode ((-1 : Aˣ) * g) h⁻¹ k₁ k₂ =
      ((ζ ^ (-(k₁ * m₂)) : Aˣ) : A) * weylMode ((-1 : Aˣ) * g) h⁻¹ (m₁ + k₁) (m₂ + k₂) ∧
    weylMode ((-1 : Aˣ) * g) h⁻¹ m₁ m₂ * weylMode ((-1 : Aˣ) * g) h⁻¹ k₁ k₂ -
        weylMode ((-1 : Aˣ) * g) h⁻¹ k₁ k₂ * weylMode ((-1 : Aˣ) * g) h⁻¹ m₁ m₂ =
      (((ζ ^ (-(k₁ * m₂)) : Aˣ) : A) - ((ζ ^ (-(m₁ * k₂)) : Aˣ) : A)) *
        weylMode ((-1 : Aˣ) * g) h⁻¹ (m₁ + k₁) (m₂ + k₂) := by
  have hkb := (kleinBottle_aut_iff_zeta_sq_one hζ hweyl).mpr hζ2
  have hζ_u : ∀ u : Aˣ, ζ * u = u * ζ := unit_central_of_ring_central hζ
  have hkb_u : ((-1 : Aˣ) * g) * h⁻¹ = ζ * h⁻¹ * ((-1 : Aˣ) * g) :=
    Units.ext (by simpa [Units.val_mul, mul_assoc] using hkb)
  exact weylMode_mul_and_sdiff_bracket hζ_u hkb_u m₁ m₂ k₁ k₂

/-- Unconditional action of the Klein-bottle resolutions on `weylMode` for arbitrary central `ζ`:
1. Orientifold reversal `(h⁻¹, (-1 : Aˣ) * g)` preserves `weylMode_mul_and_sdiff_bracket` with `ζ`.
2. Phase-conjugate flip `((-1 : Aˣ) * g, h⁻¹)` preserves `weylMode_mul_and_sdiff_bracket` with `ζ⁻¹`. -/
theorem weylMode_kleinBottle_orientifold_and_phaseFlip {g h ζ : Aˣ}
    (hζ : ∀ x : A, (ζ : A) * x = x * (ζ : A))
    (hweyl : (g : A) * (h : A) = (ζ : A) * (h : A) * (g : A))
    (m₁ m₂ k₁ k₂ : ℤ) :
    (weylMode h⁻¹ ((-1 : Aˣ) * g) m₁ m₂ * weylMode h⁻¹ ((-1 : Aˣ) * g) k₁ k₂ =
        ((ζ ^ (-(k₁ * m₂)) : Aˣ) : A) * weylMode h⁻¹ ((-1 : Aˣ) * g) (m₁ + k₁) (m₂ + k₂) ∧
      weylMode h⁻¹ ((-1 : Aˣ) * g) m₁ m₂ * weylMode h⁻¹ ((-1 : Aˣ) * g) k₁ k₂ -
          weylMode h⁻¹ ((-1 : Aˣ) * g) k₁ k₂ * weylMode h⁻¹ ((-1 : Aˣ) * g) m₁ m₂ =
        (((ζ ^ (-(k₁ * m₂)) : Aˣ) : A) - ((ζ ^ (-(m₁ * k₂)) : Aˣ) : A)) *
          weylMode h⁻¹ ((-1 : Aˣ) * g) (m₁ + k₁) (m₂ + k₂)) ∧
    (weylMode ((-1 : Aˣ) * g) h⁻¹ m₁ m₂ * weylMode ((-1 : Aˣ) * g) h⁻¹ k₁ k₂ =
        (((ζ⁻¹) ^ (-(k₁ * m₂)) : Aˣ) : A) * weylMode ((-1 : Aˣ) * g) h⁻¹ (m₁ + k₁) (m₂ + k₂) ∧
      weylMode ((-1 : Aˣ) * g) h⁻¹ m₁ m₂ * weylMode ((-1 : Aˣ) * g) h⁻¹ k₁ k₂ -
          weylMode ((-1 : Aˣ) * g) h⁻¹ k₁ k₂ * weylMode ((-1 : Aˣ) * g) h⁻¹ m₁ m₂ =
        ((((ζ⁻¹) ^ (-(k₁ * m₂)) : Aˣ) : A) - (((ζ⁻¹) ^ (-(m₁ * k₂)) : Aˣ) : A)) *
          weylMode ((-1 : Aˣ) * g) h⁻¹ (m₁ + k₁) (m₂ + k₂)) := by
  have hres := kleinBottle_orientifold_and_phaseFlip hζ hweyl
  have hζ_u : ∀ u : Aˣ, ζ * u = u * ζ := unit_central_of_ring_central hζ
  have hζinv_u : ∀ u : Aˣ, ζ⁻¹ * u = u * ζ⁻¹ := unit_inv_central_of_ring_central hζ
  have hori_u : h⁻¹ * ((-1 : Aˣ) * g) = ζ * ((-1 : Aˣ) * g) * h⁻¹ :=
    Units.ext (by simpa [Units.val_mul, mul_assoc] using hres.1)
  have hphase_u : ((-1 : Aˣ) * g) * h⁻¹ = ζ⁻¹ * h⁻¹ * ((-1 : Aˣ) * g) :=
    Units.ext (by simpa [Units.val_mul, mul_assoc] using hres.2)
  exact ⟨weylMode_mul_and_sdiff_bracket hζ_u hori_u m₁ m₂ k₁ k₂,
    weylMode_mul_and_sdiff_bracket hζinv_u hphase_u m₁ m₂ k₁ k₂⟩

/-- **Metaplectic `SL(2, ℤ)` Braid Action on `weylMode` (F22)**:
one step `F_q(g, h) = (h⁻¹, q h g)` preserves `weylMode_mul_and_sdiff_bracket` with parameter `ζ`,
while `F_q³(g, h) = (g⁻¹, h⁻¹)` iff `q * q = ζ`. -/
theorem weylMode_metaplectic_braid_preserve {g h ζ q : Aˣ}
    (hζ : ∀ x : A, (ζ : A) * x = x * (ζ : A))
    (hq : ∀ x : A, (q : A) * x = x * (q : A))
    (hweyl : (g : A) * (h : A) = (ζ : A) * (h : A) * (g : A))
    (m₁ m₂ k₁ k₂ : ℤ) :
    let step : Aˣ × Aˣ → Aˣ × Aˣ := fun p => (p.2⁻¹, q * p.2 * p.1)
    let p₁ := step (g, h)
    let p₃ := step (step p₁)
    (weylMode p₁.1 p₁.2 m₁ m₂ * weylMode p₁.1 p₁.2 k₁ k₂ =
        ((ζ ^ (-(k₁ * m₂)) : Aˣ) : A) * weylMode p₁.1 p₁.2 (m₁ + k₁) (m₂ + k₂) ∧
      weylMode p₁.1 p₁.2 m₁ m₂ * weylMode p₁.1 p₁.2 k₁ k₂ -
          weylMode p₁.1 p₁.2 k₁ k₂ * weylMode p₁.1 p₁.2 m₁ m₂ =
        (((ζ ^ (-(k₁ * m₂)) : Aˣ) : A) - ((ζ ^ (-(m₁ * k₂)) : Aˣ) : A)) *
          weylMode p₁.1 p₁.2 (m₁ + k₁) (m₂ + k₂)) ∧
    (p₃ = (g⁻¹, h⁻¹) ↔ q * q = ζ) := by
  have hm := sl2z_metaplectic_braid_iff hζ hq hweyl
  have hζ_u : ∀ u : Aˣ, ζ * u = u * ζ := unit_central_of_ring_central hζ
  have hp1_u : h⁻¹ * (q * h * g) = ζ * (q * h * g) * h⁻¹ :=
    Units.ext (by simpa [Units.val_mul, mul_assoc] using hm.1)
  exact ⟨weylMode_mul_and_sdiff_bracket hζ_u hp1_u m₁ m₂ k₁ k₂, hm.2.2⟩

/-- **Order `n = 2` `CyclotomicData` Klein-Bottle Compatibility**:
since `C.ζ ^ 2 = 1`, any `n = 2` Weyl pair `(g, h)` satisfies the naive Klein-bottle automorphism
`(-g) * h⁻¹ = ζ * h⁻¹ * (-g)` and preserves `weylMode_mul_and_sdiff_bracket`. -/
theorem cyclotomicData2_kleinBottle_aut (C : CyclotomicData A 2) {g h : Aˣ}
    (hweyl : (g : A) * (h : A) = (C.ζ : A) * (h : A) * (g : A)) (m₁ m₂ k₁ k₂ : ℤ) :
    (C.ζ : A) * (C.ζ : A) = 1 ∧
    (-(g : A)) * (↑h⁻¹ : A) = (C.ζ : A) * (↑h⁻¹ : A) * (-(g : A)) ∧
    (weylMode ((-1 : Aˣ) * g) h⁻¹ m₁ m₂ * weylMode ((-1 : Aˣ) * g) h⁻¹ k₁ k₂ =
        ((C.ζ ^ (-(k₁ * m₂)) : Aˣ) : A) * weylMode ((-1 : Aˣ) * g) h⁻¹ (m₁ + k₁) (m₂ + k₂) ∧
      weylMode ((-1 : Aˣ) * g) h⁻¹ m₁ m₂ * weylMode ((-1 : Aˣ) * g) h⁻¹ k₁ k₂ -
          weylMode ((-1 : Aˣ) * g) h⁻¹ k₁ k₂ * weylMode ((-1 : Aˣ) * g) h⁻¹ m₁ m₂ =
        (((C.ζ ^ (-(k₁ * m₂)) : Aˣ) : A) - ((C.ζ ^ (-(m₁ * k₂)) : Aˣ) : A)) *
          weylMode ((-1 : Aˣ) * g) h⁻¹ (m₁ + k₁) (m₂ + k₂)) := by
  have hζ2 : (C.ζ : A) * (C.ζ : A) = 1 := by
    simpa [sq] using C.ζ_pow_val
  exact ⟨hζ2, (kleinBottle_aut_iff_zeta_sq_one C.hζ_central hweyl).mpr hζ2,
    weylMode_kleinBottle_aut_of_zeta_sq_one C.hζ_central hweyl hζ2 m₁ m₂ k₁ k₂⟩

/-- Concrete `n = 2` `Block2 A` instantiation via `block2CyclotomicData2`, `invEpsUnit`,
and `sheetSwapUnit`: the Klein-bottle glide-flip `((-1) * invEpsUnit, sheetSwapUnit⁻¹)`
preserves both the Weyl relation and `weylMode` `sdiff(T²)` bracket. -/
theorem block2_n2_kleinBottle_weylMode (two : Aˣ) (htwo : (two : A) = 2) (m₁ m₂ k₁ k₂ : ℤ) :
    let C := block2CyclotomicData2 two htwo
    (-((invEpsUnit : (Block2 A)ˣ) : Block2 A)) * ((sheetSwapUnit⁻¹ : (Block2 A)ˣ) : Block2 A) =
        (C.ζ : Block2 A) * ((sheetSwapUnit⁻¹ : (Block2 A)ˣ) : Block2 A) *
          (-((invEpsUnit : (Block2 A)ˣ) : Block2 A)) ∧
    (weylMode ((-1 : (Block2 A)ˣ) * invEpsUnit) sheetSwapUnit⁻¹ m₁ m₂ *
          weylMode ((-1 : (Block2 A)ˣ) * invEpsUnit) sheetSwapUnit⁻¹ k₁ k₂ =
        ((C.ζ ^ (-(k₁ * m₂)) : (Block2 A)ˣ) : Block2 A) *
          weylMode ((-1 : (Block2 A)ˣ) * invEpsUnit) sheetSwapUnit⁻¹ (m₁ + k₁) (m₂ + k₂) ∧
      weylMode ((-1 : (Block2 A)ˣ) * invEpsUnit) sheetSwapUnit⁻¹ m₁ m₂ *
          weylMode ((-1 : (Block2 A)ˣ) * invEpsUnit) sheetSwapUnit⁻¹ k₁ k₂ -
        weylMode ((-1 : (Block2 A)ˣ) * invEpsUnit) sheetSwapUnit⁻¹ k₁ k₂ *
          weylMode ((-1 : (Block2 A)ˣ) * invEpsUnit) sheetSwapUnit⁻¹ m₁ m₂ =
        (((C.ζ ^ (-(k₁ * m₂)) : (Block2 A)ˣ) : Block2 A) -
          ((C.ζ ^ (-(m₁ * k₂)) : (Block2 A)ˣ) : Block2 A)) *
          weylMode ((-1 : (Block2 A)ˣ) * invEpsUnit) sheetSwapUnit⁻¹ (m₁ + k₁) (m₂ + k₂)) := by
  intro C
  have h := cyclotomicData2_kleinBottle_aut C (invEps_sheetSwap_weyl two htwo) m₁ m₂ k₁ k₂
  exact ⟨h.2.1, h.2.2⟩

/-- In `OpCyclotomic3 A`, `opCyclotomic3OmegaUnit ^ 2 ≠ 1` whenever `-(1 : A) ≠ 0`. -/
theorem opCyclotomic3_omega_sq_ne_one (hneg : -(1 : A) ≠ 0) :
    ((opCyclotomic3OmegaUnit : (OpCyclotomic3 A)ˣ) : OpCyclotomic3 A) *
      ((opCyclotomic3OmegaUnit : (OpCyclotomic3 A)ˣ) : OpCyclotomic3 A) ≠ 1 := by
  intro hsq
  have hc1 := congr_arg OpCyclotomic3.c1 hsq
  simp [opCyclotomic3OmegaUnit_val, OpCyclotomic3.omega] at hc1
  have hneg1 : -(1 : A) = 0 := by rw [hc1]; simp
  exact hneg hneg1

/-- **F21 Obstruction on `OpCyclotomic3 A` (`n = 3`)**:
whenever `-(1 : A) ≠ 0`, `opCyclotomic3OmegaUnit` satisfies `ω² ≠ 1`, so any `n = 3` Weyl pair
`(g, h)` with `g * h = ω * h * g` violates the naive Klein-bottle automorphism `(-g) h⁻¹ = ω h⁻¹ (-g)`,
while both orientifold reversal and phase-conjugate flip hold unconditionally. -/
theorem opCyclotomic3_kleinBottle_falsification (hneg : -(1 : A) ≠ 0)
    {g h : (OpCyclotomic3 A)ˣ}
    (hweyl : (g : OpCyclotomic3 A) * (h : OpCyclotomic3 A) =
      ((opCyclotomic3OmegaUnit : (OpCyclotomic3 A)ˣ) : OpCyclotomic3 A) *
        (h : OpCyclotomic3 A) * (g : OpCyclotomic3 A)) :
    (((opCyclotomic3OmegaUnit : (OpCyclotomic3 A)ˣ) : OpCyclotomic3 A) *
        ((opCyclotomic3OmegaUnit : (OpCyclotomic3 A)ˣ) : OpCyclotomic3 A) ≠ 1) ∧
    (-(g : OpCyclotomic3 A) * ((h⁻¹ : (OpCyclotomic3 A)ˣ) : OpCyclotomic3 A) ≠
      ((opCyclotomic3OmegaUnit : (OpCyclotomic3 A)ˣ) : OpCyclotomic3 A) *
        ((h⁻¹ : (OpCyclotomic3 A)ˣ) : OpCyclotomic3 A) * (-(g : OpCyclotomic3 A))) ∧
    (((h⁻¹ : (OpCyclotomic3 A)ˣ) : OpCyclotomic3 A) * (-(g : OpCyclotomic3 A)) =
      ((opCyclotomic3OmegaUnit : (OpCyclotomic3 A)ˣ) : OpCyclotomic3 A) *
        (-(g : OpCyclotomic3 A)) * ((h⁻¹ : (OpCyclotomic3 A)ˣ) : OpCyclotomic3 A)) ∧
    (-(g : OpCyclotomic3 A) * ((h⁻¹ : (OpCyclotomic3 A)ˣ) : OpCyclotomic3 A) =
      ((opCyclotomic3OmegaUnit⁻¹ : (OpCyclotomic3 A)ˣ) : OpCyclotomic3 A) *
        ((h⁻¹ : (OpCyclotomic3 A)ˣ) : OpCyclotomic3 A) * (-(g : OpCyclotomic3 A))) := by
  have hcentral : ∀ x : OpCyclotomic3 A,
      ((opCyclotomic3OmegaUnit : (OpCyclotomic3 A)ˣ) : OpCyclotomic3 A) * x =
        x * ((opCyclotomic3OmegaUnit : (OpCyclotomic3 A)ˣ) : OpCyclotomic3 A) := by
    intro x
    simpa [opCyclotomic3OmegaUnit_val] using opCyclotomic3_omega_central x
  have hsq : ((opCyclotomic3OmegaUnit : (OpCyclotomic3 A)ˣ) : OpCyclotomic3 A) *
      ((opCyclotomic3OmegaUnit : (OpCyclotomic3 A)ˣ) : OpCyclotomic3 A) ≠ 1 :=
    opCyclotomic3_omega_sq_ne_one hneg
  have hiff := kleinBottle_aut_iff_zeta_sq_one hcentral hweyl
  have hfail : -(g : OpCyclotomic3 A) * ((h⁻¹ : (OpCyclotomic3 A)ˣ) : OpCyclotomic3 A) ≠
      ((opCyclotomic3OmegaUnit : (OpCyclotomic3 A)ˣ) : OpCyclotomic3 A) *
        ((h⁻¹ : (OpCyclotomic3 A)ˣ) : OpCyclotomic3 A) * (-(g : OpCyclotomic3 A)) := by
    intro heq
    exact hsq (hiff.mp heq)
  have hres := kleinBottle_orientifold_and_phaseFlip hcentral hweyl
  exact ⟨hsq, hfail, hres.1, hres.2⟩

/-- **General `n = 3` `CyclotomicData` F21 Obstruction**:
for ANY nontrivial ring `A` (`(1 : A) ≠ 0`) and ANY `C : CyclotomicData A 3`, `C.ζ ^ 2 ≠ 1`,
so every `n = 3` Weyl pair violates the naive Klein-bottle automorphism `(-g) h⁻¹ = ζ h⁻¹ (-g)`
unless orientifold-reversed or phase-flipped. -/
theorem cyclotomicData3_kleinBottle_obstruction (h1 : (1 : A) ≠ 0) (C : CyclotomicData A 3)
    {g h : Aˣ} (hweyl : (g : A) * (h : A) = (C.ζ : A) * (h : A) * (g : A)) :
    ((C.ζ : A) * (C.ζ : A) ≠ 1) ∧
    (-(g : A) * (↑h⁻¹ : A) ≠ (C.ζ : A) * (↑h⁻¹ : A) * (-(g : A))) ∧
    ((↑h⁻¹ : A) * (-(g : A)) = (C.ζ : A) * (-(g : A)) * (↑h⁻¹ : A)) ∧
    (-(g : A) * (↑h⁻¹ : A) = (↑C.ζ⁻¹ : A) * (↑h⁻¹ : A) * (-(g : A))) := by
  have hsq : (C.ζ : A) * (C.ζ : A) ≠ 1 := by
    intro hζ2
    have hζ3 : (C.ζ : A) ^ 3 = 1 := C.ζ_pow_val
    have hζ1 : (C.ζ : A) = 1 := by
      calc
        (C.ζ : A) = (C.ζ : A) * 1 := by rw [mul_one]
        _ = (C.ζ : A) * ((C.ζ : A) * (C.ζ : A)) := by rw [hζ2]
        _ = (C.ζ : A) ^ 3 := by simp [pow_succ, pow_zero, one_mul, mul_assoc]
        _ = 1 := hζ3
    have hsum : (1 : A) + (C.ζ : A) + (C.ζ : A) ^ 2 = 0 := by
      have hs := C.hζ_sum 1 (by omega) (by omega)
      simpa [Finset.sum_range_succ, pow_zero, pow_one, add_assoc] using hs
    have h3zero : (3 : A) = 0 := by
      have h111 : (1 : A) + 1 + 1 = 0 := by
        simpa [hζ1, sq] using hsum
      have h3 : (3 : A) = 1 + 1 + 1 := by
        change ((3 : ℕ) : A) = 1 + 1 + 1
        rw [show (3 : ℕ) = 1 + 1 + 1 from rfl, Nat.cast_add, Nat.cast_add, Nat.cast_one]
      rw [h3, h111]
    have h1zero : (1 : A) = 0 := by
      calc
        (1 : A) = (↑C.nU⁻¹ : A) * (C.nU : A) := by rw [Units.inv_mul]
        _ = (↑C.nU⁻¹ : A) * (3 : A) := by rw [C.hnU, Nat.cast_ofNat]
        _ = 0 := by rw [h3zero, mul_zero]
    exact h1 h1zero
  have hfail : -(g : A) * (↑h⁻¹ : A) ≠ (C.ζ : A) * (↑h⁻¹ : A) * (-(g : A)) := by
    intro heq
    exact hsq ((kleinBottle_aut_iff_zeta_sq_one C.hζ_central hweyl).mp heq)
  have hres := kleinBottle_orientifold_and_phaseFlip C.hζ_central hweyl
  exact ⟨hsq, hfail, hres.1, hres.2⟩

/-- Concrete `Mat2C` witness showing `-(1 : Mat2C) ≠ 0` and
`(opCyclotomic3OmegaUnit : OpCyclotomic3 Mat2C)^2 ≠ 1`. -/
theorem mat2C_opCyclotomic3_omega_sq_ne_one :
    -(1 : Matrix (Fin 2) (Fin 2) ℂ) ≠ 0 ∧
    ((opCyclotomic3OmegaUnit : (OpCyclotomic3 (Matrix (Fin 2) (Fin 2) ℂ))ˣ) :
        OpCyclotomic3 (Matrix (Fin 2) (Fin 2) ℂ)) *
      ((opCyclotomic3OmegaUnit : (OpCyclotomic3 (Matrix (Fin 2) (Fin 2) ℂ))ˣ) :
        OpCyclotomic3 (Matrix (Fin 2) (Fin 2) ℂ)) ≠ 1 := by
  have hneg : -(1 : Matrix (Fin 2) (Fin 2) ℂ) ≠ 0 := by
    intro h0
    have h00 := congrFun (congrFun h0 0) 0
    simp at h00
  exact ⟨hneg, opCyclotomic3_omega_sq_ne_one hneg⟩

/-- Explicit non-vacuous `n = 3` clock-shift Weyl pair in
`(OpCyclotomic3 (Matrix (Fin 3) (Fin 3) ℂ))ˣ` satisfying `g₃ * h₃ = ω * h₃ * g₃` and exhibiting
**F21** failure and its two resolutions. -/
def fin3ClockUnit : (OpCyclotomic3 (Matrix (Fin 3) (Fin 3) ℂ))ˣ where
  val := ⟨!![(1 : ℂ), 0, 0; 0, -1, 0; 0, 0, 0], !![(0 : ℂ), 0, 0; 0, -1, 0; 0, 0, 1]⟩
  inv := ⟨!![(1 : ℂ), 0, 0; 0, 0, 0; 0, 0, -1], !![(0 : ℂ), 0, 0; 0, 1, 0; 0, 0, -1]⟩
  val_inv := by
    apply InfoGeometry.Canonical.AlbertCayleyDickson.SplitQuaternion.OpCyclotomic3.ext <;>
      (ext i j; fin_cases i <;> fin_cases j <;> simp)
  inv_val := by
    apply InfoGeometry.Canonical.AlbertCayleyDickson.SplitQuaternion.OpCyclotomic3.ext <;>
      (ext i j; fin_cases i <;> fin_cases j <;> simp)

def fin3ShiftUnit : (OpCyclotomic3 (Matrix (Fin 3) (Fin 3) ℂ))ˣ where
  val := ⟨!![(0 : ℂ), 1, 0; 0, 0, 1; 1, 0, 0], 0⟩
  inv := ⟨!![(0 : ℂ), 0, 1; 1, 0, 0; 0, 1, 0], 0⟩
  val_inv := by
    apply InfoGeometry.Canonical.AlbertCayleyDickson.SplitQuaternion.OpCyclotomic3.ext <;>
      (ext i j; fin_cases i <;> fin_cases j <;> simp)
  inv_val := by
    apply InfoGeometry.Canonical.AlbertCayleyDickson.SplitQuaternion.OpCyclotomic3.ext <;>
      (ext i j; fin_cases i <;> fin_cases j <;> simp)

theorem fin3ClockShift_weyl :
    (fin3ClockUnit : OpCyclotomic3 (Matrix (Fin 3) (Fin 3) ℂ)) *
        (fin3ShiftUnit : OpCyclotomic3 (Matrix (Fin 3) (Fin 3) ℂ)) =
      ((opCyclotomic3OmegaUnit : (OpCyclotomic3 (Matrix (Fin 3) (Fin 3) ℂ))ˣ) :
          OpCyclotomic3 (Matrix (Fin 3) (Fin 3) ℂ)) *
        (fin3ShiftUnit : OpCyclotomic3 (Matrix (Fin 3) (Fin 3) ℂ)) *
        (fin3ClockUnit : OpCyclotomic3 (Matrix (Fin 3) (Fin 3) ℂ)) := by
  apply InfoGeometry.Canonical.AlbertCayleyDickson.SplitQuaternion.OpCyclotomic3.ext <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [fin3ClockUnit, fin3ShiftUnit, opCyclotomic3OmegaUnit_val, OpCyclotomic3.omega])

theorem fin3OpCyclotomic3_f21_witness :
    (((opCyclotomic3OmegaUnit : (OpCyclotomic3 (Matrix (Fin 3) (Fin 3) ℂ))ˣ) :
          OpCyclotomic3 (Matrix (Fin 3) (Fin 3) ℂ)) *
        ((opCyclotomic3OmegaUnit : (OpCyclotomic3 (Matrix (Fin 3) (Fin 3) ℂ))ˣ) :
          OpCyclotomic3 (Matrix (Fin 3) (Fin 3) ℂ)) ≠ 1) ∧
    (-(fin3ClockUnit : OpCyclotomic3 (Matrix (Fin 3) (Fin 3) ℂ)) *
          ((fin3ShiftUnit⁻¹ : (OpCyclotomic3 (Matrix (Fin 3) (Fin 3) ℂ))ˣ) :
            OpCyclotomic3 (Matrix (Fin 3) (Fin 3) ℂ)) ≠
        ((opCyclotomic3OmegaUnit : (OpCyclotomic3 (Matrix (Fin 3) (Fin 3) ℂ))ˣ) :
            OpCyclotomic3 (Matrix (Fin 3) (Fin 3) ℂ)) *
          ((fin3ShiftUnit⁻¹ : (OpCyclotomic3 (Matrix (Fin 3) (Fin 3) ℂ))ˣ) :
            OpCyclotomic3 (Matrix (Fin 3) (Fin 3) ℂ)) *
          (-(fin3ClockUnit : OpCyclotomic3 (Matrix (Fin 3) (Fin 3) ℂ)))) ∧
    (((fin3ShiftUnit⁻¹ : (OpCyclotomic3 (Matrix (Fin 3) (Fin 3) ℂ))ˣ) :
          OpCyclotomic3 (Matrix (Fin 3) (Fin 3) ℂ)) *
          (-(fin3ClockUnit : OpCyclotomic3 (Matrix (Fin 3) (Fin 3) ℂ))) =
        ((opCyclotomic3OmegaUnit : (OpCyclotomic3 (Matrix (Fin 3) (Fin 3) ℂ))ˣ) :
            OpCyclotomic3 (Matrix (Fin 3) (Fin 3) ℂ)) *
          (-(fin3ClockUnit : OpCyclotomic3 (Matrix (Fin 3) (Fin 3) ℂ))) *
          ((fin3ShiftUnit⁻¹ : (OpCyclotomic3 (Matrix (Fin 3) (Fin 3) ℂ))ˣ) :
            OpCyclotomic3 (Matrix (Fin 3) (Fin 3) ℂ))) ∧
    (-(fin3ClockUnit : OpCyclotomic3 (Matrix (Fin 3) (Fin 3) ℂ)) *
          ((fin3ShiftUnit⁻¹ : (OpCyclotomic3 (Matrix (Fin 3) (Fin 3) ℂ))ˣ) :
            OpCyclotomic3 (Matrix (Fin 3) (Fin 3) ℂ)) =
        ((opCyclotomic3OmegaUnit⁻¹ : (OpCyclotomic3 (Matrix (Fin 3) (Fin 3) ℂ))ˣ) :
            OpCyclotomic3 (Matrix (Fin 3) (Fin 3) ℂ)) *
          ((fin3ShiftUnit⁻¹ : (OpCyclotomic3 (Matrix (Fin 3) (Fin 3) ℂ))ˣ) :
            OpCyclotomic3 (Matrix (Fin 3) (Fin 3) ℂ)) *
          (-(fin3ClockUnit : OpCyclotomic3 (Matrix (Fin 3) (Fin 3) ℂ)))) := by
  have hneg : -(1 : Matrix (Fin 3) (Fin 3) ℂ) ≠ 0 := by
    intro h0
    have h00 := congrFun (congrFun h0 0) 0
    simp at h00
  exact opCyclotomic3_kleinBottle_falsification hneg fin3ClockShift_weyl

end WeylModeAndCyclotomicBridges

/-! ## Node 5: Master Quantum Klein-Bottle & Orbifold Synthesis -/

/-- Master synthesis for **F21–F22** unifying:
1. Klein bottle `π₁(K)` & `D_∞` inside `(Block2 A)ˣ` (with `invShear = gradeEps * transMat` and
   exact faithfulness criterion `kleinBottle_faithful_iff`).
2. `SL(2, ℤ)` `S`/`T`, `ℤ₂`, metaplectic braid `F_q³ = S² ↔ q² = ζ` (**F22**), and phase-free
   `T_q` action on `weylSymMode`.
3. Signed `det = -1` reflection dichotomy (**F21**), Klein-bottle iff `ζ² = 1`, and unconditional
   orientifold/phase-conjugate resolutions on `weylMode`.
4. `Pin⁺` vs `Pin⁻` 1D/2D reflection duality (`gradeEps`, `bivectorK`, `sheetSwap`).
5. `n = 2` (`block2CyclotomicData2`) vs `n = 3` (`OpCyclotomic3`) dichotomy. -/
theorem master_quantum_klein_bottle_orbifold_synthesis
    {A B : Type*} [Ring A] [Ring B]
    (u : Aˣ) (b : A) {g h ζ q : Aˣ}
    (hζ : ∀ x : A, (ζ : A) * x = x * (ζ : A))
    (hq : ∀ x : A, (q : A) * x = x * (q : A))
    (hweyl : (g : A) * (h : A) = (ζ : A) * (h : A) * (g : A))
    (hq_weyl : g * h = (q * q) * h * g)
    (two : Aˣ) (htwo : (two : A) = 2)
    (hnegB : -(1 : B) ≠ 0)
    (m₁ m₂ k₁ k₂ : ℤ) :
    (invShear b = gradeEps * transMat b ∧
      glideUnit u * transUnit b * (glideUnit u)⁻¹ =
        transUnit (-((u : A) * b * (↑u⁻¹ : A))) ∧
      ((transUnit b)⁻¹ = transUnit b ↔ (2 : ℤ) • b = 0)) ∧
    (weylMode g⁻¹ h⁻¹ m₁ m₂ * weylMode g⁻¹ h⁻¹ k₁ k₂ =
        ((ζ ^ (-(k₁ * m₂)) : Aˣ) : A) * weylMode g⁻¹ h⁻¹ (m₁ + k₁) (m₂ + k₂) ∧
      weylMode h⁻¹ g m₁ m₂ * weylMode h⁻¹ g k₁ k₂ =
        ((ζ ^ (-(k₁ * m₂)) : Aˣ) : A) * weylMode h⁻¹ g (m₁ + k₁) (m₂ + k₂) ∧
      weylMode g (g * h) m₁ m₂ * weylMode g (g * h) k₁ k₂ =
        ((ζ ^ (-(k₁ * m₂)) : Aˣ) : A) * weylMode g (g * h) (m₁ + k₁) (m₂ + k₂) ∧
      (let step : Aˣ × Aˣ → Aˣ × Aˣ := fun p => (p.2⁻¹, q * p.2 * p.1)
       step (step (step (g, h))) = (g⁻¹, h⁻¹) ↔ q * q = ζ) ∧
      weylSymMode g (q⁻¹ * g * h) q m₁ m₂ = weylSymMode g h q (m₁ + m₂) m₂) ∧
    (((-(g : A)) * (↑h⁻¹ : A) = (ζ : A) * (↑h⁻¹ : A) * (-(g : A)) ↔ (ζ : A) * (ζ : A) = 1) ∧
      weylMode h⁻¹ ((-1 : Aˣ) * g) m₁ m₂ * weylMode h⁻¹ ((-1 : Aˣ) * g) k₁ k₂ =
        ((ζ ^ (-(k₁ * m₂)) : Aˣ) : A) * weylMode h⁻¹ ((-1 : Aˣ) * g) (m₁ + k₁) (m₂ + k₂) ∧
      weylMode ((-1 : Aˣ) * g) h⁻¹ m₁ m₂ * weylMode ((-1 : Aˣ) * g) h⁻¹ k₁ k₂ =
        (((ζ⁻¹) ^ (-(k₁ * m₂)) : Aˣ) : A) * weylMode ((-1 : Aˣ) * g) h⁻¹ (m₁ + k₁) (m₂ + k₂)) ∧
    ((gradeEps : Block2 A) * gradeEps = 1 ∧
      (bivectorK : Block2 A) * bivectorK = -1 ∧
      gradeEps * sheetSwap * gradeEps = -(sheetSwap : Block2 A) ∧
      gradeEps * bivectorK * gradeEps = -(bivectorK : Block2 A) ∧
      bivectorK * sheetSwap * (-bivectorK) = -(sheetSwap : Block2 A) ∧
      bivectorK * bivectorK * (-bivectorK) = (bivectorK : Block2 A)) ∧
    ((-((invEpsUnit : (Block2 A)ˣ) : Block2 A)) *
          ((sheetSwapUnit⁻¹ : (Block2 A)ˣ) : Block2 A) =
        ((block2CyclotomicData2 two htwo).ζ : Block2 A) *
          ((sheetSwapUnit⁻¹ : (Block2 A)ˣ) : Block2 A) *
          (-((invEpsUnit : (Block2 A)ˣ) : Block2 A)) ∧
      ((opCyclotomic3OmegaUnit : (OpCyclotomic3 B)ˣ) : OpCyclotomic3 B) *
        ((opCyclotomic3OmegaUnit : (OpCyclotomic3 B)ˣ) : OpCyclotomic3 B) ≠ 1) := by
  have hkb := kleinBottle_and_orbifold_in_block2 u b
  have hsl := weylMode_sl2z_orbifold_preserve hζ hweyl m₁ m₂ k₁ k₂
  have hmet := sl2z_metaplectic_braid_iff hζ hq hweyl
  have hq_u : ∀ x : Aˣ, q * x = x * q := unit_central_of_ring_central hq
  have hsym := (metaplecticT_pow_and_weylSymMode hq_u hq_weyl m₁ m₂).2.2
  have hres := weylMode_kleinBottle_orientifold_and_phaseFlip hζ hweyl m₁ m₂ k₁ k₂
  have hpin := pinPlus_vs_pinMinus_1D_and_2D (A := A)
  have hn2 := block2_n2_kleinBottle_weylMode two htwo m₁ m₂ k₁ k₂
  exact ⟨⟨invShear_eq_gradeEps_mul_transMat b, hkb.1, hkb.2.2.2⟩,
    ⟨hsl.2.1.1, hsl.2.2.1.1, hsl.2.2.2.1, hmet.2.2, hsym⟩,
    ⟨kleinBottle_aut_iff_zeta_sq_one hζ hweyl, hres.1.1, hres.2.1⟩,
    ⟨hpin.1.1, hpin.1.2, hpin.2.1.1, hpin.2.1.2, hpin.2.2.1.1, hpin.2.2.1.2⟩,
    ⟨hn2.1, opCyclotomic3_omega_sq_ne_one hnegB⟩⟩

end InfoGeometry.OperatorAlgebra.QuantumKleinBottleOrbifoldBridge

end
