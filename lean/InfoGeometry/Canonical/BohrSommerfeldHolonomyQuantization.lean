/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.CayleyDilatationConjugation
import InfoGeometry.Canonical.SouriauKKSForm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# Bohr–Sommerfeld Holonomy Quantization and Exact `so(3)` KKS Quantization

Bridges the compactified `U(1)` phase circle `expPhase` from `CayleyDilatationConjugation`
to the Bohr–Sommerfeld holonomy integrality condition and the concrete Kirillov–Kostant–Souriau
(`SouriauKKSForm`) 2-form on `so(3) ≃ ℝ³`:

1. `bohrSommerfeldHolonomy S := expPhase S` and `expPhase_eq_one_iff`:
   trivial holonomy `expPhase φ = 1` holds iff `φ ∈ 2πℤ`.
2. `bohrSommerfeld_quantized_iff`: action quantization `S = 2πk` (`k : ℤ`).
3. `so3Bracket`, `so3LieRing`, `so3LieAlgebra`, and `so3KKS`: cross-product Lie algebra
   `(ℝ³, ×)` and its exact KKS pairing `SouriauKKS.kksForm`.
4. `kksSphereArea r := 4 * π * r` and `kks_bohrSommerfeld_halfInteger_spin`:
   integrality of the KKS symplectic area `4πr` forces `2r ∈ ℤ` (spin quantization).
-/

namespace InfoGeometry.Canonical.BohrSommerfeldHolonomyQuantization

open InfoGeometry.Canonical.CayleyDilatationConjugation
open SouriauKKS

set_option autoImplicit false

/-- `U(1)` Bohr–Sommerfeld holonomy matrix attached to symplectic loop action `S`. -/
noncomputable def bohrSommerfeldHolonomy (S : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  expPhase S

theorem expPhase_apply_zero_zero (φ : ℝ) :
    expPhase φ 0 0 = (Real.cos φ : ℂ) := by
  simp [expPhase, compactU1Gen]

theorem expPhase_apply_one_zero (φ : ℝ) :
    expPhase φ 1 0 = (Real.sin φ : ℂ) := by
  simp [expPhase, compactU1Gen]

theorem expPhase_eq_one_iff (φ : ℝ) :
    expPhase φ = 1 ↔ ∃ k : ℤ, φ = k * (2 * Real.pi) := by
  constructor
  · intro h
    have h00 : expPhase φ 0 0 = (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 :=
      congrFun (congrFun h 0) 0
    rw [expPhase_apply_zero_zero] at h00
    have hcos_c : (Real.cos φ : ℂ) = ((1 : ℝ) : ℂ) := by simpa using h00
    have hcos : Real.cos φ = 1 := Complex.ofReal_injective hcos_c
    rw [Real.cos_eq_one_iff] at hcos
    rcases hcos with ⟨k, hk⟩
    exact ⟨k, hk.symm⟩
  · rintro ⟨k, rfl⟩
    have hcos : Real.cos (k * (2 * Real.pi)) = 1 := Real.cos_int_mul_two_pi k
    have hsq : Real.sin (k * (2 * Real.pi)) ^ 2 + Real.cos (k * (2 * Real.pi)) ^ 2 = 1 :=
      Real.sin_sq_add_cos_sq _
    have hsin : Real.sin (k * (2 * Real.pi)) = 0 := by
      rw [hcos] at hsq
      nlinarith
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [expPhase, compactU1Gen, hcos, hsin]

theorem bohrSommerfeld_quantized_iff (S : ℝ) :
    bohrSommerfeldHolonomy S = 1 ↔ ∃ k : ℤ, S = 2 * Real.pi * k := by
  rw [bohrSommerfeldHolonomy, expPhase_eq_one_iff]
  constructor <;> rintro ⟨k, hk⟩ <;> exact ⟨k, by linarith⟩

/-- Concrete `so(3)` cross-product Lie bracket on `Fin 3 → ℝ`. -/
def so3Bracket (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

theorem so3Bracket_skew (u v : Fin 3 → ℝ) :
    so3Bracket u v = -so3Bracket v u := by
  ext i
  fin_cases i <;> simp [so3Bracket] <;> ring

theorem so3Bracket_add_left (u₁ u₂ v : Fin 3 → ℝ) :
    so3Bracket (u₁ + u₂) v = so3Bracket u₁ v + so3Bracket u₂ v := by
  ext i
  fin_cases i <;> simp [so3Bracket] <;> ring

theorem so3Bracket_add_right (u v₁ v₂ : Fin 3 → ℝ) :
    so3Bracket u (v₁ + v₂) = so3Bracket u v₁ + so3Bracket u v₂ := by
  ext i
  fin_cases i <;> simp [so3Bracket] <;> ring

theorem so3Bracket_smul_left (a : ℝ) (u v : Fin 3 → ℝ) :
    so3Bracket (a • u) v = a • so3Bracket u v := by
  ext i
  fin_cases i <;> simp [so3Bracket] <;> ring

theorem so3Bracket_smul_right (a : ℝ) (u v : Fin 3 → ℝ) :
    so3Bracket u (a • v) = a • so3Bracket u v := by
  ext i
  fin_cases i <;> simp [so3Bracket] <;> ring

theorem so3Bracket_self (u : Fin 3 → ℝ) :
    so3Bracket u u = 0 := by
  ext i
  fin_cases i <;> simp [so3Bracket] <;> ring

theorem so3Bracket_jacobi (u v w : Fin 3 → ℝ) :
    so3Bracket u (so3Bracket v w) + so3Bracket v (so3Bracket w u) +
        so3Bracket w (so3Bracket u v) = 0 := by
  ext i
  fin_cases i <;> simp [so3Bracket] <;> ring

/-- Wrapper type equipping `ℝ³` with its `so(3)` cross-product Lie algebra instance. -/
@[ext]
structure SO3Vec where
  val : Fin 3 → ℝ

instance : Zero SO3Vec := ⟨⟨0⟩⟩
instance : Inhabited SO3Vec := ⟨0⟩
instance : Add SO3Vec := ⟨fun x y => ⟨x.val + y.val⟩⟩
instance : Neg SO3Vec := ⟨fun x => ⟨-x.val⟩⟩
instance : SMul ℝ SO3Vec := ⟨fun a x => ⟨a • x.val⟩⟩

@[simp] theorem so3_zero_val : (0 : SO3Vec).val = 0 := rfl
@[simp] theorem so3_add_val (x y : SO3Vec) : (x + y).val = x.val + y.val := rfl
@[simp] theorem so3_neg_val (x : SO3Vec) : (-x).val = -x.val := rfl
@[simp] theorem so3_smul_val (a : ℝ) (x : SO3Vec) : (a • x).val = a • x.val := rfl

instance : AddCommGroup SO3Vec where
  add_assoc x y z := by ext i; simp [add_assoc]
  zero_add x := by ext i; simp
  add_zero x := by ext i; simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel x := by ext i; simp
  add_comm x y := by ext i; simp [add_comm]

instance : Module ℝ SO3Vec where
  one_smul x := by ext i; simp
  mul_smul a b x := by ext i; simp; ring
  smul_zero a := by ext i; simp
  smul_add a x y := by ext i; simp; ring
  add_smul a b x := by ext i; simp; ring
  zero_smul x := by ext i; simp

instance : LieRing SO3Vec where
  bracket x y := ⟨so3Bracket x.val y.val⟩
  add_lie x y z := by ext i; exact congrFun (so3Bracket_add_left x.val y.val z.val) i
  lie_add x y z := by ext i; exact congrFun (so3Bracket_add_right x.val y.val z.val) i
  lie_self x := by ext i; exact congrFun (so3Bracket_self x.val) i
  leibniz_lie x y z := by
    ext i
    change so3Bracket x.val (so3Bracket y.val z.val) i =
      so3Bracket (so3Bracket x.val y.val) z.val i +
        so3Bracket y.val (so3Bracket x.val z.val) i
    fin_cases i <;> simp [so3Bracket] <;> ring

instance : LieAlgebra ℝ SO3Vec where
  lie_smul t x y := by ext i; exact congrFun (so3Bracket_smul_right t x.val y.val) i

/-- Dual linear functional on `SO3Vec` induced by `μ : Fin 3 → ℝ` via `dotProduct`. -/
def so3Dual (μ : Fin 3 → ℝ) : Module.Dual ℝ SO3Vec where
  toFun x := dotProduct μ x.val
  map_add' x y := dotProduct_add μ x.val y.val
  map_smul' a x := by
    change dotProduct μ (a • x.val) = a • dotProduct μ x.val
    simp [dotProduct, Finset.mul_sum, mul_left_comm]

/-- Concrete Kirillov–Kostant–Souriau pairing on `so(3) ≃ ℝ³`. -/
def so3KKS (μ u v : Fin 3 → ℝ) : ℝ :=
  dotProduct μ (so3Bracket u v)

theorem so3KKS_eq_kksForm (μ u v : Fin 3 → ℝ) :
    so3KKS μ u v = kksForm (so3Dual μ) ⟨u⟩ ⟨v⟩ :=
  rfl

theorem so3KKS_skew (μ u v : Fin 3 → ℝ) :
    so3KKS μ u v = -so3KKS μ v u :=
  kksForm_skew (so3Dual μ) ⟨u⟩ ⟨v⟩

theorem so3KKS_jacobi (μ u v w : Fin 3 → ℝ) :
    so3KKS μ u (so3Bracket v w) + so3KKS μ v (so3Bracket w u) +
        so3KKS μ w (so3Bracket u v) = 0 :=
  kksForm_jacobi (so3Dual μ) ⟨u⟩ ⟨v⟩ ⟨w⟩

/-- Symplectic area `∫_{S²} ω_KKS = 4πr` of the coadjoint sphere of radius `r` in `so(3)*`. -/
noncomputable def kksSphereArea (r : ℝ) : ℝ :=
  4 * Real.pi * r

/-- Bohr–Sommerfeld integrality on the `so(3)*` KKS sphere selects half-integer spin `2r ∈ ℤ`. -/
theorem kks_bohrSommerfeld_halfInteger_spin (r : ℝ) :
    bohrSommerfeldHolonomy (kksSphereArea r) = 1 ↔ ∃ n : ℤ, 2 * r = n := by
  rw [bohrSommerfeld_quantized_iff, kksSphereArea]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hmul : (2 * r - k) * (2 * Real.pi) = 0 := by linarith
    have hzero := (mul_eq_zero.mp hmul).resolve_right (mul_ne_zero two_ne_zero hpi)
    linarith
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    calc
      4 * Real.pi * r = 2 * Real.pi * (2 * r) := by ring
      _ = 2 * Real.pi * (n : ℝ) := by rw [hn]

end InfoGeometry.Canonical.BohrSommerfeldHolonomyQuantization
