/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace InfoGeometry.Canonical

open MvPolynomial Matrix Finset BigOperators

noncomputable section

/-! ## 1. The Planar Fat Point Algebra `𝕜[x, y] / (x, y)²` -/

/-- **Planar Fat Point Algebra (`Spec(𝕜[x, y] / (x, y)²)`):**
A 3-dimensional local Artinian commutative algebra with basis `{1, x, y}`
and 2-generator nilpotent maximal ideal `𝔪 = span{x, y}` satisfying `𝔪² = 0`. -/
@[ext]
structure PlanarFatPointAlg (𝕜 : Type*) where
  a0 : 𝕜
  ax : 𝕜
  ay : 𝕜

namespace PlanarFatPointAlg

section RingStructure

variable {𝕜 : Type*} [CommRing 𝕜]

def zero : PlanarFatPointAlg 𝕜 := ⟨0, 0, 0⟩
def one : PlanarFatPointAlg 𝕜 := ⟨1, 0, 0⟩
def add (u v : PlanarFatPointAlg 𝕜) : PlanarFatPointAlg 𝕜 :=
  ⟨u.a0 + v.a0, u.ax + v.ax, u.ay + v.ay⟩
def neg (u : PlanarFatPointAlg 𝕜) : PlanarFatPointAlg 𝕜 :=
  ⟨-u.a0, -u.ax, -u.ay⟩
def sub (u v : PlanarFatPointAlg 𝕜) : PlanarFatPointAlg 𝕜 :=
  ⟨u.a0 - v.a0, u.ax - v.ax, u.ay - v.ay⟩
def mul (u v : PlanarFatPointAlg 𝕜) : PlanarFatPointAlg 𝕜 :=
  ⟨u.a0 * v.a0, u.a0 * v.ax + u.ax * v.a0, u.a0 * v.ay + u.ay * v.a0⟩
def smul (c : 𝕜) (u : PlanarFatPointAlg 𝕜) : PlanarFatPointAlg 𝕜 :=
  ⟨c * u.a0, c * u.ax, c * u.ay⟩

instance : Zero (PlanarFatPointAlg 𝕜) := ⟨zero⟩
instance : One (PlanarFatPointAlg 𝕜) := ⟨one⟩
instance : Add (PlanarFatPointAlg 𝕜) := ⟨add⟩
instance : Neg (PlanarFatPointAlg 𝕜) := ⟨neg⟩
instance : Sub (PlanarFatPointAlg 𝕜) := ⟨sub⟩
instance : Mul (PlanarFatPointAlg 𝕜) := ⟨mul⟩
instance : SMul 𝕜 (PlanarFatPointAlg 𝕜) := ⟨smul⟩
instance {𝕜 : Type*} [CommRing 𝕜] : Inhabited (PlanarFatPointAlg 𝕜) := ⟨0⟩

@[simp] theorem a0_zero : (0 : PlanarFatPointAlg 𝕜).a0 = 0 := rfl
@[simp] theorem ax_zero : (0 : PlanarFatPointAlg 𝕜).ax = 0 := rfl
@[simp] theorem ay_zero : (0 : PlanarFatPointAlg 𝕜).ay = 0 := rfl
@[simp] theorem a0_one : (1 : PlanarFatPointAlg 𝕜).a0 = 1 := rfl
@[simp] theorem ax_one : (1 : PlanarFatPointAlg 𝕜).ax = 0 := rfl
@[simp] theorem ay_one : (1 : PlanarFatPointAlg 𝕜).ay = 0 := rfl
@[simp] theorem a0_add (u v : PlanarFatPointAlg 𝕜) : (u + v).a0 = u.a0 + v.a0 := rfl
@[simp] theorem ax_add (u v : PlanarFatPointAlg 𝕜) : (u + v).ax = u.ax + v.ax := rfl
@[simp] theorem ay_add (u v : PlanarFatPointAlg 𝕜) : (u + v).ay = u.ay + v.ay := rfl
@[simp] theorem a0_neg (u : PlanarFatPointAlg 𝕜) : (-u).a0 = -u.a0 := rfl
@[simp] theorem ax_neg (u : PlanarFatPointAlg 𝕜) : (-u).ax = -u.ax := rfl
@[simp] theorem ay_neg (u : PlanarFatPointAlg 𝕜) : (-u).ay = -u.ay := rfl
@[simp] theorem a0_sub (u v : PlanarFatPointAlg 𝕜) : (u - v).a0 = u.a0 - v.a0 := rfl
@[simp] theorem ax_sub (u v : PlanarFatPointAlg 𝕜) : (u - v).ax = u.ax - v.ax := rfl
@[simp] theorem ay_sub (u v : PlanarFatPointAlg 𝕜) : (u - v).ay = u.ay - v.ay := rfl
@[simp] theorem a0_mul (u v : PlanarFatPointAlg 𝕜) : (u * v).a0 = u.a0 * v.a0 := rfl
@[simp] theorem ax_mul (u v : PlanarFatPointAlg 𝕜) : (u * v).ax = u.a0 * v.ax + u.ax * v.a0 := rfl
@[simp] theorem ay_mul (u v : PlanarFatPointAlg 𝕜) : (u * v).ay = u.a0 * v.ay + u.ay * v.a0 := rfl
@[simp] theorem a0_smul (c : 𝕜) (u : PlanarFatPointAlg 𝕜) : (c • u).a0 = c * u.a0 := rfl
@[simp] theorem ax_smul (c : 𝕜) (u : PlanarFatPointAlg 𝕜) : (c • u).ax = c * u.ax := rfl
@[simp] theorem ay_smul (c : 𝕜) (u : PlanarFatPointAlg 𝕜) : (c • u).ay = c * u.ay := rfl

instance : CommRing (PlanarFatPointAlg 𝕜) where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  add_comm a b := by ext <;> simp [add_comm]
  neg_add_cancel a := by ext <;> simp
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  zsmul := zsmulRec
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring

@[simp] theorem a0_sum {ι : Type*} (s : Finset ι) (g : ι → PlanarFatPointAlg 𝕜) :
    (∑ i ∈ s, g i).a0 = ∑ i ∈ s, (g i).a0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

@[simp] theorem ax_sum {ι : Type*} (s : Finset ι) (g : ι → PlanarFatPointAlg 𝕜) :
    (∑ i ∈ s, g i).ax = ∑ i ∈ s, (g i).ax := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

@[simp] theorem ay_sum {ι : Type*} (s : Finset ι) (g : ι → PlanarFatPointAlg 𝕜) :
    (∑ i ∈ s, g i).ay = ∑ i ∈ s, (g i).ay := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

instance : Algebra 𝕜 (PlanarFatPointAlg 𝕜) where
  algebraMap :=
    { toFun := fun c => ⟨c, 0, 0⟩
      map_one' := rfl
      map_mul' := fun a b => by ext <;> simp
      map_zero' := rfl
      map_add' := fun a b => by ext <;> simp }
  commutes' c u := mul_comm _ _
  smul_def' c u := by
    change (⟨c * u.a0, c * u.ax, c * u.ay⟩ : PlanarFatPointAlg 𝕜) =
      (⟨c, 0, 0⟩ : PlanarFatPointAlg 𝕜) * u
    ext <;> simp

/-- First infinitesimal planar generator `x` (`dx` direction). -/
def xGen : PlanarFatPointAlg 𝕜 := ⟨0, 1, 0⟩

/-- Second infinitesimal planar generator `y` (`dy` direction). -/
def yGen : PlanarFatPointAlg 𝕜 := ⟨0, 0, 1⟩

@[simp] theorem a0_xGen : (xGen : PlanarFatPointAlg 𝕜).a0 = 0 := rfl
@[simp] theorem ax_xGen : (xGen : PlanarFatPointAlg 𝕜).ax = 1 := rfl
@[simp] theorem ay_xGen : (xGen : PlanarFatPointAlg 𝕜).ay = 0 := rfl
@[simp] theorem a0_yGen : (yGen : PlanarFatPointAlg 𝕜).a0 = 0 := rfl
@[simp] theorem ax_yGen : (yGen : PlanarFatPointAlg 𝕜).ax = 0 := rfl
@[simp] theorem ay_yGen : (yGen : PlanarFatPointAlg 𝕜).ay = 1 := rfl

theorem basis_decomp (u : PlanarFatPointAlg 𝕜) :
    u = algebraMap 𝕜 (PlanarFatPointAlg 𝕜) u.a0 + u.ax • xGen + u.ay • yGen := by
  ext <;> simp [Algebra.algebraMap_eq_smul_one]

/-- **Planar Fat-Point Nilpotency Relations (`x² = y² = x y = y x = 0`):**
Unlike the curvilinear triple point `𝕜[t]/(t³)` where `t² ≠ 0`, every product of two
planar tangent generators vanishes (`𝔪² = 0`). -/
theorem xGen_sq : (xGen : PlanarFatPointAlg 𝕜) ^ 2 = 0 := by
  rw [pow_two]; ext <;> simp

theorem yGen_sq : (yGen : PlanarFatPointAlg 𝕜) ^ 2 = 0 := by
  rw [pow_two]; ext <;> simp

theorem xGen_mul_yGen : (xGen : PlanarFatPointAlg 𝕜) * yGen = 0 := by
  ext <;> simp

theorem yGen_mul_xGen : (yGen : PlanarFatPointAlg 𝕜) * xGen = 0 := by
  ext <;> simp

end RingStructure

/-! ## 2. Exact Quotient Isomorphism `𝕜[X, Y] / (X, Y)² ≃ₐ[𝕜] PlanarFatPointAlg 𝕜` -/

section MvPolynomialQuotient

variable (𝕜 : Type*) [CommRing 𝕜]

/-- 1-jet evaluation homomorphism `𝕜[X₀, X₁] →ₐ[𝕜] PlanarFatPointAlg 𝕜` sending
`X₀ ↦ xGen` and `X₁ ↦ yGen`. -/
def jetEval : MvPolynomial (Fin 2) 𝕜 →ₐ[𝕜] PlanarFatPointAlg 𝕜 :=
  MvPolynomial.aeval ![xGen, yGen]

theorem jetEval_X0 : jetEval 𝕜 (X 0) = xGen := by
  simp [jetEval]

theorem jetEval_X1 : jetEval 𝕜 (X 1) = yGen := by
  simp [jetEval]

theorem jetEval_surjective : Function.Surjective (jetEval 𝕜) := by
  intro u
  refine ⟨C u.a0 + C u.ax * X 0 + C u.ay * X 1, ?_⟩
  simp only [map_add, map_mul, jetEval_X0, jetEval_X1]
  have hC : ∀ c : 𝕜, jetEval 𝕜 (C c) = algebraMap 𝕜 (PlanarFatPointAlg 𝕜) c := fun c => by
    simp [jetEval]
  rw [hC, hC, hC, ← Algebra.smul_def, ← Algebra.smul_def]
  exact (basis_decomp u).symm

/-- Explicit coefficient formula for `jetEval`. -/
theorem jetEval_eq_coeff (f : MvPolynomial (Fin 2) 𝕜) :
    jetEval 𝕜 f =
      ⟨f.coeff 0, f.coeff (Finsupp.single 0 1), f.coeff (Finsupp.single 1 1)⟩ := by
  have hmon : ∀ d : Fin 2 →₀ ℕ,
      jetEval 𝕜 (monomial d (f.coeff d)) =
        if d = 0 then ⟨f.coeff d, 0, 0⟩
        else if d = Finsupp.single 0 1 then ⟨0, f.coeff d, 0⟩
        else if d = Finsupp.single 1 1 then ⟨0, 0, f.coeff d⟩
        else 0 := by
    intro d
    rw [jetEval, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hd_cases :
        d = 0 ∨ d = Finsupp.single 0 1 ∨ d = Finsupp.single 1 1 ∨
          (2 ≤ d 0 ∨ 2 ≤ d 1 ∨ (1 ≤ d 0 ∧ 1 ≤ d 1)) := by
      by_cases h0 : d 0 = 0
      · by_cases h1 : d 1 = 0
        · left; ext i; fin_cases i <;> simp [h0, h1]
        · by_cases h1_1 : d 1 = 1
          · right; right; left; ext i; fin_cases i <;> simp [h0, h1_1]
          · right; right; right; right; left; omega
      · by_cases h0_1 : d 0 = 1
        · by_cases h1 : d 1 = 0
          · right; left; ext i; fin_cases i <;> simp [h0_1, h1]
          · right; right; right; right; right; omega
        · right; right; right; left; omega
    have hne00 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := by
      intro h; have := DFunLike.congr_fun h 0; simp at this
    have hne01 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := by
      intro h; have := DFunLike.congr_fun h 1; simp at this
    have hne10 : (Finsupp.single (1 : Fin 2) 1) ≠ Finsupp.single 0 1 := by
      intro h; have := DFunLike.congr_fun h 1; simp at this
    have hs00 : (Finsupp.single (0 : Fin 2) 1) 0 = 1 := Finsupp.single_eq_same
    have hs01 : (Finsupp.single (0 : Fin 2) 1) 1 = 0 := Finsupp.single_eq_of_ne (by decide)
    have hs10 : (Finsupp.single (1 : Fin 2) 1) 0 = 0 := Finsupp.single_eq_of_ne (by decide)
    have hs11 : (Finsupp.single (1 : Fin 2) 1) 1 = 1 := Finsupp.single_eq_same
    rcases hd_cases with rfl | rfl | rfl | hhigh
    · simp only [Finsupp.coe_zero, Pi.zero_apply, pow_zero, mul_one]
      ext <;> rfl
    · rw [hs00, hs01, pow_one, pow_zero, mul_one, ← Algebra.smul_def]
      simp only [hne00.symm, ↓reduceIte]
      ext <;> simp
    · rw [hs10, hs11, pow_zero, pow_one, one_mul, ← Algebra.smul_def]
      simp only [hne01.symm, hne10, ↓reduceIte]
      ext <;> simp
    · have hzero_prod : (xGen : PlanarFatPointAlg 𝕜) ^ d 0 * yGen ^ d 1 = 0 := by
        rcases hhigh with h20 | h21 | ⟨h10, h11⟩
        · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h20
          rw [hm, pow_add, xGen_sq, zero_mul, zero_mul]
        · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h21
          rw [hm, pow_add, yGen_sq, zero_mul, mul_zero]
        · obtain ⟨m0, hm0⟩ := Nat.exists_eq_add_of_le h10
          obtain ⟨m1, hm1⟩ := Nat.exists_eq_add_of_le h11
          rw [hm0, hm1, pow_add, pow_add, pow_one, pow_one]
          calc
            (xGen : PlanarFatPointAlg 𝕜) * xGen ^ m0 * (yGen * yGen ^ m1)
                = (xGen * yGen) * (xGen ^ m0 * yGen ^ m1) :=
                    mul_mul_mul_comm xGen (xGen ^ m0) yGen (yGen ^ m1)
            _ = 0 := by rw [xGen_mul_yGen, zero_mul]
      rw [hzero_prod, mul_zero]
      split_ifs with h1 h2 h3
      · subst h1; simp at hhigh
      · subst h2; simp at hhigh
      · subst h3; simp at hhigh
      · rfl
  conv_lhs => rw [f.as_sum]
  rw [map_sum]
  simp_rw [hmon]
  have hne00 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := by
    intro h; have := DFunLike.congr_fun h 0; simp at this
  have hne01 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := by
    intro h; have := DFunLike.congr_fun h 1; simp at this
  have hne10 : (Finsupp.single (1 : Fin 2) 1) ≠ Finsupp.single 0 1 := by
    intro h; have := DFunLike.congr_fun h 1; simp at this
  ext
  · rw [a0_sum]
    have hterm : ∀ d ∈ f.support,
        (if d = 0 then (⟨f.coeff d, 0, 0⟩ : PlanarFatPointAlg 𝕜)
          else if d = Finsupp.single 0 1 then ⟨0, f.coeff d, 0⟩
          else if d = Finsupp.single 1 1 then ⟨0, 0, f.coeff d⟩
          else 0).a0 = if d = 0 then f.coeff d else 0 := by
      intro d _
      by_cases h1 : d = 0
      · subst h1; simp
      · by_cases h2 : d = Finsupp.single 0 1
        · subst h2; simp [h1]
        · by_cases h3 : d = Finsupp.single 1 1
          · subst h3; simp [h1, h2]
          · simp [h1, h2, h3]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    by_cases h : (0 : Fin 2 →₀ ℕ) ∈ f.support
    · simp [h]
    · simp [h, MvPolynomial.notMem_support_iff.mp h]
  · rw [ax_sum]
    have hterm : ∀ d ∈ f.support,
        (if d = 0 then (⟨f.coeff d, 0, 0⟩ : PlanarFatPointAlg 𝕜)
          else if d = Finsupp.single 0 1 then ⟨0, f.coeff d, 0⟩
          else if d = Finsupp.single 1 1 then ⟨0, 0, f.coeff d⟩
          else 0).ax = if d = Finsupp.single 0 1 then f.coeff d else 0 := by
      intro d _
      by_cases h1 : d = 0
      · subst h1; simp [hne00]
      · by_cases h2 : d = Finsupp.single 0 1
        · subst h2; simp [h1]
        · by_cases h3 : d = Finsupp.single 1 1
          · subst h3; simp [h1, hne10]
          · simp [h1, h2, h3]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    by_cases h : Finsupp.single (0 : Fin 2) 1 ∈ f.support
    · simp [h]
    · simp [h, MvPolynomial.notMem_support_iff.mp h]
  · rw [ay_sum]
    have hterm : ∀ d ∈ f.support,
        (if d = 0 then (⟨f.coeff d, 0, 0⟩ : PlanarFatPointAlg 𝕜)
          else if d = Finsupp.single 0 1 then ⟨0, f.coeff d, 0⟩
          else if d = Finsupp.single 1 1 then ⟨0, 0, f.coeff d⟩
          else 0).ay = if d = Finsupp.single 1 1 then f.coeff d else 0 := by
      intro d _
      by_cases h1 : d = 0
      · subst h1; simp [hne01]
      · by_cases h2 : d = Finsupp.single 0 1
        · subst h2; simp [h1, hne10.symm]
        · by_cases h3 : d = Finsupp.single 1 1
          · subst h3; simp [h1, h2]
          · simp [h1, h2, h3]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    by_cases h : Finsupp.single (1 : Fin 2) 1 ∈ f.support
    · simp [h]
    · simp [h, MvPolynomial.notMem_support_iff.mp h]

/-- Maximal ideal `𝔪 = (X₀, X₁)` of the origin `(0, 0)` in `𝕜[X₀, X₁]`. -/
def originMaximalIdeal : Ideal (MvPolynomial (Fin 2) 𝕜) :=
  Ideal.span {X 0, X 1}

/-- Every element of `𝔪² = (X₀, X₁)²` lies in `ker(jetEval)`. -/
theorem originMaximalIdeal_sq_le_ker :
    originMaximalIdeal 𝕜 ^ 2 ≤ RingHom.ker (jetEval 𝕜).toRingHom := by
  rw [pow_two, Ideal.mul_le]
  intro r hr s hs
  rw [originMaximalIdeal, Ideal.mem_span_pair] at hr hs
  rcases hr with ⟨a, b, rfl⟩
  rcases hs with ⟨c, d, rfl⟩
  rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  have expand :
      (a * X 0 + b * X 1) * (c * X 0 + d * X 1) =
        (a * c) * (X 0 ^ 2) + (a * d + b * c) * (X 0 * X 1) + (b * d) * (X 1 ^ 2) := by
    ring
  rw [expand]
  simp [map_add, map_mul, map_pow, jetEval_X0, jetEval_X1, xGen_sq, yGen_sq, xGen_mul_yGen]

/-- **Exact Scheme Isomorphism (`𝕜[X, Y] / (X, Y)² ≃ₐ[𝕜] PlanarFatPointAlg 𝕜`):**
Proves that `ker(jetEval) = (X, Y)²` and identifies the coordinate ring of the
planar fat point with `PlanarFatPointAlg 𝕜`. -/
theorem ker_jetEval_eq_originMaximalIdeal_sq :
    RingHom.ker (jetEval 𝕜).toRingHom = originMaximalIdeal 𝕜 ^ 2 := by
  apply le_antisymm _ (originMaximalIdeal_sq_le_ker 𝕜)
  intro f hf
  rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, jetEval_eq_coeff] at hf
  have hc0 : f.coeff 0 = 0 := congr_arg PlanarFatPointAlg.a0 hf
  have hcx : f.coeff (Finsupp.single 0 1) = 0 := congr_arg PlanarFatPointAlg.ax hf
  have hcy : f.coeff (Finsupp.single 1 1) = 0 := congr_arg PlanarFatPointAlg.ay hf
  rw [f.as_sum]
  refine Submodule.sum_mem _ fun d _ => ?_
  by_cases hd0 : d = 0
  · subst hd0; simp [hc0]
  by_cases hdx : d = Finsupp.single 0 1
  · subst hdx; simp [hcx]
  by_cases hdy : d = Finsupp.single 1 1
  · subst hdy; simp [hcy]
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
  have hdeg2 : 2 ≤ d 0 ∨ 2 ≤ d 1 ∨ (1 ≤ d 0 ∧ 1 ≤ d 1) := by
    by_cases h0 : d 0 = 0
    · by_cases h1 : d 1 = 0
      · exfalso; apply hd0; ext i; fin_cases i <;> simp [h0, h1]
      · by_cases h1_1 : d 1 = 1
        · exfalso; apply hdy; ext i; fin_cases i <;> simp [h0, h1_1]
        · right; left; omega
    · by_cases h0_1 : d 0 = 1
      · by_cases h1 : d 1 = 0
        · exfalso; apply hdx; ext i; fin_cases i <;> simp [h0_1, h1]
        · right; right; omega
      · left; omega
  have hX0_mem : X 0 ∈ originMaximalIdeal 𝕜 := Ideal.subset_span (by simp)
  have hX1_mem : X 1 ∈ originMaximalIdeal 𝕜 := Ideal.subset_span (by simp)
  rcases hdeg2 with h20 | h21 | ⟨h10, h11⟩
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h20
    have hsq : X 0 * X 0 ∈ originMaximalIdeal 𝕜 ^ 2 := by
      rw [pow_two]; exact Ideal.mul_mem_mul hX0_mem hX0_mem
    convert Ideal.mul_mem_left _ (C (f.coeff d) * X 0 ^ m * X 1 ^ d 1) hsq using 1
    rw [hm, pow_add, pow_two]; ring
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h21
    have hsq : X 1 * X 1 ∈ originMaximalIdeal 𝕜 ^ 2 := by
      rw [pow_two]; exact Ideal.mul_mem_mul hX1_mem hX1_mem
    convert Ideal.mul_mem_left _ (C (f.coeff d) * X 0 ^ d 0 * X 1 ^ m) hsq using 1
    rw [hm, pow_add, pow_two]; ring
  · obtain ⟨m0, hm0⟩ := Nat.exists_eq_add_of_le h10
    obtain ⟨m1, hm1⟩ := Nat.exists_eq_add_of_le h11
    have hxy : X 0 * X 1 ∈ originMaximalIdeal 𝕜 ^ 2 := by
      rw [pow_two]; exact Ideal.mul_mem_mul hX0_mem hX1_mem
    convert Ideal.mul_mem_left _ (C (f.coeff d) * X 0 ^ m0 * X 1 ^ m1) hxy using 1
    rw [hm0, hm1, pow_add, pow_add, pow_one, pow_one]; ring

def quotientSchemeEquiv :
    (MvPolynomial (Fin 2) 𝕜 ⧸ originMaximalIdeal 𝕜 ^ 2) ≃ₐ[𝕜] PlanarFatPointAlg 𝕜 :=
  (Ideal.quotientEquivAlgOfEq 𝕜 (ker_jetEval_eq_originMaximalIdeal_sq 𝕜).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (jetEval_surjective 𝕜))

end MvPolynomialQuotient

/-! ## 3. Concrete 3 × 3 Matrix Realization, Chiral Radical `(N_x, N_y)` & Peirce Triangle Simplex -/

section MatrixRealization

variable (𝕜 : Type*) [CommRing 𝕜]

/-- First nilpotent radical generator `N_x = E_{1, 0}` on `Fin 3`. -/
def planarRadicalX : Matrix (Fin 3) (Fin 3) 𝕜 :=
  !![0, 0, 0;
     1, 0, 0;
     0, 0, 0]

/-- Second nilpotent radical generator `N_y = E_{2, 0}` on `Fin 3`. -/
def planarRadicalY : Matrix (Fin 3) (Fin 3) 𝕜 :=
  !![0, 0, 0;
     0, 0, 0;
     1, 0, 0]

/-- Chiral grading `Γ = diag(1, -1, -1)` separating the reduced point `(+1)`
from the 2D planar tangent space `(-1, -1)`. -/
def planarFatGrading : Matrix (Fin 3) (Fin 3) 𝕜 :=
  !![1, 0, 0;
     0, -1, 0;
     0, 0, -1]

theorem planarRadicalX_sq : planarRadicalX 𝕜 * planarRadicalX 𝕜 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [planarRadicalX]

theorem planarRadicalY_sq : planarRadicalY 𝕜 * planarRadicalY 𝕜 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [planarRadicalY]

theorem planarRadicalX_mul_Y : planarRadicalX 𝕜 * planarRadicalY 𝕜 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [planarRadicalX, planarRadicalY]

theorem planarRadicalY_mul_X : planarRadicalY 𝕜 * planarRadicalX 𝕜 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [planarRadicalX, planarRadicalY]

theorem planarFatGrading_anticomm_X :
    planarFatGrading 𝕜 * planarRadicalX 𝕜 = -(planarRadicalX 𝕜 * planarFatGrading 𝕜) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [planarFatGrading, planarRadicalX]

theorem planarFatGrading_anticomm_Y :
    planarFatGrading 𝕜 * planarRadicalY 𝕜 = -(planarRadicalY 𝕜 * planarFatGrading 𝕜) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [planarFatGrading, planarRadicalY]

/-- Explicit non-commutativity witness in `Matrix (Fin 3) (Fin 3) ℝ`:
`Γ * N_x ≠ N_x * Γ`. -/
theorem planarFatGrading_anticomm_witness :
    planarFatGrading ℝ * planarRadicalX ℝ ≠ planarRadicalX ℝ * planarFatGrading ℝ := by
  intro h
  have h10 := congr_fun (congr_fun h 1) 0
  simp [planarFatGrading, planarRadicalX, Matrix.mul_apply, Fin.sum_univ_three] at h10
  norm_num at h10

/-- Closed `3 × 3` real matrix non-commutativity witness (`N_x * N_xᵀ ≠ N_xᵀ * N_x`). -/
theorem planarRadicalX_transpose_noncomm :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℝ, A * B ≠ B * A := by
  refine ⟨planarRadicalX ℝ, (planarRadicalX ℝ)ᵀ, ?_⟩
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  simp [planarRadicalX, Matrix.mul_apply, Fin.sum_univ_three] at h00

/-- Concrete inequality form `N_x * N_xᵀ ≠ N_xᵀ * N_x` over `ℝ`. -/
theorem planarRadicalX_mul_transpose_ne :
    planarRadicalX ℝ * (planarRadicalX ℝ)ᵀ ≠ (planarRadicalX ℝ)ᵀ * planarRadicalX ℝ := by
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  simp [planarRadicalX, Matrix.mul_apply, Fin.sum_univ_three] at h00

/-- Polymorphic closed `3 × 3` matrix non-commutativity witness for any nontrivial `CommRing 𝕜`. -/
theorem planarRadicalX_transpose_noncomm_nontrivial {𝕜 : Type*} [CommRing 𝕜] [Nontrivial 𝕜] :
    ∃ A B : Matrix (Fin 3) (Fin 3) 𝕜, A * B ≠ B * A := by
  refine ⟨planarRadicalX 𝕜, (planarRadicalX 𝕜)ᵀ, ?_⟩
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  simp [planarRadicalX, Matrix.mul_apply, Fin.sum_univ_three] at h00

/-- Faithful matrix representation `PlanarFatPointAlg 𝕜 →ₐ[𝕜] Matrix (Fin 3) (Fin 3) 𝕜`. -/
def toMatrixAlgHom : PlanarFatPointAlg 𝕜 →ₐ[𝕜] Matrix (Fin 3) (Fin 3) 𝕜 where
  toFun u := u.a0 • (1 : Matrix (Fin 3) (Fin 3) 𝕜) +
    u.ax • planarRadicalX 𝕜 + u.ay • planarRadicalY 𝕜
  map_one' := by simp
  map_mul' u v := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [planarRadicalX, planarRadicalY, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  map_zero' := by simp
  map_add' u v := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [planarRadicalX, planarRadicalY]
  commutes' c := by simp [Algebra.algebraMap_eq_smul_one]

theorem toMatrixAlgHom_injective : Function.Injective (toMatrixAlgHom 𝕜) := by
  intro u v h
  have h00 := congr_fun (congr_fun h 0) 0
  have h10 := congr_fun (congr_fun h 1) 0
  have h20 := congr_fun (congr_fun h 2) 0
  simp [toMatrixAlgHom, planarRadicalX, planarRadicalY] at h00 h10 h20
  exact PlanarFatPointAlg.ext h00 h10 h20

/-- **Peirce Triangle Simplex (2-Generator Nilpotent Radical `(N_x, N_y)` Deformation of `Q`):**
Packages an idempotent projector `Q` (`Q² = Q`) together with a 2-generator nilpotent radical
`(N_x, N_y)` supported in the `Q`-corner (`Q N_x = N_x Q = N_x`, `Q N_y = N_y Q = N_y`) and
satisfying `N_x² = N_y² = N_x N_y = N_y N_x = 0`. -/
structure PeirceTriangleSimplex (n : Type*) (𝕜 : Type*)
    [Fintype n] [DecidableEq n] [CommRing 𝕜] where
  Q : Matrix n n 𝕜
  N_x : Matrix n n 𝕜
  N_y : Matrix n n 𝕜
  Q_idem : Q * Q = Q
  Q_mul_Nx : Q * N_x = N_x
  Nx_mul_Q : N_x * Q = N_x
  Q_mul_Ny : Q * N_y = N_y
  Ny_mul_Q : N_y * Q = N_y
  Nx_sq : N_x * N_x = 0
  Ny_sq : N_y * N_y = 0
  Nx_mul_Ny : N_x * N_y = 0
  Ny_mul_Nx : N_y * N_x = 0

/-- Canonical `3 × 3` realization of `PeirceTriangleSimplex` with `Q = 1`,
`N_x = planarRadicalX 𝕜`, `N_y = planarRadicalY 𝕜`. -/
def canonicalPeirceTriangleSimplex : PeirceTriangleSimplex (Fin 3) 𝕜 where
  Q := 1
  N_x := planarRadicalX 𝕜
  N_y := planarRadicalY 𝕜
  Q_idem := Matrix.one_mul 1
  Q_mul_Nx := Matrix.one_mul _
  Nx_mul_Q := Matrix.mul_one _
  Q_mul_Ny := Matrix.one_mul _
  Ny_mul_Q := Matrix.mul_one _
  Nx_sq := planarRadicalX_sq 𝕜
  Ny_sq := planarRadicalY_sq 𝕜
  Nx_mul_Ny := planarRadicalX_mul_Y 𝕜
  Ny_mul_Nx := planarRadicalY_mul_X 𝕜

instance {𝕜 : Type*} [CommRing 𝕜] : Inhabited (PeirceTriangleSimplex (Fin 3) 𝕜) where
  default := canonicalPeirceTriangleSimplex 𝕜

/-- Unital `𝕜`-algebra homomorphism `PlanarFatPointAlg 𝕜 →ₐ[𝕜] Matrix n n 𝕜` induced by
a `PeirceTriangleSimplex`, sending `u ↦ u.a0 • 1 + u.ax • N_x + u.ay • N_y`
(whose `Q`-corner `Q * (·) * Q` is `u.a0 • Q + u.ax • N_x + u.ay • N_y`, and which equals
`toMatrixAlgHom 𝕜` when `Q = 1`, `N_x = planarRadicalX 𝕜`, `N_y = planarRadicalY 𝕜`). -/
def peirceTriangleSimplex_algHom {n : Type*} [Fintype n] [DecidableEq n] {𝕜 : Type*} [CommRing 𝕜]
    (S : PeirceTriangleSimplex n 𝕜) : PlanarFatPointAlg 𝕜 →ₐ[𝕜] Matrix n n 𝕜 where
  toFun u := u.a0 • (1 : Matrix n n 𝕜) + u.ax • S.N_x + u.ay • S.N_y
  map_one' := by simp
  map_mul' u v := by
    simp only [a0_mul, ax_mul, ay_mul, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, S.Nx_sq, S.Ny_sq, S.Nx_mul_Ny, S.Ny_mul_Nx, smul_zero,
      add_zero]
    simp only [add_smul, smul_smul, mul_comm v.a0 u.a0, mul_comm v.a0 u.ax, mul_comm v.ax u.a0,
      mul_comm v.a0 u.ay, mul_comm v.ay u.a0]
    abel_nf
  map_zero' := by simp
  map_add' u v := by
    simp only [a0_add, ax_add, ay_add, add_smul]
    abel_nf
  commutes' c := by simp [Algebra.algebraMap_eq_smul_one]

/-- Non-unital `Q`-corner algebra homomorphism `PlanarFatPointAlg 𝕜 →ₙₐ[𝕜] Matrix n n 𝕜`
sending `u ↦ u.a0 • Q + u.ax • N_x + u.ay • N_y`. -/
def peirceTriangleSimplex_cornerHom {n : Type*} [Fintype n] [DecidableEq n]
    {𝕜 : Type*} [CommRing 𝕜] (S : PeirceTriangleSimplex n 𝕜) :
    PlanarFatPointAlg 𝕜 →ₙₐ[𝕜] Matrix n n 𝕜 where
  toFun u := u.a0 • S.Q + u.ax • S.N_x + u.ay • S.N_y
  map_mul' u v := by
    simp only [a0_mul, ax_mul, ay_mul, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul,
      S.Q_idem, S.Q_mul_Nx, S.Nx_mul_Q, S.Q_mul_Ny, S.Ny_mul_Q,
      S.Nx_sq, S.Ny_sq, S.Nx_mul_Ny, S.Ny_mul_Nx, smul_zero, add_zero]
    simp only [add_smul, smul_smul, mul_comm v.a0 u.a0, mul_comm v.a0 u.ax, mul_comm v.ax u.a0,
      mul_comm v.a0 u.ay, mul_comm v.ay u.a0]
    abel_nf
  map_zero' := by simp
  map_add' u v := by
    simp only [a0_add, ax_add, ay_add, add_smul]
    abel_nf
  map_smul' c u := by
    simp only [a0_smul, ax_smul, ay_smul, smul_add, smul_smul]
    rfl

/-- Compression to the `Q`-corner turns `peirceTriangleSimplex_algHom` into
`u ↦ u.a0 • Q + u.ax • N_x + u.ay • N_y`. -/
theorem peirceTriangleSimplex_corner_eq {n : Type*} [Fintype n] [DecidableEq n]
    {𝕜 : Type*} [CommRing 𝕜] (S : PeirceTriangleSimplex n 𝕜) (u : PlanarFatPointAlg 𝕜) :
    S.Q * peirceTriangleSimplex_algHom S u * S.Q =
      u.a0 • S.Q + u.ax • S.N_x + u.ay • S.N_y := by
  simp only [peirceTriangleSimplex_algHom, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
    OneHom.coe_mk, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, S.Q_idem, S.Q_mul_Nx, S.Nx_mul_Q, S.Q_mul_Ny, S.Ny_mul_Q]

/-- When `Q = 1`, `N_x = planarRadicalX 𝕜`, and `N_y = planarRadicalY 𝕜`,
`peirceTriangleSimplex_algHom` agrees identically with `toMatrixAlgHom 𝕜`. -/
theorem peirceTriangleSimplex_algHom_eq_toMatrixAlgHom :
    peirceTriangleSimplex_algHom (canonicalPeirceTriangleSimplex 𝕜) = toMatrixAlgHom 𝕜 := by
  ext u i j
  rfl

end MatrixRealization

/-! ## 4. Collision Limit (`ε → 0`) of a Non-Collinear 3-Vertex Planar Triangle -/

section TriangleCollisionLimit

variable {𝕜 : Type*} [Field 𝕜]

/-- 3-Point Planar Triangle Divided-Difference Operator:
Evaluates `f ∈ 𝕜[X₀, X₁]` on the non-collinear triangle
`p₀ = (0, 0)`, `p₁(ε) = (ε, 0)`, `p₂(ε) = (0, ε)` (`ε ≠ 0`). -/
def triangleDifferenceEval (ε : 𝕜) (f : MvPolynomial (Fin 2) 𝕜) : PlanarFatPointAlg 𝕜 :=
  let v0 := MvPolynomial.eval ![0, 0] f
  let v1 := MvPolynomial.eval ![ε, 0] f
  let v2 := MvPolynomial.eval ![0, ε] f
  ⟨v0, (v1 - v0) / ε, (v2 - v0) / ε⟩

/-- Quadratic-and-higher remainder term of the 3-point triangle divided-difference expansion. -/
def quadraticRemainder (ε : 𝕜) (f : MvPolynomial (Fin 2) 𝕜) : PlanarFatPointAlg 𝕜 :=
  let v0 := MvPolynomial.eval ![0, 0] f
  let v1 := MvPolynomial.eval ![ε, 0] f
  let v2 := MvPolynomial.eval ![0, ε] f
  ⟨0, ((v1 - v0) / ε - (jetEval 𝕜 f).ax) / ε, ((v2 - v0) / ε - (jetEval 𝕜 f).ay) / ε⟩

theorem eval_origin_eq_jetEval_a0 (f : MvPolynomial (Fin 2) 𝕜) :
    MvPolynomial.eval ![0, 0] f = (jetEval 𝕜 f).a0 := by
  rw [jetEval_eq_coeff]
  dsimp only
  conv_lhs => rw [f.as_sum]
  rw [map_sum]
  have hmon : ∀ d ∈ f.support,
      MvPolynomial.eval ![0, 0] (monomial d (f.coeff d)) =
        if d = 0 then f.coeff d else 0 := by
    intro d _
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    by_cases h0 : d 0 = 0
    · by_cases h1 : d 1 = 0
      · have hd : d = 0 := by ext i; fin_cases i <;> simp [h0, h1]
        simp [hd]
      · have hd : d ≠ 0 := by intro h; rw [h] at h1; simp at h1
        simp [hd, zero_pow h1]
    · have hd : d ≠ 0 := by intro h; rw [h] at h0; simp at h0
      simp [hd, zero_pow h0]
  rw [Finset.sum_congr rfl hmon, Finset.sum_ite_eq']
  by_cases h : (0 : Fin 2 →₀ ℕ) ∈ f.support
  · simp [h]
  · simp [h, MvPolynomial.notMem_support_iff.mp h]

/-- **Arbitrary-Polynomial Triangle Collision Expansion (`ε ≠ 0`):**
For every multivariate polynomial `f : MvPolynomial (Fin 2) 𝕜` and every `ε ≠ 0`,
`triangleDifferenceEval ε f = jetEval 𝕜 f + ε • quadraticRemainder ε f`. -/
theorem triangleDifferenceEval_eq_jetEval_add_smul
    (ε : 𝕜) (hε : ε ≠ 0) (f : MvPolynomial (Fin 2) 𝕜) :
    triangleDifferenceEval ε f = jetEval 𝕜 f + ε • quadraticRemainder ε f := by
  unfold triangleDifferenceEval quadraticRemainder
  ext
  · simp [eval_origin_eq_jetEval_a0]
  · simp only [ax_add, ax_smul]
    rw [mul_div_cancel₀ _ hε, add_sub_cancel]
  · simp only [ay_add, ay_smul]
    rw [mul_div_cancel₀ _ hε, add_sub_cancel]

/-- Exact Collision Formula (`ε ≠ 0`):
For any linear polynomial `f`, the 3-vertex triangle divided-difference evaluation equals
the planar fat point `jetEval f` (so `quadraticRemainder ε f = 0`). -/
theorem triangleDifferenceEval_linear_exact
    (ε : 𝕜) (hε : ε ≠ 0) (c dx dy : 𝕜) :
    triangleDifferenceEval ε (C c + C dx * X 0 + C dy * X 1) =
      jetEval 𝕜 (C c + C dx * X 0 + C dy * X 1) := by
  unfold triangleDifferenceEval
  simp only [map_add, map_mul, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    jetEval_X0, jetEval_X1]
  have hC : ∀ a : 𝕜, jetEval 𝕜 (C a) = algebraMap 𝕜 (PlanarFatPointAlg 𝕜) a := fun a => by
    simp [jetEval]
  rw [hC, hC, hC, ← Algebra.smul_def, ← Algebra.smul_def]
  ext <;> simp [Algebra.algebraMap_eq_smul_one] <;> field_simp [hε]

end TriangleCollisionLimit

end PlanarFatPointAlg

end

end InfoGeometry.Canonical
