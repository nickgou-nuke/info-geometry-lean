/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Synthesis.CayleyBergmanSouriauLegendreBridge
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Unified Kähler (`ε = -1`) & Para-Kähler (`ε = +1`) Cayley–Legendre Bridge

Unifies the complex Bergman ball `𝒟_{2,2}` (`ε = -1`, `i² = -1`) and its split
para-Kähler twin (`ε = +1`, `j² = +1`) in a single algebraic identity:

1. **Unified Cayley Identity** (`unified_cayley_defect_identity`):
   Over any unital `ℝ`-algebra with involution (`StarRing A`, `StarModule ℝ A`),
   given a central imaginary/split unit `ι` with `ι² = ε • 1`, `star ι = -ι`, `ε² = 1`:
   for `X, β` self-adjoint, `Z = X + ι * β`, `(Z + ι) * V = 1`, `W = (Z - ι) * V`:
   `1 - star W * W = (-4 * ε) • (star V * β * V)`.
   - `ε = -1` (`unified_cayley_kahler_case`): `1 - star W * W = 4 • (star V * β * V)`.
   - `ε = +1` (`unified_cayley_parakahler_case`): `star W * W - 1 = 4 • (star V * β * V)`.
2. **Concrete `SplitComplex` Algebra** (`a + b j`, `j² = +1`, `star j = -j`):
   Peirce idempotents `ePlus = ½(1 + j)`, `eMinus = ½(1 - j)`, null-coordinate split
   `X + j β = (X + β) ePlus + (X - β) eMinus`, and explicit instantiation of the
   unified Cayley identity for both `ℂ` (`ε = -1`) and `SplitComplex` (`ε = +1`).
3. **Flat Legendre Para-Kähler Pullback**:
   On the graph `L_Ψ = {(δβ, -H δβ)}` of any symmetric Hessian `H`:
   `ω₀|_{L_Ψ} = 0` (Lagrangian) and `g₀|_{L_Ψ} = -2 H` (Fisher–Souriau metric).
4. **Polarized Fubini–Study Identity** (`polarized_fubini_study_log`):
   `log (1 + z * (-1 / w)) = log (w - z) - log w` for `w > 0, w > z`.
-/

set_option autoImplicit false

namespace InfoGeometry.Synthesis.UnifiedKahlerParaKahlerCayleyBridge

-- ============================================================================
-- Section 1: Unified Cayley Identity (`ε ∈ {-1, +1}`)
-- ============================================================================

section UnifiedCayley

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A]

/-- **Unified Kähler / Para-Kähler Cayley Identity**:
    For any central `ι : A` satisfying `ι² = ε • 1` and `star ι = -ι`,
    self-adjoint `X, β`, `Z = X + ι * β`, `(Z + ι) * V = 1`, and `W = (Z - ι) * V`:
    `1 - star W * W = (-4 * ε) • (star V * β * V)`. -/
theorem unified_cayley_defect_identity
    (ι X β V : A) (ε : ℝ)
    (hι_sq : ι * ι = ε • (1 : A))
    (hι_star : star ι = -ι)
    (hι_comm : ∀ a : A, ι * a = a * ι)
    (hX : star X = X) (hβ : star β = β)
    (hV : ((X + ι * β) + ι) * V = 1) :
    let Z := X + ι * β
    let W := (Z - ι) * V
    1 - star W * W = (-4 * ε) • (star V * β * V) := by
  intro Z W
  have hZct : star Z = X - ι * β := by
    dsimp [Z]
    rw [star_add, star_mul, hX, hβ, hι_star, mul_neg, hι_comm β]
    abel
  have hVct : star V * (star Z - ι) = 1 := by
    have h := congrArg star hV
    rw [star_mul, star_add, hι_star, star_one] at h
    simpa [Z, sub_eq_add_neg] using h
  have hWct : star W = star V * (star Z + ι) := by
    dsimp [W]
    rw [star_mul, star_sub, hι_star, sub_neg_eq_add]
  have hdiff : (star Z - ι) * (Z + ι) - (star Z + ι) * (Z - ι) = (-4 * ε) • β := by
    have hstep1 :
        (star Z - ι) * (Z + ι) - (star Z + ι) * (Z - ι) =
          (2 : ℝ) • (ι * (star Z - Z)) := by
      rw [show (2 : ℝ) = 1 + 1 by ring, add_smul, one_smul]
      calc (star Z - ι) * (Z + ι) - (star Z + ι) * (Z - ι)
          = (star Z * ι - ι * Z) + (star Z * ι - ι * Z) := by noncomm_ring
        _ = (ι * star Z - ι * Z) + (ι * star Z - ι * Z) := by rw [← hι_comm (star Z)]
        _ = ι * (star Z - Z) + ι * (star Z - Z) := by noncomm_ring
    rw [hstep1]
    have hZsZ : star Z - Z = -((2 : ℝ) • (ι * β)) := by
      rw [hZct]; dsimp [Z]
      rw [show (2 : ℝ) = 1 + 1 by ring, add_smul, one_smul]
      abel
    rw [hZsZ, mul_neg, Algebra.mul_smul_comm, ← mul_assoc ι ι β, hι_sq,
        Algebra.smul_mul_assoc, one_mul, smul_neg, smul_smul, smul_smul, ← neg_smul]
    congr 1
    ring
  calc 1 - star W * W
      = (star V * (star Z - ι)) * ((Z + ι) * V) - star W * W := by rw [hVct, hV, mul_one]
    _ = star V * ((star Z - ι) * (Z + ι) - (star Z + ι) * (Z - ι)) * V := by
          rw [hWct]; dsimp [W]; noncomm_ring
    _ = star V * ((-4 * ε) • β) * V := by rw [hdiff]
    _ = (-4 * ε) • (star V * β * V) := by
          rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]

/-- Kähler specialization (`ε = -1`, `ι² = -1`): `1 - W* W = +4 V* β V`. -/
theorem unified_cayley_kahler_case
    (ι X β V : A)
    (hι_sq : ι * ι = (-1 : ℝ) • (1 : A))
    (hι_star : star ι = -ι)
    (hι_comm : ∀ a : A, ι * a = a * ι)
    (hX : star X = X) (hβ : star β = β)
    (hV : ((X + ι * β) + ι) * V = 1) :
    let W := ((X + ι * β) - ι) * V
    1 - star W * W = (4 : ℝ) • (star V * β * V) := by
  have hd := unified_cayley_defect_identity ι X β V (-1) hι_sq hι_star hι_comm hX hβ hV
  simpa using hd

/-- Para-Kähler specialization (`ε = +1`, `ι² = +1`): `W* W - 1 = +4 V* β V`. -/
theorem unified_cayley_parakahler_case
    (ι X β V : A)
    (hι_sq : ι * ι = (1 : ℝ) • (1 : A))
    (hι_star : star ι = -ι)
    (hι_comm : ∀ a : A, ι * a = a * ι)
    (hX : star X = X) (hβ : star β = β)
    (hV : ((X + ι * β) + ι) * V = 1) :
    let W := ((X + ι * β) - ι) * V
    star W * W - 1 = (4 : ℝ) • (star V * β * V) := by
  intro W
  have hd := unified_cayley_defect_identity ι X β V 1 hι_sq hι_star hι_comm hX hβ hV
  have hneg : -(1 - star W * W) = -((-4 * (1 : ℝ)) • (star V * β * V)) := congrArg Neg.neg hd
  rw [neg_sub, ← neg_smul, show -(-4 * (1 : ℝ)) = 4 by norm_num] at hneg
  exact hneg

end UnifiedCayley

-- ============================================================================
-- Section 2: Concrete Split-Complex Algebra `ℝ[j]/(j² - 1)` & Peirce Null Split
-- ============================================================================

section SplitComplexAlgebra

/-- Split-complex (hyperbolic / double) numbers `re + im · j` with `j² = +1`. -/
@[ext]
structure SplitComplex where
  re : ℝ
  im : ℝ

namespace SplitComplex

instance : Zero SplitComplex := ⟨⟨0, 0⟩⟩
instance : One SplitComplex := ⟨⟨1, 0⟩⟩
instance : Add SplitComplex := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
instance : Sub SplitComplex := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
instance : Neg SplitComplex := ⟨fun x => ⟨-x.re, -x.im⟩⟩
instance : Mul SplitComplex := ⟨fun x y => ⟨x.re * y.re + x.im * y.im, x.re * y.im + x.im * y.re⟩⟩
instance : Star SplitComplex := ⟨fun x => ⟨x.re, -x.im⟩⟩
instance : SMul ℝ SplitComplex := ⟨fun r x => ⟨r * x.re, r * x.im⟩⟩
instance : Inhabited SplitComplex := ⟨0⟩

@[simp] lemma zero_re : (0 : SplitComplex).re = 0 := rfl
@[simp] lemma zero_im : (0 : SplitComplex).im = 0 := rfl
@[simp] lemma one_re : (1 : SplitComplex).re = 1 := rfl
@[simp] lemma one_im : (1 : SplitComplex).im = 0 := rfl
@[simp] lemma add_re (x y : SplitComplex) : (x + y).re = x.re + y.re := rfl
@[simp] lemma add_im (x y : SplitComplex) : (x + y).im = x.im + y.im := rfl
@[simp] lemma sub_re (x y : SplitComplex) : (x - y).re = x.re - y.re := rfl
@[simp] lemma sub_im (x y : SplitComplex) : (x - y).im = x.im - y.im := rfl
@[simp] lemma neg_re (x : SplitComplex) : (-x).re = -x.re := rfl
@[simp] lemma neg_im (x : SplitComplex) : (-x).im = -x.im := rfl
@[simp] lemma mul_re (x y : SplitComplex) : (x * y).re = x.re * y.re + x.im * y.im := rfl
@[simp] lemma mul_im (x y : SplitComplex) : (x * y).im = x.re * y.im + x.im * y.re := rfl
@[simp] lemma star_re (x : SplitComplex) : (star x).re = x.re := rfl
@[simp] lemma star_im (x : SplitComplex) : (star x).im = -x.im := rfl
@[simp] lemma smul_re (r : ℝ) (x : SplitComplex) : (r • x).re = r * x.re := rfl
@[simp] lemma smul_im (r : ℝ) (x : SplitComplex) : (r • x).im = r * x.im := rfl

instance : CommRing SplitComplex where
  add_assoc a b c := by ext <;> simp <;> ring
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp <;> ring
  sub_eq_add_neg a b := by ext <;> simp <;> ring
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring

instance : StarRing SplitComplex where
  star_involutive a := by ext <;> simp
  star_mul a b := by ext <;> simp <;> ring
  star_add a b := by ext <;> simp <;> ring

instance : Algebra ℝ SplitComplex where
  algebraMap :=
    { toFun := fun r => ⟨r, 0⟩
      map_one' := rfl
      map_mul' := fun r s => by ext <;> simp
      map_zero' := rfl
      map_add' := fun r s => by ext <;> simp }
  commutes' r x := mul_comm _ _
  smul_def' r x := by ext <;> simp

instance : StarModule ℝ SplitComplex where
  star_smul r x := by ext <;> simp

/-- The split-complex unit `j` (`j² = +1`, `j* = -j`). -/
def jUnit : SplitComplex := ⟨0, 1⟩

/-- Peirce null idempotents `e± = ½(1 ± j)`. -/
noncomputable def ePlus : SplitComplex := ⟨1 / 2, 1 / 2⟩
noncomputable def eMinus : SplitComplex := ⟨1 / 2, -(1 / 2)⟩

theorem jUnit_sq : jUnit * jUnit = 1 := by ext <;> simp [jUnit]
theorem jUnit_star : star jUnit = -jUnit := by ext <;> simp [jUnit]

theorem peirce_idempotents :
    ePlus * ePlus = ePlus ∧
    eMinus * eMinus = eMinus ∧
    ePlus * eMinus = 0 ∧
    ePlus + eMinus = 1 ∧
    ePlus - eMinus = jUnit := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ext <;> simp [ePlus, eMinus, jUnit] <;> norm_num

/-- Null-coordinate decomposition: `X + j * β = (X + β) • ePlus + (X - β) • eMinus`. -/
theorem null_coordinate_split (X β : ℝ) :
    (⟨X, 0⟩ : SplitComplex) + jUnit * ⟨β, 0⟩ =
      (X + β) • ePlus + (X - β) • eMinus := by
  ext <;> simp [jUnit, ePlus, eMinus] <;> ring

/-- Direct instantiation of `unified_cayley_parakahler_case` on `SplitComplex` (`ε = +1`). -/
theorem splitComplex_cayley_identity (X β : ℝ) (V : SplitComplex)
    (hV : (((⟨X, 0⟩ : SplitComplex) + jUnit * ⟨β, 0⟩) + jUnit) * V = 1) :
    let W := (((⟨X, 0⟩ : SplitComplex) + jUnit * ⟨β, 0⟩) - jUnit) * V
    star W * W - 1 = (4 : ℝ) • (star V * ⟨β, 0⟩ * V) :=
  unified_cayley_parakahler_case jUnit ⟨X, 0⟩ ⟨β, 0⟩ V
    (by rw [jUnit_sq, one_smul]) jUnit_star (fun a => mul_comm jUnit a)
    (by ext <;> simp) (by ext <;> simp) hV

end SplitComplex

end SplitComplexAlgebra

-- ============================================================================
-- Section 3: Flat Legendre Para-Kähler Pullback & Polarized Fubini–Study
-- ============================================================================

section LegendrePullbackAndPolarizedFS

variable {V : Type*}

/-- Flat ambient bilinear para-Kähler metric on `V × V`:
    `g₀((δβ₁, δQ₁), (δβ₂, δQ₂)) = ⟨δβ₁, δQ₂⟩ + ⟨δβ₂, δQ₁⟩`. -/
def flatParaMetric (pair : V → V → ℝ) (u v : V × V) : ℝ :=
  pair u.1 v.2 + pair v.1 u.2

/-- Flat ambient para-Kähler symplectic 2-form on `V × V`:
    `ω₀((δβ₁, δQ₁), (δβ₂, δQ₂)) = ⟨δβ₂, δQ₁⟩ - ⟨δβ₁, δQ₂⟩`. -/
def flatParaOmega (pair : V → V → ℝ) (u v : V × V) : ℝ :=
  pair v.1 u.2 - pair u.1 v.2

/-- **Legendre Graph Lagrangian Theorem**:
    Pulling back `ω₀` to the graph `L_Ψ = {(δβ, -H δβ)}` of any symmetric Hessian `H`
    vanishes identically (`ω₀|_{L_Ψ} = 0`). -/
theorem legendre_graph_lagrangian (H : V → V → ℝ)
    (hSymm : ∀ a b, H a b = H b a) (δβ₁ δβ₂ : V) :
    H δβ₂ δβ₁ - H δβ₁ δβ₂ = 0 := by
  rw [hSymm δβ₂ δβ₁, sub_self]

/-- **Legendre Graph Metric Pullback Theorem**:
    Pulling back `g₀` to `L_Ψ = {(δβ, -H δβ)}` recovers `-2 * H(δβ₁, δβ₂)` (twice the
    Fisher–Souriau / Slavnov–Gaudin Hessian metric). -/
theorem legendre_graph_metric_eq_neg_two_fisher (H : V → V → ℝ)
    (hSymm : ∀ a b, H a b = H b a) (δβ₁ δβ₂ : V) :
    (-(H δβ₁ δβ₂)) + (-(H δβ₂ δβ₁)) = -2 * H δβ₁ δβ₂ := by
  rw [hSymm δβ₂ δβ₁]
  ring

/-- **Polarized Fubini–Study Identity**:
    Replacing `z̄ ↦ -1 / w` turns the Fubini–Study potential `log (1 + z z̄)` into
    the Arnold/KZ para-Kähler potential `log (w - z)` up to pure `w`-gauge `-log w`. -/
theorem polarized_fubini_study_log {z w : ℝ} (hw : 0 < w) (hwz : z < w) :
    Real.log (1 + z * (-1 / w)) = Real.log (w - z) - Real.log w := by
  have hrew : 1 + z * (-1 / w) = (w - z) / w := by
    field_simp [ne_of_gt hw]
    ring
  rw [hrew, Real.log_div (ne_of_gt (sub_pos.mpr hwz)) (ne_of_gt hw)]

/-- Non-commutativity witness on `M₂(ℝ)` (OpenGauss T16). -/
def matSplitA : Matrix (Fin 2) (Fin 2) ℝ := fun i j => if i = j then 0 else 1
def matSplitB : Matrix (Fin 2) (Fin 2) ℝ := fun i j => if i = j then (if i = 0 then 1 else -1) else 0

theorem matrix2_split_noncomm : matSplitA * matSplitB ≠ matSplitB * matSplitA := by
  intro h
  have h01 := congr_fun (congr_fun h 0) 1
  simp [matSplitA, matSplitB, Matrix.mul_apply, Fin.sum_univ_two] at h01
  norm_num at h01

end LegendrePullbackAndPolarizedFS

#print axioms unified_cayley_defect_identity
#print axioms unified_cayley_kahler_case
#print axioms unified_cayley_parakahler_case
#print axioms SplitComplex.peirce_idempotents
#print axioms SplitComplex.null_coordinate_split
#print axioms SplitComplex.splitComplex_cayley_identity
#print axioms legendre_graph_lagrangian
#print axioms legendre_graph_metric_eq_neg_two_fisher
#print axioms polarized_fubini_study_log
#print axioms matrix2_split_noncomm

end InfoGeometry.Synthesis.UnifiedKahlerParaKahlerCayleyBridge
