/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Algebra.ZornVectorMatrix
import Mathlib.Analysis.Quaternion
import Mathlib.Algebra.Lie.Killing
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Compact Zorn Lie Slice, Quaternions, Cartan–Schouten Connections & `sl₂(ℝ)` Companion

Formalizes inside the real split `ZornVectorMatrix ℝ` algebra:
1. **Compact Lie slice `Compact := ZornVec3 ℝ`** with bracket `[x, y] = -2 * (x × y)`.
2. **Quaternion embedding `quatSlice a x := ⟨a, x, -x, a⟩`**, `imaginaryZorn x`,
   `tangentZorn y`, `K0 := diagonal 1 (-1)`, multiplication correspondence to `Quaternion ℝ`,
   and orthogonal signature split `N(Q(a, x) + b • K0 + T(y)) = a² + ‖x‖² - b² - ‖y‖²`.
3. **Cartan cocycle and Killing normalization**: `g0 x y = -(1/8) * trace(ad x * ad y)`,
   `cartan = -4 * vol`, and transverse associator `Assoc(T x, T y, T z) = (cartan x y z / 2) • K0`.
4. **Cartan–Schouten connections `∇^t_x y = t • [x, y]`**: torsion `(2t - 1) • [x, y]`,
   curvature `t(t - 1) • [[x, y], z]`, unit-curvature `t = 1/2` formulas (`Ric = 2 g0`,
   `Scal = 6`, sectional quotient `= 1`), and spin-norm conservation `spin_norm_constant`.
5. **Section 8 noncompact `sl₂(ℝ)` split-quaternion companion**:
   `splitSlice a s t b := ⟨a, ![s, 0, 0], ![t, 0, 0], b⟩` identifying multiplication with
   `M₂(ℝ)` and restricting to `sl₂(ℝ)` on `a + b = 0`.
-/

noncomputable section

namespace InfoGeometry.Lie.CompactZornUnified

open scoped BigOperators Matrix
open InfoGeometry.Algebra

/-- `[kernel_verified]`: Compact three-dimensional real Lie-algebra carrier underlying the
imaginary quaternion slice of `ZornVectorMatrix ℝ`. -/
def Compact : Type := ZornVec3 ℝ

@[ext]
theorem Compact.ext {x y : Compact} (h : ∀ i : Fin 3, x i = y i) : x = y :=
  funext h

instance : AddCommGroup Compact := inferInstanceAs (AddCommGroup (Fin 3 → ℝ))
instance : Module ℝ Compact := inferInstanceAs (Module ℝ (Fin 3 → ℝ))
instance : Inhabited Compact := ⟨fun _ => 0⟩

@[simp] lemma Compact.zero_apply (i : Fin 3) : (0 : Compact) i = 0 := rfl
@[simp] lemma Compact.add_apply (x y : Compact) (i : Fin 3) : (x + y) i = x i + y i := rfl
@[simp] lemma Compact.sub_apply (x y : Compact) (i : Fin 3) : (x - y) i = x i - y i := rfl
@[simp] lemma Compact.neg_apply (x : Compact) (i : Fin 3) : (-x) i = -(x i) := rfl
@[simp] lemma Compact.smul_apply (r : ℝ) (x : Compact) (i : Fin 3) : (r • x) i = r * x i := rfl

/-- `[kernel_verified]`: Linear identification `Compact ≃ₗ[ℝ] (Fin 3 → ℝ)`. -/
def compactEquivVec3 : Compact ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `[kernel_verified]`: Standard basis vector `eᵢ : Compact`. -/
def e (i : Fin 3) : Compact := ZornVec3.basis i

@[simp] lemma e_apply (i j : Fin 3) : e i j = if i = j then 1 else 0 := by
  simp only [e, ZornVec3.basis, eq_comm]

@[simp] lemma e_zero_val (j : Fin 3) : e 0 j = ![1, 0, 0] j := by
  fin_cases j <;> simp [e_apply]

@[simp] lemma e_one_val (j : Fin 3) : e 1 j = ![0, 1, 0] j := by
  fin_cases j <;> simp [e_apply]

@[simp] lemma e_two_val (j : Fin 3) : e 2 j = ![0, 0, 1] j := by
  fin_cases j <;> simp [e_apply]

/-- `[kernel_verified]`: Cross product on `Compact`. -/
def crossC (x y : Compact) : Compact := ZornVec3.cross x y

@[simp] lemma crossC_zero (x y : Compact) : crossC x y 0 = x 1 * y 2 - x 2 * y 1 := by
  simp [crossC, ZornVec3.cross]
@[simp] lemma crossC_one (x y : Compact) : crossC x y 1 = x 2 * y 0 - x 0 * y 2 := by
  simp [crossC, ZornVec3.cross]
@[simp] lemma crossC_two (x y : Compact) : crossC x y 2 = x 0 * y 1 - x 1 * y 0 := by
  simp [crossC, ZornVec3.cross]

/-- `[kernel_verified]`: Standard coordinate basis of `Compact`. -/
def compactBasis : Module.Basis (Fin 3) ℝ Compact :=
  (Pi.basisFun ℝ (Fin 3)).map compactEquivVec3.symm

/-- `[kernel_verified]`: Compact `su(2)`-normalized bracket `[x, y] := -2 • (x × y)`. -/
def compactBracket (x y : Compact) : Compact :=
  fun i => -2 * crossC x y i

instance : Bracket Compact Compact := ⟨compactBracket⟩

@[simp]
lemma bracket_apply (x y : Compact) (i : Fin 3) :
    ⁅x, y⁆ i = -2 * crossC x y i := rfl

instance : LieRing Compact where
  add_lie x y z := by
    ext i
    fin_cases i <;> simp <;> ring
  lie_add x y z := by
    ext i
    fin_cases i <;> simp <;> ring
  lie_self x := by
    ext i
    fin_cases i <;> simp <;> ring
  leibniz_lie x y z := by
    ext i
    fin_cases i <;> simp <;> ring

instance : LieAlgebra ℝ Compact where
  lie_smul t x y := by
    ext i
    fin_cases i <;> simp <;> ring

/-- `[kernel_verified]`: Positive Euclidean inner product `g0 x y := x · y`. -/
def g0 (x y : Compact) : ℝ := ZornVec3.dot x y

/-- `[kernel_verified]`: Signed Euclidean volume form `vol x y z := x · (y × z)`. -/
def vol (x y z : Compact) : ℝ := ZornVec3.dot x (crossC y z)

/-- `[kernel_verified]`: Compact Cartan three-form `ω(x, y, z) := 2 * g0 x [y, z]`. -/
def cartan (x y z : Compact) : ℝ := 2 * g0 x ⁅y, z⁆

lemma g0_apply (x y : Compact) : g0 x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [g0, ZornVec3.dot, Fin.sum_univ_three]

lemma vol_apply (x y z : Compact) :
    vol x y z =
      x 0 * (y 1 * z 2 - y 2 * z 1) +
      x 1 * (y 2 * z 0 - y 0 * z 2) +
      x 2 * (y 0 * z 1 - y 1 * z 0) := by
  simp [vol, ZornVec3.dot, Fin.sum_univ_three]

theorem cartan_eq_neg_four_vol (x y z : Compact) :
    cartan x y z = -4 * vol x y z := by
  simp only [cartan, g0_apply, bracket_apply, vol_apply, crossC_zero, crossC_one, crossC_two]
  ring

theorem g0_lie_left (x y z : Compact) : g0 ⁅x, y⁆ z = g0 x ⁅y, z⁆ := by
  simp only [g0_apply, bracket_apply, crossC_zero, crossC_one, crossC_two]
  ring

theorem cartan_ordered_basis :
    cartan (e 0) (e 1) (e 2) = -4 := by
  rw [cartan_eq_neg_four_vol, vol_apply]
  simp

/-! ## Quaternion Slice, Transverse Plane & Split Orthogonal Form -/

/-- `[kernel_verified]`: Associative quaternion embedding `Q(a, x) := (a, x, -x, a)` inside
`ZornVectorMatrix ℝ`. -/
def quatSlice (a : ℝ) (x : Compact) : ZornVectorMatrix ℝ :=
  ⟨a, x, fun i => -(x i), a⟩

/-- `[kernel_verified]`: Pure imaginary quaternion slice `I(x) := (0, x, -x, 0)`. -/
def imaginaryZorn (x : Compact) : ZornVectorMatrix ℝ := quatSlice 0 x

/-- `[kernel_verified]`: Transverse three-plane `T(y) := (0, y, y, 0)`. -/
def tangentZorn (y : Compact) : ZornVectorMatrix ℝ := ⟨0, y, y, 0⟩

/-- `[kernel_verified]`: Peirce reflection axis `K0 := diagonal 1 (-1) = (1, 0, 0, -1)`. -/
def K0 : ZornVectorMatrix ℝ := ZornVectorMatrix.diagonal (1 : ℝ) (-1)

theorem quatSlice_mul (a b : ℝ) (x y : Compact) :
    ZornVectorMatrix.mul (quatSlice a x) (quatSlice b y) =
      quatSlice (a * b - g0 x y) (a • y + b • x - crossC x y) := by
  refine ZornVectorMatrix.ext ?_ ?_ ?_ ?_
  · simp [quatSlice, ZornVectorMatrix.mul, g0_apply, ZornVec3.dot, Fin.sum_univ_three]; ring
  · funext i
    fin_cases i <;>
      simp [quatSlice, ZornVectorMatrix.mul, ZornVec3.cross]
  · funext i
    fin_cases i <;>
      (simp [quatSlice, ZornVectorMatrix.mul, ZornVec3.cross]; ring)
  · simp [quatSlice, ZornVectorMatrix.mul, g0_apply, ZornVec3.dot, Fin.sum_univ_three]; ring

theorem imaginaryZorn_bracket (x y : Compact) :
    imaginaryZorn ⁅x, y⁆ =
      ZornVectorMatrix.commutator (imaginaryZorn x) (imaginaryZorn y) := by
  refine ZornVectorMatrix.ext ?_ ?_ ?_ ?_
  · simp [imaginaryZorn, quatSlice, ZornVectorMatrix.commutator, ZornVectorMatrix.sub,
      ZornVectorMatrix.neg, ZornVectorMatrix.add, ZornVectorMatrix.mul, ZornVec3.dot,
      Fin.sum_univ_three]; ring
  · funext i
    fin_cases i <;>
      simp [imaginaryZorn, quatSlice, ZornVectorMatrix.commutator, ZornVectorMatrix.sub,
        ZornVectorMatrix.neg, ZornVectorMatrix.add, ZornVectorMatrix.mul, ZornVec3.cross] <;>
      ring
  · funext i
    fin_cases i <;>
      simp [imaginaryZorn, quatSlice, ZornVectorMatrix.commutator, ZornVectorMatrix.sub,
        ZornVectorMatrix.neg, ZornVectorMatrix.add, ZornVectorMatrix.mul, ZornVec3.cross] <;>
      ring
  · simp [imaginaryZorn, quatSlice, ZornVectorMatrix.commutator, ZornVectorMatrix.sub,
      ZornVectorMatrix.neg, ZornVectorMatrix.add, ZornVectorMatrix.mul, ZornVec3.dot,
      Fin.sum_univ_three]; ring

/-- `[kernel_verified]`: Linear isomorphism `(ℝ × Compact) ≃ₗ[ℝ] Quaternion ℝ` sending
`(a, x) ↦ ⟨a, -x 0, -x 1, -x 2⟩` and converting `quatSlice_mul` into `Quaternion ℝ`
multiplication. -/
def quaternionCoordinates : (ℝ × Compact) ≃ₗ[ℝ] Quaternion ℝ where
  toFun p := ⟨p.1, -p.2 0, -p.2 1, -p.2 2⟩
  invFun q := (q.re, ![-q.imI, -q.imJ, -q.imK])
  left_inv p := by
    rcases p with ⟨a, x⟩
    apply Prod.ext
    · rfl
    · ext i; fin_cases i <;> simp
  right_inv q := by
    rcases q with ⟨r, i, j, k⟩
    simp
  map_add' p q := by
    ext <;> simp <;> ring
  map_smul' r p := by
    ext <;> simp

theorem quaternionCoordinates_mul (a b : ℝ) (x y : Compact) :
    quaternionCoordinates (a * b - g0 x y, a • y + b • x - crossC x y) =
      quaternionCoordinates (a, x) * quaternionCoordinates (b, y) := by
  ext <;> simp [quaternionCoordinates, g0_apply] <;> ring

theorem paravector_unitary_iff (a : ℝ) (x : Compact) :
    ‖quaternionCoordinates (a, x)‖ ^ 2 = 1 ↔ a ^ 2 + g0 x x = 1 := by
  have hnormSq :
      Quaternion.normSq (quaternionCoordinates (a, x)) = a ^ 2 + g0 x x := by
    simp only [Quaternion.normSq_def', g0_apply, sq]
    dsimp [quaternionCoordinates]
    ring
  rw [sq, ← Quaternion.normSq_eq_norm_mul_self, hnormSq]

theorem unitary_conjugation_compact_normSq (q u : Quaternion ℝ) (hq : ‖q‖ = 1) :
    ‖q * u * star q‖ = ‖u‖ := by
  rw [norm_mul, norm_mul, norm_star, hq, one_mul, mul_one]

theorem norm_splitCoordinates (a b : ℝ) (x y : Compact) :
    ZornVectorMatrix.norm (quatSlice a x + b • K0 + tangentZorn y) =
      a ^ 2 + g0 x x - b ^ 2 - g0 y y := by
  simp only [ZornVectorMatrix.norm, quatSlice, K0, ZornVectorMatrix.diagonal, tangentZorn,
    g0_apply, ZornVec3.dot, Fin.sum_univ_three]
  change (a + b * 1 + 0) * (a + b * (-1) + 0) -
      ((x 0 + b * 0 + y 0) * (-x 0 + b * 0 + y 0) +
       (x 1 + b * 0 + y 1) * (-x 1 + b * 0 + y 1) +
       (x 2 + b * 0 + y 2) * (-x 2 + b * 0 + y 2)) =
    a ^ 2 + (x 0 * x 0 + x 1 * x 1 + x 2 * x 2) - b ^ 2 -
      (y 0 * y 0 + y 1 * y 1 + y 2 * y 2)
  ring

/-- `[kernel_verified]`: Transverse associator recovers half the Cartan cocycle along `K0`:
`Assoc(T(x), T(y), T(z)) = (cartan x y z / 2) • K0`. -/
theorem tangentZorn_associator_chiral (x y z : Compact) :
    ZornVectorMatrix.associator (tangentZorn x) (tangentZorn y) (tangentZorn z) =
      (cartan x y z / 2) • K0 := by
  refine ZornVectorMatrix.ext ?_ ?_ ?_ ?_
  · simp [ZornVectorMatrix.associator, ZornVectorMatrix.sub, ZornVectorMatrix.neg,
      ZornVectorMatrix.add, ZornVectorMatrix.mul, tangentZorn, K0, ZornVectorMatrix.diagonal,
      cartan_eq_neg_four_vol, vol_apply, ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three]
    ring
  · funext i
    fin_cases i <;>
      simp [ZornVectorMatrix.associator, ZornVectorMatrix.sub, ZornVectorMatrix.neg,
        ZornVectorMatrix.add, ZornVectorMatrix.mul, tangentZorn, K0, ZornVectorMatrix.diagonal,
        ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three] <;>
      ring
  · funext i
    fin_cases i <;>
      simp [ZornVectorMatrix.associator, ZornVectorMatrix.sub, ZornVectorMatrix.neg,
        ZornVectorMatrix.add, ZornVectorMatrix.mul, tangentZorn, K0, ZornVectorMatrix.diagonal,
        ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three] <;>
      ring
  · simp [ZornVectorMatrix.associator, ZornVectorMatrix.sub, ZornVectorMatrix.neg,
      ZornVectorMatrix.add, ZornVectorMatrix.mul, tangentZorn, K0, ZornVectorMatrix.diagonal,
      cartan_eq_neg_four_vol, vol_apply, ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three]
    ring

/-! ## Adjoint Trace, Killing Metric & Cartan–Schouten Connections -/

lemma compactBasis_apply (i : Fin 3) : compactBasis i = e i := by
  ext j
  rw [compactBasis, Module.Basis.map_apply, Pi.basisFun_apply]
  change ((Pi.single i (1 : ℝ) : Fin 3 → ℝ) j) = e i j
  rw [e_apply, Pi.single_apply]
  simp only [eq_comm]

lemma compactBasis_repr (x : Compact) (i : Fin 3) : compactBasis.repr x i = x i := by
  rfl

/-- `[kernel_verified]`: Adjoint operator matrix trace recovers `-8 * g0 x y`. -/
theorem trace_ad_mul_ad (x y : Compact) :
    LinearMap.trace ℝ Compact (LieAlgebra.ad ℝ Compact x * LieAlgebra.ad ℝ Compact y) =
      -8 * g0 x y := by
  rw [LinearMap.trace_eq_matrix_trace ℝ compactBasis]
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three,
    LinearMap.toMatrix_apply, compactBasis_apply, compactBasis_repr, mul_apply_eq_comp,
    LieAlgebra.ad_apply, bracket_apply, crossC_zero, crossC_one,
    crossC_two, e_zero_val, e_one_val, e_two_val, g0_apply]
  simp [Fin.isValue]
  ring

theorem metric_eq_neg_eighth_killingForm (x y : Compact) :
    g0 x y =
      -(1 / 8 : ℝ) *
        LinearMap.trace ℝ Compact (LieAlgebra.ad ℝ Compact x * LieAlgebra.ad ℝ Compact y) := by
  rw [trace_ad_mul_ad]
  ring

/-- `[kernel_verified]`: One-parameter family of invariant Cartan–Schouten connections
`∇^t_x y := t • [x, y]`. -/
def conn (t : ℝ) (x y : Compact) : Compact := t • ⁅x, y⁆

/-- `[kernel_verified]`: Torsion `Tor^t(x, y) := ∇^t_x y - ∇^t_y x - [x, y] = (2t - 1) • [x, y]`. -/
def torsion (t : ℝ) (x y : Compact) : Compact := conn t x y - conn t y x - ⁅x, y⁆

/-- `[kernel_verified]`: Curvature operator `R^t(x, y) z := ∇^t_x (∇^t_y z) - ∇^t_y (∇^t_x z) - ∇^t_[x,y] z`. -/
def curvature (t : ℝ) (x y z : Compact) : Compact :=
  conn t x (conn t y z) - conn t y (conn t x z) - conn t ⁅x, y⁆ z

theorem torsion_eq (t : ℝ) (x y : Compact) :
    torsion t x y = (2 * t - 1) • ⁅x, y⁆ := by
  ext i
  fin_cases i <;>
    simp [torsion, conn] <;>
    ring

theorem curvature_apply (t : ℝ) (x y z : Compact) :
    curvature t x y z = (t * (t - 1)) • ⁅⁅x, y⁆, z⁆ := by
  ext i
  fin_cases i <;>
    simp [curvature, conn] <;>
    ring

theorem curvature_half (x y z : Compact) :
    curvature (1 / 2) x y z = g0 y z • x - g0 x z • y := by
  ext i
  fin_cases i <;>
    simp [curvature_apply, g0_apply] <;>
    ring

/-- `[kernel_verified]`: Ricci tensor of the Levi-Civita (`t = 1/2`) Cartan–Schouten
connection: `Ric(y, z) = 2 * g0 y z`. -/
def ricciHalf (y z : Compact) : ℝ :=
  ∑ i : Fin 3,
    g0 (e i) (curvature (1 / 2) (e i) y z)

theorem ricci_half_eq_two_metric (y z : Compact) :
    ricciHalf y z = 2 * g0 y z := by
  simp only [ricciHalf, Fin.sum_univ_three, curvature_half, g0_apply,
    Compact.sub_apply, Compact.smul_apply, e_zero_val, e_one_val, e_two_val]
  simp [Fin.isValue]
  ring

theorem scalarCurvature_half_eq_six :
    (∑ i : Fin 3, ricciHalf (e i) (e i)) = 6 := by
  simp only [Fin.sum_univ_three, ricci_half_eq_two_metric, g0_apply,
    e_zero_val, e_one_val, e_two_val]
  norm_num

theorem sectional_quotient_eq_one (x y : Compact)
    (hgram : g0 x x * g0 y y - g0 x y ^ 2 ≠ 0) :
    g0 (curvature (1 / 2) x y y) x / (g0 x x * g0 y y - g0 x y ^ 2) = 1 := by
  rw [curvature_half]
  have hnum : g0 (g0 y y • x - g0 x y • y) x = g0 x x * g0 y y - g0 x y ^ 2 := by
    simp only [g0_apply, Compact.sub_apply, Compact.smul_apply]
    ring
  rw [hnum, div_self hgram]

/-! ## Spin Conservation along Coordinate Lax Flow -/

theorem spin_norm_hasDerivAt_zero
    {μ G : ℝ → Compact} {t : ℝ}
    (hderiv : ∀ i : Fin 3, HasDerivAt (fun s => μ s i) (-(⁅μ t, G t⁆ i)) t) :
    HasDerivAt (fun s => g0 (μ s) (μ s)) 0 t := by
  have h0 := (hderiv 0).mul (hderiv 0)
  have h1 := (hderiv 1).mul (hderiv 1)
  have h2 := (hderiv 2).mul (hderiv 2)
  have hsum := (h0.add h1).add h2
  have hval :
      (-(⁅μ t, G t⁆ 0) * μ t 0 + μ t 0 * -(⁅μ t, G t⁆ 0)) +
      (-(⁅μ t, G t⁆ 1) * μ t 1 + μ t 1 * -(⁅μ t, G t⁆ 1)) +
      (-(⁅μ t, G t⁆ 2) * μ t 2 + μ t 2 * -(⁅μ t, G t⁆ 2)) = 0 := by
    simp; ring
  have hfn : (fun s => g0 (μ s) (μ s)) =
      (((fun s => μ s 0) * fun s => μ s 0) + (fun s => μ s 1) * fun s => μ s 1) +
        (fun s => μ s 2) * fun s => μ s 2 := by
    funext s
    simp [g0_apply]
  rw [hfn, ← hval]
  exact hsum

theorem spin_norm_constant
    {μ G : ℝ → Compact}
    (hderiv : ∀ t (i : Fin 3), HasDerivAt (fun s => μ s i) (-(⁅μ t, G t⁆ i)) t)
    (t : ℝ) :
    g0 (μ t) (μ t) = g0 (μ 0) (μ 0) :=
  is_const_of_deriv_eq_zero
    (fun s => (spin_norm_hasDerivAt_zero (hderiv s)).differentiableAt)
    (fun s => (spin_norm_hasDerivAt_zero (hderiv s)).deriv) t 0

/-! ## Section 8 Companion: Noncompact `sl₂(ℝ)` Split-Quaternion Slice -/

/-- `[kernel_verified]`: Section 8 collinear split-quaternion slice `(a, s e₀, t e₀, b)`
inside `ZornVectorMatrix ℝ`. -/
def splitSlice (a s t b : ℝ) : ZornVectorMatrix ℝ :=
  ⟨a, ![s, 0, 0], ![t, 0, 0], b⟩

theorem splitSlice_mul_eq_matrix_mul (a s t b c u v d : ℝ) :
    ZornVectorMatrix.mul (splitSlice a s t b) (splitSlice c u v d) =
      splitSlice (a * c + s * v) (a * u + d * s) (c * t + b * v) (t * u + b * d) := by
  refine ZornVectorMatrix.ext ?_ ?_ ?_ ?_
  · simp [splitSlice, ZornVectorMatrix.mul, ZornVec3.dot, Fin.sum_univ_three]
  · funext i
    fin_cases i <;>
      simp [splitSlice, ZornVectorMatrix.mul, ZornVec3.cross]
  · funext i
    fin_cases i <;>
      simp [splitSlice, ZornVectorMatrix.mul, ZornVec3.cross]
  · simp [splitSlice, ZornVectorMatrix.mul, ZornVec3.dot, Fin.sum_univ_three]

theorem splitSlice_norm_eq_det (a s t b : ℝ) :
    ZornVectorMatrix.norm (splitSlice a s t b) = a * b - s * t := by
  simp [splitSlice, ZornVectorMatrix.norm, ZornVec3.dot, Fin.sum_univ_three]

theorem splitSlice_commutator_sl2 (a s t c u v : ℝ) :
    ZornVectorMatrix.commutator (splitSlice a s t (-a)) (splitSlice c u v (-c)) =
      splitSlice (s * v - u * t) (2 * (a * u - c * s)) (2 * (c * t - a * v))
        (-(s * v - u * t)) := by
  refine ZornVectorMatrix.ext ?_ ?_ ?_ ?_
  · simp [ZornVectorMatrix.commutator, ZornVectorMatrix.sub, ZornVectorMatrix.neg,
      ZornVectorMatrix.add, splitSlice, ZornVectorMatrix.mul, ZornVec3.dot,
      Fin.sum_univ_three]; ring
  · funext i
    fin_cases i
    · simp [ZornVectorMatrix.commutator, ZornVectorMatrix.sub, ZornVectorMatrix.neg,
        ZornVectorMatrix.add, splitSlice, ZornVectorMatrix.mul, ZornVec3.cross]; ring
    · simp [ZornVectorMatrix.commutator, ZornVectorMatrix.sub, ZornVectorMatrix.neg,
        ZornVectorMatrix.add, splitSlice, ZornVectorMatrix.mul, ZornVec3.cross]
    · simp [ZornVectorMatrix.commutator, ZornVectorMatrix.sub, ZornVectorMatrix.neg,
        ZornVectorMatrix.add, splitSlice, ZornVectorMatrix.mul, ZornVec3.cross]
  · funext i
    fin_cases i
    · simp [ZornVectorMatrix.commutator, ZornVectorMatrix.sub, ZornVectorMatrix.neg,
        ZornVectorMatrix.add, splitSlice, ZornVectorMatrix.mul, ZornVec3.cross]; ring
    · simp [ZornVectorMatrix.commutator, ZornVectorMatrix.sub, ZornVectorMatrix.neg,
        ZornVectorMatrix.add, splitSlice, ZornVectorMatrix.mul, ZornVec3.cross]
    · simp [ZornVectorMatrix.commutator, ZornVectorMatrix.sub, ZornVectorMatrix.neg,
        ZornVectorMatrix.add, splitSlice, ZornVectorMatrix.mul, ZornVec3.cross]
  · simp [ZornVectorMatrix.commutator, ZornVectorMatrix.sub, ZornVectorMatrix.neg,
      ZornVectorMatrix.add, splitSlice, ZornVectorMatrix.mul, ZornVec3.dot,
      Fin.sum_univ_three]; ring

end InfoGeometry.Lie.CompactZornUnified
