/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Lie.CompactZornLieAndGeometry
import InfoGeometry.Lie.CompactZornObstructionAndKleinBridge
import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Lie.TraceForm
import Mathlib.Algebra.Lie.Cochain
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Section 2 Peirce-vs-Signature Splitting & Section 8 Noncompact `sl₂(ℝ)` Zorn Companion

Complements `CompactZornLieAndGeometry`, `CompactZornPluckerCohomology`, and
`CompactZornObstructionAndKleinBridge` with the remaining algebraic/geometric structures from
`CompactCartan_Revised.pdf`:

1. **Section 2 Peirce-vs-Signature Splitting (`ZornVectorMatrix ℝ`)**:
   - `P0 := diagonal 1 0` is idempotent (`P0_idem`), and `leftMulOp P0` projects onto the
     null coordinate subspace `⟨X.a, X.v, 0, 0⟩` (`leftMulOp_P0_apply`, `norm_leftMulOp_P0_eq_zero`),
   - `leftMulOp K0` exchanges the definite quaternion slice `quatSlice a x` and its
     negative-definite orthogonal complement `b • K0 + tangentZorn y` (`leftMulOp_K0_quatSlice`,
     `leftMulOp_K0_perp`, `norm_leftMulOp_K0`), proving that the Peirce projector `L_P` and the
     signature decomposition are distinct splittings.
2. **Section 8 Native Matrix Algebra Equivalence (`SplitSlice2 ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ`)**:
   - `ofMat2` embeds `M₂(ℝ)` multiplicatively into `ZornVectorMatrix ℝ` (`ofMat2_mul`,
     `ofMat2_norm : norm (ofMat2 M) = M.det`),
   - `splitSliceAlgEquiv` promotes `SplitSlice2` to an explicit associative real `AlgEquiv`.
3. **Section 8 Noncompact `sl₂(ℝ)` Lie Equivalence (`NoncompactSl2 ≃ₗ⁅ℝ⁆ LieAlgebra.SpecialLinear.sl (Fin 2) ℝ`)**:
   - Equips `NoncompactSl2` (`trace = 0` slice `(h, e, f) ↦ splitSlice h e f (-h)`) with native
     `LieRing` and `LieAlgebra ℝ` matching Zorn commutators (`toZorn_bracket`), and builds
     `noncompactSl2Equiv` into Mathlib's `LieAlgebra.SpecialLinear.sl (Fin 2) ℝ`.
4. **Indefinite Killing Metric (Signature `(2, 1)`), Cartan–Schouten Curvature & Weighted Trace**:
   - `killingForm_eq_eight_mul_gSl2` (`gSl2 X Y = (1 / 8) * killingForm X Y`, opposite sign to
     compact `g0`),
   - explicit orthogonal basis `(basisH, basisE + basisF, basisE - basisF)` realizing signature `(2, 1)`,
   - torsion-free `t = 1/2` curvature `curvatureSl2_half`, Ricci tensor `-2 * gSl2`, sectional
     quotient `-1` (negative constant curvature companion to the compact `+1` slice), and
   - weighted-trace identity `trace_ad_commutator_sl2` with non-cyclicity witness on `(H, E, F)`.
5. **Native Scalar CE Cohomology `H³_CE(NoncompactSl2; ℝ) ≃ₗ[ℝ] ℝ`**:
   - Degree-1 two-sided primitive `sl2TwoPrimitive` (`sl2Differential1_twoPrimitive`),
   - native `sl2Differential2_eq_native` and six-term `sl2Differential3_eq_zero`,
   - `sl2ThirdCohomologyEquiv_cartanClass = 2` (`sl2CartanClass_ne_zero`).
-/

noncomputable section

namespace InfoGeometry.Lie.NoncompactZornSl2Companion

open scoped BigOperators Matrix
open InfoGeometry.Algebra
open InfoGeometry.Lie.CompactZornUnified

/-! ## 1. Section 2: Peirce Projector `L_P` vs. Norm Signature Splitting -/

/-- Null idempotent `P = (1, 0, 0, 0)` in `ZornVectorMatrix ℝ`. -/
def P0 : ZornVectorMatrix ℝ := ZornVectorMatrix.diagonal 1 0

theorem P0_idem : ZornVectorMatrix.mul P0 P0 = P0 := by
  refine ZornVectorMatrix.ext ?_ ?_ ?_ ?_
  · simp [P0, ZornVectorMatrix.diagonal, ZornVectorMatrix.mul, ZornVec3.dot]
  · funext i; fin_cases i <;> simp [P0, ZornVectorMatrix.diagonal, ZornVectorMatrix.mul, ZornVec3.cross]
  · funext i; fin_cases i <;> simp [P0, ZornVectorMatrix.diagonal, ZornVectorMatrix.mul, ZornVec3.cross]
  · simp [P0, ZornVectorMatrix.diagonal, ZornVectorMatrix.mul, ZornVec3.dot]

theorem leftMulOp_P0_apply (X : ZornVectorMatrix ℝ) :
    leftMulOp P0 X = ⟨X.a, X.v, 0, 0⟩ := by
  refine ZornVectorMatrix.ext ?_ ?_ ?_ ?_
  · simp [leftMulOp, P0, ZornVectorMatrix.diagonal, ZornVectorMatrix.mul, ZornVec3.dot]
  · funext i
    fin_cases i <;>
      simp [leftMulOp, P0, ZornVectorMatrix.diagonal, ZornVectorMatrix.mul, ZornVec3.cross]
  · funext i
    fin_cases i <;>
      simp [leftMulOp, P0, ZornVectorMatrix.diagonal, ZornVectorMatrix.mul, ZornVec3.cross]
  · simp [leftMulOp, P0, ZornVectorMatrix.diagonal, ZornVectorMatrix.mul, ZornVec3.dot]

theorem leftMulOp_P0_idem : leftMulOp P0 * leftMulOp P0 = leftMulOp P0 := by
  ext X
  · simp [mul_apply_eq_comp, leftMulOp_P0_apply]
  · simp [mul_apply_eq_comp, leftMulOp_P0_apply]
  · simp [mul_apply_eq_comp, leftMulOp_P0_apply]
  · simp [mul_apply_eq_comp, leftMulOp_P0_apply]

/-- The image of the Peirce projector `L_P` is totally isotropic (`norm = 0`). -/
theorem norm_leftMulOp_P0_eq_zero (X : ZornVectorMatrix ℝ) :
    ZornVectorMatrix.norm (leftMulOp P0 X) = 0 := by
  simp [leftMulOp_P0_apply, ZornVectorMatrix.norm, ZornVec3.dot]

/-- The complementary subspace `ker(L_P) = im(1 - L_P)` is also totally isotropic. -/
theorem norm_sub_leftMulOp_P0_eq_zero (X : ZornVectorMatrix ℝ) :
    ZornVectorMatrix.norm (X - leftMulOp P0 X) = 0 := by
  have hsub : X - leftMulOp P0 X = ⟨0, 0, X.w, X.b⟩ := by
    rw [leftMulOp_P0_apply]
    have hx : (⟨X.a, X.v, 0, 0⟩ : ZornVectorMatrix ℝ) =
        ⟨X.a, X.v, 0, 0⟩ := rfl
    rw [hx, sub_eq_add_neg]
    refine ZornVectorMatrix.ext ?_ ?_ ?_ ?_
    · exact add_neg_cancel X.a
    · funext i
      show X.v i + -(X.v i) = 0
      exact add_neg_cancel (X.v i)
    · funext i
      show X.w i + -(0 : ZornVec3 ℝ) i = X.w i
      simp
    · exact add_zero X.b
  rw [hsub]
  simp [ZornVectorMatrix.norm, ZornVec3.dot]

/-- `L_{K0}` maps the positive-definite quaternion slice onto its negative-definite complement. -/
theorem leftMulOp_K0_quatSlice (a : ℝ) (x : Compact) :
    leftMulOp K0 (quatSlice a x) = a • K0 + tangentZorn x := by
  rw [left_pole_reflection]
  refine ZornVectorMatrix.ext ?_ ?_ ?_ ?_
  · simp [quatSlice, K0, ZornVectorMatrix.diagonal, tangentZorn]
  · funext i; fin_cases i <;> simp [quatSlice, K0, ZornVectorMatrix.diagonal, tangentZorn]
  · funext i; fin_cases i <;> simp [quatSlice, K0, ZornVectorMatrix.diagonal, tangentZorn]
  · simp [quatSlice, K0, ZornVectorMatrix.diagonal, tangentZorn]

/-- `L_{K0}` maps the negative-definite complement back onto the quaternion slice. -/
theorem leftMulOp_K0_perp (b : ℝ) (y : Compact) :
    leftMulOp K0 (b • K0 + tangentZorn y) = quatSlice b y := by
  rw [left_pole_reflection]
  refine ZornVectorMatrix.ext ?_ ?_ ?_ ?_
  · simp [quatSlice, K0, ZornVectorMatrix.diagonal, tangentZorn]
  · funext i; fin_cases i <;> simp [quatSlice, K0, ZornVectorMatrix.diagonal, tangentZorn]
  · funext i; fin_cases i <;> simp [quatSlice, K0, ZornVectorMatrix.diagonal, tangentZorn]
  · simp [quatSlice, K0, ZornVectorMatrix.diagonal, tangentZorn]

/-- `L_{K0}` reverses the Zorn quadratic form `norm`. -/
theorem norm_leftMulOp_K0 (X : ZornVectorMatrix ℝ) :
    ZornVectorMatrix.norm (leftMulOp K0 X) = -ZornVectorMatrix.norm X := by
  rw [left_pole_reflection]
  simp only [ZornVectorMatrix.norm, ZornVec3.dot, Fin.sum_univ_three]
  simp [Fin.isValue]
  ring

/-! ## 2. Section 8: Native Matrix Algebra Equivalence `SplitSlice2 ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ` -/

/-- Embed a `2 × 2` real matrix into the `splitSlice` subalgebra of `ZornVectorMatrix ℝ`. -/
theorem mat2R_noncomm_witness :
    !![(0 : ℝ), 1; 0, 0] * !![0, 0; 1, 0] ≠ !![0, 0; 1, 0] * !![0, 1; 0, 0] := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
  simp [Matrix.mul_apply] at h00

def ofMat2 (M : Matrix (Fin 2) (Fin 2) ℝ) : ZornVectorMatrix ℝ :=
  splitSlice (M 0 0) (M 0 1) (M 1 0) (M 1 1)

theorem ofMat2_one : ofMat2 (1 : Matrix (Fin 2) (Fin 2) ℝ) = ZornVectorMatrix.one := by
  refine ZornVectorMatrix.ext ?_ ?_ ?_ ?_
  · simp [ofMat2, splitSlice, ZornVectorMatrix.one]
  · funext i; fin_cases i <;> simp [ofMat2, splitSlice, ZornVectorMatrix.one]
  · funext i; fin_cases i <;> simp [ofMat2, splitSlice, ZornVectorMatrix.one]
  · simp [ofMat2, splitSlice, ZornVectorMatrix.one]

theorem ofMat2_add (M N : Matrix (Fin 2) (Fin 2) ℝ) :
    ofMat2 (M + N) = ofMat2 M + ofMat2 N := by
  refine ZornVectorMatrix.ext ?_ ?_ ?_ ?_
  · simp [ofMat2, splitSlice]
  · funext i; fin_cases i <;> simp [ofMat2, splitSlice]
  · funext i; fin_cases i <;> simp [ofMat2, splitSlice]
  · simp [ofMat2, splitSlice]

theorem ofMat2_smul (r : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    ofMat2 (r • M) = r • ofMat2 M := by
  refine ZornVectorMatrix.ext ?_ ?_ ?_ ?_
  · simp [ofMat2, splitSlice]
  · funext i; fin_cases i <;> simp [ofMat2, splitSlice]
  · funext i; fin_cases i <;> simp [ofMat2, splitSlice]
  · simp [ofMat2, splitSlice]

theorem ofMat2_mul (M N : Matrix (Fin 2) (Fin 2) ℝ) :
    ZornVectorMatrix.mul (ofMat2 M) (ofMat2 N) = ofMat2 (M * N) := by
  unfold ofMat2
  rw [splitSlice_mul_eq_matrix_mul]
  refine ZornVectorMatrix.ext ?_ ?_ ?_ ?_
  · simp [splitSlice, Matrix.mul_apply, Fin.sum_univ_two]
  · funext i; fin_cases i <;> simp [splitSlice, Matrix.mul_apply, Fin.sum_univ_two]; ring
  · funext i; fin_cases i <;> simp [splitSlice, Matrix.mul_apply, Fin.sum_univ_two]; ring
  · simp [splitSlice, Matrix.mul_apply, Fin.sum_univ_two]

theorem ofMat2_norm (M : Matrix (Fin 2) (Fin 2) ℝ) :
    ZornVectorMatrix.norm (ofMat2 M) = M.det := by
  rw [ofMat2, splitSlice_norm_eq_det, Matrix.det_fin_two]

theorem ofMat2_injective : Function.Injective ofMat2 := by
  intro M N h
  ext i j
  have ha := congrArg ZornVectorMatrix.a h
  have hv0 := congrArg (fun Z => Z.v 0) h
  have hw0 := congrArg (fun Z => Z.w 0) h
  have hb := congrArg ZornVectorMatrix.b h
  fin_cases i <;> fin_cases j
  · exact ha
  · simpa [ofMat2, splitSlice] using hv0
  · simpa [ofMat2, splitSlice] using hw0
  · exact hb

/-- Four-parameter associative split-quaternion carrier `(a, s, t, b)` corresponding to
`splitSlice a s t b` inside `ZornVectorMatrix ℝ`. -/
@[ext]
structure SplitSlice2 where
  a : ℝ
  s : ℝ
  t : ℝ
  b : ℝ

namespace SplitSlice2

/-- Embed `SplitSlice2` into `ZornVectorMatrix ℝ`. -/
def toZorn (x : SplitSlice2) : ZornVectorMatrix ℝ :=
  splitSlice x.a x.s x.t x.b

theorem toZorn_injective : Function.Injective toZorn := by
  intro x y h
  ext
  · exact congrArg ZornVectorMatrix.a h
  · exact congrArg (fun Z => Z.v 0) h
  · exact congrArg (fun Z => Z.w 0) h
  · exact congrArg ZornVectorMatrix.b h

instance : Zero SplitSlice2 := ⟨⟨0, 0, 0, 0⟩⟩
instance : One SplitSlice2 := ⟨⟨1, 0, 0, 1⟩⟩
instance : Add SplitSlice2 := ⟨fun x y => ⟨x.a + y.a, x.s + y.s, x.t + y.t, x.b + y.b⟩⟩
instance : Neg SplitSlice2 := ⟨fun x => ⟨-x.a, -x.s, -x.t, -x.b⟩⟩
instance : Sub SplitSlice2 := ⟨fun x y => ⟨x.a - y.a, x.s - y.s, x.t - y.t, x.b - y.b⟩⟩
instance : SMul ℝ SplitSlice2 := ⟨fun r x => ⟨r * x.a, r * x.s, r * x.t, r * x.b⟩⟩
instance : Mul SplitSlice2 :=
  ⟨fun x y => ⟨x.a * y.a + x.s * y.t, x.a * y.s + x.s * y.b,
    x.t * y.a + x.b * y.t, x.t * y.s + x.b * y.b⟩⟩

@[simp] lemma zero_a : (0 : SplitSlice2).a = 0 := rfl
@[simp] lemma zero_s : (0 : SplitSlice2).s = 0 := rfl
@[simp] lemma zero_t : (0 : SplitSlice2).t = 0 := rfl
@[simp] lemma zero_b : (0 : SplitSlice2).b = 0 := rfl
@[simp] lemma one_a : (1 : SplitSlice2).a = 1 := rfl
@[simp] lemma one_s : (1 : SplitSlice2).s = 0 := rfl
@[simp] lemma one_t : (1 : SplitSlice2).t = 0 := rfl
@[simp] lemma one_b : (1 : SplitSlice2).b = 1 := rfl
@[simp] lemma add_a (x y : SplitSlice2) : (x + y).a = x.a + y.a := rfl
@[simp] lemma add_s (x y : SplitSlice2) : (x + y).s = x.s + y.s := rfl
@[simp] lemma add_t (x y : SplitSlice2) : (x + y).t = x.t + y.t := rfl
@[simp] lemma add_b (x y : SplitSlice2) : (x + y).b = x.b + y.b := rfl
@[simp] lemma neg_a (x : SplitSlice2) : (-x).a = -x.a := rfl
@[simp] lemma neg_s (x : SplitSlice2) : (-x).s = -x.s := rfl
@[simp] lemma neg_t (x : SplitSlice2) : (-x).t = -x.t := rfl
@[simp] lemma neg_b (x : SplitSlice2) : (-x).b = -x.b := rfl
@[simp] lemma sub_a (x y : SplitSlice2) : (x - y).a = x.a - y.a := rfl
@[simp] lemma sub_s (x y : SplitSlice2) : (x - y).s = x.s - y.s := rfl
@[simp] lemma sub_t (x y : SplitSlice2) : (x - y).t = x.t - y.t := rfl
@[simp] lemma sub_b (x y : SplitSlice2) : (x - y).b = x.b - y.b := rfl
@[simp] lemma smul_a (r : ℝ) (x : SplitSlice2) : (r • x).a = r * x.a := rfl
@[simp] lemma smul_s (r : ℝ) (x : SplitSlice2) : (r • x).s = r * x.s := rfl
@[simp] lemma smul_t (r : ℝ) (x : SplitSlice2) : (r • x).t = r * x.t := rfl
@[simp] lemma smul_b (r : ℝ) (x : SplitSlice2) : (r • x).b = r * x.b := rfl
@[simp] lemma mul_a (x y : SplitSlice2) : (x * y).a = x.a * y.a + x.s * y.t := rfl
@[simp] lemma mul_s (x y : SplitSlice2) : (x * y).s = x.a * y.s + x.s * y.b := rfl
@[simp] lemma mul_t (x y : SplitSlice2) : (x * y).t = x.t * y.a + x.b * y.t := rfl
@[simp] lemma mul_b (x y : SplitSlice2) : (x * y).b = x.t * y.s + x.b * y.b := rfl

instance : AddCommGroup SplitSlice2 where
  add_assoc x y z := by ext <;> simp <;> ring
  zero_add x := by ext <;> simp
  add_zero x := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel x := by ext <;> simp
  add_comm x y := by ext <;> simp <;> ring
  sub_eq_add_neg x y := by ext <;> simp <;> ring

instance : Ring SplitSlice2 where
  mul_assoc x y z := by ext <;> simp <;> ring
  one_mul x := by ext <;> simp
  mul_one x := by ext <;> simp
  left_distrib x y z := by ext <;> simp <;> ring
  right_distrib x y z := by ext <;> simp <;> ring
  zero_mul x := by ext <;> simp
  mul_zero x := by ext <;> simp
  npow := npowRec

def splitAlgebraMap : ℝ →+* SplitSlice2 where
  toFun r := ⟨r, 0, 0, r⟩
  map_one' := by ext <;> simp
  map_mul' r₁ r₂ := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' r₁ r₂ := by ext <;> simp

@[simp] lemma splitAlgebraMap_a (r : ℝ) : (splitAlgebraMap r).a = r := rfl
@[simp] lemma splitAlgebraMap_s (r : ℝ) : (splitAlgebraMap r).s = 0 := rfl
@[simp] lemma splitAlgebraMap_t (r : ℝ) : (splitAlgebraMap r).t = 0 := rfl
@[simp] lemma splitAlgebraMap_b (r : ℝ) : (splitAlgebraMap r).b = r := rfl

instance : SMul ℝ SplitSlice2 := inferInstance

instance : Algebra ℝ SplitSlice2 where
  algebraMap := splitAlgebraMap
  commutes' r x := by ext <;> simp [splitAlgebraMap, mul_comm]
  smul_def' r x := by ext <;> simp [splitAlgebraMap]

theorem toZorn_mul (x y : SplitSlice2) :
    (x * y).toZorn = ZornVectorMatrix.mul x.toZorn y.toZorn := by
  dsimp [toZorn]
  rw [splitSlice_mul_eq_matrix_mul]
  refine ZornVectorMatrix.ext ?_ ?_ ?_ ?_
  · simp [splitSlice]
  · funext i; fin_cases i <;> simp [splitSlice]; ring
  · funext i; fin_cases i <;> simp [splitSlice]; ring
  · simp [splitSlice]

/-- Native real algebra isomorphism between `SplitSlice2` and `Matrix (Fin 2) (Fin 2) ℝ`. -/
def splitSliceAlgEquiv : SplitSlice2 ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ where
  toFun x := !![x.a, x.s; x.t, x.b]
  invFun M := ⟨M 0 0, M 0 1, M 1 0, M 1 1⟩
  left_inv x := by ext <;> simp
  right_inv M := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_add' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  commutes' r := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Algebra.algebraMap_eq_smul_one]

theorem toZorn_eq_ofMat2 (x : SplitSlice2) :
    x.toZorn = ofMat2 (splitSliceAlgEquiv x) := by
  simp [toZorn, ofMat2, splitSliceAlgEquiv]

theorem norm_toZorn_eq_det (x : SplitSlice2) :
    ZornVectorMatrix.norm x.toZorn = (splitSliceAlgEquiv x).det := by
  rw [toZorn_eq_ofMat2, ofMat2_norm]

end SplitSlice2

/-! ## 3. Section 8: Noncompact `sl₂(ℝ)` Lie Equivalence & Signature `(2, 1)` Killing Metric -/

/-- Three-dimensional trace-zero carrier `⟨h, e, f⟩ ↦ splitSlice h e f (-h)` inside
`ZornVectorMatrix ℝ`. -/
@[ext]
structure NoncompactSl2 where
  h : ℝ
  e : ℝ
  f : ℝ

namespace NoncompactSl2

/-- Embed `NoncompactSl2` into `ZornVectorMatrix ℝ`. -/
def toZorn (X : NoncompactSl2) : ZornVectorMatrix ℝ :=
  splitSlice X.h X.e X.f (-X.h)

theorem toZorn_injective : Function.Injective toZorn := by
  intro X Y hXY
  ext
  · exact congrArg ZornVectorMatrix.a hXY
  · exact congrArg (fun Z => Z.v 0) hXY
  · exact congrArg (fun Z => Z.w 0) hXY

instance : Zero NoncompactSl2 := ⟨⟨0, 0, 0⟩⟩
instance : Add NoncompactSl2 := ⟨fun X Y => ⟨X.h + Y.h, X.e + Y.e, X.f + Y.f⟩⟩
instance : Neg NoncompactSl2 := ⟨fun X => ⟨-X.h, -X.e, -X.f⟩⟩
instance : Sub NoncompactSl2 := ⟨fun X Y => ⟨X.h - Y.h, X.e - Y.e, X.f - Y.f⟩⟩
instance : SMul ℝ NoncompactSl2 := ⟨fun r X => ⟨r * X.h, r * X.e, r * X.f⟩⟩
instance : Bracket NoncompactSl2 NoncompactSl2 :=
  ⟨fun X Y =>
    ⟨X.e * Y.f - Y.e * X.f,
     2 * (X.h * Y.e - Y.h * X.e),
     2 * (Y.h * X.f - X.h * Y.f)⟩⟩

@[simp] lemma zero_h : (0 : NoncompactSl2).h = 0 := rfl
@[simp] lemma zero_e : (0 : NoncompactSl2).e = 0 := rfl
@[simp] lemma zero_f : (0 : NoncompactSl2).f = 0 := rfl
@[simp] lemma add_h (X Y : NoncompactSl2) : (X + Y).h = X.h + Y.h := rfl
@[simp] lemma add_e (X Y : NoncompactSl2) : (X + Y).e = X.e + Y.e := rfl
@[simp] lemma add_f (X Y : NoncompactSl2) : (X + Y).f = X.f + Y.f := rfl
@[simp] lemma neg_h (X : NoncompactSl2) : (-X).h = -X.h := rfl
@[simp] lemma neg_e (X : NoncompactSl2) : (-X).e = -X.e := rfl
@[simp] lemma neg_f (X : NoncompactSl2) : (-X).f = -X.f := rfl
@[simp] lemma sub_h (X Y : NoncompactSl2) : (X - Y).h = X.h - Y.h := rfl
@[simp] lemma sub_e (X Y : NoncompactSl2) : (X - Y).e = X.e - Y.e := rfl
@[simp] lemma sub_f (X Y : NoncompactSl2) : (X - Y).f = X.f - Y.f := rfl
@[simp] lemma smul_h (r : ℝ) (X : NoncompactSl2) : (r • X).h = r * X.h := rfl
@[simp] lemma smul_e (r : ℝ) (X : NoncompactSl2) : (r • X).e = r * X.e := rfl
@[simp] lemma smul_f (r : ℝ) (X : NoncompactSl2) : (r • X).f = r * X.f := rfl
@[simp] lemma bracket_h (X Y : NoncompactSl2) : ⁅X, Y⁆.h = X.e * Y.f - Y.e * X.f := rfl
@[simp] lemma bracket_e (X Y : NoncompactSl2) : ⁅X, Y⁆.e = 2 * (X.h * Y.e - Y.h * X.e) := rfl
@[simp] lemma bracket_f (X Y : NoncompactSl2) : ⁅X, Y⁆.f = 2 * (Y.h * X.f - X.h * Y.f) := rfl

instance : AddCommGroup NoncompactSl2 where
  add_assoc X Y Z := by ext <;> simp <;> ring
  zero_add X := by ext <;> simp
  add_zero X := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel X := by ext <;> simp
  add_comm X Y := by ext <;> simp <;> ring
  sub_eq_add_neg X Y := by ext <;> simp <;> ring

instance : Module ℝ NoncompactSl2 where
  one_smul X := by ext <;> simp
  mul_smul r s X := by ext <;> simp <;> ring
  smul_zero r := by ext <;> simp
  smul_add r X Y := by ext <;> simp <;> ring
  add_smul r s X := by ext <;> simp <;> ring
  zero_smul X := by ext <;> simp

instance : LieRing NoncompactSl2 where
  add_lie X Y Z := by ext <;> simp <;> ring
  lie_add X Y Z := by ext <;> simp <;> ring
  lie_self X := by ext <;> simp
  leibniz_lie X Y Z := by ext <;> simp <;> ring

instance : LieAlgebra ℝ NoncompactSl2 where
  lie_smul r X Y := by ext <;> simp <;> ring

/-- Exact identification of the Lie bracket on `NoncompactSl2` with the Zorn commutator on the
trace-zero slice `(h, e e₀, f e₀, -h)`. -/
theorem toZorn_bracket (X Y : NoncompactSl2) :
    (⁅X, Y⁆).toZorn = ZornVectorMatrix.commutator X.toZorn Y.toZorn := by
  dsimp [toZorn]
  exact (splitSlice_commutator_sl2 X.h X.e X.f Y.h Y.e Y.f).symm

/-- Native Lie algebra equivalence `NoncompactSl2 ≃ₗ⁅ℝ⁆ LieAlgebra.SpecialLinear.sl (Fin 2) ℝ`. -/
def noncompactSl2Equiv : NoncompactSl2 ≃ₗ⁅ℝ⁆ LieAlgebra.SpecialLinear.sl (Fin 2) ℝ where
  toFun X :=
    ⟨!![X.h, X.e; X.f, -X.h], by
      change Matrix.trace !![X.h, X.e; X.f, -X.h] = 0
      simp [Matrix.trace]⟩
  invFun M := ⟨M.1 0 0, M.1 0 1, M.1 1 0⟩
  left_inv X := by ext <;> simp
  right_inv M := by
    apply Subtype.ext
    have htr : M.1 0 0 + M.1 1 1 = 0 := by
      have hm := M.2
      change Matrix.trace M.1 = 0 at hm
      simpa [Matrix.trace, Fin.sum_univ_two] using hm
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    linarith
  map_add' X Y := by
    apply Subtype.ext
    ext i j; fin_cases i <;> fin_cases j <;> simp; ring
  map_smul' r X := by
    apply Subtype.ext
    ext i j; fin_cases i <;> fin_cases j <;> simp
  map_lie' {X Y} := by
    apply Subtype.ext
    rw [LieAlgebra.SpecialLinear.sl_bracket]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Standard Chevalley basis generators of `NoncompactSl2`. -/
def basisH : NoncompactSl2 := ⟨1, 0, 0⟩
def basisE : NoncompactSl2 := ⟨0, 1, 0⟩
def basisF : NoncompactSl2 := ⟨0, 0, 1⟩

@[simp] theorem bracket_basisH_basisE : ⁅basisH, basisE⁆ = (2 : ℝ) • basisE := by
  ext <;> simp [basisH, basisE]

@[simp] theorem bracket_basisH_basisF : ⁅basisH, basisF⁆ = (-2 : ℝ) • basisF := by
  ext <;> simp [basisH, basisF]

@[simp] theorem bracket_basisE_basisF : ⁅basisE, basisF⁆ = basisH := by
  ext <;> simp [basisH, basisE, basisF]

/-- Explicit coordinate linear equivalence `NoncompactSl2 ≃ₗ[ℝ] (Fin 3 → ℝ)`. -/
def equivFin3 : NoncompactSl2 ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun X := ![X.h, X.e, X.f]
  invFun v := ⟨v 0, v 1, v 2⟩
  left_inv X := by ext <;> simp
  right_inv v := by ext i; fin_cases i <;> simp
  map_add' X Y := by ext i; fin_cases i <;> simp
  map_smul' r X := by ext i; fin_cases i <;> simp

/-- Ordered Chevalley basis `[basisH, basisE, basisF]` of `NoncompactSl2`. -/
def sl2Basis : Module.Basis (Fin 3) ℝ NoncompactSl2 :=
  (Pi.basisFun ℝ (Fin 3)).map equivFin3.symm

@[simp] lemma sl2Basis_zero : sl2Basis 0 = basisH := by
  ext <;> simp [sl2Basis, equivFin3, basisH, Pi.basisFun_apply]

@[simp] lemma sl2Basis_one : sl2Basis 1 = basisE := by
  ext <;> simp [sl2Basis, equivFin3, basisE, Pi.basisFun_apply]

@[simp] lemma sl2Basis_two : sl2Basis 2 = basisF := by
  ext <;> simp [sl2Basis, equivFin3, basisF, Pi.basisFun_apply]

@[simp] lemma sl2Basis_repr (X : NoncompactSl2) : sl2Basis.repr X = ![X.h, X.e, X.f] := by
  ext i; fin_cases i <;> simp [sl2Basis, equivFin3]

/-- Indefinite symmetric bilinear metric on `sl₂(ℝ)`: `gSl2 X Y = X.h Y.h + ½ (X.e Y.f + X.f Y.e)`. -/
def gSl2 (X Y : NoncompactSl2) : ℝ :=
  X.h * Y.h + (1 / 2 : ℝ) * (X.e * Y.f + X.f * Y.e)

theorem gSl2_symm (X Y : NoncompactSl2) : gSl2 X Y = gSl2 Y X := by
  simp only [gSl2]; ring

theorem gSl2_adjoint_invariant (X Y Z : NoncompactSl2) :
    gSl2 ⁅X, Y⁆ Z = gSl2 X ⁅Y, Z⁆ := by
  simp only [gSl2, bracket_h, bracket_e, bracket_f]; ring

/-- Matrix trace of `ad X ∘ ad Y` equals `+8 * gSl2 X Y` (opposite sign to compact `-8 * g0`). -/
theorem killingForm_eq_eight_mul_gSl2 (X Y : NoncompactSl2) :
    killingForm ℝ NoncompactSl2 X Y = 8 * gSl2 X Y := by
  change LinearMap.trace ℝ NoncompactSl2
    (LieAlgebra.ad ℝ NoncompactSl2 X * LieAlgebra.ad ℝ NoncompactSl2 Y) = 8 * gSl2 X Y
  rw [LinearMap.trace_eq_matrix_trace ℝ sl2Basis]
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three,
    LinearMap.toMatrix_apply, sl2Basis_zero, sl2Basis_one, sl2Basis_two, sl2Basis_repr,
    mul_apply_eq_comp, LieAlgebra.ad_apply, gSl2, basisH, basisE, basisF]
  simp [Fin.isValue]
  ring

theorem gSl2_eq_eighth_killingForm (X Y : NoncompactSl2) :
    gSl2 X Y = (1 / 8 : ℝ) * killingForm ℝ NoncompactSl2 X Y := by
  rw [killingForm_eq_eight_mul_gSl2]; ring

/-- Indefinite signature `(2, 1)` realized on the orthogonal basis
`(basisH, basisE + basisF, basisE - basisF)`. -/
theorem gSl2_signature_two_one :
    gSl2 basisH basisH = 1 ∧
    gSl2 (basisE + basisF) (basisE + basisF) = 1 ∧
    gSl2 (basisE - basisF) (basisE - basisF) = -1 ∧
    gSl2 basisH (basisE + basisF) = 0 ∧
    gSl2 basisH (basisE - basisF) = 0 ∧
    gSl2 (basisE + basisF) (basisE - basisF) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [gSl2, basisH, basisE, basisF] <;> norm_num

/-- Noncompact Cartan three-cocycle `ω(X, Y, Z) = 2 * gSl2 X ⁅Y, Z⁆`. -/
def cartanSl2 (X Y Z : NoncompactSl2) : ℝ :=
  2 * gSl2 X ⁅Y, Z⁆

theorem cartanSl2_eq_two_det (X Y Z : NoncompactSl2) :
    cartanSl2 X Y Z =
      2 * (X.h * (Y.e * Z.f - Y.f * Z.e) -
           X.e * (Y.h * Z.f - Y.f * Z.h) +
           X.f * (Y.h * Z.e - Y.e * Z.h)) := by
  simp only [cartanSl2, gSl2, bracket_h, bracket_e, bracket_f]; ring

theorem cartanSl2_basis : cartanSl2 basisH basisE basisF = 2 := by
  simp [cartanSl2, gSl2, basisH, basisE, basisF]

/-- Weighted adjoint trace recovers `+4 * cartanSl2 X Y Z`. -/
theorem trace_ad_commutator_sl2 (X Y Z : NoncompactSl2) :
    LinearMap.trace ℝ NoncompactSl2
      (LieAlgebra.ad ℝ NoncompactSl2 X *
        (LieAlgebra.ad ℝ NoncompactSl2 Y * LieAlgebra.ad ℝ NoncompactSl2 Z -
          LieAlgebra.ad ℝ NoncompactSl2 Z * LieAlgebra.ad ℝ NoncompactSl2 Y)) =
      4 * cartanSl2 X Y Z := by
  have hcomm :
      LieAlgebra.ad ℝ NoncompactSl2 Y * LieAlgebra.ad ℝ NoncompactSl2 Z -
          LieAlgebra.ad ℝ NoncompactSl2 Z * LieAlgebra.ad ℝ NoncompactSl2 Y =
        LieAlgebra.ad ℝ NoncompactSl2 ⁅Y, Z⁆ := by
    apply LinearMap.ext
    intro W
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, LieAlgebra.ad_apply]
    ext <;> simp
  rw [hcomm]
  have hk : LinearMap.trace ℝ NoncompactSl2
      (LieAlgebra.ad ℝ NoncompactSl2 X * LieAlgebra.ad ℝ NoncompactSl2 ⁅Y, Z⁆) =
      8 * gSl2 X ⁅Y, Z⁆ := killingForm_eq_eight_mul_gSl2 X ⁅Y, Z⁆
  rw [hk, cartanSl2]
  ring

theorem trace_ad_commutator_sl2_basis :
    LinearMap.trace ℝ NoncompactSl2
      (LieAlgebra.ad ℝ NoncompactSl2 basisH *
        (LieAlgebra.ad ℝ NoncompactSl2 basisE * LieAlgebra.ad ℝ NoncompactSl2 basisF -
          LieAlgebra.ad ℝ NoncompactSl2 basisF * LieAlgebra.ad ℝ NoncompactSl2 basisE)) = 8 := by
  rw [trace_ad_commutator_sl2, cartanSl2_basis]
  norm_num

/-- Because `ad basisH` does not commute with `ad basisE`, the weighted trace functional `τ_{ad H}`
fails cyclicity (exhibiting a nonzero commutator trace `8 ≠ 0`), even though ordinary trace is cyclic. -/
theorem not_commute_ad_basisH_basisE :
    ¬ Commute (LieAlgebra.ad ℝ NoncompactSl2 basisH) (LieAlgebra.ad ℝ NoncompactSl2 basisE) := by
  intro hc
  have hev := congrArg (fun φ : Module.End ℝ NoncompactSl2 => φ basisF) hc.eq
  simp only [mul_apply_eq_comp, LieAlgebra.ad_apply,
    bracket_basisE_basisF, bracket_basisH_basisF, lie_self, map_smul] at hev
  have he := congrArg NoncompactSl2.h hev
  norm_num [basisH] at he

/-! ## 4. Cartan–Schouten Connections on `NoncompactSl2` (Negative Curvature `-1`) -/

def connSl2 (t : ℝ) (X Y : NoncompactSl2) : NoncompactSl2 := t • ⁅X, Y⁆
def torsionSl2 (t : ℝ) (X Y : NoncompactSl2) : NoncompactSl2 := connSl2 t X Y - connSl2 t Y X - ⁅X, Y⁆
def curvatureSl2 (t : ℝ) (X Y Z : NoncompactSl2) : NoncompactSl2 :=
  connSl2 t X (connSl2 t Y Z) - connSl2 t Y (connSl2 t X Z) - connSl2 t ⁅X, Y⁆ Z

theorem torsionSl2_eq (t : ℝ) (X Y : NoncompactSl2) :
    torsionSl2 t X Y = (2 * t - 1) • ⁅X, Y⁆ := by
  ext <;> simp [torsionSl2, connSl2] <;> ring

theorem curvatureSl2_apply (t : ℝ) (X Y Z : NoncompactSl2) :
    curvatureSl2 t X Y Z = (t * (t - 1)) • ⁅⁅X, Y⁆, Z⁆ := by
  ext <;> simp [curvatureSl2, connSl2] <;> ring

theorem curvatureSl2_half (X Y Z : NoncompactSl2) :
    curvatureSl2 (1 / 2) X Y Z = gSl2 X Z • Y - gSl2 Y Z • X := by
  ext <;> simp [curvatureSl2_apply, gSl2] <;> ring

/-- Coordinate-free Levi-Civita (`t = 1/2`) Ricci tensor `Ric(Y, Z) = tr(X ↦ R_{1/2}(X, Y) Z)`. -/
def curvatureSl2HalfEnd (Y Z : NoncompactSl2) : Module.End ℝ NoncompactSl2 where
  toFun X := curvatureSl2 (1 / 2) X Y Z
  map_add' X₁ X₂ := by
    rw [curvatureSl2_half, curvatureSl2_half, curvatureSl2_half]
    ext <;> simp [gSl2] <;> ring
  map_smul' r X := by
    rw [curvatureSl2_half, curvatureSl2_half]
    ext <;> simp [gSl2] <;> ring

def ricciSl2Half (Y Z : NoncompactSl2) : ℝ :=
  LinearMap.trace ℝ NoncompactSl2 (curvatureSl2HalfEnd Y Z)

theorem ricciSl2Half_eq_neg_two_gSl2 (Y Z : NoncompactSl2) :
    ricciSl2Half Y Z = -2 * gSl2 Y Z := by
  rw [ricciSl2Half, LinearMap.trace_eq_matrix_trace ℝ sl2Basis]
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three,
    LinearMap.toMatrix_apply, sl2Basis_zero, sl2Basis_one, sl2Basis_two, sl2Basis_repr,
    LinearMap.coe_mk, AddHom.coe_mk, curvatureSl2HalfEnd, curvatureSl2_half,
    gSl2, basisH, basisE, basisF]
  simp [Fin.isValue]
  ring

theorem sectional_quotient_sl2_eq_neg_one (X Y : NoncompactSl2)
    (hgram : gSl2 X X * gSl2 Y Y - gSl2 X Y ^ 2 ≠ 0) :
    gSl2 (curvatureSl2 (1 / 2) X Y Y) X / (gSl2 X X * gSl2 Y Y - gSl2 X Y ^ 2) = -1 := by
  rw [curvatureSl2_half]
  have hnum : gSl2 (gSl2 X Y • Y - gSl2 Y Y • X) X = -(gSl2 X X * gSl2 Y Y - gSl2 X Y ^ 2) := by
    simp only [gSl2, sub_h, sub_e, sub_f, smul_h, smul_e, smul_f]
    ring
  rw [hnum, neg_div, div_self hgram]

/-! ## 5. Native Scalar Chevalley–Eilenberg Cohomology `H³_CE(NoncompactSl2; ℝ) ≃ₗ[ℝ] ℝ` -/

instance : Bracket NoncompactSl2 ℝ := ⟨fun _ _ => 0⟩

instance : LieRingModule NoncompactSl2 ℝ where
  add_lie _ _ _ := by change (0 : ℝ) = 0 + 0; ring
  lie_add _ _ _ := by change (0 : ℝ) = 0 + 0; ring
  leibniz_lie _ _ _ := by change (0 : ℝ) = 0 + 0; ring

instance : LieModule ℝ NoncompactSl2 ℝ where
  smul_lie _ _ _ := by change (0 : ℝ) = _ • 0; simp
  lie_smul _ _ _ := by change (0 : ℝ) = _ • 0; simp

instance : LieModule.IsTrivial NoncompactSl2 ℝ where
  trivial _ _ := rfl

open LieModule.Cohomology

abbrev Sl2OneCochain := oneCochain ℝ NoncompactSl2 ℝ
abbrev Sl2TwoCochain : Type := ↑(twoCochain ℝ NoncompactSl2 ℝ)
abbrev Sl2ThreeCochain := AlternatingMap ℝ NoncompactSl2 ℝ (Fin 3)
abbrev Sl2FourCochain := AlternatingMap ℝ NoncompactSl2 ℝ (Fin 4)

def sl2Differential1 : Sl2OneCochain →ₗ[ℝ] Sl2TwoCochain := d₁₂ ℝ NoncompactSl2 ℝ

/-- Explicit inverse `q ↦ f_q` in degree 1 solving `d₁ f_q = q` on `sl₂(ℝ)`. -/
def sl2TwoPrimitive : Sl2TwoCochain →ₗ[ℝ] Sl2OneCochain where
  toFun q :=
    { toFun := fun X =>
        -(q basisE basisF * X.h)
        - (1 / 2 : ℝ) * q basisH basisE * X.e
        + (1 / 2 : ℝ) * q basisH basisF * X.f
      map_add' := fun X Y => by simp only [add_h, add_e, add_f]; ring
      map_smul' := fun r X => by simp only [smul_h, smul_e, smul_f, smul_eq_mul, RingHom.id_apply]; ring }
  map_add' q₁ q₂ := by
    ext X
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, add_apply_apply]
    ring
  map_smul' r q := by
    ext X
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_apply_apply,
      smul_eq_mul, RingHom.id_apply]
    ring

private lemma sl2TwoCochain_basis_decomp (q : Sl2TwoCochain) (X Y : NoncompactSl2) :
    q X Y =
      q basisH basisE * (X.h * Y.e - Y.h * X.e) +
      q basisH basisF * (X.h * Y.f - Y.h * X.f) +
      q basisE basisF * (X.e * Y.f - Y.e * X.f) := by
  have hX : X = X.h • basisH + X.e • basisE + X.f • basisF := by
    ext <;> simp [basisH, basisE, basisF]
  have hY : Y = Y.h • basisH + Y.e • basisE + Y.f • basisF := by
    ext <;> simp [basisH, basisE, basisF]
  have hEH : q basisE basisH = -q basisH basisE := by
    have h := q.2 (basisH + basisE)
    have h0 := q.2 basisH
    have h1 := q.2 basisE
    simp only [map_add, LinearMap.add_apply] at h
    change (q : NoncompactSl2 →ₗ[ℝ] NoncompactSl2 →ₗ[ℝ] ℝ) basisE basisH =
      -((q : NoncompactSl2 →ₗ[ℝ] NoncompactSl2 →ₗ[ℝ] ℝ) basisH basisE)
    have h0' : (q : NoncompactSl2 →ₗ[ℝ] NoncompactSl2 →ₗ[ℝ] ℝ) basisH basisH = 0 := h0
    have h1' : (q : NoncompactSl2 →ₗ[ℝ] NoncompactSl2 →ₗ[ℝ] ℝ) basisE basisE = 0 := h1
    linarith
  have hFH : q basisF basisH = -q basisH basisF := by
    have h := q.2 (basisH + basisF)
    have h0 := q.2 basisH
    have h1 := q.2 basisF
    simp only [map_add, LinearMap.add_apply] at h
    change (q : NoncompactSl2 →ₗ[ℝ] NoncompactSl2 →ₗ[ℝ] ℝ) basisF basisH =
      -((q : NoncompactSl2 →ₗ[ℝ] NoncompactSl2 →ₗ[ℝ] ℝ) basisH basisF)
    have h0' : (q : NoncompactSl2 →ₗ[ℝ] NoncompactSl2 →ₗ[ℝ] ℝ) basisH basisH = 0 := h0
    have h1' : (q : NoncompactSl2 →ₗ[ℝ] NoncompactSl2 →ₗ[ℝ] ℝ) basisF basisF = 0 := h1
    linarith
  have hFE : q basisF basisE = -q basisE basisF := by
    have h := q.2 (basisE + basisF)
    have h0 := q.2 basisE
    have h1 := q.2 basisF
    simp only [map_add, LinearMap.add_apply] at h
    change (q : NoncompactSl2 →ₗ[ℝ] NoncompactSl2 →ₗ[ℝ] ℝ) basisF basisE =
      -((q : NoncompactSl2 →ₗ[ℝ] NoncompactSl2 →ₗ[ℝ] ℝ) basisE basisF)
    have h0' : (q : NoncompactSl2 →ₗ[ℝ] NoncompactSl2 →ₗ[ℝ] ℝ) basisE basisE = 0 := h0
    have h1' : (q : NoncompactSl2 →ₗ[ℝ] NoncompactSl2 →ₗ[ℝ] ℝ) basisF basisF = 0 := h1
    linarith
  have hHH : q basisH basisH = 0 := q.2 basisH
  have hEE : q basisE basisE = 0 := q.2 basisE
  have hFF : q basisF basisF = 0 := q.2 basisF
  conv_lhs => rw [hX, hY]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    hHH, hEE, hFF, hEH, hFH, hFE]
  ring

theorem sl2Differential1_twoPrimitive (q : Sl2TwoCochain) :
    sl2Differential1 (sl2TwoPrimitive q) = q := by
  apply Subtype.ext
  ext X Y
  show d₁₂ ℝ NoncompactSl2 ℝ (sl2TwoPrimitive q) X Y = q X Y
  rw [d₁₂_apply_apply_ofTrivial, sl2TwoCochain_basis_decomp q X Y]
  simp [sl2TwoPrimitive]
  ring

theorem twoPrimitive_sl2Differential1 (f : Sl2OneCochain) :
    sl2TwoPrimitive (sl2Differential1 f) = f := by
  ext X
  have hX : X = X.h • basisH + X.e • basisE + X.f • basisF := by
    ext <;> simp [basisH, basisE, basisF]
  have hf : f X = X.h * f basisH + X.e * f basisE + X.f * f basisF := by
    conv_lhs => rw [hX]
    simp only [map_add, map_smul, smul_eq_mul]
  rw [hf]
  simp only [sl2TwoPrimitive, sl2Differential1, LinearMap.coe_mk, AddHom.coe_mk,
    d₁₂_apply_apply_ofTrivial, bracket_basisH_basisE, bracket_basisH_basisF,
    bracket_basisE_basisF, map_smul, smul_eq_mul]
  ring

theorem sl2Native_d23_eq_zero (q : Sl2TwoCochain) (X Y Z : NoncompactSl2) :
    d₂₃ ℝ NoncompactSl2 ℝ q X Y Z = 0 := by
  have hcomp := congrArg (fun φ => φ (sl2TwoPrimitive q) X Y Z)
    (d₂₃_comp_d₁₂ (R := ℝ) (L := NoncompactSl2) (M := ℝ))
  simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hcomp
  change d₂₃ ℝ NoncompactSl2 ℝ (sl2Differential1 (sl2TwoPrimitive q)) X Y Z = 0 at hcomp
  rw [sl2Differential1_twoPrimitive] at hcomp
  exact hcomp

def sl2Differential2 : Sl2TwoCochain →ₗ[ℝ] Sl2ThreeCochain where
  toFun q :=
    { toFun := fun v => d₂₃ ℝ NoncompactSl2 ℝ q (v 0) (v 1) (v 2)
      map_update_add' := fun v i x y => by
        rw [sl2Native_d23_eq_zero, sl2Native_d23_eq_zero, sl2Native_d23_eq_zero, add_zero]
      map_update_smul' := fun v i c x => by
        rw [sl2Native_d23_eq_zero, sl2Native_d23_eq_zero, smul_zero]
      map_eq_zero_of_eq' := fun v _ _ _ _ => sl2Native_d23_eq_zero q (v 0) (v 1) (v 2) }
  map_add' q₁ q₂ := by
    ext v
    change d₂₃ ℝ NoncompactSl2 ℝ (q₁ + q₂) (v 0) (v 1) (v 2) =
      d₂₃ ℝ NoncompactSl2 ℝ q₁ (v 0) (v 1) (v 2) +
        d₂₃ ℝ NoncompactSl2 ℝ q₂ (v 0) (v 1) (v 2)
    rw [sl2Native_d23_eq_zero, sl2Native_d23_eq_zero, sl2Native_d23_eq_zero, add_zero]
  map_smul' r q := by
    ext v
    change d₂₃ ℝ NoncompactSl2 ℝ (r • q) (v 0) (v 1) (v 2) =
      r * d₂₃ ℝ NoncompactSl2 ℝ q (v 0) (v 1) (v 2)
    rw [sl2Native_d23_eq_zero, sl2Native_d23_eq_zero, mul_zero]

theorem sl2Differential2_eq_native (q : Sl2TwoCochain) (v : Fin 3 → NoncompactSl2) :
    sl2Differential2 q v = d₂₃ ℝ NoncompactSl2 ℝ q (v 0) (v 1) (v 2) := rfl

@[simp]
theorem sl2Differential2_eq_zero : sl2Differential2 = 0 := by
  ext q v
  exact sl2Native_d23_eq_zero q (v 0) (v 1) (v 2)

/-- Determinant volume 3-form on `NoncompactSl2`. -/
def sl2Vol (X Y Z : NoncompactSl2) : ℝ :=
  X.h * (Y.e * Z.f - Y.f * Z.e) -
    X.e * (Y.h * Z.f - Y.f * Z.h) +
    X.f * (Y.h * Z.e - Y.e * Z.h)

def sl2VolForm : Sl2ThreeCochain :=
  (Matrix.detRowAlternating (R := ℝ) (n := Fin 3)).compLinearMap equivFin3.toLinearMap

@[simp]
theorem sl2VolForm_apply (v : Fin 3 → NoncompactSl2) :
    sl2VolForm v = sl2Vol (v 0) (v 1) (v 2) := by
  change Matrix.det (Matrix.of fun i j => equivFin3 (v i) j) = sl2Vol (v 0) (v 1) (v 2)
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, equivFin3, LinearEquiv.coe_mk, sl2Vol]
  simp [Fin.isValue, mul_assoc, mul_add, add_mul, _root_.sub_eq_add_neg, neg_add,
    mul_neg, neg_mul, mul_comm, mul_left_comm]
  abel

def sl2BasisTriple : Fin 3 → NoncompactSl2 := ![basisH, basisE, basisF]

@[simp]
theorem sl2VolForm_basisTriple : sl2VolForm sl2BasisTriple = 1 := by
  simp [sl2VolForm_apply, sl2BasisTriple, sl2Vol, basisH, basisE, basisF]

def cartanSl2Form : Sl2ThreeCochain := (2 : ℝ) • sl2VolForm

@[simp]
theorem cartanSl2Form_apply (X Y Z : NoncompactSl2) :
    cartanSl2Form ![X, Y, Z] = cartanSl2 X Y Z := by
  simp only [cartanSl2Form, smul_apply, smul_eq_mul, sl2VolForm_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, cartanSl2_eq_two_det, sl2Vol]

private lemma sl2_alt_eq01 (f : Sl2ThreeCochain) (x y : NoncompactSl2) : f ![x, x, y] = 0 :=
  f.map_eq_zero_of_eq (i := 0) (j := 1) ![x, x, y] rfl (by decide)

private lemma sl2_alt_eq02 (f : Sl2ThreeCochain) (x y : NoncompactSl2) : f ![x, y, x] = 0 :=
  f.map_eq_zero_of_eq (i := 0) (j := 2) ![x, y, x] rfl (by decide)

private lemma sl2_alt_eq12 (f : Sl2ThreeCochain) (x y : NoncompactSl2) : f ![x, y, y] = 0 :=
  f.map_eq_zero_of_eq (i := 1) (j := 2) ![x, y, y] rfl (by decide)

private lemma sl2ThreeCochain_basis_perm (f : Sl2ThreeCochain) (a b c : Fin 3) :
    f ![sl2Basis a, sl2Basis b, sl2Basis c] =
      sl2Vol (sl2Basis a) (sl2Basis b) (sl2Basis c) * f sl2BasisTriple := by
  have hswap01 : ∀ x y z : NoncompactSl2, f ![y, x, z] = -f ![x, y, z] := fun x y z => by
    have h := f.map_swap (v := ![x, y, z]) (by decide : (0 : Fin 3) ≠ 1)
    have hfun : (![x, y, z] ∘ ⇑(Equiv.swap (0 : Fin 3) 1)) = ![y, x, z] := by
      funext i; fin_cases i <;> rfl
    rw [hfun] at h
    simpa [Units.smul_def] using h
  have hswap12 : ∀ x y z : NoncompactSl2, f ![x, z, y] = -f ![x, y, z] := fun x y z => by
    have h := f.map_swap (v := ![x, y, z]) (by decide : (1 : Fin 3) ≠ 2)
    have hfun : (![x, y, z] ∘ ⇑(Equiv.swap (1 : Fin 3) 2)) = ![x, z, y] := by
      funext i; fin_cases i <;> rfl
    rw [hfun] at h
    simpa [Units.smul_def] using h
  have hswap02 : ∀ x y z : NoncompactSl2, f ![z, y, x] = -f ![x, y, z] := fun x y z => by
    have h := f.map_swap (v := ![x, y, z]) (by decide : (0 : Fin 3) ≠ 2)
    have hfun : (![x, y, z] ∘ ⇑(Equiv.swap (0 : Fin 3) 2)) = ![z, y, x] := by
      funext i; fin_cases i <;> rfl
    rw [hfun] at h
    simpa [Units.smul_def] using h
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [sl2_alt_eq01, sl2_alt_eq02, sl2_alt_eq12, sl2Vol, sl2BasisTriple,
      basisH, basisE, basisF] <;>
    first
    | exact hswap12 _ _ _
    | exact hswap01 _ _ _
    | exact hswap02 _ _ _
    | (rw [hswap12 { h := 0, e := 1, f := 0 } { h := 1, e := 0, f := 0 } { h := 0, e := 0, f := 1 },
          hswap01 { h := 1, e := 0, f := 0 } { h := 0, e := 1, f := 0 } { h := 0, e := 0, f := 1 },
          neg_neg])
    | (rw [hswap01 { h := 1, e := 0, f := 0 } { h := 0, e := 0, f := 1 } { h := 0, e := 1, f := 0 },
          hswap12 { h := 1, e := 0, f := 0 } { h := 0, e := 1, f := 0 } { h := 0, e := 0, f := 1 },
          neg_neg])

private lemma sl2ThreeCochain_map_add0 (f : Sl2ThreeCochain) (x₁ x₂ y z : NoncompactSl2) :
    f ![x₁ + x₂, y, z] = f ![x₁, y, z] + f ![x₂, y, z] := by
  have h := f.map_update_add ![x₁, y, z] 0 x₁ x₂
  have h0 : Function.update ![x₁, y, z] (0 : Fin 3) (x₁ + x₂) = ![x₁ + x₂, y, z] := by
    funext i; fin_cases i <;> rfl
  have h1 : Function.update ![x₁, y, z] (0 : Fin 3) x₁ = ![x₁, y, z] := by
    funext i; fin_cases i <;> rfl
  have h2 : Function.update ![x₁, y, z] (0 : Fin 3) x₂ = ![x₂, y, z] := by
    funext i; fin_cases i <;> rfl
  simpa [h0, h1, h2] using h

private lemma sl2ThreeCochain_map_add1 (f : Sl2ThreeCochain) (x y₁ y₂ z : NoncompactSl2) :
    f ![x, y₁ + y₂, z] = f ![x, y₁, z] + f ![x, y₂, z] := by
  have h := f.map_update_add ![x, y₁, z] 1 y₁ y₂
  have h0 : Function.update ![x, y₁, z] (1 : Fin 3) (y₁ + y₂) = ![x, y₁ + y₂, z] := by
    funext i; fin_cases i <;> rfl
  have h1 : Function.update ![x, y₁, z] (1 : Fin 3) y₁ = ![x, y₁, z] := by
    funext i; fin_cases i <;> rfl
  have h2 : Function.update ![x, y₁, z] (1 : Fin 3) y₂ = ![x, y₂, z] := by
    funext i; fin_cases i <;> rfl
  simpa [h0, h1, h2] using h

private lemma sl2ThreeCochain_map_add2 (f : Sl2ThreeCochain) (x y z₁ z₂ : NoncompactSl2) :
    f ![x, y, z₁ + z₂] = f ![x, y, z₁] + f ![x, y, z₂] := by
  have h := f.map_update_add ![x, y, z₁] 2 z₁ z₂
  have h0 : Function.update ![x, y, z₁] (2 : Fin 3) (z₁ + z₂) = ![x, y, z₁ + z₂] := by
    funext i; fin_cases i <;> rfl
  have h1 : Function.update ![x, y, z₁] (2 : Fin 3) z₁ = ![x, y, z₁] := by
    funext i; fin_cases i <;> rfl
  have h2 : Function.update ![x, y, z₁] (2 : Fin 3) z₂ = ![x, y, z₂] := by
    funext i; fin_cases i <;> rfl
  simpa [h0, h1, h2] using h

private lemma sl2ThreeCochain_map_smul0 (f : Sl2ThreeCochain) (c : ℝ) (x y z : NoncompactSl2) :
    f ![c • x, y, z] = c * f ![x, y, z] := by
  have h := f.map_update_smul ![x, y, z] 0 c x
  have h0 : Function.update ![x, y, z] (0 : Fin 3) (c • x) = ![c • x, y, z] := by
    funext i; fin_cases i <;> rfl
  have h1 : Function.update ![x, y, z] (0 : Fin 3) x = ![x, y, z] := by
    funext i; fin_cases i <;> rfl
  simpa [h0, h1, smul_eq_mul] using h

private lemma sl2ThreeCochain_map_smul1 (f : Sl2ThreeCochain) (c : ℝ) (x y z : NoncompactSl2) :
    f ![x, c • y, z] = c * f ![x, y, z] := by
  have h := f.map_update_smul ![x, y, z] 1 c y
  have h0 : Function.update ![x, y, z] (1 : Fin 3) (c • y) = ![x, c • y, z] := by
    funext i; fin_cases i <;> rfl
  have h1 : Function.update ![x, y, z] (1 : Fin 3) y = ![x, y, z] := by
    funext i; fin_cases i <;> rfl
  simpa [h0, h1, smul_eq_mul] using h

private lemma sl2ThreeCochain_map_smul2 (f : Sl2ThreeCochain) (c : ℝ) (x y z : NoncompactSl2) :
    f ![x, y, c • z] = c * f ![x, y, z] := by
  have h := f.map_update_smul ![x, y, z] 2 c z
  have h0 : Function.update ![x, y, z] (2 : Fin 3) (c • z) = ![x, y, c • z] := by
    funext i; fin_cases i <;> rfl
  have h1 : Function.update ![x, y, z] (2 : Fin 3) z = ![x, y, z] := by
    funext i; fin_cases i <;> rfl
  simpa [h0, h1, smul_eq_mul] using h

theorem sl2ThreeCochain_eq_smul_vol (f : Sl2ThreeCochain) (v : Fin 3 → NoncompactSl2) :
    f v = f sl2BasisTriple * sl2Vol (v 0) (v 1) (v 2) := by
  have hv : v = ![v 0, v 1, v 2] := by
    ext i <;> fin_cases i <;> rfl
  rw [hv]
  have h0 : v 0 = (v 0).h • sl2Basis 0 + (v 0).e • sl2Basis 1 + (v 0).f • sl2Basis 2 := by
    ext <;> simp [basisH, basisE, basisF]
  have h1 : v 1 = (v 1).h • sl2Basis 0 + (v 1).e • sl2Basis 1 + (v 1).f • sl2Basis 2 := by
    ext <;> simp [basisH, basisE, basisF]
  have h2 : v 2 = (v 2).h • sl2Basis 0 + (v 2).e • sl2Basis 1 + (v 2).f • sl2Basis 2 := by
    ext <;> simp [basisH, basisE, basisF]
  conv_lhs => rw [h0, h1, h2]
  simp only [sl2ThreeCochain_map_add0, sl2ThreeCochain_map_smul0,
    sl2ThreeCochain_map_add1, sl2ThreeCochain_map_smul1,
    sl2ThreeCochain_map_add2, sl2ThreeCochain_map_smul2,
    sl2ThreeCochain_basis_perm]
  simp [sl2Vol, basisH, basisE, basisF]
  ring

/-- Six-term degree-3 Chevalley–Eilenberg differential `d₃` on `NoncompactSl2`. -/
def sl2SixTermCE (g : NoncompactSl2 → NoncompactSl2 → NoncompactSl2 → ℝ)
    (v : Fin 4 → NoncompactSl2) : ℝ :=
  -g ⁅v 0, v 1⁆ (v 2) (v 3)
  + g ⁅v 0, v 2⁆ (v 1) (v 3)
  - g ⁅v 0, v 3⁆ (v 1) (v 2)
  - g ⁅v 1, v 2⁆ (v 0) (v 3)
  + g ⁅v 1, v 3⁆ (v 0) (v 2)
  - g ⁅v 2, v 3⁆ (v 0) (v 1)

theorem sl2SixTermCE_vol_eq_zero (c : ℝ) (v : Fin 4 → NoncompactSl2) :
    sl2SixTermCE (fun X Y Z => c * sl2Vol X Y Z) v = 0 := by
  simp only [sl2SixTermCE, sl2Vol, bracket_h, bracket_e, bracket_f]
  ring

theorem sl2SixTermCE_threeCochain_eq_zero (f : Sl2ThreeCochain) (v : Fin 4 → NoncompactSl2) :
    sl2SixTermCE (fun X Y Z => f ![X, Y, Z]) v = 0 := by
  have hce : sl2SixTermCE (fun X Y Z => f ![X, Y, Z]) v =
      sl2SixTermCE (fun X Y Z => f sl2BasisTriple * sl2Vol X Y Z) v := by
    simp only [sl2SixTermCE]
    rw [sl2ThreeCochain_eq_smul_vol f ![⁅v 0, v 1⁆, v 2, v 3],
      sl2ThreeCochain_eq_smul_vol f ![⁅v 0, v 2⁆, v 1, v 3],
      sl2ThreeCochain_eq_smul_vol f ![⁅v 0, v 3⁆, v 1, v 2],
      sl2ThreeCochain_eq_smul_vol f ![⁅v 1, v 2⁆, v 0, v 3],
      sl2ThreeCochain_eq_smul_vol f ![⁅v 1, v 3⁆, v 0, v 2],
      sl2ThreeCochain_eq_smul_vol f ![⁅v 2, v 3⁆, v 0, v 1]]
    simp
  rw [hce]
  exact sl2SixTermCE_vol_eq_zero (f sl2BasisTriple) v

/-- Bundled degree-3 CE differential `Sl2ThreeCochain →ₗ[ℝ] Sl2FourCochain`. -/
def sl2Differential3 : Sl2ThreeCochain →ₗ[ℝ] Sl2FourCochain where
  toFun f :=
    { toFun := fun v => sl2SixTermCE (fun X Y Z => f ![X, Y, Z]) v
      map_update_add' := fun v i x y => by
        rw [sl2SixTermCE_threeCochain_eq_zero, sl2SixTermCE_threeCochain_eq_zero,
          sl2SixTermCE_threeCochain_eq_zero, add_zero]
      map_update_smul' := fun v i c x => by
        rw [sl2SixTermCE_threeCochain_eq_zero, sl2SixTermCE_threeCochain_eq_zero, smul_zero]
      map_eq_zero_of_eq' := fun v _ _ _ _ => sl2SixTermCE_threeCochain_eq_zero f v }
  map_add' f₁ f₂ := by
    ext v
    change sl2SixTermCE (fun X Y Z => (f₁ + f₂) ![X, Y, Z]) v =
      sl2SixTermCE (fun X Y Z => f₁ ![X, Y, Z]) v +
        sl2SixTermCE (fun X Y Z => f₂ ![X, Y, Z]) v
    rw [sl2SixTermCE_threeCochain_eq_zero, sl2SixTermCE_threeCochain_eq_zero,
      sl2SixTermCE_threeCochain_eq_zero, add_zero]
  map_smul' r f := by
    ext v
    change sl2SixTermCE (fun X Y Z => (r • f) ![X, Y, Z]) v =
      r * sl2SixTermCE (fun X Y Z => f ![X, Y, Z]) v
    rw [sl2SixTermCE_threeCochain_eq_zero, sl2SixTermCE_threeCochain_eq_zero, mul_zero]

@[simp]
theorem sl2Differential3_eq_zero : sl2Differential3 = 0 := by
  ext f v
  exact sl2SixTermCE_threeCochain_eq_zero f v

abbrev Sl2ThreeCocycleSubmodule : Submodule ℝ Sl2ThreeCochain := LinearMap.ker sl2Differential3
def Sl2ThreeCocycle : Type := ↥Sl2ThreeCocycleSubmodule

instance : AddCommGroup Sl2ThreeCocycle :=
  inferInstanceAs (AddCommGroup ↥Sl2ThreeCocycleSubmodule)

instance : Module ℝ Sl2ThreeCocycle :=
  inferInstanceAs (Module ℝ ↥Sl2ThreeCocycleSubmodule)

def Sl2ThreeCocycle.val (x : Sl2ThreeCocycle) : Sl2ThreeCochain := Subtype.val x
def Sl2ThreeCocycle.mk (f : Sl2ThreeCochain) (hf : sl2Differential3 f = 0) : Sl2ThreeCocycle :=
  (⟨f, LinearMap.mem_ker.mpr hf⟩ : ↥Sl2ThreeCocycleSubmodule)

@[ext]
lemma Sl2ThreeCocycle.ext {x y : Sl2ThreeCocycle} (h : x.val = y.val) : x = y := Subtype.ext h

@[simp] lemma Sl2ThreeCocycle.val_mk (f : Sl2ThreeCochain) (hf : sl2Differential3 f = 0) :
    (Sl2ThreeCocycle.mk f hf).val = f := rfl

@[simp] lemma Sl2ThreeCocycle.val_zero : (0 : Sl2ThreeCocycle).val = 0 := rfl
@[simp] lemma Sl2ThreeCocycle.val_add (x y : Sl2ThreeCocycle) : (x + y).val = x.val + y.val := rfl
@[simp] lemma Sl2ThreeCocycle.val_sub (x y : Sl2ThreeCocycle) : (x - y).val = x.val - y.val := rfl
@[simp] lemma Sl2ThreeCocycle.val_smul (r : ℝ) (x : Sl2ThreeCocycle) : (r • x).val = r • x.val := rfl

def sl2BoundaryToCycles : Sl2TwoCochain →ₗ[ℝ] Sl2ThreeCocycle where
  toFun q := Sl2ThreeCocycle.mk (sl2Differential2 q) (by simp)
  map_add' _ _ := Sl2ThreeCocycle.ext (by simp)
  map_smul' _ _ := Sl2ThreeCocycle.ext (by simp)

/-- Native third scalar CE cohomology quotient `H³_CE(NoncompactSl2; ℝ) = ker d₃ / range d₂`. -/
abbrev Sl2ThirdCohomology := Sl2ThreeCocycle ⧸ LinearMap.range sl2BoundaryToCycles

def sl2ThreeCochainToCocycle : Sl2ThreeCochain →ₗ[ℝ] Sl2ThreeCocycle where
  toFun f := Sl2ThreeCocycle.mk f (by simp)
  map_add' _ _ := Sl2ThreeCocycle.ext (by simp)
  map_smul' _ _ := Sl2ThreeCocycle.ext (by simp)

def sl2ThirdClass : Sl2ThreeCochain →ₗ[ℝ] Sl2ThirdCohomology :=
  (LinearMap.range sl2BoundaryToCycles).mkQ.comp sl2ThreeCochainToCocycle

def sl2CartanClass : Sl2ThirdCohomology := sl2ThirdClass cartanSl2Form

private lemma sl2Boundary_range_eq_bot : LinearMap.range sl2BoundaryToCycles = ⊥ := by
  rw [eq_bot_iff]
  rintro x ⟨q, rfl⟩
  rw [Submodule.mem_bot]
  apply Sl2ThreeCocycle.ext
  change sl2Differential2 q = 0
  simp

private def sl2QuotEquiv : Sl2ThirdCohomology ≃ₗ[ℝ] Sl2ThreeCocycle :=
  (LinearMap.range sl2BoundaryToCycles).quotEquivOfEqBot sl2Boundary_range_eq_bot

private def sl2CocycleEquiv : Sl2ThreeCocycle ≃ₗ[ℝ] Sl2ThreeCochain where
  toFun := Sl2ThreeCocycle.val
  invFun f := Sl2ThreeCocycle.mk f (by simp)
  left_inv x := Sl2ThreeCocycle.ext rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def sl2CochainEquiv : Sl2ThreeCochain ≃ₗ[ℝ] ℝ where
  toFun f := f sl2BasisTriple
  invFun r := r • sl2VolForm
  left_inv f := by
    ext v
    simpa [sl2VolForm_apply, mul_comm] using (sl2ThreeCochain_eq_smul_vol f v).symm
  right_inv r := by simp [sl2BasisTriple, sl2Vol, basisH, basisE, basisF]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Native linear equivalence `H³_CE(NoncompactSl2; ℝ) ≃ₗ[ℝ] ℝ` via evaluation on `(H, E, F)`. -/
def sl2ThirdCohomologyEquiv : Sl2ThirdCohomology ≃ₗ[ℝ] ℝ :=
  sl2QuotEquiv.trans (sl2CocycleEquiv.trans sl2CochainEquiv : Sl2ThreeCocycle ≃ₗ[ℝ] ℝ)

@[simp]
lemma sl2ThirdCohomologyEquiv_sl2ThirdClass (f : Sl2ThreeCochain) :
    sl2ThirdCohomologyEquiv (sl2ThirdClass f) = f sl2BasisTriple := by
  rw [sl2ThirdCohomologyEquiv, LinearEquiv.trans_apply, sl2ThirdClass, LinearMap.comp_apply,
    Submodule.mkQ_apply, sl2QuotEquiv, Submodule.quotEquivOfEqBot_apply_mk]
  rfl

theorem sl2ThirdCohomologyEquiv_cartanClass :
    sl2ThirdCohomologyEquiv sl2CartanClass = 2 := by
  rw [sl2CartanClass, sl2ThirdCohomologyEquiv_sl2ThirdClass]
  change (2 : ℝ) * sl2VolForm sl2BasisTriple = 2
  rw [sl2VolForm_basisTriple]
  norm_num

theorem sl2CartanClass_ne_zero : sl2CartanClass ≠ 0 := by
  intro h
  have h2 := sl2ThirdCohomologyEquiv_cartanClass
  rw [h, map_zero] at h2
  norm_num at h2

end NoncompactSl2

end InfoGeometry.Lie.NoncompactZornSl2Companion

private theorem noncomm_witness_mat_2_Real :
    ∃ X Y : Matrix (Fin 2) (Fin 2) ℝ, X * Y ≠ Y * X := by
  let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0
  let Y : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j => if i = 1 ∧ j = 0 then 1 else 0
  refine ⟨X, Y, ?_⟩
  intro h
  have h00 : (X * Y) 0 0 = (Y * X) 0 0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
  rw [Matrix.mul_apply, Matrix.mul_apply] at h00
  have h1 : (∑ k : Fin 2, X 0 k * Y k 0) = 1 := by
    rw [Finset.sum_eq_single (1 : Fin 2)]
    · simp [X, Y]
    · intro k _ hk; simp [X, Y, hk]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have h0 : (∑ k : Fin 2, Y 0 k * X k 0) = 0 := by
    simp [X, Y]
  rw [h1, h0] at h00
  exact one_ne_zero h00
