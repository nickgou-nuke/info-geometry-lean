/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Superalgebra.AlbertJordanThreeGenerationFreudenthal
import InfoGeometry.Algebra.H3ZornCubicNormStructure

/-!
# Coordinate alignment of the two existing split-Albert cubic carriers

This module compares the color-coordinate `AlbertMatrix27` cubic polynomial
with the established `H3Zorn` cubic norm.  It proves cubic compatibility of an
explicit coordinate map; it does not identify `channelMul` with a Jordan
product or claim an algebra isomorphism.
-/

namespace InfoGeometry.Superalgebra.AlbertFreudenthalH3ZornCubicAlignment

open InfoGeometry.Superalgebra.AlbertJordanFreudenthal
open InfoGeometry.Algebra

variable {R : Type*} [CommRing R]

/-- Read the named color coordinates as a canonical `Fin 3` vector. -/
def colorToZorn (u : ColorVec3 R) : ZornVec3 R :=
  fun i => if i = 0 then u.c1 else if i = 1 then u.c2 else u.c3

theorem color_dot_toZorn (u v : ColorVec3 R) :
    ColorVec3.dot u v = ZornVec3.dot (colorToZorn u) (colorToZorn v) := by
  rw [ZornVec3.dot_eq_sum_coords]
  simp [ColorVec3.dot, colorToZorn]

theorem color_cross_toZorn (u v : ColorVec3 R) :
    colorToZorn (ColorVec3.cross u v) =
      ZornVec3.cross (colorToZorn u) (colorToZorn v) := by
  funext i
  fin_cases i <;> simp [colorToZorn, ColorVec3.cross, ZornVec3.cross]

/-- The split-octonion coordinate carrier used by the color owner, in canonical
Zorn-vector-matrix coordinates. -/
def splitOctonionToZorn (X : SplitOctonion R) : ZornVectorMatrix R :=
  ⟨X.a, colorToZorn X.u, colorToZorn X.v, X.b⟩

theorem splitOctonion_mul_toZorn (X Y : SplitOctonion R) :
    splitOctonionToZorn (SplitOctonion.mul X Y) =
      ZornVectorMatrix.mul (splitOctonionToZorn X) (splitOctonionToZorn Y) := by
  cases X with
  | mk xa xu xv xb =>
    cases Y with
    | mk ya yu yv yb =>
      ext i
      · simp [splitOctonionToZorn, SplitOctonion.mul, ColorVec3.dot,
          ColorVec3.sub, ColorVec3.add, ColorVec3.smul, ColorVec3.cross,
          colorToZorn, ZornVectorMatrix.mul, ZornVec3.dot, ZornVec3.cross,
          Fin.sum_univ_three]
      · fin_cases i <;>
          simp [splitOctonionToZorn, SplitOctonion.mul, ColorVec3.dot,
            ColorVec3.sub, ColorVec3.add, ColorVec3.smul, ColorVec3.cross,
            colorToZorn, ZornVectorMatrix.mul, ZornVec3.dot, ZornVec3.cross,
            Fin.sum_univ_three]
      · fin_cases i <;>
          simp [splitOctonionToZorn, SplitOctonion.mul, ColorVec3.dot,
            ColorVec3.sub, ColorVec3.add, ColorVec3.smul, ColorVec3.cross,
            colorToZorn, ZornVectorMatrix.mul, ZornVec3.dot, ZornVec3.cross,
            Fin.sum_univ_three]
      · simp [splitOctonionToZorn, SplitOctonion.mul, ColorVec3.dot,
          ColorVec3.sub, ColorVec3.add, ColorVec3.smul, ColorVec3.cross,
          colorToZorn, ZornVectorMatrix.mul, ZornVec3.dot, ZornVec3.cross,
          Fin.sum_univ_three]
        ring

theorem splitOctonion_norm_toZorn (X : SplitOctonion R) :
    SplitOctonion.intervalNorm X =
      ZornVectorMatrix.norm (splitOctonionToZorn X) := by
  cases X with
  | mk xa xu xv xb =>
    simp [SplitOctonion.intervalNorm, splitOctonionToZorn,
      ZornVectorMatrix.norm, ColorVec3.dot, colorToZorn,
      ZornVec3.dot, Fin.sum_univ_three]

theorem splitOctonion_trace_toZorn (X : SplitOctonion R) :
    SplitOctonion.trace X = ZornVectorMatrix.trace (splitOctonionToZorn X) := rfl

/-- Read a canonical Zorn coordinate vector back into the named color basis. -/
def zornToColor (v : ZornVec3 R) : ColorVec3 R := ⟨v 0, v 1, v 2⟩

/-- Inverse coordinate conversion from canonical Zorn matrices to the color
owner's split-octonion coordinates. -/
def splitOctonionFromZorn (X : ZornVectorMatrix R) : SplitOctonion R :=
  ⟨X.a, zornToColor X.v, zornToColor X.w, X.b⟩

omit [CommRing R] in
theorem splitOctonionFromZorn_toZorn (X : ZornVectorMatrix R) :
    splitOctonionToZorn (splitOctonionFromZorn X) = X := by
  cases X with
  | mk a v w b =>
    apply ZornVectorMatrix.ext <;> try rfl
    · funext i
      fin_cases i <;> rfl
    · funext i
      fin_cases i <;> rfl

omit [CommRing R] in
theorem splitOctonionToZorn_fromZorn (X : SplitOctonion R) :
    splitOctonionFromZorn (splitOctonionToZorn X) = X := by
  cases X with
  | mk a u v b =>
    apply SplitOctonion.ext
    · rfl
    · apply ColorVec3.ext <;> rfl
    · apply ColorVec3.ext <;> rfl
    · rfl

/-- Align the three off-diagonal coordinates using the orientation of the
canonical `H3Zorn` cubic cycle `a → b → c → a`. -/
def albertToH3Zorn (M : AlbertMatrix27 R) : H3Zorn R :=
  ⟨M.alpha1, M.alpha2, M.alpha3,
    splitOctonionToZorn M.X3,
    splitOctonionToZorn M.X1,
    splitOctonionToZorn M.X2⟩

/-- Inverse coordinate assignment for the cubic-cycle alignment. -/
def albertFromH3Zorn (X : H3Zorn R) : AlbertMatrix27 R :=
  ⟨X.α₁, X.α₂, X.α₃,
    splitOctonionFromZorn X.b,
    splitOctonionFromZorn X.c,
    splitOctonionFromZorn X.a⟩

/-- The two 27-coordinate carriers are isomorphic as coordinate types. -/
def albertH3ZornEquiv : AlbertMatrix27 R ≃ H3Zorn R where
  toFun := albertToH3Zorn
  invFun := albertFromH3Zorn
  left_inv M := by
    cases M with
    | mk α₁ α₂ α₃ X1 X2 X3 =>
      apply AlbertMatrix27.ext
      · rfl
      · rfl
      · rfl
      · exact splitOctonionToZorn_fromZorn X1
      · exact splitOctonionToZorn_fromZorn X2
      · exact splitOctonionToZorn_fromZorn X3
  right_inv X := by
    apply H3Zorn.ext_h3
    · rfl
    · rfl
    · rfl
    · exact splitOctonionFromZorn_toZorn X.a
    · exact splitOctonionFromZorn_toZorn X.b
    · exact splitOctonionFromZorn_toZorn X.c

/-- Pull back the canonical Freudenthal quadratic adjoint along the proved
coordinate equivalence. -/
noncomputable def freudenthalAdjoint (M : AlbertMatrix27 R) : AlbertMatrix27 R :=
  albertH3ZornEquiv.symm (H3Zorn.adjointQuad (albertH3ZornEquiv M))

/-- The pulled-back quadratic adjoint satisfies the canonical cubic-adjoint
identity after applying the explicit coordinate equivalence. -/
theorem freudenthalAdjoint_square_readout (M : AlbertMatrix27 R) :
    albertH3ZornEquiv (freudenthalAdjoint (freudenthalAdjoint M)) =
      H3Zorn.normCubic (albertH3ZornEquiv M) • albertH3ZornEquiv M := by
  simp only [freudenthalAdjoint, Equiv.apply_symm_apply]
  exact H3Zorn.adjointQuad_adjointQuad (albertH3ZornEquiv M)

/-- The canonical symmetric Freudenthal cross product, transported to the
color-coordinate carrier by the proved 27-coordinate equivalence. -/
noncomputable def jordanCrossProductColor
    (M N : AlbertMatrix27 R) : AlbertMatrix27 R :=
  albertH3ZornEquiv.symm
    (H3Zorn.crossProduct (albertH3ZornEquiv M) (albertH3ZornEquiv N))

theorem h3zorn_crossProduct_comm (X Y : H3Zorn R) :
    H3Zorn.crossProduct X Y = H3Zorn.crossProduct Y X := by
  unfold H3Zorn.crossProduct
  rw [add_comm X Y]
  abel

theorem jordanCrossProductColor_comm (M N : AlbertMatrix27 R) :
    jordanCrossProductColor M N = jordanCrossProductColor N M := by
  apply albertH3ZornEquiv.injective
  simp only [jordanCrossProductColor, Equiv.apply_symm_apply]
  exact h3zorn_crossProduct_comm _ _

theorem jordanCrossProductColor_self_readout (M : AlbertMatrix27 R) :
    albertH3ZornEquiv (jordanCrossProductColor M M) =
      (2 : R) • H3Zorn.adjointQuad (albertH3ZornEquiv M) := by
  simp [jordanCrossProductColor, H3Zorn.crossProduct_self]

/-- The explicit integer obstruction prevents the componentwise channel
operation from agreeing pointwise with the canonical symmetric cross product. -/
theorem channelMul_not_jordanCrossProductColor :
    ¬ ∀ M N : AlbertMatrix27 ℤ,
      AlbertMatrix27.channelMul M N = jordanCrossProductColor M N := by
  intro h
  apply AlbertMatrix27.channelMul_counterexample_ne
  calc
    AlbertMatrix27.channelMul AlbertMatrix27.channelMulCounterexampleLeft
        AlbertMatrix27.channelMulCounterexampleRight =
      jordanCrossProductColor AlbertMatrix27.channelMulCounterexampleLeft
        AlbertMatrix27.channelMulCounterexampleRight := h _ _
    _ = jordanCrossProductColor AlbertMatrix27.channelMulCounterexampleRight
        AlbertMatrix27.channelMulCounterexampleLeft := jordanCrossProductColor_comm _ _
    _ = AlbertMatrix27.channelMul AlbertMatrix27.channelMulCounterexampleRight
        AlbertMatrix27.channelMulCounterexampleLeft := (h _ _).symm

theorem freudenthal_cubic_eq_h3zorn (M : AlbertMatrix27 R) :
    AlbertMatrix27.freudenthalDetLeft M =
      H3Zorn.normCubic (albertToH3Zorn M) := by
  rw [AlbertMatrix27.freudenthalDetLeft, H3Zorn.normCubic]
  simp only [albertToH3Zorn]
  rw [splitOctonion_norm_toZorn, splitOctonion_norm_toZorn,
    splitOctonion_norm_toZorn]
  have hprod : splitOctonionToZorn
      (SplitOctonion.mul (SplitOctonion.mul M.X1 M.X2) M.X3) =
      ZornVectorMatrix.mul
        (ZornVectorMatrix.mul (splitOctonionToZorn M.X1)
          (splitOctonionToZorn M.X2)) (splitOctonionToZorn M.X3) := by
    rw [splitOctonion_mul_toZorn, splitOctonion_mul_toZorn]
  have htrace : SplitOctonion.trace
      (SplitOctonion.mul (SplitOctonion.mul M.X1 M.X2) M.X3) =
      ZornVectorMatrix.trace
        (ZornVectorMatrix.mul
          (ZornVectorMatrix.mul (splitOctonionToZorn M.X3)
            (splitOctonionToZorn M.X1)) (splitOctonionToZorn M.X2)) := by
    rw [splitOctonion_trace_toZorn, hprod]
    calc
      ZornVectorMatrix.trace
          (ZornVectorMatrix.mul
            (ZornVectorMatrix.mul (splitOctonionToZorn M.X1)
              (splitOctonionToZorn M.X2)) (splitOctonionToZorn M.X3)) =
        ZornVectorMatrix.trace
          (ZornVectorMatrix.mul
            (ZornVectorMatrix.mul (splitOctonionToZorn M.X2)
              (splitOctonionToZorn M.X3)) (splitOctonionToZorn M.X1)) :=
          ZornVectorMatrix.trace_mul_cyclic _ _ _
      _ = ZornVectorMatrix.trace
          (ZornVectorMatrix.mul
            (ZornVectorMatrix.mul (splitOctonionToZorn M.X3)
              (splitOctonionToZorn M.X1)) (splitOctonionToZorn M.X2)) :=
          ZornVectorMatrix.trace_mul_cyclic _ _ _
  rw [htrace]

end InfoGeometry.Superalgebra.AlbertFreudenthalH3ZornCubicAlignment
