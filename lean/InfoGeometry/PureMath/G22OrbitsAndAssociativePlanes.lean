/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import InfoGeometry.PureMath.SplitOctonionZornCore
import InfoGeometry.PureMath.G22CartanAndFiveGrading
import InfoGeometry.Algebra.Zorn.SplitDerivation
import InfoGeometry.Lie.CanonicalZornDerivationDimension

/-!
# Split-G2 Orbits, Rank-Nullity, Real su(2,1), Associative 3-Planes, and Integer Hypercomplex Splits
-/

set_option autoImplicit false

namespace InfoGeometry.PureMath.G22OrbitsAndAssociativePlanes

open scoped BigOperators
open Matrix
open InfoGeometry.Algebra
open InfoGeometry.Algebra.ZornVectorMatrix
open InfoGeometry.Lie.CanonicalZornDerivation
open InfoGeometry.Lie.CanonicalZornDerivationDimension
open InfoGeometry.PureMath.SplitOctonionZornCore
open InfoGeometry.PureMath.G22CartanAndFiveGrading
open InfoGeometry.PureMath.NarainSpacetimeDrazin

section IntegerHypercomplexSplits

def leftMulCdInt (k : Fin 8) : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun i j =>
    (SplitOctonionCD.basis (R := ℤ) k * SplitOctonionCD.basis (R := ℤ) j).coords i

def eta44Int : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.diagonal ![1, 1, 1, 1, -1, -1, -1, -1]

private theorem cd_to_zorn_inj_int {x y : SplitOctonionCD ℤ}
    (h : cdToZorn x = cdToZorn y) : x = y := by
  have ha : x.coords 0 + x.coords 4 = y.coords 0 + y.coords 4 := congrArg ZornVectorMatrix.a h
  have hb : x.coords 0 - x.coords 4 = y.coords 0 - y.coords 4 := congrArg ZornVectorMatrix.b h
  have hv0 : -x.coords 1 + x.coords 5 = -y.coords 1 + y.coords 5 :=
    congrArg (fun z : ZornVectorMatrix ℤ => z.v 0) h
  have hv1 : -x.coords 2 + x.coords 6 = -y.coords 2 + y.coords 6 :=
    congrArg (fun z : ZornVectorMatrix ℤ => z.v 1) h
  have hv2 : -x.coords 3 + x.coords 7 = -y.coords 3 + y.coords 7 :=
    congrArg (fun z : ZornVectorMatrix ℤ => z.v 2) h
  have hw0 : x.coords 1 + x.coords 5 = y.coords 1 + y.coords 5 :=
    congrArg (fun z : ZornVectorMatrix ℤ => z.w 0) h
  have hw1 : x.coords 2 + x.coords 6 = y.coords 2 + y.coords 6 :=
    congrArg (fun z : ZornVectorMatrix ℤ => z.w 1) h
  have hw2 : x.coords 3 + x.coords 7 = y.coords 3 + y.coords 7 :=
    congrArg (fun z : ZornVectorMatrix ℤ => z.w 2) h
  ext i
  fin_cases i <;> dsimp <;> omega

private theorem zorn_mul_add_right_int (u x y : ZornVectorMatrix ℤ) :
    ZornVectorMatrix.mul u (ZornVectorMatrix.add x y) =
      ZornVectorMatrix.add (ZornVectorMatrix.mul u x) (ZornVectorMatrix.mul u y) := by
  ext i
  · simp [ZornVectorMatrix.mul, ZornVectorMatrix.add, ZornVec3.dot, Fin.sum_univ_three]; ring
  · fin_cases i <;>
      simp [ZornVectorMatrix.mul, ZornVectorMatrix.add, ZornVec3.cross] <;> ring
  · fin_cases i <;>
      simp [ZornVectorMatrix.mul, ZornVectorMatrix.add, ZornVec3.cross] <;> ring
  · simp [ZornVectorMatrix.mul, ZornVectorMatrix.add, ZornVec3.dot, Fin.sum_univ_three]; ring

private theorem zorn_mul_smul_right_int (u : ZornVectorMatrix ℤ) (r : ℤ) (x : ZornVectorMatrix ℤ) :
    ZornVectorMatrix.mul u (ZornVectorMatrix.smul r x) =
      ZornVectorMatrix.smul r (ZornVectorMatrix.mul u x) := by
  ext i
  · simp [ZornVectorMatrix.mul, ZornVectorMatrix.smul, ZornVec3.dot, Fin.sum_univ_three]; ring
  · fin_cases i <;>
      simp [ZornVectorMatrix.mul, ZornVectorMatrix.smul, ZornVec3.cross] <;> ring
  · fin_cases i <;>
      simp [ZornVectorMatrix.mul, ZornVectorMatrix.smul, ZornVec3.cross] <;> ring
  · simp [ZornVectorMatrix.mul, ZornVectorMatrix.smul, ZornVec3.dot, Fin.sum_univ_three]; ring

private theorem cd_to_zorn_add_int (x y : SplitOctonionCD ℤ) :
    cdToZorn (x + y) = ZornVectorMatrix.add (cdToZorn x) (cdToZorn y) := by
  ext i
  · simp [cdToZorn, SplitOctonionCD.add_coords]; ring
  · fin_cases i <;> simp [cdToZorn, SplitOctonionCD.add_coords] <;> ring
  · fin_cases i <;> simp [cdToZorn, SplitOctonionCD.add_coords] <;> ring
  · simp [cdToZorn, SplitOctonionCD.add_coords]; ring

private theorem cd_to_zorn_smul_int (r : ℤ) (x : SplitOctonionCD ℤ) :
    cdToZorn (SplitOctonionCD.smul r x) = ZornVectorMatrix.smul r (cdToZorn x) := by
  ext i
  · simp [cdToZorn, SplitOctonionCD.smul]; ring
  · fin_cases i <;> simp [cdToZorn, SplitOctonionCD.smul] <;> ring
  · fin_cases i <;> simp [cdToZorn, SplitOctonionCD.smul] <;> ring
  · simp [cdToZorn, SplitOctonionCD.smul]; ring

private theorem cd_sum_eight (f : Fin 8 → SplitOctonionCD ℤ) :
    ((f 0 + f 1) + (f 2 + f 3)) + ((f 4 + f 5) + (f 6 + f 7)) =
      ⟨fun i => (f 0).coords i + (f 1).coords i + (f 2).coords i + (f 3).coords i +
        (f 4).coords i + (f 5).coords i + (f 6).coords i + (f 7).coords i⟩ := by
  ext i
  simp [SplitOctonionCD.add_coords]
  ring

theorem left_mul_cd_int_mul_vec (k : Fin 8) (x : SplitOctonionCD ℤ) :
    leftMulCdInt k *ᵥ x.coords = (SplitOctonionCD.basis (R := ℤ) k * x).coords := by
  change (⟨leftMulCdInt k *ᵥ x.coords⟩ : SplitOctonionCD ℤ).coords = _
  congr 1
  apply cd_to_zorn_inj_int
  rw [cd_to_zorn_mul]
  let b (j : Fin 8) : SplitOctonionCD ℤ :=
    SplitOctonionCD.smul (x.coords j) (SplitOctonionCD.basis (R := ℤ) j)
  let p (j : Fin 8) : SplitOctonionCD ℤ :=
    SplitOctonionCD.smul (x.coords j)
      (SplitOctonionCD.basis (R := ℤ) k * SplitOctonionCD.basis (R := ℤ) j)
  have hx_eq : x = ((b 0 + b 1) + (b 2 + b 3)) + ((b 4 + b 5) + (b 6 + b 7)) := by
    rw [cd_sum_eight]
    ext i
    fin_cases i <;> simp [b, SplitOctonionCD.smul, SplitOctonionCD.basis]
  have hlhs : (⟨leftMulCdInt k *ᵥ x.coords⟩ : SplitOctonionCD ℤ) =
      ((p 0 + p 1) + (p 2 + p 3)) + ((p 4 + p 5) + (p 6 + p 7)) := by
    rw [cd_sum_eight]
    ext i
    simp [p, Matrix.mulVec, dotProduct, Fin.sum_univ_eight, leftMulCdInt,
      SplitOctonionCD.smul]
    ring
  rw [hlhs, hx_eq]
  have hterm (j : Fin 8) :
      cdToZorn (p j) = ZornVectorMatrix.mul (cdToZorn (SplitOctonionCD.basis (R := ℤ) k))
        (cdToZorn (b j)) := by
    simp only [p, b, cd_to_zorn_smul_int, cd_to_zorn_mul, zorn_mul_smul_right_int]
  simp only [cd_to_zorn_add_int, zorn_mul_add_right_int]
  rw [hterm 0, hterm 1, hterm 2, hterm 3, hterm 4, hterm 5, hterm 6, hterm 7]

def parakahlerJ : Matrix (Fin 8) (Fin 8) ℤ := leftMulCdInt 4
def quatI1 : Matrix (Fin 8) (Fin 8) ℤ := leftMulCdInt 1
def quatI2 : Matrix (Fin 8) (Fin 8) ℤ := leftMulCdInt 2
def quatI3 : Matrix (Fin 8) (Fin 8) ℤ := quatI1 * quatI2
def gammaHInt : Matrix (Fin 8) (Fin 8) ℤ := -(leftMulCdInt 1 * leftMulCdInt 2 * leftMulCdInt 3)
def paraQuatI : Matrix (Fin 8) (Fin 8) ℤ := leftMulCdInt 1
def paraQuatJ : Matrix (Fin 8) (Fin 8) ℤ := leftMulCdInt 4
def paraQuatK : Matrix (Fin 8) (Fin 8) ℤ := paraQuatI * paraQuatJ
def gammaHpInt : Matrix (Fin 8) (Fin 8) ℤ := leftMulCdInt 1 * leftMulCdInt 4 * leftMulCdInt 5

private theorem parakahler_j_eq :
    parakahlerJ =
      !![0,  0,  0,  0, 1,  0,  0,  0;
         0,  0,  0,  0, 0, -1,  0,  0;
         0,  0,  0,  0, 0,  0, -1,  0;
         0,  0,  0,  0, 0,  0,  0, -1;
         1,  0,  0,  0, 0,  0,  0,  0;
         0, -1,  0,  0, 0,  0,  0,  0;
         0,  0, -1,  0, 0,  0,  0,  0;
         0,  0,  0, -1, 0,  0,  0,  0] := by
  decide

private theorem gamma_hp_int_eq :
    gammaHpInt = Matrix.diagonal ![1, 1, -1, -1, 1, 1, -1, -1] := by
  decide

theorem parakahler_j_sq : parakahlerJ ^ 2 = 1 := by
  rw [sq]; decide

theorem parakahler_j_anti_isometry : parakahlerJᵀ * eta44Int * parakahlerJ = -eta44Int := by
  decide

theorem parakahler_j_skew_metric : parakahlerJᵀ * eta44Int = -eta44Int * parakahlerJ := by
  decide

theorem quat_i3_ne_l3 : quatI3 ≠ leftMulCdInt 3 := by
  decide

theorem gamma_h_eq_eta44 : gammaHInt = eta44Int := by
  decide

theorem quat_relations :
    quatI1 ^ 2 = -1 ∧ quatI2 ^ 2 = -1 ∧ quatI3 ^ 2 = -1 ∧ quatI1 * quatI2 * quatI3 = -1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sq]; decide
  · rw [sq]; decide
  · rw [sq]; decide
  · decide

theorem quat_isometries :
    quatI1ᵀ * eta44Int * quatI1 = eta44Int ∧
    quatI2ᵀ * eta44Int * quatI2 = eta44Int ∧
    quatI3ᵀ * eta44Int * quatI3 = eta44Int := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

theorem quat_j_comm_relations :
    quatI3 * parakahlerJ = parakahlerJ * quatI3 ∧
    quatI1 * parakahlerJ = -parakahlerJ * quatI1 ∧
    quatI2 * parakahlerJ = -parakahlerJ * quatI2 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

theorem para_quat_relations :
    paraQuatI ^ 2 = -1 ∧ paraQuatJ ^ 2 = 1 ∧ paraQuatK ^ 2 = 1 ∧
    paraQuatI * paraQuatJ = paraQuatK ∧ paraQuatJ * paraQuatI = -paraQuatK := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [sq]; decide
  · rw [sq]; decide
  · rw [sq]; decide
  · decide
  · decide

theorem gamma_hp_sq : gammaHpInt ^ 2 = 1 := by
  rw [sq]; decide

theorem gamma_hp_comm :
    gammaHpInt * paraQuatI = paraQuatI * gammaHpInt ∧
    gammaHpInt * paraQuatJ = paraQuatJ * gammaHpInt ∧
    gammaHpInt * paraQuatK = paraQuatK * gammaHpInt := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

theorem gamma_hp_eta44_symm : gammaHpIntᵀ * eta44Int = eta44Int * gammaHpInt := by
  decide

theorem mat8_int_noncomm_witness :
    quatI1 * quatI2 ≠ quatI2 * quatI1 := by
  decide

end IntegerHypercomplexSplits

noncomputable section

section RationalProjectorSplits

def mat8IntToRat (M : Matrix (Fin 8) (Fin 8) ℤ) : Matrix (Fin 8) (Fin 8) ℚ :=
  M.map (Int.castRingHom ℚ)

private theorem mat8_int_to_rat_mul (A B : Matrix (Fin 8) (Fin 8) ℤ) :
    mat8IntToRat (A * B) = mat8IntToRat A * mat8IntToRat B := by
  ext i j
  simp [mat8IntToRat, Matrix.mul_apply]

def eta44Rat : Matrix (Fin 8) (Fin 8) ℚ := mat8IntToRat eta44Int
def parakahlerJRat : Matrix (Fin 8) (Fin 8) ℚ := mat8IntToRat parakahlerJ
def quatI1Rat : Matrix (Fin 8) (Fin 8) ℚ := mat8IntToRat quatI1
def quatI2Rat : Matrix (Fin 8) (Fin 8) ℚ := mat8IntToRat quatI2
def quatI3Rat : Matrix (Fin 8) (Fin 8) ℚ := mat8IntToRat quatI3
def gammaHpRat : Matrix (Fin 8) (Fin 8) ℚ := mat8IntToRat gammaHpInt

def parakahlerPPlus : Matrix (Fin 8) (Fin 8) ℚ :=
  (1 / 2 : ℚ) • ((1 : Matrix (Fin 8) (Fin 8) ℚ) + parakahlerJRat)

def parakahlerPMinus : Matrix (Fin 8) (Fin 8) ℚ :=
  (1 / 2 : ℚ) • ((1 : Matrix (Fin 8) (Fin 8) ℚ) - parakahlerJRat)

def gammaHpPPlus : Matrix (Fin 8) (Fin 8) ℚ :=
  (1 / 2 : ℚ) • ((1 : Matrix (Fin 8) (Fin 8) ℚ) + gammaHpRat)

def gammaHpPMinus : Matrix (Fin 8) (Fin 8) ℚ :=
  (1 / 2 : ℚ) • ((1 : Matrix (Fin 8) (Fin 8) ℚ) - gammaHpRat)

def sheetWPlus : Submodule ℚ (Fin 8 → ℚ) := LinearMap.range parakahlerPPlus.mulVecLin
def sheetWMinus : Submodule ℚ (Fin 8 → ℚ) := LinearMap.range parakahlerPMinus.mulVecLin
def blockHPrime : Submodule ℚ (Fin 8 → ℚ) := LinearMap.range gammaHpPPlus.mulVecLin
def blockHPrimePerp : Submodule ℚ (Fin 8 → ℚ) := LinearMap.range gammaHpPMinus.mulVecLin

theorem parakahler_j_rat_sq : parakahlerJRat * parakahlerJRat = 1 := by
  rw [parakahlerJRat, ← mat8_int_to_rat_mul, ← sq, parakahler_j_sq]
  ext i j; fin_cases i <;> fin_cases j <;> simp [mat8IntToRat]

theorem gamma_hp_rat_sq : gammaHpRat * gammaHpRat = 1 := by
  rw [gammaHpRat, ← mat8_int_to_rat_mul, ← sq, gamma_hp_sq]
  ext i j; fin_cases i <;> fin_cases j <;> simp [mat8IntToRat]

theorem parakahler_projectors_idempotent :
    parakahlerPPlus + parakahlerPMinus = 1 ∧
    parakahlerPPlus * parakahlerPPlus = parakahlerPPlus ∧
    parakahlerPMinus * parakahlerPMinus = parakahlerPMinus ∧
    parakahlerPPlus * parakahlerPMinus = 0 ∧
    parakahlerPMinus * parakahlerPPlus = 0 := by
  have hJ2 : parakahlerJRat * parakahlerJRat = 1 := parakahler_j_rat_sq
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold parakahlerPPlus parakahlerPMinus
    rw [← _root_.smul_add, add_add_sub_cancel, ← two_smul ℚ (1 : Matrix (Fin 8) (Fin 8) ℚ), smul_smul]
    norm_num
  · unfold parakahlerPPlus
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, _root_.add_mul, _root_.mul_add,
      _root_.mul_add, _root_.one_mul, _root_.mul_one, hJ2]
    ext i j; simp; ring
  · unfold parakahlerPMinus
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, _root_.sub_mul, _root_.mul_sub,
      _root_.mul_sub, _root_.one_mul, _root_.mul_one, hJ2]
    ext i j; simp; ring
  · unfold parakahlerPPlus parakahlerPMinus
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, _root_.add_mul, _root_.mul_sub,
      _root_.mul_sub, _root_.one_mul, _root_.mul_one, hJ2]
    ext i j; simp
  · unfold parakahlerPPlus parakahlerPMinus
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, _root_.sub_mul, _root_.mul_add,
      _root_.mul_add, _root_.one_mul, _root_.mul_one, hJ2]
    ext i j; simp; ring

theorem gamma_hp_projectors_idempotent :
    gammaHpPPlus + gammaHpPMinus = 1 ∧
    gammaHpPPlus * gammaHpPPlus = gammaHpPPlus ∧
    gammaHpPMinus * gammaHpPMinus = gammaHpPMinus ∧
    gammaHpPPlus * gammaHpPMinus = 0 ∧
    gammaHpPMinus * gammaHpPPlus = 0 := by
  have hG2 : gammaHpRat * gammaHpRat = 1 := gamma_hp_rat_sq
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold gammaHpPPlus gammaHpPMinus
    rw [← _root_.smul_add, add_add_sub_cancel, ← two_smul ℚ (1 : Matrix (Fin 8) (Fin 8) ℚ), smul_smul]
    norm_num
  · unfold gammaHpPPlus
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, _root_.add_mul, _root_.mul_add,
      _root_.mul_add, _root_.one_mul, _root_.mul_one, hG2]
    ext i j; simp; ring
  · unfold gammaHpPMinus
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, _root_.sub_mul, _root_.mul_sub,
      _root_.mul_sub, _root_.one_mul, _root_.mul_one, hG2]
    ext i j; simp; ring
  · unfold gammaHpPPlus gammaHpPMinus
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, _root_.add_mul, _root_.mul_sub,
      _root_.mul_sub, _root_.one_mul, _root_.mul_one, hG2]
    ext i j; simp
  · unfold gammaHpPPlus gammaHpPMinus
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, _root_.sub_mul, _root_.mul_add,
      _root_.mul_add, _root_.one_mul, _root_.mul_one, hG2]
    ext i j; simp; ring

theorem quat_swaps_parakahler_projectors :
    quatI1Rat * parakahlerPPlus = parakahlerPMinus * quatI1Rat ∧
    quatI2Rat * parakahlerPPlus = parakahlerPMinus * quatI2Rat ∧
    quatI3Rat * parakahlerPPlus = parakahlerPPlus * quatI3Rat := by
  rcases quat_j_comm_relations with ⟨h3, h1, h2⟩
  have hc1 : quatI1Rat * parakahlerJRat = -(parakahlerJRat * quatI1Rat) := by
    rw [quatI1Rat, parakahlerJRat, ← mat8_int_to_rat_mul, ← mat8_int_to_rat_mul, h1]
    ext i j; simp [mat8IntToRat, _root_.neg_mul]
  have hc2 : quatI2Rat * parakahlerJRat = -(parakahlerJRat * quatI2Rat) := by
    rw [quatI2Rat, parakahlerJRat, ← mat8_int_to_rat_mul, ← mat8_int_to_rat_mul, h2]
    ext i j; simp [mat8IntToRat, _root_.neg_mul]
  have hc3 : quatI3Rat * parakahlerJRat = parakahlerJRat * quatI3Rat := by
    rw [quatI3Rat, parakahlerJRat, ← mat8_int_to_rat_mul, ← mat8_int_to_rat_mul, h3]
  refine ⟨?_, ?_, ?_⟩
  · unfold parakahlerPPlus parakahlerPMinus
    rw [Matrix.mul_smul, Matrix.smul_mul, _root_.mul_add, _root_.mul_one, hc1, _root_.sub_mul,
      _root_.one_mul, _root_.sub_eq_add_neg]
  · unfold parakahlerPPlus parakahlerPMinus
    rw [Matrix.mul_smul, Matrix.smul_mul, _root_.mul_add, _root_.mul_one, hc2, _root_.sub_mul,
      _root_.one_mul, _root_.sub_eq_add_neg]
  · unfold parakahlerPPlus
    rw [Matrix.mul_smul, Matrix.smul_mul, _root_.mul_add, _root_.add_mul, _root_.mul_one,
      _root_.one_mul, hc3]

theorem sheet_w_plus_minus_is_compl : IsCompl sheetWPlus sheetWMinus := by
  rcases parakahler_projectors_idempotent with ⟨hsum, hpp, _, hpm, _⟩
  refine ⟨?_, ?_⟩
  · rw [Submodule.disjoint_def]
    intro v hv1 hv2
    rcases hv1 with ⟨x, rfl⟩
    rcases hv2 with ⟨y, hy⟩
    simp only [Matrix.mulVecLin_apply] at hy ⊢
    calc
      parakahlerPPlus *ᵥ x = (parakahlerPPlus * parakahlerPPlus) *ᵥ x := by rw [hpp]
      _ = parakahlerPPlus *ᵥ (parakahlerPPlus *ᵥ x) := by rw [Matrix.mulVec_mulVec]
      _ = parakahlerPPlus *ᵥ (parakahlerPMinus *ᵥ y) := by rw [hy]
      _ = (parakahlerPPlus * parakahlerPMinus) *ᵥ y := by rw [← Matrix.mulVec_mulVec]
      _ = 0 := by rw [hpm, Matrix.zero_mulVec]
  · rw [codisjoint_iff, eq_top_iff]
    intro v _
    have hv : v = parakahlerPPlus.mulVecLin v + parakahlerPMinus.mulVecLin v := by
      rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, ← Matrix.add_mulVec, hsum,
        Matrix.one_mulVec]
    rw [hv]
    exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨v, rfl⟩)
      (Submodule.mem_sup_right ⟨v, rfl⟩)

theorem block_h_prime_is_compl : IsCompl blockHPrime blockHPrimePerp := by
  rcases gamma_hp_projectors_idempotent with ⟨hsum, hpp, _, hpm, _⟩
  refine ⟨?_, ?_⟩
  · rw [Submodule.disjoint_def]
    intro v hv1 hv2
    rcases hv1 with ⟨x, rfl⟩
    rcases hv2 with ⟨y, hy⟩
    simp only [Matrix.mulVecLin_apply] at hy ⊢
    calc
      gammaHpPPlus *ᵥ x = (gammaHpPPlus * gammaHpPPlus) *ᵥ x := by rw [hpp]
      _ = gammaHpPPlus *ᵥ (gammaHpPPlus *ᵥ x) := by rw [Matrix.mulVec_mulVec]
      _ = gammaHpPPlus *ᵥ (gammaHpPMinus *ᵥ y) := by rw [hy]
      _ = (gammaHpPPlus * gammaHpPMinus) *ᵥ y := by rw [← Matrix.mulVec_mulVec]
      _ = 0 := by rw [hpm, Matrix.zero_mulVec]
  · rw [codisjoint_iff, eq_top_iff]
    intro v _
    have hv : v = gammaHpPPlus.mulVecLin v + gammaHpPMinus.mulVecLin v := by
      rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, ← Matrix.add_mulVec, hsum,
        Matrix.one_mulVec]
    rw [hv]
    exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨v, rfl⟩)
      (Submodule.mem_sup_right ⟨v, rfl⟩)

theorem sheet_w_plus_minus_isotropic :
    (∀ u ∈ sheetWPlus, ∀ v ∈ sheetWPlus, dotProduct u (eta44Rat *ᵥ v) = 0) ∧
    (∀ u ∈ sheetWMinus, ∀ v ∈ sheetWMinus, dotProduct u (eta44Rat *ᵥ v) = 0) := by
  have hskew : parakahlerJRatᵀ * eta44Rat + eta44Rat * parakahlerJRat = 0 := by
    have h1 : parakahlerJRatᵀ * eta44Rat = -(eta44Rat * parakahlerJRat) := by
      ext i j
      have h0 := congrFun (congrFun parakahler_j_skew_metric i) j
      have h0' : ∑ x : Fin 8, parakahlerJ x i * eta44Int x j =
          -(∑ x : Fin 8, eta44Int i x * parakahlerJ x j) := by
        simpa [Matrix.transpose_apply, Matrix.mul_apply, Matrix.neg_apply, _root_.neg_mul] using h0
      have hc := congrArg (Int.cast (R := ℚ)) h0'
      simpa [parakahlerJRat, eta44Rat, mat8IntToRat, Matrix.transpose_apply,
        Matrix.mul_apply, Matrix.neg_apply, Matrix.map_apply, eq_intCast,
        Int.cast_sum, Int.cast_mul, Int.cast_neg] using hc
    rw [h1, neg_add_cancel]
  have hanti : parakahlerJRatᵀ * eta44Rat * parakahlerJRat = -eta44Rat := by
    have h0 := parakahler_j_anti_isometry
    ext i j
    have hij := congrFun (congrFun h0 i) j
    have hc := congrArg (Int.cast (R := ℚ)) hij
    simpa [parakahlerJRat, eta44Rat, mat8IntToRat, Matrix.transpose_apply,
      Matrix.mul_apply, Matrix.neg_apply, Matrix.map_apply, eq_intCast,
      Int.cast_sum, Int.cast_mul, Int.cast_neg] using hc
  have hP (s : ℚ) (hs : s = 1 ∨ s = -1) (x y : Fin 8 → ℚ) :
      dotProduct (((1 / 2 : ℚ) • (1 + s • parakahlerJRat)) *ᵥ x)
        (eta44Rat *ᵥ (((1 / 2 : ℚ) • (1 + s • parakahlerJRat)) *ᵥ y)) = 0 := by
    let P : Matrix (Fin 8) (Fin 8) ℚ := (1 / 2 : ℚ) • (1 + s • parakahlerJRat)
    change dotProduct (P *ᵥ x) (eta44Rat *ᵥ (P *ᵥ y)) = 0
    rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec]
    have hPT : Pᵀ * eta44Rat * P = 0 := by
      dsimp [P]
      simp only [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_one,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, _root_.add_mul, _root_.mul_add,
        _root_.one_mul, _root_.mul_one, hanti, smul_neg]
      have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
      have hsum : eta44Rat + s • (parakahlerJRatᵀ * eta44Rat) +
          s • (eta44Rat * parakahlerJRat) + (s * s) • (-eta44Rat) = 0 := by
        rw [hss, _root_.one_smul]
        calc
          eta44Rat + s • (parakahlerJRatᵀ * eta44Rat) +
              s • (eta44Rat * parakahlerJRat) + -eta44Rat
              = (eta44Rat + -eta44Rat) +
                s • (parakahlerJRatᵀ * eta44Rat + eta44Rat * parakahlerJRat) := by
            rw [_root_.smul_add]; abel
          _ = 0 := by rw [add_neg_cancel, hskew, _root_.smul_zero, _root_.add_zero]
      calc
        (1 / 2 : ℚ) • ((1 / 2 : ℚ) • (eta44Rat + s • (parakahlerJRatᵀ * eta44Rat)) +
            (s * (1 / 2)) • (eta44Rat * parakahlerJRat + -(s • eta44Rat)))
            = (1 / 4 : ℚ) • (eta44Rat + s • (parakahlerJRatᵀ * eta44Rat) +
                s • (eta44Rat * parakahlerJRat) + (s * s) • (-eta44Rat)) := by
          ext i j; simp; ring
        _ = 0 := by rw [hsum, _root_.smul_zero]
    have hP0 : (Pᵀ * eta44Rat * P) *ᵥ y = 0 := by rw [hPT, Matrix.zero_mulVec]
    have hP1 : dotProduct x ((Pᵀ * eta44Rat * P) *ᵥ y) = 0 := by rw [hP0, dotProduct_zero]
    simpa [Matrix.mul_assoc, Matrix.mulVec_mulVec] using hP1
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    have h1 := hP 1 (Or.inl rfl) x y
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply]
    change (parakahlerPPlus *ᵥ x) ⬝ᵥ (eta44Rat *ᵥ (parakahlerPPlus *ᵥ y)) = 0
    simpa [parakahlerPPlus, _root_.one_smul] using h1
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    have hm : parakahlerPMinus = (1 / 2 : ℚ) • (1 + (-1 : ℚ) • parakahlerJRat) := by
      rw [parakahlerPMinus, neg_one_smul, _root_.sub_eq_add_neg]
    rw [hm]
    exact hP (-1) (Or.inr rfl) x y

theorem finrank_sheet_w_plus_minus :
    Module.finrank ℚ sheetWPlus = 4 ∧ Module.finrank ℚ sheetWMinus = 4 := by
  let idx : Fin 4 → Fin 8 := ![0, 1, 2, 3]
  let wPlusVec (j : Fin 4) : sheetWPlus :=
    ⟨parakahlerPPlus.mulVecLin (Pi.single (idx j) 1), ⟨Pi.single (idx j) 1, rfl⟩⟩
  let wMinusVec (j : Fin 4) : sheetWMinus :=
    ⟨parakahlerPMinus.mulVecLin (Pi.single (idx j) 1), ⟨Pi.single (idx j) 1, rfl⟩⟩
  have hli_p : LinearIndependent ℚ wPlusVec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hv := congrArg (fun x : sheetWPlus => x.1 (idx j)) hc
    fin_cases j <;>
      (simp [wPlusVec, idx, parakahlerPPlus, parakahlerJRat, mat8IntToRat, parakahler_j_eq,
        Fin.sum_univ_four] at hv
       dsimp; linarith)
  have hli_m : LinearIndependent ℚ wMinusVec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hv := congrArg (fun x : sheetWMinus => x.1 (idx j)) hc
    fin_cases j <;>
      (simp [wMinusVec, idx, parakahlerPMinus, parakahlerJRat, mat8IntToRat, parakahler_j_eq,
        Fin.sum_univ_four] at hv
       dsimp; linarith)
  have hge_p : 4 ≤ Module.finrank ℚ sheetWPlus := by
    have h1 := hli_p.fintype_card_le_finrank
    simpa using h1
  have hge_m : 4 ≤ Module.finrank ℚ sheetWMinus := by
    have h1 := hli_m.fintype_card_le_finrank
    simpa using h1
  have hsum : Module.finrank ℚ sheetWPlus + Module.finrank ℚ sheetWMinus = 8 := by
    have h := Submodule.finrank_add_eq_of_isCompl sheet_w_plus_minus_is_compl
    simpa using h
  exact ⟨by omega, by omega⟩

theorem gamma_hp_comm_parakahler_rat :
    gammaHpRat * parakahlerJRat = parakahlerJRat * gammaHpRat := by
  rw [gammaHpRat, parakahlerJRat, ← mat8_int_to_rat_mul, ← mat8_int_to_rat_mul]
  have hc : gammaHpInt * parakahlerJ = parakahlerJ * gammaHpInt := gamma_hp_comm.2.1
  rw [hc]

private theorem sheet_w_plus_coords (y : Fin 8 → ℚ) (hy : y ∈ sheetWPlus) :
    y 4 = y 0 ∧ y 5 = -y 1 := by
  rcases hy with ⟨x, rfl⟩
  simp only [Matrix.mulVecLin_apply, parakahlerPPlus, parakahlerJRat, mat8IntToRat, parakahler_j_eq]
  constructor
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight]; module

private theorem gamma_hp_rat_eq_diag :
    gammaHpRat = Matrix.diagonal ![1, 1, -1, -1, 1, 1, -1, -1] := by
  rw [gammaHpRat, gamma_hp_int_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat8IntToRat]

private theorem gamma_hp_p_plus_eq :
    gammaHpPPlus = Matrix.diagonal ![1, 1, 0, 0, 1, 1, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gammaHpPPlus, gamma_hp_rat_eq_diag] <;> norm_num

private theorem gamma_hp_p_minus_eq :
    gammaHpPMinus = Matrix.diagonal ![0, 0, 1, 1, 0, 0, 1, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gammaHpPMinus, gamma_hp_rat_eq_diag] <;> norm_num

private theorem gamma_hp_projectors_comm_parakahler :
    gammaHpPPlus * parakahlerPPlus = parakahlerPPlus * gammaHpPPlus ∧
    gammaHpPPlus * parakahlerPMinus = parakahlerPMinus * gammaHpPPlus ∧
    gammaHpPMinus * parakahlerPPlus = parakahlerPPlus * gammaHpPMinus ∧
    gammaHpPMinus * parakahlerPMinus = parakahlerPMinus * gammaHpPMinus := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold gammaHpPPlus parakahlerPPlus
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    simp only [_root_.add_mul, _root_.mul_add, _root_.one_mul, _root_.mul_one,
      gamma_hp_comm_parakahler_rat]
    abel
  · unfold gammaHpPPlus parakahlerPMinus
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    simp only [_root_.add_mul, _root_.mul_add, _root_.one_mul, _root_.mul_one,
      _root_.sub_eq_add_neg, Matrix.neg_mul, Matrix.mul_neg, gamma_hp_comm_parakahler_rat]
    abel
  · unfold gammaHpPMinus parakahlerPPlus
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    simp only [_root_.add_mul, _root_.mul_add, _root_.one_mul, _root_.mul_one,
      _root_.sub_eq_add_neg, Matrix.neg_mul, Matrix.mul_neg, gamma_hp_comm_parakahler_rat]
    abel
  · unfold gammaHpPMinus parakahlerPMinus
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    simp only [_root_.add_mul, _root_.mul_add, _root_.one_mul, _root_.mul_one,
      _root_.sub_eq_add_neg, Matrix.neg_mul, Matrix.mul_neg, gamma_hp_comm_parakahler_rat]
    abel

private theorem mem_block_h_prime_iff (v : Fin 8 → ℚ) :
    v ∈ blockHPrime ↔ v 2 = 0 ∧ v 3 = 0 ∧ v 6 = 0 ∧ v 7 = 0 := by
  constructor
  · rintro ⟨x, rfl⟩
    simp [gamma_hp_p_plus_eq, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]
  · rintro ⟨h2, h3, h6, h7⟩
    refine ⟨v, ?_⟩
    ext i
    fin_cases i <;>
      simp [gamma_hp_p_plus_eq, Matrix.mulVec, dotProduct, Fin.sum_univ_eight, h2, h3, h6, h7]

private theorem mem_block_h_prime_perp_iff (v : Fin 8 → ℚ) :
    v ∈ blockHPrimePerp ↔ v 0 = 0 ∧ v 1 = 0 ∧ v 4 = 0 ∧ v 5 = 0 := by
  constructor
  · rintro ⟨x, rfl⟩
    simp [gamma_hp_p_minus_eq, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]
  · rintro ⟨h0, h1, h4, h5⟩
    refine ⟨v, ?_⟩
    ext i
    fin_cases i <;>
      simp [gamma_hp_p_minus_eq, Matrix.mulVec, dotProduct, Fin.sum_univ_eight, h0, h1, h4, h5]

private theorem finrank_block_h_prime_pair :
    Module.finrank ℚ blockHPrime = 4 ∧ Module.finrank ℚ blockHPrimePerp = 4 := by
  let f1 : blockHPrime →ₗ[ℚ] (Fin 4 → ℚ) :=
    { toFun := fun v => ![v.1 0, v.1 1, v.1 4, v.1 5]
      map_add' := fun u v => by ext i; fin_cases i <;> simp
      map_smul' := fun c v => by ext i; fin_cases i <;> simp }
  have hf1 : Function.Injective f1 := by
    intro u v huv
    obtain ⟨u2, u3, u6, u7⟩ := (mem_block_h_prime_iff u.1).mp u.2
    obtain ⟨v2, v3, v6, v7⟩ := (mem_block_h_prime_iff v.1).mp v.2
    apply Subtype.ext; ext i; fin_cases i
    · exact congrFun huv 0
    · exact congrFun huv 1
    · dsimp; rw [u2, v2]
    · dsimp; rw [u3, v3]
    · exact congrFun huv 2
    · exact congrFun huv 3
    · dsimp; rw [u6, v6]
    · dsimp; rw [u7, v7]
  let f2 : blockHPrimePerp →ₗ[ℚ] (Fin 4 → ℚ) :=
    { toFun := fun v => ![v.1 2, v.1 3, v.1 6, v.1 7]
      map_add' := fun u v => by ext i; fin_cases i <;> simp
      map_smul' := fun c v => by ext i; fin_cases i <;> simp }
  have hf2 : Function.Injective f2 := by
    intro u v huv
    obtain ⟨u0, u1, u4, u5⟩ := (mem_block_h_prime_perp_iff u.1).mp u.2
    obtain ⟨v0, v1, v4, v5⟩ := (mem_block_h_prime_perp_iff v.1).mp v.2
    apply Subtype.ext; ext i; fin_cases i
    · dsimp; rw [u0, v0]
    · dsimp; rw [u1, v1]
    · exact congrFun huv 0
    · exact congrFun huv 1
    · dsimp; rw [u4, v4]
    · dsimp; rw [u5, v5]
    · exact congrFun huv 2
    · exact congrFun huv 3
  have hle1 : Module.finrank ℚ blockHPrime ≤ 4 := by
    simpa using LinearMap.finrank_le_finrank_of_injective hf1
  have hle2 : Module.finrank ℚ blockHPrimePerp ≤ 4 := by
    simpa using LinearMap.finrank_le_finrank_of_injective hf2
  have hsum : Module.finrank ℚ blockHPrime + Module.finrank ℚ blockHPrimePerp = 8 := by
    simpa using Submodule.finrank_add_eq_of_isCompl block_h_prime_is_compl
  exact ⟨by omega, by omega⟩

private theorem finrank_sheet_w_plus_inf_h_prime :
    Module.finrank ℚ ↥(sheetWPlus ⊓ blockHPrime) = 2 := by
  have hcomm_pq := gamma_hp_projectors_comm_parakahler.1
  let b0 : ↥(sheetWPlus ⊓ blockHPrime) :=
    ⟨(gammaHpPPlus * parakahlerPPlus) *ᵥ Pi.single 0 1,
     ⟨⟨gammaHpPPlus *ᵥ Pi.single 0 1, by
        change parakahlerPPlus *ᵥ (gammaHpPPlus *ᵥ Pi.single 0 1) = _
        rw [Matrix.mulVec_mulVec, ← hcomm_pq]⟩,
      ⟨parakahlerPPlus *ᵥ Pi.single 0 1, by
        change gammaHpPPlus *ᵥ (parakahlerPPlus *ᵥ Pi.single 0 1) = _
        rw [Matrix.mulVec_mulVec]⟩⟩⟩
  let b1 : ↥(sheetWPlus ⊓ blockHPrime) :=
    ⟨(gammaHpPPlus * parakahlerPPlus) *ᵥ Pi.single 1 1,
     ⟨⟨gammaHpPPlus *ᵥ Pi.single 1 1, by
        change parakahlerPPlus *ᵥ (gammaHpPPlus *ᵥ Pi.single 1 1) = _
        rw [Matrix.mulVec_mulVec, ← hcomm_pq]⟩,
      ⟨parakahlerPPlus *ᵥ Pi.single 1 1, by
        change gammaHpPPlus *ᵥ (parakahlerPPlus *ᵥ Pi.single 1 1) = _
        rw [Matrix.mulVec_mulVec]⟩⟩⟩
  have hli : LinearIndependent ℚ ![b0, b1] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 := congrArg (fun x : ↥(sheetWPlus ⊓ blockHPrime) => x.1 0) hc
    have h1 := congrArg (fun x : ↥(sheetWPlus ⊓ blockHPrime) => x.1 1) hc
    have hb00 : b0.1 0 = 1 / 2 := by
      dsimp [b0]
      rw [← Matrix.mulVec_mulVec, gamma_hp_p_plus_eq, parakahlerPPlus, parakahlerJRat,
        mat8IntToRat, parakahler_j_eq]
      norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_eight]
    have hb10 : b1.1 0 = 0 := by
      dsimp [b1]
      rw [← Matrix.mulVec_mulVec, gamma_hp_p_plus_eq, parakahlerPPlus, parakahlerJRat,
        mat8IntToRat, parakahler_j_eq]
      norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_eight]
    have hb01 : b0.1 1 = 0 := by
      dsimp [b0]
      rw [← Matrix.mulVec_mulVec, gamma_hp_p_plus_eq, parakahlerPPlus, parakahlerJRat,
        mat8IntToRat, parakahler_j_eq]
      norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_eight]
    have hb11 : b1.1 1 = 1 / 2 := by
      dsimp [b1]
      rw [← Matrix.mulVec_mulVec, gamma_hp_p_plus_eq, parakahlerPPlus, parakahlerJRat,
        mat8IntToRat, parakahler_j_eq]
      norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_eight]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Submodule.coe_add,
      Submodule.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ZeroMemClass.coe_zero,
      Pi.zero_apply] at h0 h1
    rw [hb00, hb10] at h0
    rw [hb01, hb11] at h1
    fin_cases i <;> (dsimp; linarith)
  have hge : 2 ≤ Module.finrank ℚ ↥(sheetWPlus ⊓ blockHPrime) := by
    simpa using hli.fintype_card_le_finrank
  have hle : Module.finrank ℚ ↥(sheetWPlus ⊓ blockHPrime) ≤ 2 := by
    let f : ↥(sheetWPlus ⊓ blockHPrime) →ₗ[ℚ] (Fin 2 → ℚ) :=
      { toFun := fun v => ![v.1 0, v.1 1]
        map_add' := fun u v => by ext i; fin_cases i <;> simp
        map_smul' := fun c v => by ext i; fin_cases i <;> simp }
    have hinj : Function.Injective f := by
      intro u v huv
      have hu_h := (mem_block_h_prime_iff u.1).mp u.2.2
      have hv_h := (mem_block_h_prime_iff v.1).mp v.2.2
      have hu4 : u.1 4 = u.1 0 := (sheet_w_plus_coords u.1 u.2.1).1
      have hu5 : u.1 5 = -u.1 1 := (sheet_w_plus_coords u.1 u.2.1).2
      have hv4 : v.1 4 = v.1 0 := (sheet_w_plus_coords v.1 v.2.1).1
      have hv5 : v.1 5 = -v.1 1 := (sheet_w_plus_coords v.1 v.2.1).2
      rcases hu_h with ⟨hu2, hu3, hu6, hu7⟩
      rcases hv_h with ⟨hv2, hv3, hv6, hv7⟩
      apply Subtype.ext; ext i; fin_cases i
      · exact congrFun huv 0
      · exact congrFun huv 1
      · dsimp; rw [hu2, hv2]
      · dsimp; rw [hu3, hv3]
      · dsimp; rw [hu4, hv4]; exact congrFun huv 0
      · dsimp; rw [hu5, hv5]; exact congrArg Neg.neg (congrFun huv 1)
      · dsimp; rw [hu6, hv6]
      · dsimp; rw [hu7, hv7]
    simpa using LinearMap.finrank_le_finrank_of_injective hinj
  exact le_antisymm hle hge

theorem finrank_block_h_prime_and_refinement :
    Module.finrank ℚ blockHPrime = 4 ∧
    Module.finrank ℚ blockHPrimePerp = 4 ∧
    Module.finrank ℚ ↥(sheetWPlus ⊓ blockHPrime) = 2 ∧
    Module.finrank ℚ ↥(sheetWPlus ⊓ blockHPrimePerp) = 2 ∧
    Module.finrank ℚ ↥(sheetWMinus ⊓ blockHPrime) = 2 ∧
    Module.finrank ℚ ↥(sheetWMinus ⊓ blockHPrimePerp) = 2 := by
  rcases gamma_hp_projectors_comm_parakahler with ⟨hcomm_pq, hcomm_pmq, hcomm_mq, hcomm_mmq⟩
  have h_dim_hp := finrank_block_h_prime_pair
  have h_wp_hp := finrank_sheet_w_plus_inf_h_prime
  have h_wp_hp_perp : Module.finrank ℚ ↥(sheetWPlus ⊓ blockHPrimePerp) = 2 := by
    have hsplit : sheetWPlus = (sheetWPlus ⊓ blockHPrime) ⊔ (sheetWPlus ⊓ blockHPrimePerp) := by
      apply le_antisymm
      · rintro v ⟨x, rfl⟩
        rw [Matrix.mulVecLin_apply]
        have hx : parakahlerPPlus *ᵥ x =
            (gammaHpPPlus * parakahlerPPlus) *ᵥ x + (gammaHpPMinus * parakahlerPPlus) *ᵥ x := by
          rw [← Matrix.add_mulVec, ← _root_.add_mul, gamma_hp_projectors_idempotent.1, _root_.one_mul]
        rw [hx]
        exact Submodule.add_mem _
          (Submodule.mem_sup_left (Submodule.mem_inf.mpr ⟨⟨gammaHpPPlus *ᵥ x, by
            rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← hcomm_pq]⟩,
            ⟨parakahlerPPlus *ᵥ x, by
              rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]⟩⟩))
          (Submodule.mem_sup_right (Submodule.mem_inf.mpr ⟨⟨gammaHpPMinus *ᵥ x, by
            rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← hcomm_mq]⟩,
            ⟨parakahlerPPlus *ᵥ x, by
              rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]⟩⟩))
      · exact sup_le inf_le_left inf_le_left
    have hdisj : Disjoint (sheetWPlus ⊓ blockHPrime) (sheetWPlus ⊓ blockHPrimePerp) :=
      block_h_prime_is_compl.disjoint.mono inf_le_right inf_le_right
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq
      (sheetWPlus ⊓ blockHPrime) (sheetWPlus ⊓ blockHPrimePerp)
    rw [← hsplit, disjoint_iff.mp hdisj, finrank_bot, _root_.add_zero,
      finrank_sheet_w_plus_minus.1, h_wp_hp] at hadd
    omega
  have h_wm_hp : Module.finrank ℚ ↥(sheetWMinus ⊓ blockHPrime) = 2 := by
    have hsplit : blockHPrime = (sheetWPlus ⊓ blockHPrime) ⊔ (sheetWMinus ⊓ blockHPrime) := by
      apply le_antisymm
      · rintro v ⟨x, rfl⟩
        rw [Matrix.mulVecLin_apply]
        have hx : gammaHpPPlus *ᵥ x =
            (parakahlerPPlus * gammaHpPPlus) *ᵥ x + (parakahlerPMinus * gammaHpPPlus) *ᵥ x := by
          rw [← Matrix.add_mulVec, ← _root_.add_mul, parakahler_projectors_idempotent.1, _root_.one_mul]
        rw [hx]
        exact Submodule.add_mem _
          (Submodule.mem_sup_left (Submodule.mem_inf.mpr ⟨⟨gammaHpPPlus *ᵥ x, by
            rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]⟩,
            ⟨parakahlerPPlus *ᵥ x, by
              rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hcomm_pq]⟩⟩))
          (Submodule.mem_sup_right (Submodule.mem_inf.mpr ⟨⟨gammaHpPPlus *ᵥ x, by
            rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]⟩,
            ⟨parakahlerPMinus *ᵥ x, by
              rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hcomm_pmq]⟩⟩))
      · exact sup_le inf_le_right inf_le_right
    have hdisj : Disjoint (sheetWPlus ⊓ blockHPrime) (sheetWMinus ⊓ blockHPrime) :=
      sheet_w_plus_minus_is_compl.disjoint.mono inf_le_left inf_le_left
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq
      (sheetWPlus ⊓ blockHPrime) (sheetWMinus ⊓ blockHPrime)
    rw [← hsplit, disjoint_iff.mp hdisj, finrank_bot, _root_.add_zero, h_dim_hp.1, h_wp_hp] at hadd
    omega
  have h_wm_hp_perp : Module.finrank ℚ ↥(sheetWMinus ⊓ blockHPrimePerp) = 2 := by
    have hsplit : sheetWMinus = (sheetWMinus ⊓ blockHPrime) ⊔ (sheetWMinus ⊓ blockHPrimePerp) := by
      apply le_antisymm
      · rintro v ⟨x, rfl⟩
        rw [Matrix.mulVecLin_apply]
        have hx : parakahlerPMinus *ᵥ x =
            (gammaHpPPlus * parakahlerPMinus) *ᵥ x + (gammaHpPMinus * parakahlerPMinus) *ᵥ x := by
          rw [← Matrix.add_mulVec, ← _root_.add_mul, gamma_hp_projectors_idempotent.1, _root_.one_mul]
        rw [hx]
        exact Submodule.add_mem _
          (Submodule.mem_sup_left (Submodule.mem_inf.mpr ⟨⟨gammaHpPPlus *ᵥ x, by
            rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← hcomm_pmq]⟩,
            ⟨parakahlerPMinus *ᵥ x, by
              rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]⟩⟩))
          (Submodule.mem_sup_right (Submodule.mem_inf.mpr ⟨⟨gammaHpPMinus *ᵥ x, by
            rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← hcomm_mmq]⟩,
            ⟨parakahlerPMinus *ᵥ x, by
              rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]⟩⟩))
      · exact sup_le inf_le_left inf_le_left
    have hdisj : Disjoint (sheetWMinus ⊓ blockHPrime) (sheetWMinus ⊓ blockHPrimePerp) :=
      block_h_prime_is_compl.disjoint.mono inf_le_right inf_le_right
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq
      (sheetWMinus ⊓ blockHPrime) (sheetWMinus ⊓ blockHPrimePerp)
    rw [← hsplit, disjoint_iff.mp hdisj, finrank_bot, _root_.add_zero,
      finrank_sheet_w_plus_minus.2, h_wm_hp] at hadd
    omega
  exact ⟨h_dim_hp.1, h_dim_hp.2, h_wp_hp, h_wp_hp_perp, h_wm_hp, h_wm_hp_perp⟩

theorem block_h_prime_signature_two_two :
    Matrix.trace (gammaHpPPlus * eta44Rat) = 0 ∧
    Matrix.trace (gammaHpPMinus * eta44Rat) = 0 := by
  have hgp : gammaHpRat = Matrix.diagonal ![1, 1, -1, -1, 1, 1, -1, -1] := by
    rw [gammaHpRat, gamma_hp_int_eq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mat8IntToRat]
  refine ⟨?_, ?_⟩
  · simp [gammaHpPPlus, hgp, eta44Rat, mat8IntToRat, eta44Int,
      Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_eight]
    norm_num
  · simp [gammaHpPMinus, hgp, eta44Rat, mat8IntToRat, eta44Int,
      Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_eight]

end RationalProjectorSplits

section OrbitEvaluationAndRankNullity

def zornCdBasis (k : Fin 8) : ZornVectorMatrix ℝ :=
  cdToZorn (SplitOctonionCD.basis k)

def imZornSubmodule : Submodule ℝ (ZornVectorMatrix ℝ) where
  carrier := {X | ZornVectorMatrix.trace X = 0}
  zero_mem' := by simp [ZornVectorMatrix.trace, ZornVectorMatrix.zero]
  add_mem' {X Y} hX hY := by
    change ZornVectorMatrix.trace (ZornVectorMatrix.add X Y) = 0
    simp [ZornVectorMatrix.trace, ZornVectorMatrix.add] at hX hY ⊢
    linarith
  smul_mem' r {X} hX := by
    change ZornVectorMatrix.trace (ZornVectorMatrix.smul r X) = 0
    simp [ZornVectorMatrix.trace, ZornVectorMatrix.smul] at hX ⊢
    linear_combination r * hX

def imZornCoordEquiv : imZornSubmodule ≃ₗ[ℝ] (Fin 7 → ℝ) where
  toFun X := ![X.1.a, X.1.v 0, X.1.v 1, X.1.v 2, X.1.w 0, X.1.w 1, X.1.w 2]
  invFun p := ⟨⟨p 0, ![p 1, p 2, p 3], ![p 4, p 5, p 6], -p 0⟩, by
    simp [imZornSubmodule, ZornVectorMatrix.trace]⟩
  left_inv X := by
    apply Subtype.ext
    have htr : X.1.a + X.1.b = 0 := X.2
    ext i
    · rfl
    · fin_cases i <;> rfl
    · fin_cases i <;> rfl
    · change -X.1.a = X.1.b; linarith
  right_inv p := by
    funext i; fin_cases i <;> rfl
  map_add' X Y := by
    funext i; fin_cases i <;> rfl
  map_smul' r X := by
    funext i; fin_cases i <;> rfl

theorem finrank_im_zorn_submodule : Module.finrank ℝ imZornSubmodule = 7 := by
  rw [imZornCoordEquiv.finrank_eq]
  simp

def zornDerEval (D : Der) (x : ZornVectorMatrix ℝ) : ZornVectorMatrix ℝ :=
  (vectorCanonicalLieEquiv.symm D) x

theorem zorn_der_eval_trace_zero (D : Der) (x : ZornVectorMatrix ℝ) :
    ZornVectorMatrix.trace (zornDerEval D x) = 0 := by
  obtain ⟨M, p, q, rfl⟩ := split_der_surjective D
  simp [zornDerEval, splitDer]

theorem zorn_der_eval_bilin44_self (D : Der) (x : ZornVectorMatrix ℝ) :
    zornBilin44 (zornDerEval D x) x = 0 := by
  obtain ⟨M, p, q, rfl⟩ := split_der_surjective D
  have hskew := splitDerivation_norm_skew M p q x x
  have hdx : zornDerEval (splitDer M p q) x = splitDerivation M p q x := by
    simp [zornDerEval, splitDer]
  rw [hdx]
  have hp (y : ZornVectorMatrix ℝ) :
      QuadraticMap.polar ZornVectorMatrix.norm y x = 2 * zornBilin44 y x := by
    change ZornVectorMatrix.norm (ZornVectorMatrix.add y x) -
        ZornVectorMatrix.norm y - ZornVectorMatrix.norm x =
      2 * zornBilin44 y x
    simp [zorn_bilin44_eq_coord, ZornVectorMatrix.norm, ZornVectorMatrix.add,
      ZornVec3.dot, Fin.sum_univ_three]
    ring
  rw [hp] at hskew
  have hsym : QuadraticMap.polar ZornVectorMatrix.norm x (splitDerivation M p q x) =
      2 * zornBilin44 (splitDerivation M p q x) x := by
    change ZornVectorMatrix.norm (ZornVectorMatrix.add x (splitDerivation M p q x)) -
        ZornVectorMatrix.norm x - ZornVectorMatrix.norm (splitDerivation M p q x) =
      2 * zornBilin44 (splitDerivation M p q x) x
    simp [zorn_bilin44_eq_coord, ZornVectorMatrix.norm, ZornVectorMatrix.add,
      ZornVec3.dot, Fin.sum_univ_three]
    ring
  rw [hsym] at hskew
  linarith

def evMap (x : ZornVectorMatrix ℝ) : Der →ₗ[ℝ] imZornSubmodule where
  toFun D := ⟨zornDerEval D x, zorn_der_eval_trace_zero D x⟩
  map_add' D E := by
    apply Subtype.ext
    change (vectorCanonicalLieEquiv.symm (D + E)) x =
      ZornVectorMatrix.add ((vectorCanonicalLieEquiv.symm D) x)
        ((vectorCanonicalLieEquiv.symm E) x)
    rw [map_add]
    rfl
  map_smul' r D := by
    apply Subtype.ext
    change (vectorCanonicalLieEquiv.symm (r • D)) x =
      ZornVectorMatrix.smul r ((vectorCanonicalLieEquiv.symm D) x)
    rw [map_smul]
    rfl

def evProjMap (x : imZornSubmodule) : Der →ₗ[ℝ] (imZornSubmodule ⧸ (ℝ ∙ x)) :=
  (Submodule.mkQ (ℝ ∙ x)).comp (evMap x.1)

def imZornBilinFunctional (x : imZornSubmodule) : imZornSubmodule →ₗ[ℝ] ℝ where
  toFun y := zornBilin44 y.1 x.1
  map_add' y₁ y₂ := by
    simp [zorn_bilin44_eq_coord, ZornVec3.dot, Fin.sum_univ_three]
    ring
  map_smul' r y := by
    simp [zorn_bilin44_eq_coord, ZornVec3.dot, Fin.sum_univ_three]
    ring

def imZornPerp (x : imZornSubmodule) : Submodule ℝ imZornSubmodule :=
  LinearMap.ker (imZornBilinFunctional x)

theorem ev_map_range_le_perp (x : imZornSubmodule) :
    LinearMap.range (evMap x.1) ≤ imZornPerp x := by
  rintro _ ⟨D, rfl⟩
  exact zorn_der_eval_bilin44_self D x.1

theorem im_zorn_bilin_functional_ne_zero (x : imZornSubmodule) (hx : x ≠ 0) :
    imZornBilinFunctional x ≠ 0 := by
  intro hf
  have hxtr : x.1.b = -x.1.a := by
    have h := x.2
    change ZornVectorMatrix.trace x.1 = 0 at h
    simp [ZornVectorMatrix.trace] at h
    linarith
  have ha : x.1.a = 0 := by
    let y0 : imZornSubmodule := ⟨⟨1, 0, 0, -1⟩, by simp [imZornSubmodule, ZornVectorMatrix.trace]⟩
    have h0 := congrArg (fun f : imZornSubmodule →ₗ[ℝ] ℝ => f y0) hf
    simp [imZornBilinFunctional, zorn_bilin44_eq_coord, y0, ZornVec3.dot, hxtr] at h0
    linarith
  have hv (i : Fin 3) : x.1.v i = 0 := by
    let yw : imZornSubmodule := ⟨⟨0, 0, Pi.single i 1, 0⟩, by
      simp [imZornSubmodule, ZornVectorMatrix.trace]⟩
    have hw := congrArg (fun f : imZornSubmodule →ₗ[ℝ] ℝ => f yw) hf
    simp [imZornBilinFunctional, zorn_bilin44_eq_coord, yw, ZornVec3.dot,
      Fin.sum_univ_three, Pi.single_apply] at hw
    fin_cases i <;> (simp at hw; dsimp; linarith)
  have hw (i : Fin 3) : x.1.w i = 0 := by
    let yv : imZornSubmodule := ⟨⟨0, Pi.single i 1, 0, 0⟩, by
      simp [imZornSubmodule, ZornVectorMatrix.trace]⟩
    have hvi := congrArg (fun f : imZornSubmodule →ₗ[ℝ] ℝ => f yv) hf
    simp [imZornBilinFunctional, zorn_bilin44_eq_coord, yv, ZornVec3.dot,
      Fin.sum_univ_three, Pi.single_apply] at hvi
    fin_cases i <;> (simp at hvi; dsimp; linarith)
  apply hx
  apply Subtype.ext
  ext i
  · exact ha
  · exact hv i
  · exact hw i
  · rw [hxtr, ha, neg_zero]; rfl

theorem finrank_im_zorn_perp (x : imZornSubmodule) (hx : x ≠ 0) :
    Module.finrank ℝ (imZornPerp x) = 6 := by
  have hne := im_zorn_bilin_functional_ne_zero x hx
  have hrk := LinearMap.finrank_range_add_finrank_ker (imZornBilinFunctional x)
  have hrange : LinearMap.range (imZornBilinFunctional x) = ⊤ := by
    obtain ⟨y, hy⟩ := DFunLike.ne_iff.mp hne
    rw [eq_top_iff]
    intro r _
    refine ⟨(r / imZornBilinFunctional x y) • y, ?_⟩
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hy]
  rw [hrange, finrank_top, Module.finrank_self, finrank_im_zorn_submodule] at hrk
  change 1 + Module.finrank ℝ (imZornPerp x) = 7 at hrk
  omega

theorem finrank_ev_map_range_le_six (x : imZornSubmodule) (hx : x ≠ 0) :
    Module.finrank ℝ (LinearMap.range (evMap x.1)) ≤ 6 := by
  have h := Submodule.finrank_mono (ev_map_range_le_perp x)
  rwa [finrank_im_zorn_perp x hx] at h

theorem nonnull_ev_proj_ker_eq (x : imZornSubmodule) (hnn : zornBilin44 x.1 x.1 ≠ 0) :
    LinearMap.ker (evProjMap x) = LinearMap.ker (evMap x.1) := by
  apply le_antisymm
  · intro D hD
    rw [LinearMap.mem_ker, evProjMap, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero] at hD
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hD
    have horth : zornBilin44 (evMap x.1 D).1 x.1 = 0 := zorn_der_eval_bilin44_self D x.1
    rw [← hc] at horth
    have hsm : zornBilin44 (c • x).1 x.1 = c * zornBilin44 x.1 x.1 := by
      simp [zorn_bilin44_eq_coord, ZornVec3.dot, Fin.sum_univ_three]
      ring
    rw [hsm] at horth
    have hc0 : c = 0 := (mul_eq_zero.mp horth).resolve_right hnn
    rw [hc0, zero_smul] at hc
    rw [LinearMap.mem_ker]
    exact hc.symm
  · intro D hD
    rw [LinearMap.mem_ker] at hD ⊢
    simp [evProjMap, hD]

theorem finrank_ev_proj_range_le_five (x : imZornSubmodule) (hx : x ≠ 0)
    (hnull : zornBilin44 x.1 x.1 = 0) :
    Module.finrank ℝ (LinearMap.range (evProjMap x)) ≤ 5 := by
  have hxperp : x ∈ imZornPerp x := hnull
  have hrange : LinearMap.range (evProjMap x) ≤ (imZornPerp x).map (Submodule.mkQ (ℝ ∙ x)) := by
    rintro _ ⟨D, rfl⟩
    exact ⟨evMap x.1 D, ev_map_range_le_perp x ⟨D, rfl⟩, rfl⟩
  let qmap : imZornPerp x →ₗ[ℝ] (imZornSubmodule ⧸ (ℝ ∙ x)) :=
    (Submodule.mkQ (ℝ ∙ x)).comp (imZornPerp x).subtype
  have hqrange : LinearMap.range qmap = (imZornPerp x).map (Submodule.mkQ (ℝ ∙ x)) := by
    ext z
    simp [qmap]
  have hqker : LinearMap.ker qmap = (ℝ ∙ x).comap (imZornPerp x).subtype := by
    ext y
    simp [qmap, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  have hker_dim : Module.finrank ℝ (LinearMap.ker qmap) = 1 := by
    rw [hqker]
    have hx_sub : (⟨x, hxperp⟩ : imZornPerp x) ≠ 0 := by
      intro h0
      exact hx (congrArg Subtype.val h0)
    have heq : (ℝ ∙ x).comap (imZornPerp x).subtype = ℝ ∙ (⟨x, hxperp⟩ : imZornPerp x) := by
      ext ⟨y, hy⟩
      simp [Submodule.mem_span_singleton]
    rw [heq, finrank_span_singleton hx_sub]
  have hrk := LinearMap.finrank_range_add_finrank_ker qmap
  rw [hqrange, hker_dim, finrank_im_zorn_perp x hx] at hrk
  have hdim_map : Module.finrank ℝ ((imZornPerp x).map (Submodule.mkQ (ℝ ∙ x))) = 5 := by omega
  exact (Submodule.finrank_mono hrange).trans (le_of_eq hdim_map)

def imE1 : imZornSubmodule := ⟨zornCdBasis 1, by
  simp [imZornSubmodule, zornCdBasis, cdToZorn, SplitOctonionCD.basis, ZornVectorMatrix.trace]⟩

def imE4 : imZornSubmodule := ⟨zornCdBasis 4, by
  simp [imZornSubmodule, zornCdBasis, cdToZorn, SplitOctonionCD.basis, ZornVectorMatrix.trace]⟩

def imNull0 : imZornSubmodule := ⟨zornCdBasis 1 + zornCdBasis 4, by
  simp [imZornSubmodule, zornCdBasis, cdToZorn, SplitOctonionCD.basis, ZornVectorMatrix.trace]⟩

theorem im_norm_regimes :
    zornBilin44 imE1.1 imE1.1 = 1 ∧ imE1 ≠ 0 ∧
    zornBilin44 imE4.1 imE4.1 = -1 ∧ imE4 ≠ 0 ∧
    zornBilin44 imNull0.1 imNull0.1 = 0 ∧ imNull0 ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [imE1, zornCdBasis, cdToZorn, SplitOctonionCD.basis, zorn_bilin44_eq_coord,
      ZornVec3.dot, Fin.sum_univ_three]; norm_num
  · intro h
    have hv := congrArg (fun x : imZornSubmodule => x.1.v 0) h
    simp [imE1, zornCdBasis, cdToZorn, SplitOctonionCD.basis] at hv
  · simp [imE4, zornCdBasis, cdToZorn, SplitOctonionCD.basis, zorn_bilin44_eq_coord,
      ZornVec3.dot, Fin.sum_univ_three]
  · intro h
    have ha := congrArg (fun x : imZornSubmodule => x.1.a) h
    dsimp [imE4, zornCdBasis, cdToZorn, SplitOctonionCD.basis] at ha
    norm_num at ha
  · simp [imNull0, zornCdBasis, cdToZorn, SplitOctonionCD.basis, zorn_bilin44_eq_coord,
      ZornVec3.dot, Fin.sum_univ_three]; norm_num
  · intro h
    have ha := congrArg (fun x : imZornSubmodule => x.1.a) h
    simp [imNull0, zornCdBasis, cdToZorn, SplitOctonionCD.basis] at ha

private theorem sl3_diag12_trace :
    Matrix.trace (!![1, 0, 0; 0, -1, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℝ) = 0 := by
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three]

private def sl3Diag12 : Sl3 :=
  ⟨!![1, 0, 0; 0, -1, 0; 0, 0, 0], sl3_diag12_trace⟩

def evTestDerE1 (j : Fin 6) : Der :=
  match j with
  | 0 => splitDer 0 ![1, 0, 0] 0
  | 1 => splitDer sl3Diag12 0 0
  | 2 => splitDer (sl3Elem 1 0 (by decide)) 0 0
  | 3 => splitDer (sl3Elem 2 0 (by decide)) 0 0
  | 4 => splitDer (sl3Elem 0 1 (by decide)) 0 0
  | 5 => splitDer (sl3Elem 0 2 (by decide)) 0 0

def evTestDerE4 (j : Fin 6) : Der :=
  match j with
  | 0 => splitDer 0 ![1, 0, 0] 0
  | 1 => splitDer 0 ![0, 1, 0] 0
  | 2 => splitDer 0 ![0, 0, 1] 0
  | 3 => splitDer 0 0 ![1, 0, 0]
  | 4 => splitDer 0 0 ![0, 1, 0]
  | 5 => splitDer 0 0 ![0, 0, 1]

private def projSixCoords (y : imZornSubmodule) : Fin 6 → ℝ :=
  ![y.1.a, y.1.v 0, y.1.v 1, y.1.v 2, y.1.w 1, y.1.w 2]

private def projSixCoordsE4 (y : imZornSubmodule) : Fin 6 → ℝ :=
  ![y.1.v 0, y.1.v 1, y.1.v 2, y.1.w 0, y.1.w 1, y.1.w 2]

def evMinor6E1 : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j => projSixCoords (evMap imE1.1 (evTestDerE1 j)) i

def evMinor6E4 : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j => projSixCoordsE4 (evMap imE4.1 (evTestDerE4 j)) i

def evMinor6Null : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j => projSixCoords (evMap imNull0.1 (evTestDerE1 j)) i

private theorem ev_minor6_e1_eq :
    evMinor6E1 = Matrix.diagonal ![1, -1, -1, -1, -1, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [evMinor6E1, projSixCoords, evMap, zornDerEval, imE1, zornCdBasis, cdToZorn,
      SplitOctonionCD.basis, evTestDerE1, splitDer, splitDerivation_apply, matrixAction,
      offDiagonalAction, sl3Diag12, sl3Elem, Matrix.mulVec, dotProduct, ZornVec3.dot,
      ZornVec3.cross, Fin.sum_univ_three]

private theorem ev_minor6_e4_eq :
    evMinor6E4 = Matrix.diagonal ![-2, -2, -2, 2, 2, 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [evMinor6E4, projSixCoordsE4, evMap, zornDerEval, imE4, zornCdBasis, cdToZorn,
      SplitOctonionCD.basis, evTestDerE4, splitDer, splitDerivation_apply, matrixAction,
      offDiagonalAction, ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three]
  all_goals norm_num

private theorem ev_minor6_null_eq :
    evMinor6Null =
      !![1,  0,  0,  0,  0,  0;
        -2, -1,  0,  0,  0,  0;
         0,  0, -1,  0,  0,  0;
         0,  0,  0, -1,  0,  0;
         0,  0,  0,  0, -1,  0;
         0,  0,  0,  0,  0, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [evMinor6Null, projSixCoords, evMap, zornDerEval, imNull0, zornCdBasis, cdToZorn,
      SplitOctonionCD.basis, evTestDerE1, splitDer, splitDerivation_apply, matrixAction,
      offDiagonalAction, sl3Diag12, sl3Elem, Matrix.mulVec, dotProduct, ZornVec3.dot,
      ZornVec3.cross, Fin.sum_univ_three]
  norm_num

theorem ev_minors6_det_ne_zero :
    evMinor6E1.det ≠ 0 ∧ evMinor6E4.det ≠ 0 ∧ evMinor6Null.det ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [ev_minor6_e1_eq, Matrix.det_diagonal]
    simp [Fin.prod_univ_succ]
  · rw [ev_minor6_e4_eq, Matrix.det_diagonal]
    simp [Fin.prod_univ_succ]
  · rw [ev_minor6_null_eq]
    rw [Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_six, Matrix.det_succ_row_zero, Fin.sum_univ_five,
      Fin.sum_univ_four, Fin.sum_univ_three]

private theorem linear_independent_of_ev_minor6 (x : imZornSubmodule) (D : Fin 6 → Der)
    (proj : imZornSubmodule →ₗ[ℝ] (Fin 6 → ℝ))
    (hdet : (Matrix.of fun i j => proj (evMap x.1 (D j)) i).det ≠ 0) :
    LinearIndependent ℝ (fun j => evMap x.1 (D j)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hmul : (Matrix.of fun i j => proj (evMap x.1 (D j)) i) *ᵥ c = 0 := by
    ext i
    have hi := congrArg (fun y : imZornSubmodule => proj y i) hc
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      map_zero, Pi.zero_apply] at hi
    simpa [Matrix.mulVec, dotProduct, mul_comm] using hi
  have hc0 : c = 0 := by
    by_contra hne
    exact hdet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨c, hne, hmul⟩)
  intro j
  exact congrFun hc0 j

theorem ev_rank_nullity_all_regimes :
    (Module.finrank ℝ (LinearMap.ker (evMap imE1.1)) = 8 ∧
      Module.finrank ℝ (LinearMap.range (evMap imE1.1)) = 6 ∧
      Module.finrank ℝ (LinearMap.ker (evProjMap imE1)) = 8 ∧
      Module.finrank ℝ (LinearMap.range (evProjMap imE1)) = 6) ∧
    (Module.finrank ℝ (LinearMap.ker (evMap imE4.1)) = 8 ∧
      Module.finrank ℝ (LinearMap.range (evMap imE4.1)) = 6 ∧
      Module.finrank ℝ (LinearMap.ker (evProjMap imE4)) = 8 ∧
      Module.finrank ℝ (LinearMap.range (evProjMap imE4)) = 6) ∧
    (Module.finrank ℝ (LinearMap.ker (evMap imNull0.1)) = 8 ∧
      Module.finrank ℝ (LinearMap.range (evMap imNull0.1)) = 6) := by
  let proj1 : imZornSubmodule →ₗ[ℝ] (Fin 6 → ℝ) :=
    { toFun := projSixCoords
      map_add' := fun u v => by funext i; fin_cases i <;> rfl
      map_smul' := fun r u => by funext i; fin_cases i <;> rfl }
  let proj4 : imZornSubmodule →ₗ[ℝ] (Fin 6 → ℝ) :=
    { toFun := projSixCoordsE4
      map_add' := fun u v => by funext i; fin_cases i <;> rfl
      map_smul' := fun r u => by funext i; fin_cases i <;> rfl }
  have hdim_e1 : Module.finrank ℝ (LinearMap.range (evMap imE1.1)) = 6 := by
    have hli : LinearIndependent ℝ (fun j => evMap imE1.1 (evTestDerE1 j)) :=
      linear_independent_of_ev_minor6 imE1 evTestDerE1 proj1 ev_minors6_det_ne_zero.1
    have hge : 6 ≤ Module.finrank ℝ (LinearMap.range (evMap imE1.1)) := by
      have hspan : Submodule.span ℝ (Set.range fun j => evMap imE1.1 (evTestDerE1 j)) ≤
          LinearMap.range (evMap imE1.1) := by
        rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; exact ⟨evTestDerE1 j, rfl⟩
      have hs := Submodule.finrank_mono hspan
      rw [finrank_span_eq_card hli, Fintype.card_fin] at hs
      exact hs
    exact le_antisymm (finrank_ev_map_range_le_six imE1 im_norm_regimes.2.1) hge
  have hdim_e4 : Module.finrank ℝ (LinearMap.range (evMap imE4.1)) = 6 := by
    have hli : LinearIndependent ℝ (fun j => evMap imE4.1 (evTestDerE4 j)) :=
      linear_independent_of_ev_minor6 imE4 evTestDerE4 proj4 ev_minors6_det_ne_zero.2.1
    have hge : 6 ≤ Module.finrank ℝ (LinearMap.range (evMap imE4.1)) := by
      have hspan : Submodule.span ℝ (Set.range fun j => evMap imE4.1 (evTestDerE4 j)) ≤
          LinearMap.range (evMap imE4.1) := by
        rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; exact ⟨evTestDerE4 j, rfl⟩
      have hs := Submodule.finrank_mono hspan
      rw [finrank_span_eq_card hli, Fintype.card_fin] at hs
      exact hs
    exact le_antisymm (finrank_ev_map_range_le_six imE4 im_norm_regimes.2.2.2.1) hge
  have hdim_null : Module.finrank ℝ (LinearMap.range (evMap imNull0.1)) = 6 := by
    have hli : LinearIndependent ℝ (fun j => evMap imNull0.1 (evTestDerE1 j)) :=
      linear_independent_of_ev_minor6 imNull0 evTestDerE1 proj1 ev_minors6_det_ne_zero.2.2
    have hge : 6 ≤ Module.finrank ℝ (LinearMap.range (evMap imNull0.1)) := by
      have hspan : Submodule.span ℝ (Set.range fun j => evMap imNull0.1 (evTestDerE1 j)) ≤
          LinearMap.range (evMap imNull0.1) := by
        rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; exact ⟨evTestDerE1 j, rfl⟩
      have hs := Submodule.finrank_mono hspan
      rw [finrank_span_eq_card hli, Fintype.card_fin] at hs
      exact hs
    exact le_antisymm (finrank_ev_map_range_le_six imNull0 im_norm_regimes.2.2.2.2.2) hge
  have hk1 : Module.finrank ℝ (LinearMap.ker (evMap imE1.1)) = 8 := by
    have hr := LinearMap.finrank_range_add_finrank_ker (evMap imE1.1)
    rw [hdim_e1, finrank_canonicalZornDerivations] at hr; omega
  have hk4 : Module.finrank ℝ (LinearMap.ker (evMap imE4.1)) = 8 := by
    have hr := LinearMap.finrank_range_add_finrank_ker (evMap imE4.1)
    rw [hdim_e4, finrank_canonicalZornDerivations] at hr; omega
  have hkn : Module.finrank ℝ (LinearMap.ker (evMap imNull0.1)) = 8 := by
    have hr := LinearMap.finrank_range_add_finrank_ker (evMap imNull0.1)
    rw [hdim_null, finrank_canonicalZornDerivations] at hr; omega
  have hpk1 : Module.finrank ℝ (LinearMap.ker (evProjMap imE1)) = 8 := by
    rw [nonnull_ev_proj_ker_eq imE1 (by rw [im_norm_regimes.1]; norm_num), hk1]
  have hpr1 : Module.finrank ℝ (LinearMap.range (evProjMap imE1)) = 6 := by
    have hr := LinearMap.finrank_range_add_finrank_ker (evProjMap imE1)
    rw [hpk1, finrank_canonicalZornDerivations] at hr; omega
  have hpk4 : Module.finrank ℝ (LinearMap.ker (evProjMap imE4)) = 8 := by
    rw [nonnull_ev_proj_ker_eq imE4 (by rw [im_norm_regimes.2.2.1]; norm_num), hk4]
  have hpr4 : Module.finrank ℝ (LinearMap.range (evProjMap imE4)) = 6 := by
    have hr := LinearMap.finrank_range_add_finrank_ker (evProjMap imE4)
    rw [hpk4, finrank_canonicalZornDerivations] at hr; omega
  exact ⟨⟨hk1, hdim_e1, hpk1, hpr1⟩, ⟨hk4, hdim_e4, hpk4, hpr4⟩, ⟨hkn, hdim_null⟩⟩

def nullScalingDer : Der := splitDer (-sl3Diag12) ![1, 0, 0] 0

theorem null_scaling_der_witness :
    evMap imNull0.1 nullScalingDer = imNull0 ∧
    nullScalingDer ∈ LinearMap.ker (evProjMap imNull0) ∧
    nullScalingDer ∉ LinearMap.ker (evMap imNull0.1) := by
  have hev : evMap imNull0.1 nullScalingDer = imNull0 := by
    apply Subtype.ext
    ext i
    · simp [evMap, zornDerEval, nullScalingDer, imNull0, zornCdBasis, cdToZorn,
        SplitOctonionCD.basis, splitDer, splitDerivation_apply, matrixAction,
        offDiagonalAction, sl3Diag12, ZornVec3.dot, Fin.sum_univ_three]
    · fin_cases i <;>
        simp [evMap, zornDerEval, nullScalingDer, imNull0, zornCdBasis, cdToZorn,
          SplitOctonionCD.basis, splitDer, splitDerivation_apply, matrixAction,
          offDiagonalAction, sl3Diag12, ZornVec3.cross]
    · fin_cases i <;>
        simp [evMap, zornDerEval, nullScalingDer, imNull0, zornCdBasis, cdToZorn,
          SplitOctonionCD.basis, splitDer, splitDerivation_apply, matrixAction,
          offDiagonalAction, sl3Diag12, ZornVec3.cross]
    · simp [evMap, zornDerEval, nullScalingDer, imNull0, zornCdBasis, cdToZorn,
        SplitOctonionCD.basis, splitDer, splitDerivation_apply, matrixAction,
        offDiagonalAction, sl3Diag12, ZornVec3.dot, Fin.sum_univ_three]
  refine ⟨hev, ?_, ?_⟩
  · rw [LinearMap.mem_ker, evProjMap, LinearMap.comp_apply, hev, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span rfl
  · rw [LinearMap.mem_ker, hev]
    exact im_norm_regimes.2.2.2.2.2

def evMinor5NullProj : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j =>
    let y := evMap imNull0.1 (evTestDerE1 (Fin.succ j))
    (![y.1.v 0 + y.1.a, y.1.v 1, y.1.v 2, y.1.w 1, y.1.w 2] : Fin 5 → ℝ) i

theorem ev_minor5_null_proj_det_ne_zero :
    evMinor5NullProj = -(1 : Matrix (Fin 5) (Fin 5) ℝ) ∧ evMinor5NullProj.det ≠ 0 := by
  have heq : evMinor5NullProj = Matrix.diagonal ![-1, -1, -1, -1, -1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [evMinor5NullProj, evMap, zornDerEval, imNull0, zornCdBasis, cdToZorn,
        SplitOctonionCD.basis, evTestDerE1, splitDer, splitDerivation_apply, matrixAction,
        offDiagonalAction, sl3Diag12, sl3Elem, Matrix.mulVec, dotProduct, ZornVec3.dot,
        ZornVec3.cross, Fin.sum_univ_three]
  have h1 : evMinor5NullProj = -(1 : Matrix (Fin 5) (Fin 5) ℝ) := by
    rw [heq]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  refine ⟨h1, ?_⟩
  rw [heq, Matrix.det_diagonal]
  simp [Fin.prod_univ_succ]

theorem ev_proj_null_rank_nullity :
    Module.finrank ℝ (LinearMap.ker (evProjMap imNull0)) = 9 ∧
    Module.finrank ℝ (LinearMap.range (evProjMap imNull0)) = 5 ∧
    LinearMap.ker (evMap imNull0.1) < LinearMap.ker (evProjMap imNull0) := by
  let proj5Raw : imZornSubmodule →ₗ[ℝ] (Fin 5 → ℝ) :=
    { toFun := fun y => ![y.1.v 0 + y.1.a, y.1.v 1, y.1.v 2, y.1.w 1, y.1.w 2]
      map_add' := fun u v => by funext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r u => by funext i; fin_cases i <;> simp <;> ring }
  have hker5 : (ℝ ∙ imNull0) ≤ LinearMap.ker proj5Raw := by
    rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, LinearMap.mem_ker]
    funext i
    fin_cases i <;>
      simp [proj5Raw, imNull0, zornCdBasis, cdToZorn, SplitOctonionCD.basis] <;>
      norm_num
  let proj5Q : (imZornSubmodule ⧸ (ℝ ∙ imNull0)) →ₗ[ℝ] (Fin 5 → ℝ) :=
    Submodule.liftQ (ℝ ∙ imNull0) proj5Raw hker5
  have hli : LinearIndependent ℝ (fun j : Fin 5 => evProjMap imNull0 (evTestDerE1 (Fin.succ j))) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hmul : evMinor5NullProj *ᵥ c = 0 := by
      ext i
      have hi := congrArg (fun z : imZornSubmodule ⧸ (ℝ ∙ imNull0) => proj5Q z i) hc
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        map_zero, Pi.zero_apply] at hi
      have hterm (j : Fin 5) :
          proj5Q (evProjMap imNull0 (evTestDerE1 (Fin.succ j))) i = evMinor5NullProj i j := by
        simp [proj5Q, evProjMap, Submodule.liftQ_apply, proj5Raw, evMinor5NullProj]
      simp_rw [hterm] at hi
      simpa [Matrix.mulVec, dotProduct, mul_comm] using hi
    have hc0 : c = 0 := by
      by_contra hne
      exact ev_minor5_null_proj_det_ne_zero.2
        (Matrix.exists_mulVec_eq_zero_iff.mp ⟨c, hne, hmul⟩)
    intro j; exact congrFun hc0 j
  have hge5 : 5 ≤ Module.finrank ℝ (LinearMap.range (evProjMap imNull0)) := by
    have hspan : Submodule.span ℝ
        (Set.range fun j : Fin 5 => evProjMap imNull0 (evTestDerE1 (Fin.succ j))) ≤
        LinearMap.range (evProjMap imNull0) := by
      rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; exact ⟨evTestDerE1 (Fin.succ j), rfl⟩
    have hs := Submodule.finrank_mono hspan
    rw [finrank_span_eq_card hli, Fintype.card_fin] at hs
    exact hs
  have him5 : Module.finrank ℝ (LinearMap.range (evProjMap imNull0)) = 5 :=
    le_antisymm (finrank_ev_proj_range_le_five imNull0
      im_norm_regimes.2.2.2.2.2 im_norm_regimes.2.2.2.2.1) hge5
  have hker9 : Module.finrank ℝ (LinearMap.ker (evProjMap imNull0)) = 9 := by
    have hr := LinearMap.finrank_range_add_finrank_ker (evProjMap imNull0)
    rw [him5, finrank_canonicalZornDerivations] at hr; omega
  have hle_ker : LinearMap.ker (evMap imNull0.1) ≤ LinearMap.ker (evProjMap imNull0) := by
    intro D hD
    rw [LinearMap.mem_ker] at hD ⊢
    simp [evProjMap, hD]
  have hlt : LinearMap.ker (evMap imNull0.1) < LinearMap.ker (evProjMap imNull0) :=
    lt_of_le_of_ne hle_ker (fun heq => by
      have hm := null_scaling_der_witness.2.1
      rw [← heq] at hm
      exact null_scaling_der_witness.2.2 hm)
  exact ⟨hker9, him5, hlt⟩

end OrbitEvaluationAndRankNullity

section RealSU21AndVectorStabilizers

attribute [local instance 100] LieRing.ofAssociativeRing

def eta21Complex : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal ![1, 1, -1]

def su21Subalgebra : LieSubalgebra ℝ (Matrix (Fin 3) (Fin 3) ℂ) where
  carrier := {X | Xᴴ * eta21Complex + eta21Complex * X = 0 ∧ Matrix.trace X = 0}
  zero_mem' := by simp
  add_mem' {A B} hA hB := by
    refine ⟨?_, ?_⟩
    · rw [Matrix.conjTranspose_add, _root_.add_mul, _root_.mul_add]
      calc
        Aᴴ * eta21Complex + Bᴴ * eta21Complex + (eta21Complex * A + eta21Complex * B)
            = (Aᴴ * eta21Complex + eta21Complex * A) +
              (Bᴴ * eta21Complex + eta21Complex * B) := by abel
        _ = 0 := by rw [hA.1, hB.1, _root_.add_zero]
    · rw [Matrix.trace_add, hA.2, hB.2, _root_.add_zero]
  smul_mem' r {A} hA := by
    refine ⟨?_, ?_⟩
    · have hsm : (r • A)ᴴ = r • Aᴴ := by
        ext i j
        simp [Complex.real_smul, mul_comm]
      rw [hsm]
      ext i j
      have hij := congrFun (congrFun hA.1 i) j
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply] at hij
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply,
        Complex.real_smul, Matrix.zero_apply]
      calc
        ∑ x, (↑r * Aᴴ i x) * eta21Complex x j +
            ∑ x, eta21Complex i x * (↑r * A x j)
            = ↑r * (∑ x, Aᴴ i x * eta21Complex x j +
                ∑ x, eta21Complex i x * A x j) := by
          simp only [Finset.mul_sum, _root_.mul_add]
          congr 1 <;> refine Finset.sum_congr rfl fun x _ => ?_ <;> ring
        _ = 0 := by rw [hij, MulZeroClass.mul_zero]
    · rw [Matrix.trace_smul, hA.2, _root_.smul_zero]
  lie_mem' {A B} hA hB := by
    refine ⟨?_, ?_⟩
    · rw [LieRing.of_associative_ring_bracket]
      have hA' : Aᴴ * eta21Complex = -(eta21Complex * A) := eq_neg_of_add_eq_zero_left hA.1
      have hB' : Bᴴ * eta21Complex = -(eta21Complex * B) := eq_neg_of_add_eq_zero_left hB.1
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        _root_.sub_mul, _root_.mul_sub]
      calc
        (Bᴴ * Aᴴ) * eta21Complex - (Aᴴ * Bᴴ) * eta21Complex +
            (eta21Complex * (A * B) - eta21Complex * (B * A))
            = Bᴴ * (Aᴴ * eta21Complex) - Aᴴ * (Bᴴ * eta21Complex) +
              (eta21Complex * A * B - eta21Complex * B * A) := by
          simp only [Matrix.mul_assoc]
        _ = Bᴴ * (-(eta21Complex * A)) - Aᴴ * (-(eta21Complex * B)) +
              (eta21Complex * A * B - eta21Complex * B * A) := by
          rw [hA', hB']
        _ = -(Bᴴ * eta21Complex) * A + (Aᴴ * eta21Complex) * B +
              (eta21Complex * A * B - eta21Complex * B * A) := by
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, sub_neg_eq_add]
        _ = 0 := by
          rw [hA', hB']
          simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
          abel
    · rw [LieRing.of_associative_ring_bracket, Matrix.trace_sub, Matrix.trace_mul_comm,
        _root_.sub_self]

def su21GenMat (a : Fin 8) : Matrix (Fin 3) (Fin 3) ℂ :=
  match a with
  | 0 => !![0, Complex.I / 2, 0; Complex.I / 2, 0, 0; 0, 0, 0]
  | 1 => !![0, 1 / 2, 0; -1 / 2, 0, 0; 0, 0, 0]
  | 2 => !![Complex.I / 2, 0, 0; 0, -Complex.I / 2, 0; 0, 0, 0]
  | 3 => !![Complex.I / 2, 0, 0; 0, Complex.I / 2, 0; 0, 0, -Complex.I]
  | 4 => !![0, 0, 1; 0, 0, 0; 1, 0, 0]
  | 5 => !![0, 0, Complex.I; 0, 0, 0; -Complex.I, 0, 0]
  | 6 => !![0, 0, 0; 0, 0, 1; 0, 1, 0]
  | 7 => !![0, 0, 0; 0, 0, Complex.I; 0, -Complex.I, 0]

theorem su21_gen_mem (a : Fin 8) : su21GenMat a ∈ su21Subalgebra := by
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases a <;> fin_cases i <;> fin_cases j <;>
      apply Complex.ext <;>
      simp [su21GenMat, eta21Complex, Matrix.conjTranspose_apply, Matrix.mul_apply,
        Fin.sum_univ_three, map_ofNat] <;>
      try norm_num
  · fin_cases a <;>
      (simp [su21GenMat, Matrix.trace, Matrix.diag, Fin.sum_univ_three]; try norm_num; try ring)

def su21Gen (a : Fin 8) : su21Subalgebra := ⟨su21GenMat a, su21_gen_mem a⟩

theorem su21_gen_linear_independent : LinearIndependent ℝ su21Gen := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hm := congrArg Subtype.val hc
  have e00i := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => (M 0 0).im) hm
  have e11i := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => (M 1 1).im) hm
  have e01r := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => (M 0 1).re) hm
  have e01i := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => (M 0 1).im) hm
  have e02r := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => (M 0 2).re) hm
  have e02i := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => (M 0 2).im) hm
  have e12r := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => (M 1 2).re) hm
  have e12i := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => (M 1 2).im) hm
  simp only [su21Gen, su21GenMat, Fin.sum_univ_eight] at e00i e11i e01r e01i e02r e02i e12r e12i
  norm_num at e00i e11i e01r e01i e02r e02i e12r e12i
  intro a
  fin_cases a <;> (dsimp; linarith)

theorem su21_gen_span_eq_top : Submodule.span ℝ (Set.range su21Gen) = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨X, hX⟩ _
  rcases hX with ⟨hskew, htr⟩
  have h00r : (X 0 0).re = 0 := by
    have h := congrArg Complex.re (congrFun (congrFun hskew 0) 0)
    simp [eta21Complex, Matrix.conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_three] at h
    linarith
  have h11r : (X 1 1).re = 0 := by
    have h := congrArg Complex.re (congrFun (congrFun hskew 1) 1)
    simp [eta21Complex, Matrix.conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_three] at h
    linarith
  have h22r : (X 2 2).re = 0 := by
    have h := congrArg Complex.re (congrFun (congrFun hskew 2) 2)
    simp [eta21Complex, Matrix.conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_three] at h
    linarith
  have h22i : (X 2 2).im = -(X 0 0).im - (X 1 1).im := by
    have h := congrArg Complex.im htr
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three] at h
    linarith
  have h10r : (X 1 0).re = -(X 0 1).re := by
    have h := congrArg Complex.re (congrFun (congrFun hskew 0) 1)
    simp [eta21Complex, Matrix.conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_three] at h
    linarith
  have h10i : (X 1 0).im = (X 0 1).im := by
    have h := congrArg Complex.im (congrFun (congrFun hskew 0) 1)
    simp [eta21Complex, Matrix.conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_three] at h
    linarith
  have h20r : (X 2 0).re = (X 0 2).re := by
    have h := congrArg Complex.re (congrFun (congrFun hskew 0) 2)
    simp [eta21Complex, Matrix.conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_three] at h
    linarith
  have h20i : (X 2 0).im = -(X 0 2).im := by
    have h := congrArg Complex.im (congrFun (congrFun hskew 0) 2)
    simp [eta21Complex, Matrix.conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_three] at h
    linarith
  have h21r : (X 2 1).re = (X 1 2).re := by
    have h := congrArg Complex.re (congrFun (congrFun hskew 1) 2)
    simp [eta21Complex, Matrix.conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_three] at h
    linarith
  have h21i : (X 2 1).im = -(X 1 2).im := by
    have h := congrArg Complex.im (congrFun (congrFun hskew 1) 2)
    simp [eta21Complex, Matrix.conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_three] at h
    linarith
  let c : Fin 8 → ℝ :=
    ![2 * (X 0 1).im, 2 * (X 0 1).re, (X 0 0).im - (X 1 1).im,
      (X 0 0).im + (X 1 1).im, (X 0 2).re, (X 0 2).im, (X 1 2).re, (X 1 2).im]
  have hdecomp : (⟨X, ⟨hskew, htr⟩⟩ : su21Subalgebra) = ∑ a : Fin 8, c a • su21Gen a := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      apply Complex.ext <;>
      simp [c, su21Gen, su21GenMat, Fin.sum_univ_eight, h00r, h11r, h22r, h22i,
        h10r, h10i, h20r, h20i, h21r, h21i] <;>
      ring
  rw [hdecomp]
  exact Submodule.sum_mem _ fun a _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

theorem finrank_su21_subalgebra : Module.finrank ℝ su21Subalgebra = 8 := by
  have hcard : Fintype.card (Fin 8) = 8 := by decide
  rw [← hcard]
  exact Module.finrank_eq_card_basis
    (Module.Basis.mk su21_gen_linear_independent (le_of_eq su21_gen_span_eq_top.symm))

def su21StructConstPos2 (a b c : Fin 8) : ℤ :=
  match a, b, c with
  | 0, 1, 2 => -2
  | 0, 2, 1 => 2
  | 0, 4, 7 => 1
  | 0, 5, 6 => -1
  | 0, 6, 5 => 1
  | 0, 7, 4 => -1
  | 1, 2, 0 => -2
  | 1, 4, 6 => -1
  | 1, 5, 7 => -1
  | 1, 6, 4 => 1
  | 1, 7, 5 => 1
  | 2, 4, 5 => 1
  | 2, 5, 4 => -1
  | 2, 6, 7 => -1
  | 2, 7, 6 => 1
  | 3, 4, 5 => 3
  | 3, 5, 4 => -3
  | 3, 6, 7 => 3
  | 3, 7, 6 => -3
  | 4, 5, 2 => -4
  | 4, 5, 3 => -4
  | 4, 6, 1 => 4
  | 4, 7, 0 => -4
  | 5, 6, 0 => 4
  | 5, 7, 1 => 4
  | 6, 7, 2 => 4
  | 6, 7, 3 => -4
  | _, _, _ => 0

def su21StructConstPos (a b c : Fin 8) : ℚ :=
  (su21StructConstPos2 a b c : ℚ) / 2

def su21StructConst (a b c : Fin 8) : ℚ :=
  if a < b then su21StructConstPos a b c
  else if b < a then -su21StructConstPos b a c
  else 0

theorem su21_struct_const_half_int (a b c : Fin 8) :
    ∃ z : ℤ, su21StructConst a b c = (z : ℚ) / 2 := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact ⟨su21StructConstPos2 a b c, by simp [su21StructConst, su21StructConstPos, hab]⟩
  · exact ⟨0, by simp [su21StructConst]⟩
  · refine ⟨-su21StructConstPos2 b a c, ?_⟩
    simp [su21StructConst, not_lt_of_gt hba, hba, su21StructConstPos]
    ring

private def su21GenRe2 (a : Fin 8) : Matrix (Fin 3) (Fin 3) ℤ :=
  match a with
  | 1 => !![0, 1, 0; -1, 0, 0; 0, 0, 0]
  | 4 => !![0, 0, 2; 0, 0, 0; 2, 0, 0]
  | 6 => !![0, 0, 0; 0, 0, 2; 0, 2, 0]
  | _ => 0

private def su21GenIm2 (a : Fin 8) : Matrix (Fin 3) (Fin 3) ℤ :=
  match a with
  | 0 => !![0, 1, 0; 1, 0, 0; 0, 0, 0]
  | 2 => !![1, 0, 0; 0, -1, 0; 0, 0, 0]
  | 3 => !![1, 0, 0; 0, 1, 0; 0, 0, -2]
  | 5 => !![0, 0, 2; 0, 0, 0; -2, 0, 0]
  | 7 => !![0, 0, 0; 0, 0, 2; 0, -2, 0]
  | _ => 0

private theorem su21_gen_mat_decomp (a : Fin 8) (i j : Fin 3) :
    2 * su21GenMat a i j = (su21GenRe2 a i j : ℂ) + (su21GenIm2 a i j : ℂ) * Complex.I := by
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    (simp [su21GenMat, su21GenRe2, su21GenIm2]; try norm_num)

private theorem su21_bracket_re_decide (a b : Fin 8) (hab : a < b) :
    (su21GenRe2 a * su21GenRe2 b - su21GenIm2 a * su21GenIm2 b) -
      (su21GenRe2 b * su21GenRe2 a - su21GenIm2 b * su21GenIm2 a) =
    ∑ c : Fin 8, su21StructConstPos2 a b c • su21GenRe2 c := by
  revert a b hab; decide

private theorem su21_bracket_im_decide (a b : Fin 8) (hab : a < b) :
    (su21GenRe2 a * su21GenIm2 b + su21GenIm2 a * su21GenRe2 b) -
      (su21GenRe2 b * su21GenIm2 a + su21GenIm2 b * su21GenRe2 a) =
    ∑ c : Fin 8, su21StructConstPos2 a b c • su21GenIm2 c := by
  revert a b hab; decide

private theorem su21_bracket_lt (a b : Fin 8) (hab : a < b) :
    ⁅su21Gen a, su21Gen b⁆ = ∑ c : Fin 8, (su21StructConstPos a b c : ℝ) • su21Gen c := by
  apply Subtype.ext
  change su21GenMat a * su21GenMat b - su21GenMat b * su21GenMat a =
    ∑ c : Fin 8, (su21StructConstPos a b c : ℝ) • su21GenMat c
  have hre := su21_bracket_re_decide a b hab
  have him := su21_bracket_im_decide a b hab
  ext i j
  have hre_ij := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℤ => (M i j : ℝ)) hre
  have him_ij := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℤ => (M i j : ℝ)) him
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Int.cast_sub, Int.cast_add, Int.cast_sum,
    Int.cast_mul, Fin.sum_univ_three, Fin.sum_univ_eight] at hre_ij him_ij
  apply mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0)
  have h4lhs : (4 : ℂ) * (su21GenMat a * su21GenMat b - su21GenMat b * su21GenMat a) i j =
      ∑ x : Fin 3, (2 * su21GenMat a i x) * (2 * su21GenMat b x j) -
      ∑ x : Fin 3, (2 * su21GenMat b i x) * (2 * su21GenMat a x j) := by
    rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, _root_.mul_sub,
      Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> (refine Finset.sum_congr rfl fun x _ => ?_; ring)
  have h4rhs : (4 : ℂ) * (∑ c : Fin 8, (su21StructConstPos a b c : ℝ) • su21GenMat c) i j =
      ∑ c : Fin 8, (su21StructConstPos2 a b c : ℂ) * (2 * su21GenMat c i j) := by
    simp only [Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul, su21StructConstPos,
      Rat.cast_div, Rat.cast_intCast, Rat.cast_ofNat, Complex.ofReal_div,
      Complex.ofReal_intCast, Complex.ofReal_ofNat, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring
  rw [h4lhs, h4rhs]
  simp only [su21_gen_mat_decomp]
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.re_sum, Complex.mul_re, Complex.add_re, Complex.add_im,
      Complex.mul_im, Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im,
      Fin.sum_univ_three, Fin.sum_univ_eight]
    linarith
  · simp only [Complex.sub_im, Complex.im_sum, Complex.mul_im, Complex.add_im, Complex.add_re,
      Complex.mul_re, Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im,
      Fin.sum_univ_three, Fin.sum_univ_eight]
    linarith

theorem su21_bracket_closure (a b : Fin 8) :
    ⁅su21Gen a, su21Gen b⁆ = ∑ c : Fin 8, (su21StructConst a b c : ℝ) • su21Gen c := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · simp [su21StructConst, hab, su21_bracket_lt a b hab]
  · simp [su21StructConst]
  · have hne : ¬a < b := not_lt_of_gt hba
    simp only [su21StructConst, hne, hba, ↓reduceIte, ↓reduceIte, Rat.cast_neg, neg_smul,
      Finset.sum_neg_distrib]
    rw [← lie_skew, su21_bracket_lt b a hba]

def stabDer (x : ZornVectorMatrix ℝ) : LieSubalgebra ℝ Der where
  carrier := {D | zornDerEval D x = 0}
  zero_mem' := by simp only [Set.mem_setOf_eq, zornDerEval, map_zero]; rfl
  add_mem' {D E} hD hE := by
    change zornDerEval (D + E) x = 0
    simp only [zornDerEval, map_add] at hD hE ⊢
    change ZornVectorMatrix.add ((vectorCanonicalLieEquiv.symm D) x)
      ((vectorCanonicalLieEquiv.symm E) x) = 0
    rw [hD, hE]; ext r <;> simp [ZornVectorMatrix.add]
  smul_mem' r {D} hD := by
    change zornDerEval (r • D) x = 0
    simp only [zornDerEval, map_smul] at hD ⊢
    change ZornVectorMatrix.smul r ((vectorCanonicalLieEquiv.symm D) x) = 0
    rw [hD]; ext r <;> simp [ZornVectorMatrix.smul]
  lie_mem' {D E} hD hE := by
    change zornDerEval ⁅D, E⁆ x = 0
    simp only [zornDerEval, LieEquiv.map_lie] at hD hE ⊢
    change ZornVectorMatrix.sub ((vectorCanonicalLieEquiv.symm D) ((vectorCanonicalLieEquiv.symm E) x))
      ((vectorCanonicalLieEquiv.symm E) ((vectorCanonicalLieEquiv.symm D) x)) = 0
    rw [hD, hE]
    simp

private theorem stab_e1_coords_iff (M : Sl3) (p q : ZornVec3 ℝ) :
    splitDer M p q ∈ stabDer imE1.1 ↔
      M.1 0 0 = 0 ∧ q 0 = -p 0 ∧ q 1 = -M.1 2 0 ∧ q 2 = M.1 1 0 ∧
      p 1 = -M.1 0 2 ∧ p 2 = M.1 0 1 := by
  change zornDerEval (splitDer M p q) imE1.1 = 0 ↔ _
  have hev : zornDerEval (splitDer M p q) imE1.1 = splitDerivation M p q imE1.1 := by
    simp [zornDerEval, splitDer]
  rw [hev]
  constructor
  · intro h
    have ha := congrArg ZornVectorMatrix.a h
    have hv0 := congrArg (fun z : ZornVectorMatrix ℝ => z.v 0) h
    have hv1 := congrArg (fun z : ZornVectorMatrix ℝ => z.v 1) h
    have hv2 := congrArg (fun z : ZornVectorMatrix ℝ => z.v 2) h
    have hw1 := congrArg (fun z : ZornVectorMatrix ℝ => z.w 1) h
    have hw2 := congrArg (fun z : ZornVectorMatrix ℝ => z.w 2) h
    simp [imE1, zornCdBasis, cdToZorn, SplitOctonionCD.basis, splitDerivation_apply,
      matrixAction, offDiagonalAction, Matrix.mulVec, dotProduct, ZornVec3.dot,
      ZornVec3.cross, Fin.sum_univ_three] at ha hv0 hv1 hv2 hw1 hw2
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h00, hq0, hq1, hq2, hp1, hp2⟩
    ext i
    · simp [imE1, zornCdBasis, cdToZorn, SplitOctonionCD.basis, splitDerivation_apply,
        matrixAction, offDiagonalAction, ZornVec3.dot, Fin.sum_univ_three, hq0]
    · fin_cases i <;>
        simp [imE1, zornCdBasis, cdToZorn, SplitOctonionCD.basis, splitDerivation_apply,
          matrixAction, offDiagonalAction, Matrix.mulVec, dotProduct, ZornVec3.cross,
          Fin.sum_univ_three, h00, hq1, hq2]
    · fin_cases i <;>
        simp [imE1, zornCdBasis, cdToZorn, SplitOctonionCD.basis, splitDerivation_apply,
          matrixAction, offDiagonalAction, Matrix.mulVec, dotProduct, ZornVec3.cross,
          Fin.sum_univ_three, h00, hp1, hp2]
    · simp [imE1, zornCdBasis, cdToZorn, SplitOctonionCD.basis, splitDerivation_apply,
        matrixAction, offDiagonalAction, ZornVec3.dot, Fin.sum_univ_three, hq0]

private def stabE1ToMat3C (D : Der) : Matrix (Fin 3) (Fin 3) ℂ :=
  let pr := canonicalParameterLinearEquiv.symm D
  let M := (paramToSl3 pr).1
  let p0 := paramToP pr 0
  !![Complex.I * (-2 * p0), ⟨-M 0 2 + M 2 0, M 0 1 - M 1 0⟩, ⟨-M 0 2 - M 2 0, -(M 0 1 + M 1 0)⟩;
     ⟨M 0 2 - M 2 0, M 0 1 - M 1 0⟩, Complex.I * ((M 1 2 - M 2 1) / 2 + p0), ⟨-M 1 1, (M 1 2 + M 2 1) / 2⟩;
     ⟨-M 0 2 - M 2 0, M 0 1 + M 1 0⟩, ⟨-M 1 1, -(M 1 2 + M 2 1) / 2⟩, Complex.I * ((-M 1 2 + M 2 1) / 2 + p0)]

private theorem stab_e1_to_mat3c_mem (D : Der) : stabE1ToMat3C D ∈ su21Subalgebra := by
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [stabE1ToMat3C, eta21Complex, Matrix.conjTranspose_apply, Matrix.mul_apply,
        Fin.sum_univ_three, map_ofNat] <;>
      ring
  · simp [stabE1ToMat3C, Matrix.trace, Matrix.diag, Fin.sum_univ_three]
    apply Complex.ext <;> simp <;> ring

private def su21ToSl3 (X : Matrix (Fin 3) (Fin 3) ℂ) : Sl3 :=
  let m01 := ((X 0 1).im - (X 0 2).im) / 2
  let m10 := -((X 0 1).im + (X 0 2).im) / 2
  let m02 := -((X 0 1).re + (X 0 2).re) / 2
  let m20 := ((X 0 1).re - (X 0 2).re) / 2
  let m11 := -(X 1 2).re
  let m12 := ((X 1 1).im - (X 2 2).im) / 2 + (X 1 2).im
  let m21 := -((X 1 1).im - (X 2 2).im) / 2 + (X 1 2).im
  ⟨!![0, m01, m02; m10, m11, m12; m20, m21, -m11], by
    change Matrix.trace !![0, m01, m02; m10, m11, m12; m20, m21, -m11] = 0
    unfold Matrix.trace Matrix.diag
    simp [Fin.sum_univ_three]⟩

private def su21ToDer (X : Matrix (Fin 3) (Fin 3) ℂ) : Der :=
  let M := su21ToSl3 X
  let p0 := -(X 0 0).im / 2
  splitDer M ![p0, -M.1 0 2, M.1 0 1] ![-p0, -M.1 2 0, M.1 1 0]

private theorem su21_to_der_mem (X : Matrix (Fin 3) (Fin 3) ℂ) : su21ToDer X ∈ stabDer imE1.1 := by
  unfold su21ToDer
  rw [stab_e1_coords_iff]
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem param_to_sl3_add (x y : Fin 14 → ℝ) :
    (paramToSl3 (x + y)).1 = (paramToSl3 x).1 + (paramToSl3 y).1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [paramToSl3] <;> ring

private theorem param_to_sl3_smul (r : ℝ) (x : Fin 14 → ℝ) :
    (paramToSl3 (r • x)).1 = r • (paramToSl3 x).1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [paramToSl3] <;> ring

private theorem param_to_p_add (x y : Fin 14 → ℝ) :
    paramToP (x + y) = paramToP x + paramToP y := by
  ext i; fin_cases i <;> simp [paramToP] <;> ring

private theorem param_to_p_smul (r : ℝ) (x : Fin 14 → ℝ) :
    paramToP (r • x) = r • paramToP x := by
  ext i; fin_cases i <;> simp [paramToP]

private theorem param_to_q_add (x y : Fin 14 → ℝ) :
    paramToQ (x + y) = paramToQ x + paramToQ y := by
  ext i; fin_cases i <;> simp [paramToQ] <;> ring

private theorem param_to_q_smul (r : ℝ) (x : Fin 14 → ℝ) :
    paramToQ (r • x) = r • paramToQ x := by
  ext i; fin_cases i <;> simp [paramToQ]

private theorem stab_e1_lie_row0 (M N : Sl3) (p q r s : ZornVec3 ℝ)
    (hM00 : M.1 0 0 = 0) (hM22 : M.1 2 2 = -M.1 1 1)
    (hN00 : N.1 0 0 = 0) (hN22 : N.1 2 2 = -N.1 1 1)
    (hq0 : q 0 = -p 0) (hq1 : q 1 = -M.1 2 0) (hq2 : q 2 = M.1 1 0)
    (hp1 : p 1 = -M.1 0 2) (hp2 : p 2 = M.1 0 1)
    (hs0 : s 0 = -r 0) (hs1 : s 1 = -N.1 2 0) (hs2 : s 2 = N.1 1 0)
    (hr1 : r 1 = -N.1 0 2) (hr2 : r 2 = N.1 0 1) :
    ∀ j : Fin 3,
      stabE1ToMat3C (splitDer (splitBracketMatrix M N p q r s)
        (M.1 *ᵥ r - N.1 *ᵥ p - 2 • ZornVec3.cross q s)
        (-M.1ᵀ *ᵥ s + N.1ᵀ *ᵥ q + 2 • ZornVec3.cross p r)) 0 j =
      (stabE1ToMat3C (splitDer M p q) * stabE1ToMat3C (splitDer N r s) -
        stabE1ToMat3C (splitDer N r s) * stabE1ToMat3C (splitDer M p q)) 0 j := by
  intro j
  dsimp only [stabE1ToMat3C]
  simp only [split_der_eq_canonical_param, LinearEquiv.symm_apply_apply,
    param_to_split_to_param]
  fin_cases j <;> dsimp <;> apply Complex.ext <;>
    (simp only [Matrix.sub_apply,
      Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail,
      ite_true, ite_false, Fin.isValue,
      Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_neg, Complex.ofReal_sub,
      Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat,
      splitBracketMatrix, mixedMatrix, Matrix.mulVec, dotProduct, ZornVec3.dot,
      ZornVec3.cross, Fin.sum_univ_three, Pi.sub_apply, Pi.add_apply, Pi.neg_apply,
      Pi.smul_apply, smul_eq_mul, hM00, hM22, hN00, hN22, hq0, hq1, hq2, hp1, hp2,
      hs0, hs1, hs2, hr1, hr2];
     norm_num;
     ring)

private theorem stab_e1_lie_row1 (M N : Sl3) (p q r s : ZornVec3 ℝ)
    (hM00 : M.1 0 0 = 0) (hM22 : M.1 2 2 = -M.1 1 1)
    (hN00 : N.1 0 0 = 0) (hN22 : N.1 2 2 = -N.1 1 1)
    (hq0 : q 0 = -p 0) (hq1 : q 1 = -M.1 2 0) (hq2 : q 2 = M.1 1 0)
    (hp1 : p 1 = -M.1 0 2) (hp2 : p 2 = M.1 0 1)
    (hs0 : s 0 = -r 0) (hs1 : s 1 = -N.1 2 0) (hs2 : s 2 = N.1 1 0)
    (hr1 : r 1 = -N.1 0 2) (hr2 : r 2 = N.1 0 1) :
    ∀ j : Fin 3,
      stabE1ToMat3C (splitDer (splitBracketMatrix M N p q r s)
        (M.1 *ᵥ r - N.1 *ᵥ p - 2 • ZornVec3.cross q s)
        (-M.1ᵀ *ᵥ s + N.1ᵀ *ᵥ q + 2 • ZornVec3.cross p r)) 1 j =
      (stabE1ToMat3C (splitDer M p q) * stabE1ToMat3C (splitDer N r s) -
        stabE1ToMat3C (splitDer N r s) * stabE1ToMat3C (splitDer M p q)) 1 j := by
  intro j
  dsimp only [stabE1ToMat3C]
  simp only [split_der_eq_canonical_param, LinearEquiv.symm_apply_apply,
    param_to_split_to_param]
  fin_cases j <;> dsimp <;> apply Complex.ext <;>
    (simp only [Matrix.sub_apply,
      Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail,
      ite_true, ite_false, Fin.isValue,
      Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_neg, Complex.ofReal_sub,
      Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat,
      splitBracketMatrix, mixedMatrix, Matrix.mulVec, dotProduct, ZornVec3.dot,
      ZornVec3.cross, Fin.sum_univ_three, Pi.sub_apply, Pi.add_apply, Pi.neg_apply,
      Pi.smul_apply, smul_eq_mul, hM00, hM22, hN00, hN22, hq0, hq1, hq2, hp1, hp2,
      hs0, hs1, hs2, hr1, hr2];
     norm_num;
     ring)

private theorem stab_e1_lie_row2 (M N : Sl3) (p q r s : ZornVec3 ℝ)
    (hM00 : M.1 0 0 = 0) (hM22 : M.1 2 2 = -M.1 1 1)
    (hN00 : N.1 0 0 = 0) (hN22 : N.1 2 2 = -N.1 1 1)
    (hq0 : q 0 = -p 0) (hq1 : q 1 = -M.1 2 0) (hq2 : q 2 = M.1 1 0)
    (hp1 : p 1 = -M.1 0 2) (hp2 : p 2 = M.1 0 1)
    (hs0 : s 0 = -r 0) (hs1 : s 1 = -N.1 2 0) (hs2 : s 2 = N.1 1 0)
    (hr1 : r 1 = -N.1 0 2) (hr2 : r 2 = N.1 0 1) :
    ∀ j : Fin 3,
      stabE1ToMat3C (splitDer (splitBracketMatrix M N p q r s)
        (M.1 *ᵥ r - N.1 *ᵥ p - 2 • ZornVec3.cross q s)
        (-M.1ᵀ *ᵥ s + N.1ᵀ *ᵥ q + 2 • ZornVec3.cross p r)) 2 j =
      (stabE1ToMat3C (splitDer M p q) * stabE1ToMat3C (splitDer N r s) -
        stabE1ToMat3C (splitDer N r s) * stabE1ToMat3C (splitDer M p q)) 2 j := by
  intro j
  dsimp only [stabE1ToMat3C]
  simp only [split_der_eq_canonical_param, LinearEquiv.symm_apply_apply,
    param_to_split_to_param]
  fin_cases j <;> dsimp <;> apply Complex.ext <;>
    (simp only [Matrix.sub_apply,
      Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail,
      ite_true, ite_false, Fin.isValue,
      Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_neg, Complex.ofReal_sub,
      Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat,
      splitBracketMatrix, mixedMatrix, Matrix.mulVec, dotProduct, ZornVec3.dot,
      ZornVec3.cross, Fin.sum_univ_three, Pi.sub_apply, Pi.add_apply, Pi.neg_apply,
      Pi.smul_apply, smul_eq_mul, hM00, hM22, hN00, hN22, hq0, hq1, hq2, hp1, hp2,
      hs0, hs1, hs2, hr1, hr2];
     norm_num;
     ring)

private theorem stab_e1_left_inv_sl3 (D : Der) (M : Sl3) (p : ZornVec3 ℝ)
    (h00 : M.1 0 0 = 0) (h22 : M.1 2 2 = -M.1 1 1)
    (hM' : paramToSl3 (canonicalParameterLinearEquiv.symm D) = M)
    (hp' : paramToP (canonicalParameterLinearEquiv.symm D) = p) :
    su21ToSl3 (stabE1ToMat3C D) = M := by
  have hmat : stabE1ToMat3C D =
      !![Complex.I * (-2 * p 0), ⟨-M.1 0 2 + M.1 2 0, M.1 0 1 - M.1 1 0⟩,
          ⟨-M.1 0 2 - M.1 2 0, -(M.1 0 1 + M.1 1 0)⟩;
         ⟨M.1 0 2 - M.1 2 0, M.1 0 1 - M.1 1 0⟩,
          Complex.I * ((M.1 1 2 - M.1 2 1) / 2 + p 0),
          ⟨-M.1 1 1, (M.1 1 2 + M.1 2 1) / 2⟩;
         ⟨-M.1 0 2 - M.1 2 0, M.1 0 1 + M.1 1 0⟩,
          ⟨-M.1 1 1, -(M.1 1 2 + M.1 2 1) / 2⟩,
          Complex.I * ((-M.1 1 2 + M.1 2 1) / 2 + p 0)] := by
    dsimp only [stabE1ToMat3C]
    rw [hM', hp']
  apply Subtype.ext
  rw [hmat]
  ext i j; fin_cases i <;> fin_cases j <;> dsimp <;>
    simp [su21ToSl3, h00, h22] <;> ring

private theorem stab_e1_left_inv (D : stabDer imE1.1) :
    su21ToDer (stabE1ToMat3C D.1) = D.1 := by
  obtain ⟨M, p, q, hD⟩ := split_der_surjective D.1
  have hmem : splitDer M p q ∈ stabDer imE1.1 := hD ▸ D.2
  obtain ⟨h00, hq0, hq1, hq2, hp1, hp2⟩ := (stab_e1_coords_iff M p q).mp hmem
  have h22 : M.1 2 2 = -M.1 1 1 := by
    have htr := M.2
    change Matrix.trace M.1 = 0 at htr
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three, h00] at htr
    linarith
  have hpr : canonicalParameterLinearEquiv.symm D.1 = splitToParam M p q := by
    rw [hD, split_der_eq_canonical_param, LinearEquiv.symm_apply_apply]
  have hM' : paramToSl3 (canonicalParameterLinearEquiv.symm D.1) = M := by
    rw [hpr]; exact (param_to_split_to_param M p q).1
  have hp' : paramToP (canonicalParameterLinearEquiv.symm D.1) = p := by
    rw [hpr]; exact (param_to_split_to_param M p q).2.1
  have hM_eq := stab_e1_left_inv_sl3 D.1 M p h00 h22 hM' hp'
  conv_rhs => rw [hD]
  dsimp only [su21ToDer]
  rw [hM_eq]
  congr 1
  · ext i; fin_cases i <;> simp [stabE1ToMat3C, hp', hp1, hp2]
  · ext i; fin_cases i <;> simp [stabE1ToMat3C, hp', hq0, hq1, hq2]

private theorem stab_e1_right_inv (X : su21Subalgebra) :
    stabE1ToMat3C (su21ToDer X.1) = X.1 := by
  rcases X.2 with ⟨hskew, htr⟩
  have h00r : (X.1 0 0).re = 0 := by
    have h := congrArg Complex.re (congrFun (congrFun hskew 0) 0)
    simp [eta21Complex, Matrix.conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_three] at h
    linarith
  have h11r : (X.1 1 1).re = 0 := by
    have h := congrArg Complex.re (congrFun (congrFun hskew 1) 1)
    simp [eta21Complex, Matrix.conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_three] at h
    linarith
  have h22r : (X.1 2 2).re = 0 := by
    have h := congrArg Complex.re (congrFun (congrFun hskew 2) 2)
    simp [eta21Complex, Matrix.conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_three] at h
    linarith
  have h22i : (X.1 2 2).im = -(X.1 0 0).im - (X.1 1 1).im := by
    have h := congrArg Complex.im htr
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three] at h
    linarith
  have h10r : (X.1 1 0).re = -(X.1 0 1).re := by
    have h := congrArg Complex.re (congrFun (congrFun hskew 0) 1)
    simp [eta21Complex, Matrix.conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_three] at h
    linarith
  have h10i : (X.1 1 0).im = (X.1 0 1).im := by
    have h := congrArg Complex.im (congrFun (congrFun hskew 0) 1)
    simp [eta21Complex, Matrix.conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_three] at h
    linarith
  have h20r : (X.1 2 0).re = (X.1 0 2).re := by
    have h := congrArg Complex.re (congrFun (congrFun hskew 0) 2)
    simp [eta21Complex, Matrix.conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_three] at h
    linarith
  have h20i : (X.1 2 0).im = -(X.1 0 2).im := by
    have h := congrArg Complex.im (congrFun (congrFun hskew 0) 2)
    simp [eta21Complex, Matrix.conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_three] at h
    linarith
  have h21r : (X.1 2 1).re = (X.1 1 2).re := by
    have h := congrArg Complex.re (congrFun (congrFun hskew 1) 2)
    simp [eta21Complex, Matrix.conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_three] at h
    linarith
  have h21i : (X.1 2 1).im = -(X.1 1 2).im := by
    have h := congrArg Complex.im (congrFun (congrFun hskew 1) 2)
    simp [eta21Complex, Matrix.conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_three] at h
    linarith
  unfold stabE1ToMat3C su21ToDer
  simp only [split_der_eq_canonical_param, LinearEquiv.symm_apply_apply,
    param_to_split_to_param]
  ext i j
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    simp [su21ToSl3, h00r, h11r, h22r, h22i, h10r, h10i, h20r, h20i, h21r, h21i] <;>
    ring

private theorem stab_e1_map_lie (D E : stabDer imE1.1) :
    stabE1ToMat3C (⁅D, E⁆ : stabDer imE1.1).1 =
      stabE1ToMat3C D.1 * stabE1ToMat3C E.1 - stabE1ToMat3C E.1 * stabE1ToMat3C D.1 := by
  obtain ⟨M, p, q, hD⟩ := split_der_surjective D.1
  obtain ⟨N, r, s, hE⟩ := split_der_surjective E.1
  obtain ⟨hM00, hq0, hq1, hq2, hp1, hp2⟩ := (stab_e1_coords_iff M p q).mp (hD ▸ D.2)
  obtain ⟨hN00, hs0, hs1, hs2, hr1, hr2⟩ := (stab_e1_coords_iff N r s).mp (hE ▸ E.2)
  have hM22 : M.1 2 2 = -M.1 1 1 := by
    have htr := M.2; change Matrix.trace M.1 = 0 at htr
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three, hM00] at htr; linarith
  have hN22 : N.1 2 2 = -N.1 1 1 := by
    have htr := N.2; change Matrix.trace N.1 = 0 at htr
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three, hN00] at htr; linarith
  have hbr : (⁅D, E⁆ : stabDer imE1.1).1 =
      splitDer (splitBracketMatrix M N p q r s)
        (M.1 *ᵥ r - N.1 *ᵥ p - 2 • ZornVec3.cross q s)
        (-M.1ᵀ *ᵥ s + N.1ᵀ *ᵥ q + 2 • ZornVec3.cross p r) := by
    change ⁅D.1, E.1⁆ = _
    rw [hD, hE, split_der_bracket]
  rw [hbr, hD, hE]
  ext i j
  fin_cases i
  · exact stab_e1_lie_row0 M N p q r s hM00 hM22 hN00 hN22
      hq0 hq1 hq2 hp1 hp2 hs0 hs1 hs2 hr1 hr2 j
  · exact stab_e1_lie_row1 M N p q r s hM00 hM22 hN00 hN22
      hq0 hq1 hq2 hp1 hp2 hs0 hs1 hs2 hr1 hr2 j
  · exact stab_e1_lie_row2 M N p q r s hM00 hM22 hN00 hN22
      hq0 hq1 hq2 hp1 hp2 hs0 hs1 hs2 hr1 hr2 j

def stabE1EquivSu21 : stabDer imE1.1 ≃ₗ⁅ℝ⁆ su21Subalgebra where
  toFun D := ⟨stabE1ToMat3C D.1, stab_e1_to_mat3c_mem D.1⟩
  invFun X := ⟨su21ToDer X.1, su21_to_der_mem X.1⟩
  left_inv D := Subtype.ext (stab_e1_left_inv D)
  right_inv X := Subtype.ext (stab_e1_right_inv X)
  map_add' D E := by
    apply Subtype.ext
    have haddM := param_to_sl3_add (canonicalParameterLinearEquiv.symm D.1)
      (canonicalParameterLinearEquiv.symm E.1)
    have haddP := param_to_p_add (canonicalParameterLinearEquiv.symm D.1)
      (canonicalParameterLinearEquiv.symm E.1)
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [stabE1ToMat3C, haddM, haddP] <;> ring
  map_smul' r D := by
    apply Subtype.ext
    have hsmulM := param_to_sl3_smul r (canonicalParameterLinearEquiv.symm D.1)
    have hsmulP := param_to_p_smul r (canonicalParameterLinearEquiv.symm D.1)
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [stabE1ToMat3C, hsmulM, hsmulP, Complex.real_smul] <;> ring
  map_lie' {D E} := Subtype.ext (stab_e1_map_lie D E)

theorem stab_e4_coords_iff (M : Sl3) (p q : ZornVec3 ℝ) :
    splitDer M p q ∈ stabDer imE4.1 ↔ p = 0 ∧ q = 0 := by
  change zornDerEval (splitDer M p q) imE4.1 = 0 ↔ _
  have hev : zornDerEval (splitDer M p q) imE4.1 = splitDerivation M p q imE4.1 := by
    simp [zornDerEval, splitDer]
  rw [hev]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · ext i
      have hv := congrArg (fun z : ZornVectorMatrix ℝ => z.v i) h
      fin_cases i <;>
        (simp [imE4, zornCdBasis, cdToZorn, SplitOctonionCD.basis, splitDerivation_apply,
          matrixAction, offDiagonalAction, Matrix.mulVec, dotProduct, ZornVec3.cross,
          Fin.sum_univ_three] at hv
         norm_num at hv
         dsimp; linarith)
    · ext i
      have hw := congrArg (fun z : ZornVectorMatrix ℝ => z.w i) h
      fin_cases i <;>
        (simp [imE4, zornCdBasis, cdToZorn, SplitOctonionCD.basis, splitDerivation_apply,
          matrixAction, offDiagonalAction, Matrix.mulVec, dotProduct, ZornVec3.cross,
          Fin.sum_univ_three] at hw
         dsimp; linarith)
  · rintro ⟨rfl, rfl⟩
    ext i
    · simp [imE4, zornCdBasis, cdToZorn, SplitOctonionCD.basis, splitDerivation_apply,
        matrixAction, offDiagonalAction, ZornVec3.dot]
    · fin_cases i <;>
        simp [imE4, zornCdBasis, cdToZorn, SplitOctonionCD.basis, splitDerivation_apply,
          matrixAction, offDiagonalAction, Matrix.mulVec, dotProduct, ZornVec3.cross,
          Fin.sum_univ_three]
    · fin_cases i <;>
        simp [imE4, zornCdBasis, cdToZorn, SplitOctonionCD.basis, splitDerivation_apply,
          matrixAction, offDiagonalAction, Matrix.mulVec, dotProduct, ZornVec3.cross,
          Fin.sum_univ_three]
    · simp [imE4, zornCdBasis, cdToZorn, SplitOctonionCD.basis, splitDerivation_apply,
        matrixAction, offDiagonalAction, ZornVec3.dot]

def stabE4EquivSl3 : stabDer imE4.1 ≃ₗ⁅ℝ⁆ Sl3 where
  toFun D := paramToSl3 (canonicalParameterLinearEquiv.symm D.1)
  invFun M := ⟨splitDer M 0 0, (stab_e4_coords_iff M 0 0).mpr ⟨rfl, rfl⟩⟩
  left_inv D := by
    apply Subtype.ext
    obtain ⟨M, p, q, hD⟩ := split_der_surjective D.1
    obtain ⟨rfl, rfl⟩ := (stab_e4_coords_iff M p q).mp (hD ▸ D.2)
    dsimp
    simp_rw [hD, split_der_eq_canonical_param, LinearEquiv.symm_apply_apply,
      (param_to_split_to_param M 0 0).1]
  right_inv M := by
    dsimp
    rw [split_der_eq_canonical_param, LinearEquiv.symm_apply_apply]
    exact (param_to_split_to_param M 0 0).1
  map_add' D E := by
    obtain ⟨M, p, q, hD⟩ := split_der_surjective D.1
    obtain ⟨N, r, s, hE⟩ := split_der_surjective E.1
    obtain ⟨rfl, rfl⟩ := (stab_e4_coords_iff M p q).mp (hD ▸ D.2)
    obtain ⟨rfl, rfl⟩ := (stab_e4_coords_iff N r s).mp (hE ▸ E.2)
    change paramToSl3 (canonicalParameterLinearEquiv.symm (D.1 + E.1)) =
      paramToSl3 (canonicalParameterLinearEquiv.symm D.1) +
      paramToSl3 (canonicalParameterLinearEquiv.symm E.1)
    rw [hD, hE, split_der_add, _root_.add_zero, split_der_eq_canonical_param,
      split_der_eq_canonical_param, split_der_eq_canonical_param,
      LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
      (param_to_split_to_param (M + N) 0 0).1, (param_to_split_to_param M 0 0).1,
      (param_to_split_to_param N 0 0).1]
  map_smul' c D := by
    obtain ⟨M, p, q, hD⟩ := split_der_surjective D.1
    obtain ⟨rfl, rfl⟩ := (stab_e4_coords_iff M p q).mp (hD ▸ D.2)
    change paramToSl3 (canonicalParameterLinearEquiv.symm (c • D.1)) =
      c • paramToSl3 (canonicalParameterLinearEquiv.symm D.1)
    rw [hD, split_der_smul, _root_.smul_zero, split_der_eq_canonical_param,
      split_der_eq_canonical_param, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
      (param_to_split_to_param (c • M) 0 0).1, (param_to_split_to_param M 0 0).1]
  map_lie' {D E} := by
    obtain ⟨M, p, q, hD⟩ := split_der_surjective D.1
    obtain ⟨N, r, s, hE⟩ := split_der_surjective E.1
    obtain ⟨rfl, rfl⟩ := (stab_e4_coords_iff M p q).mp (hD ▸ D.2)
    obtain ⟨rfl, rfl⟩ := (stab_e4_coords_iff N r s).mp (hE ▸ E.2)
    change paramToSl3 (canonicalParameterLinearEquiv.symm ⁅D.1, E.1⁆) =
      ⁅paramToSl3 (canonicalParameterLinearEquiv.symm D.1),
       paramToSl3 (canonicalParameterLinearEquiv.symm E.1)⁆
    rw [hD, hE, split_der_bracket]
    simp only [Matrix.mulVec_zero, _root_.sub_zero, ZornVec3.cross_zero_left,
      _root_.smul_zero, neg_zero, _root_.add_zero, split_der_eq_canonical_param,
      LinearEquiv.symm_apply_apply, param_to_split_to_param]
    apply Subtype.ext
    change M.1 * N.1 - N.1 * M.1 + mixedMatrix 0 0 - mixedMatrix 0 0 = M.1 * N.1 - N.1 * M.1
    simp [mixedMatrix]

theorem finrank_stab_e1_and_e4 :
    Module.finrank ℝ (stabDer imE1.1) = 8 ∧ Module.finrank ℝ (stabDer imE4.1) = 8 := by
  refine ⟨?_, ?_⟩
  · rw [stabE1EquivSu21.toLinearEquiv.finrank_eq, finrank_su21_subalgebra]
  · have h : Module.finrank ℝ Sl3 = 8 := by
      have hk := ev_rank_nullity_all_regimes.2.1.1
      have heq : LinearMap.ker (evMap imE4.1) = (stabDer imE4.1).toSubmodule := by
        ext D
        simp [LinearMap.mem_ker, evMap, stabDer, Subtype.ext_iff]
      rw [heq] at hk
      rwa [← stabE4EquivSl3.toLinearEquiv.finrank_eq]
    rw [stabE4EquivSl3.toLinearEquiv.finrank_eq, h]

theorem stab_e4_stabilizes_parakahler_sheets (D : Der) (hD : D ∈ stabDer imE4.1)
    (x : ZornVectorMatrix ℝ) :
    zornDerEval D (ZornVectorMatrix.mul imE4.1 x) =
      ZornVectorMatrix.mul imE4.1 (zornDerEval D x) := by
  have hd : zornDerEval D imE4.1 = 0 := hD
  have hleib := (vectorCanonicalLieEquiv.symm D).map_mul imE4.1 x
  change zornDerEval D (ZornVectorMatrix.mul imE4.1 x) =
    ZornVectorMatrix.add (ZornVectorMatrix.mul (zornDerEval D imE4.1) x)
      (ZornVectorMatrix.mul imE4.1 (zornDerEval D x)) at hleib
  rw [hd] at hleib
  have hz : ZornVectorMatrix.mul (0 : ZornVectorMatrix ℝ) x = 0 := by
    ext i
    · simp [ZornVectorMatrix.mul, ZornVec3.dot]
    · fin_cases i <;> simp [ZornVectorMatrix.mul, ZornVec3.cross]
    · fin_cases i <;> simp [ZornVectorMatrix.mul, ZornVec3.cross]
    · simp [ZornVectorMatrix.mul, ZornVec3.dot]
  rw [hz] at hleib
  have h0a : ZornVectorMatrix.add (0 : ZornVectorMatrix ℝ) (ZornVectorMatrix.mul imE4.1 (zornDerEval D x)) =
      ZornVectorMatrix.mul imE4.1 (zornDerEval D x) := by
    ext i <;> simp [ZornVectorMatrix.add]
  rwa [h0a] at hleib

end RealSU21AndVectorStabilizers

section AssociativeThreePlanes

attribute [local instance 100] LieRing.ofAssociativeRing

def pointwiseStab (b : Fin 3 → ZornVectorMatrix ℝ) : LieSubalgebra ℝ Der where
  carrier := {D | ∀ i, zornDerEval D (b i) = 0}
  zero_mem' i := by simp only [zornDerEval, map_zero]; rfl
  add_mem' {D E} hD hE i := by
    change zornDerEval (D + E) (b i) = 0
    simp only [zornDerEval, map_add]
    have hDi : (vectorCanonicalLieEquiv.symm D) (b i) = 0 := hD i
    have hEi : (vectorCanonicalLieEquiv.symm E) (b i) = 0 := hE i
    change ZornVectorMatrix.add ((vectorCanonicalLieEquiv.symm D) (b i))
      ((vectorCanonicalLieEquiv.symm E) (b i)) = 0
    rw [hDi, hEi]; ext r <;> simp [ZornVectorMatrix.add]
  smul_mem' r {D} hD i := by
    change zornDerEval (r • D) (b i) = 0
    simp only [zornDerEval, map_smul]
    have hDi : (vectorCanonicalLieEquiv.symm D) (b i) = 0 := hD i
    change ZornVectorMatrix.smul r ((vectorCanonicalLieEquiv.symm D) (b i)) = 0
    rw [hDi]; ext r <;> simp [ZornVectorMatrix.smul]
  lie_mem' {D E} hD hE i := by
    change zornDerEval ⁅D, E⁆ (b i) = 0
    simp only [zornDerEval, LieEquiv.map_lie]
    have hDi : (vectorCanonicalLieEquiv.symm D) (b i) = 0 := hD i
    have hEi : (vectorCanonicalLieEquiv.symm E) (b i) = 0 := hE i
    change ZornVectorMatrix.sub ((vectorCanonicalLieEquiv.symm D) ((vectorCanonicalLieEquiv.symm E) (b i)))
      ((vectorCanonicalLieEquiv.symm E) ((vectorCanonicalLieEquiv.symm D) (b i))) = 0
    rw [hDi, hEi]
    simp

def setwiseStab (P : Submodule ℝ (ZornVectorMatrix ℝ)) : LieSubalgebra ℝ Der where
  carrier := {D | ∀ x ∈ P, zornDerEval D x ∈ P}
  zero_mem' x _ := by
    simp only [zornDerEval, map_zero]
    change (0 : ZornVectorMatrix ℝ) ∈ P
    exact P.zero_mem
  add_mem' {D E} hD hE x hx := by
    change zornDerEval (D + E) x ∈ P
    simp only [zornDerEval, map_add]
    exact P.add_mem (hD x hx) (hE x hx)
  smul_mem' r {D} hD x hx := by
    change zornDerEval (r • D) x ∈ P
    simp only [zornDerEval, map_smul]
    exact P.smul_mem r (hD x hx)
  lie_mem' {D E} hD hE x hx := by
    simp only [Set.mem_setOf_eq, zornDerEval, LieEquiv.map_lie]
    exact P.sub_mem (hD _ (hE x hx)) (hE _ (hD x hx))

def isAssociativeThreePlane (b : Fin 3 → ZornVectorMatrix ℝ) : Prop :=
  LinearIndependent ℝ b ∧
  (∀ i, ZornVectorMatrix.trace (b i) = 0) ∧
  (∀ i j, zornCommutator (b i) (b j) ∈ Submodule.span ℝ (Set.range b)) ∧
  (∀ i j k, _root_.InfoGeometry.PureMath.SplitOctonionZornCore.zornAssociator (b i) (b j) (b k) = 0)

def planePos3 : Fin 3 → ZornVectorMatrix ℝ := ![zornCdBasis 1, zornCdBasis 2, zornCdBasis 3]
def planeSplit3 : Fin 3 → ZornVectorMatrix ℝ := ![zornCdBasis 1, zornCdBasis 4, zornCdBasis 5]
def candidateMix3 : Fin 3 → ZornVectorMatrix ℝ :=
  ![zornCdBasis 1 + zornCdBasis 4, zornCdBasis 2, zornCdBasis 3]
def planeDegPos : Fin 3 → ZornVectorMatrix ℝ :=
  ![zornCdBasis 1, zornCdBasis 2 + zornCdBasis 6, zornCdBasis 3 - zornCdBasis 7]
def planeDegNeg : Fin 3 → ZornVectorMatrix ℝ := ![zornCdBasis 4, U 0, V 1]
def planeDegNull : Fin 3 → ZornVectorMatrix ℝ := ![U 0, U 1, V 2]

def heisenberg3Subalgebra : LieSubalgebra ℝ (Matrix (Fin 3) (Fin 3) ℝ) where
  carrier := {M | M 0 0 = 0 ∧ M 1 0 = 0 ∧ M 1 1 = 0 ∧ M 2 0 = 0 ∧ M 2 1 = 0 ∧ M 2 2 = 0}
  zero_mem' := by simp
  add_mem' {A B} hA hB := by
    simp only [Set.mem_setOf_eq, Matrix.add_apply] at hA hB ⊢
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hA.1, hB.1, _root_.add_zero]
    · rw [hA.2.1, hB.2.1, _root_.add_zero]
    · rw [hA.2.2.1, hB.2.2.1, _root_.add_zero]
    · rw [hA.2.2.2.1, hB.2.2.2.1, _root_.add_zero]
    · rw [hA.2.2.2.2.1, hB.2.2.2.2.1, _root_.add_zero]
    · rw [hA.2.2.2.2.2, hB.2.2.2.2.2, _root_.add_zero]
  smul_mem' r {A} hA := by
    simp only [Set.mem_setOf_eq, Matrix.smul_apply, smul_eq_mul] at hA ⊢
    refine ⟨by simp [hA.1], by simp [hA.2.1], by simp [hA.2.2.1],
      by simp [hA.2.2.2.1], by simp [hA.2.2.2.2.1], by simp [hA.2.2.2.2.2]⟩
  lie_mem' {A B} hA hB := by
    rcases hA with ⟨a00, a10, a11, a20, a21, a22⟩
    rcases hB with ⟨b00, b10, b11, b20, b21, b22⟩
    simp only [Set.mem_setOf_eq, LieRing.of_associative_ring_bracket, Matrix.sub_apply,
      Matrix.mul_apply, Fin.sum_univ_three]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [a00, a10, a11, a20, a21, a22, b00, b10, b11, b20, b21, b22]

theorem heisenberg3_step2_nilpotent (A B C : heisenberg3Subalgebra) : ⁅⁅A, B⁆, C⁆ = 0 := by
  apply Subtype.ext
  ext i j
  rcases A.2 with ⟨a00, a10, a11, a20, a21, a22⟩
  rcases B.2 with ⟨b00, b10, b11, b20, b21, b22⟩
  rcases C.2 with ⟨c00, c10, c11, c20, c21, c22⟩
  fin_cases i <;> fin_cases j <;>
    simp [LieRing.of_associative_ring_bracket, Matrix.mul_apply, Fin.sum_univ_three,
      a00, a10, a11, a20, a21, a22, b00, b10, b11, b20, b21, b22,
      c00, c10, c11, c20, c21, c22]

theorem heisenberg3_not_iso_e2 : IsEmpty (heisenberg3Subalgebra ≃ₗ⁅ℝ⁆ e2Subalgebra) := by
  refine ⟨fun e => ?_⟩
  have hnil : ∀ X Y Z : e2Subalgebra, ⁅⁅X, Y⁆, Z⁆ = 0 := by
    intro X Y Z
    have h0 := congrArg e (heisenberg3_step2_nilpotent (e.symm X) (e.symm Y) (e.symm Z))
    simpa [LieEquiv.map_lie] using h0
  have he2 : ⁅⁅(⟨e2RotZ, e2_gens_mem_e2_subalgebra.1⟩ : e2Subalgebra),
      (⟨e2Shear1, e2_gens_mem_e2_subalgebra.2.1⟩ : e2Subalgebra)⁆,
      (⟨e2RotZ, e2_gens_mem_e2_subalgebra.1⟩ : e2Subalgebra)⁆ =
      (⟨e2Shear1, e2_gens_mem_e2_subalgebra.2.1⟩ : e2Subalgebra) := by
    apply Subtype.ext
    rcases wigner_little_groups_5graded.2.1 with ⟨h01, h02, _, _⟩
    change (e2RotZ * e2Shear1 - e2Shear1 * e2RotZ) * e2RotZ -
      e2RotZ * (e2RotZ * e2Shear1 - e2Shear1 * e2RotZ) = e2Shear1
    have h01' : e2RotZ * e2Shear1 - e2Shear1 * e2RotZ = e2Shear2 := h01
    have h02' : e2RotZ * e2Shear2 - e2Shear2 * e2RotZ = -e2Shear1 := h02
    rw [h01']
    calc
      e2Shear2 * e2RotZ - e2RotZ * e2Shear2 = -(e2RotZ * e2Shear2 - e2Shear2 * e2RotZ) := by abel
      _ = e2Shear1 := by rw [h02', neg_neg]
  have hz := hnil ⟨e2RotZ, e2_gens_mem_e2_subalgebra.1⟩
    ⟨e2Shear1, e2_gens_mem_e2_subalgebra.2.1⟩ ⟨e2RotZ, e2_gens_mem_e2_subalgebra.1⟩
  rw [he2] at hz
  have h10 := congrArg (fun M : e2Subalgebra => M.1 0 1) hz
  simp [e2Shear1] at h10

private theorem zorn_sub_a (X Y : ZornVectorMatrix ℝ) : (X - Y).a = X.a - Y.a := rfl
private theorem zorn_sub_v (X Y : ZornVectorMatrix ℝ) : (X - Y).v = X.v - Y.v := rfl
private theorem zorn_sub_w (X Y : ZornVectorMatrix ℝ) : (X - Y).w = X.w - Y.w := rfl
private theorem zorn_sub_b (X Y : ZornVectorMatrix ℝ) : (X - Y).b = X.b - Y.b := rfl
private theorem zorn_add_a (X Y : ZornVectorMatrix ℝ) : (X + Y).a = X.a + Y.a := rfl
private theorem zorn_add_v (X Y : ZornVectorMatrix ℝ) : (X + Y).v = X.v + Y.v := rfl
private theorem zorn_add_w (X Y : ZornVectorMatrix ℝ) : (X + Y).w = X.w + Y.w := rfl
private theorem zorn_add_b (X Y : ZornVectorMatrix ℝ) : (X + Y).b = X.b + Y.b := rfl
private theorem zorn_neg_a (X : ZornVectorMatrix ℝ) : (-X).a = -X.a := rfl
private theorem zorn_neg_v (X : ZornVectorMatrix ℝ) : (-X).v = -X.v := rfl
private theorem zorn_neg_w (X : ZornVectorMatrix ℝ) : (-X).w = -X.w := rfl
private theorem zorn_neg_b (X : ZornVectorMatrix ℝ) : (-X).b = -X.b := rfl
private theorem zorn_smul_a (r : ℝ) (X : ZornVectorMatrix ℝ) : (r • X).a = r * X.a := rfl
private theorem zorn_smul_v (r : ℝ) (X : ZornVectorMatrix ℝ) : (r • X).v = r • X.v := rfl
private theorem zorn_smul_w (r : ℝ) (X : ZornVectorMatrix ℝ) : (r • X).w = r • X.w := rfl
private theorem zorn_smul_b (r : ℝ) (X : ZornVectorMatrix ℝ) : (r • X).b = r * X.b := rfl

private theorem zorn_cd_basis_eval (k : Fin 8) :
    zornCdBasis k = cdToZorn (SplitOctonionCD.basis k) := rfl

private theorem zorn_cd_basis_1 : zornCdBasis 1 = ⟨0, ![-1, 0, 0], ![1, 0, 0], 0⟩ := by
  ext i
  · simp [zornCdBasis, cdToZorn, SplitOctonionCD.basis]
  · fin_cases i <;> simp [zornCdBasis, cdToZorn, SplitOctonionCD.basis]
  · fin_cases i <;> simp [zornCdBasis, cdToZorn, SplitOctonionCD.basis]
  · simp [zornCdBasis, cdToZorn, SplitOctonionCD.basis]

private theorem zorn_cd_basis_2 : zornCdBasis 2 = ⟨0, ![0, -1, 0], ![0, 1, 0], 0⟩ := by
  ext i
  · simp [zornCdBasis, cdToZorn, SplitOctonionCD.basis]
  · fin_cases i <;> simp [zornCdBasis, cdToZorn, SplitOctonionCD.basis]
  · fin_cases i <;> simp [zornCdBasis, cdToZorn, SplitOctonionCD.basis]
  · simp [zornCdBasis, cdToZorn, SplitOctonionCD.basis]

private theorem zorn_cd_basis_3 : zornCdBasis 3 = ⟨0, ![0, 0, -1], ![0, 0, 1], 0⟩ := by
  ext i
  · simp [zornCdBasis, cdToZorn, SplitOctonionCD.basis]
  · fin_cases i <;> simp [zornCdBasis, cdToZorn, SplitOctonionCD.basis]
  · fin_cases i <;> simp [zornCdBasis, cdToZorn, SplitOctonionCD.basis]
  · simp [zornCdBasis, cdToZorn, SplitOctonionCD.basis]

private theorem zorn_cd_basis_4 : zornCdBasis 4 = ⟨1, ![0, 0, 0], ![0, 0, 0], -1⟩ := by
  ext i
  · simp [zornCdBasis, cdToZorn, SplitOctonionCD.basis]
  · fin_cases i <;> simp [zornCdBasis, cdToZorn, SplitOctonionCD.basis]
  · fin_cases i <;> simp [zornCdBasis, cdToZorn, SplitOctonionCD.basis]
  · simp [zornCdBasis, cdToZorn, SplitOctonionCD.basis]

private theorem zorn_cd_basis_5 : zornCdBasis 5 = ⟨0, ![1, 0, 0], ![1, 0, 0], 0⟩ := by
  ext i
  · simp [zornCdBasis, cdToZorn, SplitOctonionCD.basis]
  · fin_cases i <;> simp [zornCdBasis, cdToZorn, SplitOctonionCD.basis]
  · fin_cases i <;> simp [zornCdBasis, cdToZorn, SplitOctonionCD.basis]
  · simp [zornCdBasis, cdToZorn, SplitOctonionCD.basis]

private theorem zorn_cd_basis_6 : zornCdBasis 6 = ⟨0, ![0, 1, 0], ![0, 1, 0], 0⟩ := by
  ext i
  · simp [zornCdBasis, cdToZorn, SplitOctonionCD.basis]
  · fin_cases i <;> simp [zornCdBasis, cdToZorn, SplitOctonionCD.basis]
  · fin_cases i <;> simp [zornCdBasis, cdToZorn, SplitOctonionCD.basis]
  · simp [zornCdBasis, cdToZorn, SplitOctonionCD.basis]

private theorem zorn_cd_basis_7 : zornCdBasis 7 = ⟨0, ![0, 0, 1], ![0, 0, 1], 0⟩ := by
  ext i
  · simp [zornCdBasis, cdToZorn, SplitOctonionCD.basis]
  · fin_cases i <;> simp [zornCdBasis, cdToZorn, SplitOctonionCD.basis]
  · fin_cases i <;> simp [zornCdBasis, cdToZorn, SplitOctonionCD.basis]
  · simp [zornCdBasis, cdToZorn, SplitOctonionCD.basis]

private theorem plane_pos3_associator_0 (j k : Fin 3) :
    _root_.InfoGeometry.PureMath.SplitOctonionZornCore.zornAssociator
      (planePos3 0) (planePos3 j) (planePos3 k) = 0 := by
  fin_cases j <;> fin_cases k <;> dsimp <;>
    (ext r
     · simp [SplitOctonionZornCore.zornAssociator, ZornVectorMatrix.mul, zorn_sub_a,
         planePos3, zorn_cd_basis_1, zorn_cd_basis_2, zorn_cd_basis_3,
         ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three]
     · fin_cases r <;> dsimp <;>
         simp [SplitOctonionZornCore.zornAssociator, ZornVectorMatrix.mul, zorn_sub_v,
           planePos3, zorn_cd_basis_1, zorn_cd_basis_2, zorn_cd_basis_3,
           ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three]
     · fin_cases r <;> dsimp <;>
         simp [SplitOctonionZornCore.zornAssociator, ZornVectorMatrix.mul, zorn_sub_w,
           planePos3, zorn_cd_basis_1, zorn_cd_basis_2, zorn_cd_basis_3,
           ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three]
     · simp [SplitOctonionZornCore.zornAssociator, ZornVectorMatrix.mul, zorn_sub_b,
         planePos3, zorn_cd_basis_1, zorn_cd_basis_2, zorn_cd_basis_3,
         ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three])

private theorem plane_pos3_associator_1 (j k : Fin 3) :
    _root_.InfoGeometry.PureMath.SplitOctonionZornCore.zornAssociator
      (planePos3 1) (planePos3 j) (planePos3 k) = 0 := by
  fin_cases j <;> fin_cases k <;> dsimp <;>
    (ext r
     · simp [SplitOctonionZornCore.zornAssociator, ZornVectorMatrix.mul, zorn_sub_a,
         planePos3, zorn_cd_basis_1, zorn_cd_basis_2, zorn_cd_basis_3,
         ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three]
     · fin_cases r <;> dsimp <;>
         simp [SplitOctonionZornCore.zornAssociator, ZornVectorMatrix.mul, zorn_sub_v,
           planePos3, zorn_cd_basis_1, zorn_cd_basis_2, zorn_cd_basis_3,
           ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three]
     · fin_cases r <;> dsimp <;>
         simp [SplitOctonionZornCore.zornAssociator, ZornVectorMatrix.mul, zorn_sub_w,
           planePos3, zorn_cd_basis_1, zorn_cd_basis_2, zorn_cd_basis_3,
           ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three]
     · simp [SplitOctonionZornCore.zornAssociator, ZornVectorMatrix.mul, zorn_sub_b,
         planePos3, zorn_cd_basis_1, zorn_cd_basis_2, zorn_cd_basis_3,
         ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three])

private theorem plane_pos3_associator_2 (j k : Fin 3) :
    _root_.InfoGeometry.PureMath.SplitOctonionZornCore.zornAssociator
      (planePos3 2) (planePos3 j) (planePos3 k) = 0 := by
  fin_cases j <;> fin_cases k <;> dsimp <;>
    (ext r
     · simp [SplitOctonionZornCore.zornAssociator, ZornVectorMatrix.mul, zorn_sub_a,
         planePos3, zorn_cd_basis_1, zorn_cd_basis_2, zorn_cd_basis_3,
         ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three]
     · fin_cases r <;> dsimp <;>
         simp [SplitOctonionZornCore.zornAssociator, ZornVectorMatrix.mul, zorn_sub_v,
           planePos3, zorn_cd_basis_1, zorn_cd_basis_2, zorn_cd_basis_3,
           ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three]
     · fin_cases r <;> dsimp <;>
         simp [SplitOctonionZornCore.zornAssociator, ZornVectorMatrix.mul, zorn_sub_w,
           planePos3, zorn_cd_basis_1, zorn_cd_basis_2, zorn_cd_basis_3,
           ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three]
     · simp [SplitOctonionZornCore.zornAssociator, ZornVectorMatrix.mul, zorn_sub_b,
         planePos3, zorn_cd_basis_1, zorn_cd_basis_2, zorn_cd_basis_3,
         ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three])

private theorem plane_pos3_associator (i j k : Fin 3) :
    _root_.InfoGeometry.PureMath.SplitOctonionZornCore.zornAssociator
      (planePos3 i) (planePos3 j) (planePos3 k) = 0 := by
  fin_cases i
  · exact plane_pos3_associator_0 j k
  · exact plane_pos3_associator_1 j k
  · exact plane_pos3_associator_2 j k

theorem plane_pos3_associative_and_sig :
    isAssociativeThreePlane planePos3 ∧
    (∀ i j : Fin 3, zornBilin44 (planePos3 i) (planePos3 j) = if i = j then 1 else 0) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc i
    fin_cases i
    · have hw := congrArg (fun z : ZornVectorMatrix ℝ => z.w 0) hc
      simp [planePos3, zornCdBasis, cdToZorn, SplitOctonionCD.basis, Fin.sum_univ_three] at hw
      exact hw
    · have hw := congrArg (fun z : ZornVectorMatrix ℝ => z.w 1) hc
      simp [planePos3, zornCdBasis, cdToZorn, SplitOctonionCD.basis, Fin.sum_univ_three] at hw
      exact hw
    · have hw := congrArg (fun z : ZornVectorMatrix ℝ => z.w 2) hc
      simp [planePos3, zornCdBasis, cdToZorn, SplitOctonionCD.basis, Fin.sum_univ_three] at hw
      exact hw
  · intro i; fin_cases i <;>
      simp [planePos3, zornCdBasis, cdToZorn, SplitOctonionCD.basis, ZornVectorMatrix.trace]
  · intro i j
    have hmem (k : Fin 3) : planePos3 k ∈ Submodule.span ℝ (Set.range planePos3) :=
      Submodule.subset_span ⟨k, rfl⟩
    fin_cases i <;> fin_cases j <;> dsimp <;>
      first
      | (rw [show zornCommutator (planePos3 0) (planePos3 0) = 0 by simp [zornCommutator]]; exact Submodule.zero_mem _)
      | (rw [show zornCommutator (planePos3 1) (planePos3 1) = 0 by simp [zornCommutator]]; exact Submodule.zero_mem _)
      | (rw [show zornCommutator (planePos3 2) (planePos3 2) = 0 by simp [zornCommutator]]; exact Submodule.zero_mem _)
      | (have h01 : zornCommutator (planePos3 0) (planePos3 1) = (2 : ℝ) • planePos3 2 := by
           ext r
           · simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_a, zorn_smul_a, planePos3, zorn_cd_basis_1, zorn_cd_basis_2, zorn_cd_basis_3, ZornVec3.dot, Fin.sum_univ_three]
           · fin_cases r <;> dsimp <;> simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_v, zorn_smul_v, planePos3, zorn_cd_basis_1, zorn_cd_basis_2, zorn_cd_basis_3, ZornVec3.cross, Fin.sum_univ_three] <;> norm_num
           · fin_cases r <;> dsimp <;> simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_w, zorn_smul_w, planePos3, zorn_cd_basis_1, zorn_cd_basis_2, zorn_cd_basis_3, ZornVec3.cross, Fin.sum_univ_three] <;> norm_num
           · simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_b, zorn_smul_b, planePos3, zorn_cd_basis_1, zorn_cd_basis_2, zorn_cd_basis_3, ZornVec3.dot, Fin.sum_univ_three]
         rw [h01]; exact Submodule.smul_mem _ _ (hmem 2))
      | (have h10 : zornCommutator (planePos3 1) (planePos3 0) = (-2 : ℝ) • planePos3 2 := by
           ext r
           · simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_a, zorn_smul_a, zorn_neg_a, ZornVectorMatrix.smul, ZornVectorMatrix.neg, planePos3, zorn_cd_basis_1, zorn_cd_basis_2, zorn_cd_basis_3, ZornVec3.dot, Fin.sum_univ_three]
           · fin_cases r <;> dsimp <;> simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_v, zorn_smul_v, zorn_neg_v, ZornVectorMatrix.smul, ZornVectorMatrix.neg, planePos3, zorn_cd_basis_1, zorn_cd_basis_2, zorn_cd_basis_3, ZornVec3.cross, Fin.sum_univ_three] <;> norm_num
           · fin_cases r <;> dsimp <;> simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_w, zorn_smul_w, zorn_neg_w, ZornVectorMatrix.smul, ZornVectorMatrix.neg, planePos3, zorn_cd_basis_1, zorn_cd_basis_2, zorn_cd_basis_3, ZornVec3.cross, Fin.sum_univ_three] <;> norm_num
           · simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_b, zorn_smul_b, zorn_neg_b, ZornVectorMatrix.smul, ZornVectorMatrix.neg, planePos3, zorn_cd_basis_1, zorn_cd_basis_2, zorn_cd_basis_3, ZornVec3.dot, Fin.sum_univ_three]
         rw [h10]; exact Submodule.smul_mem _ _ (hmem 2))
      | (have h12 : zornCommutator (planePos3 1) (planePos3 2) = (2 : ℝ) • planePos3 0 := by
           ext r
           · simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_a, zorn_smul_a, planePos3, zorn_cd_basis_1, zorn_cd_basis_2, zorn_cd_basis_3, ZornVec3.dot, Fin.sum_univ_three]
           · fin_cases r <;> dsimp <;> simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_v, zorn_smul_v, planePos3, zorn_cd_basis_1, zorn_cd_basis_2, zorn_cd_basis_3, ZornVec3.cross, Fin.sum_univ_three] <;> norm_num
           · fin_cases r <;> dsimp <;> simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_w, zorn_smul_w, planePos3, zorn_cd_basis_1, zorn_cd_basis_2, zorn_cd_basis_3, ZornVec3.cross, Fin.sum_univ_three] <;> norm_num
           · simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_b, zorn_smul_b, planePos3, zorn_cd_basis_1, zorn_cd_basis_2, zorn_cd_basis_3, ZornVec3.dot, Fin.sum_univ_three]
         rw [h12]; exact Submodule.smul_mem _ _ (hmem 0))
      | (have h21 : zornCommutator (planePos3 2) (planePos3 1) = (-2 : ℝ) • planePos3 0 := by
           ext r
           · simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_a, zorn_smul_a, zorn_neg_a, ZornVectorMatrix.smul, ZornVectorMatrix.neg, planePos3, zorn_cd_basis_1, zorn_cd_basis_2, zorn_cd_basis_3, ZornVec3.dot, Fin.sum_univ_three]
           · fin_cases r <;> dsimp <;> simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_v, zorn_smul_v, zorn_neg_v, ZornVectorMatrix.smul, ZornVectorMatrix.neg, planePos3, zorn_cd_basis_1, zorn_cd_basis_2, zorn_cd_basis_3, ZornVec3.cross, Fin.sum_univ_three] <;> norm_num
           · fin_cases r <;> dsimp <;> simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_w, zorn_smul_w, zorn_neg_w, ZornVectorMatrix.smul, ZornVectorMatrix.neg, planePos3, zorn_cd_basis_1, zorn_cd_basis_2, zorn_cd_basis_3, ZornVec3.cross, Fin.sum_univ_three] <;> norm_num
           · simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_b, zorn_smul_b, zorn_neg_b, ZornVectorMatrix.smul, ZornVectorMatrix.neg, planePos3, zorn_cd_basis_1, zorn_cd_basis_2, zorn_cd_basis_3, ZornVec3.dot, Fin.sum_univ_three]
         rw [h21]; exact Submodule.smul_mem _ _ (hmem 0))
      | (have h20 : zornCommutator (planePos3 2) (planePos3 0) = (2 : ℝ) • planePos3 1 := by
           ext r
           · simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_a, zorn_smul_a, planePos3, zorn_cd_basis_1, zorn_cd_basis_2, zorn_cd_basis_3, ZornVec3.dot, Fin.sum_univ_three]
           · fin_cases r <;> dsimp <;> simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_v, zorn_smul_v, planePos3, zorn_cd_basis_1, zorn_cd_basis_2, zorn_cd_basis_3, ZornVec3.cross, Fin.sum_univ_three] <;> norm_num
           · fin_cases r <;> dsimp <;> simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_w, zorn_smul_w, planePos3, zorn_cd_basis_1, zorn_cd_basis_2, zorn_cd_basis_3, ZornVec3.cross, Fin.sum_univ_three] <;> norm_num
           · simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_b, zorn_smul_b, planePos3, zorn_cd_basis_1, zorn_cd_basis_2, zorn_cd_basis_3, ZornVec3.dot, Fin.sum_univ_three]
         rw [h20]; exact Submodule.smul_mem _ _ (hmem 1))
      | (have h02 : zornCommutator (planePos3 0) (planePos3 2) = (-2 : ℝ) • planePos3 1 := by
           ext r
           · simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_a, zorn_smul_a, zorn_neg_a, ZornVectorMatrix.smul, ZornVectorMatrix.neg, planePos3, zorn_cd_basis_1, zorn_cd_basis_2, zorn_cd_basis_3, ZornVec3.dot, Fin.sum_univ_three]
           · fin_cases r <;> dsimp <;> simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_v, zorn_smul_v, zorn_neg_v, ZornVectorMatrix.smul, ZornVectorMatrix.neg, planePos3, zorn_cd_basis_1, zorn_cd_basis_2, zorn_cd_basis_3, ZornVec3.cross, Fin.sum_univ_three] <;> norm_num
           · fin_cases r <;> dsimp <;> simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_w, zorn_smul_w, zorn_neg_w, ZornVectorMatrix.smul, ZornVectorMatrix.neg, planePos3, zorn_cd_basis_1, zorn_cd_basis_2, zorn_cd_basis_3, ZornVec3.cross, Fin.sum_univ_three] <;> norm_num
           · simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_b, zorn_smul_b, zorn_neg_b, ZornVectorMatrix.smul, ZornVectorMatrix.neg, planePos3, zorn_cd_basis_1, zorn_cd_basis_2, zorn_cd_basis_3, ZornVec3.dot, Fin.sum_univ_three]
         rw [h02]; exact Submodule.smul_mem _ _ (hmem 1))
  · exact plane_pos3_associator
  · intro i j; fin_cases i <;> fin_cases j <;> dsimp <;>
      simp [planePos3, zornCdBasis, cdToZorn, SplitOctonionCD.basis, zorn_bilin44_eq_coord,
        ZornVec3.dot, Fin.sum_univ_three] <;> norm_num

private theorem plane_pos3_pointwise_iff (M : Sl3) (p q : ZornVec3 ℝ) :
    splitDer M p q ∈ pointwiseStab planePos3 ↔
      M.1 0 0 = 0 ∧ M.1 1 1 = 0 ∧ M.1 0 1 = -M.1 1 0 ∧
      M.1 0 2 = -M.1 2 0 ∧ M.1 1 2 = -M.1 2 1 ∧
      p 0 = M.1 1 2 ∧ p 1 = M.1 2 0 ∧ p 2 = M.1 0 1 ∧ q = -p := by
  have htr : M.1 2 2 = -M.1 0 0 - M.1 1 1 := by
    have h := M.2; change Matrix.trace M.1 = 0 at h
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three] at h; linarith
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2
    have h0a := congrArg ZornVectorMatrix.a h0
    have h1a := congrArg ZornVectorMatrix.a h1
    have h2a := congrArg ZornVectorMatrix.a h2
    have h0v0 := congrArg (fun z : ZornVectorMatrix ℝ => z.v 0) h0
    have h0v1 := congrArg (fun z : ZornVectorMatrix ℝ => z.v 1) h0
    have h0v2 := congrArg (fun z : ZornVectorMatrix ℝ => z.v 2) h0
    have h1v1 := congrArg (fun z : ZornVectorMatrix ℝ => z.v 1) h1
    have h1v2 := congrArg (fun z : ZornVectorMatrix ℝ => z.v 2) h1
    have h0w1 := congrArg (fun z : ZornVectorMatrix ℝ => z.w 1) h0
    have h0w2 := congrArg (fun z : ZornVectorMatrix ℝ => z.w 2) h0
    have h1w2 := congrArg (fun z : ZornVectorMatrix ℝ => z.w 2) h1
    simp [zornDerEval, splitDer, planePos3, zornCdBasis, cdToZorn, SplitOctonionCD.basis,
      splitDerivation_apply, matrixAction, offDiagonalAction, Matrix.mulVec, dotProduct,
      ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three] at h0a h1a h2a h0v0 h0v1 h0v2 h1v1 h1v2 h0w1 h0w2 h1w2
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith, ?_⟩
    ext i; fin_cases i <;> simp <;> linarith
  · rintro ⟨h00, h11, h01, h02, h12, hp0, hp1, hp2, hq⟩
    intro i
    have h22 : M.1 2 2 = 0 := by rw [htr, h00, h11]; ring
    fin_cases i <;>
      (ext r
       · simp [zornDerEval, splitDer, planePos3, zornCdBasis, cdToZorn, SplitOctonionCD.basis,
           splitDerivation_apply, matrixAction, offDiagonalAction, ZornVec3.dot,
           Fin.sum_univ_three, hq]
       · fin_cases r <;>
           simp [zornDerEval, splitDer, planePos3, zornCdBasis, cdToZorn, SplitOctonionCD.basis,
             splitDerivation_apply, matrixAction, offDiagonalAction, Matrix.mulVec, dotProduct,
             ZornVec3.cross, Fin.sum_univ_three, h00, h11, h22, h01, h02, h12, hp0, hp1, hp2, hq]
       · fin_cases r <;>
           simp [zornDerEval, splitDer, planePos3, zornCdBasis, cdToZorn, SplitOctonionCD.basis,
             splitDerivation_apply, matrixAction, offDiagonalAction, Matrix.mulVec, dotProduct,
             ZornVec3.cross, Fin.sum_univ_three, h00, h11, h22, h01, h02, h12, hp0, hp1, hp2, hq]
       · simp [zornDerEval, splitDer, planePos3, zornCdBasis, cdToZorn, SplitOctonionCD.basis,
           splitDerivation_apply, matrixAction, offDiagonalAction, ZornVec3.dot,
           Fin.sum_univ_three, hq])

private theorem plane_pos3_lie_row (i : Fin 3) (M N : Sl3) (p q r s : ZornVec3 ℝ)
    (hM00 : M.1 0 0 = 0) (hM11 : M.1 1 1 = 0) (hM22 : M.1 2 2 = 0)
    (hM01 : M.1 0 1 = -M.1 1 0) (hM02 : M.1 0 2 = -M.1 2 0) (hM12 : M.1 1 2 = -M.1 2 1)
    (hN00 : N.1 0 0 = 0) (hN11 : N.1 1 1 = 0) (hN22 : N.1 2 2 = 0)
    (hN01 : N.1 0 1 = -N.1 1 0) (hN02 : N.1 0 2 = -N.1 2 0) (hN12 : N.1 1 2 = -N.1 2 1)
    (hp0 : p 0 = M.1 1 2) (hp1 : p 1 = M.1 2 0) (hp2 : p 2 = M.1 0 1) (hq : q = -p)
    (hr0 : r 0 = N.1 1 2) (hr1 : r 1 = N.1 2 0) (hr2 : r 2 = N.1 0 1) (hs : s = -r) :
    let f := fun A : Sl3 =>
      (2 : ℝ) • !![0, A.1 0 1 - A.1 1 0, A.1 0 2 - A.1 2 0;
        A.1 1 0 - A.1 0 1, 0, A.1 1 2 - A.1 2 1;
        A.1 2 0 - A.1 0 2, A.1 2 1 - A.1 1 2, 0]
    ∀ j : Fin 3,
      (f (splitBracketMatrix M N p q r s)) i j = (f M * f N - f N * f M) i j := by
  intro f j
  dsimp only [f]
  fin_cases i <;> fin_cases j <;> dsimp <;>
    (simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply,
      smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_fin_one, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one, Fin.isValue,
      splitBracketMatrix, mixedMatrix,
      ZornVec3.dot, Fin.sum_univ_three, Pi.neg_apply, Pi.smul_apply,
      hM00, hM11, hM22, hM01, hM02, hM12, hN00, hN11, hN22, hN01, hN02, hN12,
      hp0, hp1, hp2, hq, hr0, hr1, hr2, hs];
     norm_num;
     ring)

private def so3ToSl3 (A : so3Subalgebra) : Sl3 :=
  ⟨(1 / 4 : ℝ) • A.1, by
    change Matrix.trace ((1 / 4 : ℝ) • A.1) = 0
    have hskew : A.1ᵀ = -A.1 := A.2
    have h0 := congrFun (congrFun hskew 0) 0
    have h1 := congrFun (congrFun hskew 1) 1
    have h2 := congrFun (congrFun hskew 2) 2
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h0 h1 h2
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three]
    linarith⟩

private def planePos3ToSo3 (D : pointwiseStab planePos3) : so3Subalgebra :=
  let pr := canonicalParameterLinearEquiv.symm D.1
  let M := (paramToSl3 pr).1
  ⟨(2 : ℝ) • !![0, M 0 1 - M 1 0, M 0 2 - M 2 0;
      M 1 0 - M 0 1, 0, M 1 2 - M 2 1;
      M 2 0 - M 0 2, M 2 1 - M 1 2, 0], by
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring⟩

private def so3ToPlanePos3 (A : so3Subalgebra) : pointwiseStab planePos3 :=
  let p : ZornVec3 ℝ := ![-(1 / 4 : ℝ) * A.1 2 1, -(1 / 4 : ℝ) * A.1 0 2, -(1 / 4 : ℝ) * A.1 1 0]
  let M := so3ToSl3 A
  ⟨splitDer M p (-p), (plane_pos3_pointwise_iff M p (-p)).mpr (by
    have hskew (a b : Fin 3) : A.1 a b = -A.1 b a := congrFun (congrFun A.2 b) a
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
    · dsimp [M, so3ToSl3]; linarith [hskew 0 0]
    · dsimp [M, so3ToSl3]; linarith [hskew 1 1]
    · dsimp [M, so3ToSl3]; linarith [hskew 0 1]
    · dsimp [M, so3ToSl3]; linarith [hskew 0 2]
    · dsimp [M, so3ToSl3]; linarith [hskew 1 2]
    · dsimp [M, so3ToSl3, p]; linarith [hskew 1 2]
    · dsimp [M, so3ToSl3, p]; linarith [hskew 2 0]
    · dsimp [M, so3ToSl3, p]; linarith [hskew 0 1])⟩

private theorem plane_pos3_left_inv (D : pointwiseStab planePos3) :
    so3ToPlanePos3 (planePos3ToSo3 D) = D := by
  apply Subtype.ext
  obtain ⟨M, p, q, hD⟩ := split_der_surjective D.1
  obtain ⟨h00, h11, h01, h02, h12, hp0, hp1, hp2, hq⟩ :=
    (plane_pos3_pointwise_iff M p q).mp (hD ▸ D.2)
  have hpr : canonicalParameterLinearEquiv.symm D.1 = splitToParam M p q := by
    rw [hD, split_der_eq_canonical_param, LinearEquiv.symm_apply_apply]
  have hM' : (paramToSl3 (canonicalParameterLinearEquiv.symm D.1)).1 = M.1 := by
    rw [hpr]; exact congrArg Subtype.val (param_to_split_to_param M p q).1
  have h22 : M.1 2 2 = 0 := by
    have h := M.2; change Matrix.trace M.1 = 0 at h
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three, h00, h11] at h; linarith
  conv_rhs => rw [hD]
  dsimp only [so3ToPlanePos3, planePos3ToSo3, so3ToSl3]
  congr 1
  · apply Subtype.ext; dsimp only; rw [hM']
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [h00, h11, h22, h01, h02, h12] <;> ring
  · rw [hM']
    ext i; fin_cases i <;> simp [hp0, hp1, hp2, h01, h02, h12] <;> ring
  · rw [hM']
    ext i; fin_cases i <;> simp [hq, hp0, hp1, hp2, h01, h02, h12] <;> ring

private theorem plane_pos3_right_inv (A : so3Subalgebra) :
    planePos3ToSo3 (so3ToPlanePos3 A) = A := by
  apply Subtype.ext
  dsimp only [planePos3ToSo3, so3ToPlanePos3]
  let p : ZornVec3 ℝ := ![-(1 / 4 : ℝ) * A.1 2 1, -(1 / 4 : ℝ) * A.1 0 2, -(1 / 4 : ℝ) * A.1 1 0]
  let M := so3ToSl3 A
  have hM' : (paramToSl3 (canonicalParameterLinearEquiv.symm (splitDer M p (-p)))).1 = M.1 := by
    rw [split_der_eq_canonical_param, LinearEquiv.symm_apply_apply]
    exact congrArg Subtype.val (param_to_split_to_param M p (-p)).1
  rw [hM']
  have hskew (a b : Fin 3) : A.1 a b = -A.1 b a := congrFun (congrFun A.2 b) a
  have h00 : A.1 0 0 = 0 := by linarith [hskew 0 0]
  have h11 : A.1 1 1 = 0 := by linarith [hskew 1 1]
  have h22 : A.1 2 2 = 0 := by linarith [hskew 2 2]
  ext i j; fin_cases i <;> fin_cases j <;> dsimp <;>
    simp [M, so3ToSl3, h00, h11, h22, hskew 0 1, hskew 0 2, hskew 1 2] <;>
    ring

def planePos3PointwiseEquivSo3 : pointwiseStab planePos3 ≃ₗ⁅ℝ⁆ so3Subalgebra where
  toFun := planePos3ToSo3
  invFun := so3ToPlanePos3
  left_inv := plane_pos3_left_inv
  right_inv := plane_pos3_right_inv
  map_add' D E := by
    apply Subtype.ext
    have haddM := param_to_sl3_add (canonicalParameterLinearEquiv.symm D.1)
      (canonicalParameterLinearEquiv.symm E.1)
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [planePos3ToSo3, haddM] <;> ring
  map_smul' r D := by
    apply Subtype.ext
    have hsmulM := param_to_sl3_smul r (canonicalParameterLinearEquiv.symm D.1)
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [planePos3ToSo3, hsmulM] <;> ring
  map_lie' {D E} := by
    apply Subtype.ext
    obtain ⟨M, p, q, hD⟩ := split_der_surjective D.1
    obtain ⟨N, r, s, hE⟩ := split_der_surjective E.1
    obtain ⟨hM00, hM11, hM01, hM02, hM12, hp0, hp1, hp2, hq⟩ :=
      (plane_pos3_pointwise_iff M p q).mp (hD ▸ D.2)
    obtain ⟨hN00, hN11, hN01, hN02, hN12, hr0, hr1, hr2, hs⟩ :=
      (plane_pos3_pointwise_iff N r s).mp (hE ▸ E.2)
    have hM22 : M.1 2 2 = 0 := by
      have h := M.2; change Matrix.trace M.1 = 0 at h
      simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three, hM00, hM11] at h; linarith
    have hN22 : N.1 2 2 = 0 := by
      have h := N.2; change Matrix.trace N.1 = 0 at h
      simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three, hN00, hN11] at h; linarith
    let M3 := splitBracketMatrix M N p q r s
    let p3 := M.1 *ᵥ r - N.1 *ᵥ p - 2 • ZornVec3.cross q s
    let q3 := -M.1ᵀ *ᵥ s + N.1ᵀ *ᵥ q + 2 • ZornVec3.cross p r
    have hbr : (⁅D, E⁆ : pointwiseStab planePos3).1 = splitDer M3 p3 q3 := by
      change ⁅D.1, E.1⁆ = _
      rw [hD, hE, split_der_bracket]
    have hM3 : paramToSl3 (canonicalParameterLinearEquiv.symm (⁅D, E⁆ : pointwiseStab planePos3).1) = M3 := by
      rw [hbr, split_der_eq_canonical_param, LinearEquiv.symm_apply_apply]
      exact (param_to_split_to_param M3 p3 q3).1
    have hMD : paramToSl3 (canonicalParameterLinearEquiv.symm D.1) = M := by
      rw [hD, split_der_eq_canonical_param, LinearEquiv.symm_apply_apply]
      exact (param_to_split_to_param M p q).1
    have hME : paramToSl3 (canonicalParameterLinearEquiv.symm E.1) = N := by
      rw [hE, split_der_eq_canonical_param, LinearEquiv.symm_apply_apply]
      exact (param_to_split_to_param N r s).1
    change _ = _ * _ - _ * _
    dsimp only [planePos3ToSo3]
    rw [hM3, hMD, hME]
    ext i j
    exact plane_pos3_lie_row i M N p q r s hM00 hM11 hM22 hM01 hM02 hM12
      hN00 hN11 hN22 hN01 hN02 hN12 hp0 hp1 hp2 hq hr0 hr1 hr2 hs j

theorem plane_pos3_setwise_eq_cartan_k :
    setwiseStab (Submodule.span ℝ (Set.range planePos3)) = cartanK := by
  ext D
  obtain ⟨M, p, q, rfl⟩ := split_der_surjective D
  rw [mem_cartan_k_split_der_iff]
  have hmem (x : ZornVectorMatrix ℝ) :
      x ∈ Submodule.span ℝ (Set.range planePos3) ↔ x.a = 0 ∧ x.b = 0 ∧ x.w = -x.v := by
    constructor
    · intro hx
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨i, rfl⟩
        fin_cases i <;>
          refine ⟨by simp [planePos3, zornCdBasis, cdToZorn, SplitOctonionCD.basis],
            by simp [planePos3, zornCdBasis, cdToZorn, SplitOctonionCD.basis],
            by ext k; fin_cases k <;>
              simp [planePos3, zornCdBasis, cdToZorn, SplitOctonionCD.basis]⟩
      · refine ⟨by simp, by simp, by ext k; simp⟩
      · rintro u v _ _ ⟨ha1, hb1, hw1⟩ ⟨ha2, hb2, hw2⟩
        refine ⟨by simp [ha1, ha2], by simp [hb1, hb2], ?_⟩
        ext k; simp [hw1, hw2]; ring
      · rintro r u _ ⟨ha, hb, hw⟩
        refine ⟨by simp [ha], by simp [hb], ?_⟩
        ext k; simp [hw]
    · rintro ⟨ha, hb, hw⟩
      have hw' : ∀ k : Fin 3, x.w k = -x.v k := congrFun hw
      have hx : x = -(x.v 0) • planePos3 0 - (x.v 1) • planePos3 1 - (x.v 2) • planePos3 2 := by
        ext k
        · simp [zorn_sub_a, zorn_neg_a, zorn_smul_a, ZornVectorMatrix.smul, ZornVectorMatrix.neg,
            planePos3, zornCdBasis, cdToZorn, SplitOctonionCD.basis, ha]
        · fin_cases k <;>
            simp [zorn_sub_v, zorn_neg_v, zorn_smul_v, ZornVectorMatrix.smul, ZornVectorMatrix.neg,
              planePos3, zornCdBasis, cdToZorn, SplitOctonionCD.basis]
        · fin_cases k <;>
            simp [zorn_sub_w, zorn_neg_w, zorn_smul_w, ZornVectorMatrix.smul, ZornVectorMatrix.neg,
              planePos3, zornCdBasis, cdToZorn, SplitOctonionCD.basis, hw' 0, hw' 1, hw' 2]
        · simp [zorn_sub_b, zorn_neg_b, zorn_smul_b, ZornVectorMatrix.smul, ZornVectorMatrix.neg,
            planePos3, zornCdBasis, cdToZorn, SplitOctonionCD.basis, hb]
      rw [hx]
      exact Submodule.sub_mem _ (Submodule.sub_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))
  constructor
  · intro hset
    have h0 := (hmem _).mp (hset (planePos3 0) (Submodule.subset_span ⟨0, rfl⟩))
    have h1 := (hmem _).mp (hset (planePos3 1) (Submodule.subset_span ⟨1, rfl⟩))
    have h2 := (hmem _).mp (hset (planePos3 2) (Submodule.subset_span ⟨2, rfl⟩))
    have h0a := h0.1; have h1a := h1.1; have h2a := h2.1
    have h0w := h0.2.2; have h1w := h1.2.2; have h2w := h2.2.2
    simp [zornDerEval, splitDer, planePos3, zornCdBasis, cdToZorn, SplitOctonionCD.basis,
      splitDerivation_apply, matrixAction, offDiagonalAction, ZornVec3.dot,
      Fin.sum_univ_three] at h0a h1a h2a
    have hq : q = -p := by
      ext i; fin_cases i <;> simp <;> linarith
    have h00 := congrFun h0w 0; have h01 := congrFun h0w 1; have h02 := congrFun h0w 2
    have h10 := congrFun h1w 0; have h11 := congrFun h1w 1; have h12 := congrFun h1w 2
    have h20 := congrFun h2w 0; have h21 := congrFun h2w 1; have h22 := congrFun h2w 2
    simp [zornDerEval, splitDer, planePos3, zornCdBasis, cdToZorn, SplitOctonionCD.basis,
      splitDerivation_apply, matrixAction, offDiagonalAction, Matrix.mulVec, dotProduct,
      ZornVec3.cross, Fin.sum_univ_three, hq] at h00 h01 h02 h10 h11 h12 h20 h21 h22
    refine ⟨?_, hq⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> linarith
  · rintro ⟨hM, hq⟩ x hx
    obtain ⟨ha, hb, hw⟩ := (hmem x).mp hx
    rw [hmem]
    refine ⟨?_, ?_, ?_⟩
    · simp [zornDerEval, splitDer, splitDerivation_apply, matrixAction, offDiagonalAction,
        ZornVec3.dot, Fin.sum_univ_three, hq, hw]
    · simp [zornDerEval, splitDer, splitDerivation_apply, matrixAction, offDiagonalAction,
        ZornVec3.dot, Fin.sum_univ_three, hq, hw]
    · ext k
      have hMij (a b : Fin 3) : M.1 a b = -M.1 b a := by
        have h := congrFun (congrFun hM a) b
        simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
        linarith
      have hM00 : M.1 0 0 = 0 := by linarith [hMij 0 0]
      have hM11 : M.1 1 1 = 0 := by linarith [hMij 1 1]
      have hM22 : M.1 2 2 = 0 := by linarith [hMij 2 2]
      fin_cases k <;> dsimp <;>
        simp [zornDerEval, splitDer, splitDerivation_apply, matrixAction, offDiagonalAction,
          Matrix.mulVec, dotProduct, ZornVec3.cross, Fin.sum_univ_three, ha, hb, hq, hw,
          hM00, hM11, hM22, hMij 0 1, hMij 0 2, hMij 1 2] <;>
        ring

theorem plane_pos3_dimensions :
    Module.finrank ℝ (pointwiseStab planePos3) = 3 ∧
    Module.finrank ℝ (setwiseStab (Submodule.span ℝ (Set.range planePos3))) = 6 := by
  refine ⟨?_, ?_⟩
  · rw [planePos3PointwiseEquivSo3.toLinearEquiv.finrank_eq]
    let e : so3Subalgebra ≃ₗ[ℝ] (Fin 3 → ℝ) :=
      { toFun := fun A => ![A.1 2 1, A.1 0 2, A.1 1 0]
        invFun := fun v => ⟨!![0, -v 2, v 1; v 2, 0, -v 0; -v 1, v 0, 0], by
          ext i j; fin_cases i <;> fin_cases j <;> simp⟩
        left_inv := fun A => by
          apply Subtype.ext
          have hskew (a b : Fin 3) : A.1 a b = -A.1 b a := congrFun (congrFun A.2 b) a
          have h00 : A.1 0 0 = 0 := by linarith [hskew 0 0]
          have h11 : A.1 1 1 = 0 := by linarith [hskew 1 1]
          have h22 : A.1 2 2 = 0 := by linarith [hskew 2 2]
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [h00, h11, h22, hskew 0 1, hskew 0 2, hskew 1 2]
        right_inv := fun v => by funext i; fin_cases i <;> simp
        map_add' := fun A B => by funext i; fin_cases i <;> simp
        map_smul' := fun r A => by funext i; fin_cases i <;> simp }
    rw [e.finrank_eq]
    simp
  · rw [plane_pos3_setwise_eq_cartan_k]
    exact finrank_cartan_k

private theorem plane_split3_associator_0 (j k : Fin 3) :
    _root_.InfoGeometry.PureMath.SplitOctonionZornCore.zornAssociator
      (planeSplit3 0) (planeSplit3 j) (planeSplit3 k) = 0 := by
  fin_cases j <;> fin_cases k <;> dsimp <;>
    (ext r
     · simp [SplitOctonionZornCore.zornAssociator, ZornVectorMatrix.mul, zorn_sub_a,
         planeSplit3, zorn_cd_basis_1, zorn_cd_basis_4, zorn_cd_basis_5,
         ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three]
     · fin_cases r <;> dsimp <;>
         simp [SplitOctonionZornCore.zornAssociator, ZornVectorMatrix.mul, zorn_sub_v,
           planeSplit3, zorn_cd_basis_1, zorn_cd_basis_4, zorn_cd_basis_5,
           ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three]
     · fin_cases r <;> dsimp <;>
         simp [SplitOctonionZornCore.zornAssociator, ZornVectorMatrix.mul, zorn_sub_w,
           planeSplit3, zorn_cd_basis_1, zorn_cd_basis_4, zorn_cd_basis_5,
           ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three]
     · simp [SplitOctonionZornCore.zornAssociator, ZornVectorMatrix.mul, zorn_sub_b,
         planeSplit3, zorn_cd_basis_1, zorn_cd_basis_4, zorn_cd_basis_5,
         ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three])

private theorem plane_split3_associator_1 (j k : Fin 3) :
    _root_.InfoGeometry.PureMath.SplitOctonionZornCore.zornAssociator
      (planeSplit3 1) (planeSplit3 j) (planeSplit3 k) = 0 := by
  fin_cases j <;> fin_cases k <;> dsimp <;>
    (ext r
     · simp [SplitOctonionZornCore.zornAssociator, ZornVectorMatrix.mul, zorn_sub_a,
         planeSplit3, zorn_cd_basis_1, zorn_cd_basis_4, zorn_cd_basis_5,
         ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three]
     · fin_cases r <;> dsimp <;>
         simp [SplitOctonionZornCore.zornAssociator, ZornVectorMatrix.mul, zorn_sub_v,
           planeSplit3, zorn_cd_basis_1, zorn_cd_basis_4, zorn_cd_basis_5,
           ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three]
     · fin_cases r <;> dsimp <;>
         simp [SplitOctonionZornCore.zornAssociator, ZornVectorMatrix.mul, zorn_sub_w,
           planeSplit3, zorn_cd_basis_1, zorn_cd_basis_4, zorn_cd_basis_5,
           ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three]
     · simp [SplitOctonionZornCore.zornAssociator, ZornVectorMatrix.mul, zorn_sub_b,
         planeSplit3, zorn_cd_basis_1, zorn_cd_basis_4, zorn_cd_basis_5,
         ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three])

private theorem plane_split3_associator_2 (j k : Fin 3) :
    _root_.InfoGeometry.PureMath.SplitOctonionZornCore.zornAssociator
      (planeSplit3 2) (planeSplit3 j) (planeSplit3 k) = 0 := by
  fin_cases j <;> fin_cases k <;> dsimp <;>
    (ext r
     · simp [SplitOctonionZornCore.zornAssociator, ZornVectorMatrix.mul, zorn_sub_a,
         planeSplit3, zorn_cd_basis_1, zorn_cd_basis_4, zorn_cd_basis_5,
         ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three]
     · fin_cases r <;> dsimp <;>
         simp [SplitOctonionZornCore.zornAssociator, ZornVectorMatrix.mul, zorn_sub_v,
           planeSplit3, zorn_cd_basis_1, zorn_cd_basis_4, zorn_cd_basis_5,
           ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three]
     · fin_cases r <;> dsimp <;>
         simp [SplitOctonionZornCore.zornAssociator, ZornVectorMatrix.mul, zorn_sub_w,
           planeSplit3, zorn_cd_basis_1, zorn_cd_basis_4, zorn_cd_basis_5,
           ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three]
     · simp [SplitOctonionZornCore.zornAssociator, ZornVectorMatrix.mul, zorn_sub_b,
         planeSplit3, zorn_cd_basis_1, zorn_cd_basis_4, zorn_cd_basis_5,
         ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three])

private theorem plane_split3_associator (i j k : Fin 3) :
    _root_.InfoGeometry.PureMath.SplitOctonionZornCore.zornAssociator
      (planeSplit3 i) (planeSplit3 j) (planeSplit3 k) = 0 := by
  fin_cases i
  · exact plane_split3_associator_0 j k
  · exact plane_split3_associator_1 j k
  · exact plane_split3_associator_2 j k

theorem plane_split3_associative_and_sig :
    isAssociativeThreePlane planeSplit3 ∧
    (∀ i j : Fin 3,
      zornBilin44 (planeSplit3 i) (planeSplit3 j) =
        if i = j then (if i = 0 then 1 else -1) else 0) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc i
    have ha := congrArg ZornVectorMatrix.a hc
    have hv := congrArg (fun z : ZornVectorMatrix ℝ => z.v 0) hc
    have hw := congrArg (fun z : ZornVectorMatrix ℝ => z.w 0) hc
    simp [planeSplit3, zornCdBasis, cdToZorn, SplitOctonionCD.basis, Fin.sum_univ_three] at ha hv hw
    fin_cases i <;> (dsimp; linarith)
  · intro i; fin_cases i <;>
      simp [planeSplit3, zornCdBasis, cdToZorn, SplitOctonionCD.basis, ZornVectorMatrix.trace]
  · intro i j
    have hmem (k : Fin 3) : planeSplit3 k ∈ Submodule.span ℝ (Set.range planeSplit3) :=
      Submodule.subset_span ⟨k, rfl⟩
    fin_cases i <;> fin_cases j <;> dsimp <;>
      first
      | (rw [show zornCommutator (planeSplit3 0) (planeSplit3 0) = 0 by simp [zornCommutator]]; exact Submodule.zero_mem _)
      | (rw [show zornCommutator (planeSplit3 1) (planeSplit3 1) = 0 by simp [zornCommutator]]; exact Submodule.zero_mem _)
      | (rw [show zornCommutator (planeSplit3 2) (planeSplit3 2) = 0 by simp [zornCommutator]]; exact Submodule.zero_mem _)
      | (have h01 : zornCommutator (planeSplit3 0) (planeSplit3 1) = (2 : ℝ) • planeSplit3 2 := by
           ext r
           · simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_a, zorn_smul_a, planeSplit3, zorn_cd_basis_1, zorn_cd_basis_4, zorn_cd_basis_5, ZornVec3.dot, Fin.sum_univ_three]
           · fin_cases r <;> dsimp <;> simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_v, zorn_smul_v, planeSplit3, zorn_cd_basis_1, zorn_cd_basis_4, zorn_cd_basis_5, ZornVec3.cross, Fin.sum_univ_three] <;> norm_num
           · fin_cases r <;> dsimp <;> simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_w, zorn_smul_w, planeSplit3, zorn_cd_basis_1, zorn_cd_basis_4, zorn_cd_basis_5, ZornVec3.cross, Fin.sum_univ_three] <;> norm_num
           · simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_b, zorn_smul_b, planeSplit3, zorn_cd_basis_1, zorn_cd_basis_4, zorn_cd_basis_5, ZornVec3.dot, Fin.sum_univ_three]
         rw [h01]; exact Submodule.smul_mem _ _ (hmem 2))
      | (have h10 : zornCommutator (planeSplit3 1) (planeSplit3 0) = (-2 : ℝ) • planeSplit3 2 := by
           ext r
           · simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_a, zorn_smul_a, zorn_neg_a, ZornVectorMatrix.smul, ZornVectorMatrix.neg, planeSplit3, zorn_cd_basis_1, zorn_cd_basis_4, zorn_cd_basis_5, ZornVec3.dot, Fin.sum_univ_three]
           · fin_cases r <;> dsimp <;> simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_v, zorn_smul_v, zorn_neg_v, ZornVectorMatrix.smul, ZornVectorMatrix.neg, planeSplit3, zorn_cd_basis_1, zorn_cd_basis_4, zorn_cd_basis_5, ZornVec3.cross, Fin.sum_univ_three] <;> norm_num
           · fin_cases r <;> dsimp <;> simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_w, zorn_smul_w, zorn_neg_w, ZornVectorMatrix.smul, ZornVectorMatrix.neg, planeSplit3, zorn_cd_basis_1, zorn_cd_basis_4, zorn_cd_basis_5, ZornVec3.cross, Fin.sum_univ_three] <;> norm_num
           · simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_b, zorn_smul_b, zorn_neg_b, ZornVectorMatrix.smul, ZornVectorMatrix.neg, planeSplit3, zorn_cd_basis_1, zorn_cd_basis_4, zorn_cd_basis_5, ZornVec3.dot, Fin.sum_univ_three]
         rw [h10]; exact Submodule.smul_mem _ _ (hmem 2))
      | (have h12 : zornCommutator (planeSplit3 1) (planeSplit3 2) = (-2 : ℝ) • planeSplit3 0 := by
           ext r
           · simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_a, zorn_smul_a, zorn_neg_a, ZornVectorMatrix.smul, ZornVectorMatrix.neg, planeSplit3, zorn_cd_basis_1, zorn_cd_basis_4, zorn_cd_basis_5, ZornVec3.dot, Fin.sum_univ_three]
           · fin_cases r <;> dsimp <;> simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_v, zorn_smul_v, zorn_neg_v, ZornVectorMatrix.smul, ZornVectorMatrix.neg, planeSplit3, zorn_cd_basis_1, zorn_cd_basis_4, zorn_cd_basis_5, ZornVec3.cross, Fin.sum_univ_three] <;> norm_num
           · fin_cases r <;> dsimp <;> simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_w, zorn_smul_w, zorn_neg_w, ZornVectorMatrix.smul, ZornVectorMatrix.neg, planeSplit3, zorn_cd_basis_1, zorn_cd_basis_4, zorn_cd_basis_5, ZornVec3.cross, Fin.sum_univ_three] <;> norm_num
           · simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_b, zorn_smul_b, zorn_neg_b, ZornVectorMatrix.smul, ZornVectorMatrix.neg, planeSplit3, zorn_cd_basis_1, zorn_cd_basis_4, zorn_cd_basis_5, ZornVec3.dot, Fin.sum_univ_three]
         rw [h12]; exact Submodule.smul_mem _ _ (hmem 0))
      | (have h21 : zornCommutator (planeSplit3 2) (planeSplit3 1) = (2 : ℝ) • planeSplit3 0 := by
           ext r
           · simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_a, zorn_smul_a, planeSplit3, zorn_cd_basis_1, zorn_cd_basis_4, zorn_cd_basis_5, ZornVec3.dot, Fin.sum_univ_three]
           · fin_cases r <;> dsimp <;> simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_v, zorn_smul_v, planeSplit3, zorn_cd_basis_1, zorn_cd_basis_4, zorn_cd_basis_5, ZornVec3.cross, Fin.sum_univ_three] <;> norm_num
           · fin_cases r <;> dsimp <;> simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_w, zorn_smul_w, planeSplit3, zorn_cd_basis_1, zorn_cd_basis_4, zorn_cd_basis_5, ZornVec3.cross, Fin.sum_univ_three] <;> norm_num
           · simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_b, zorn_smul_b, planeSplit3, zorn_cd_basis_1, zorn_cd_basis_4, zorn_cd_basis_5, ZornVec3.dot, Fin.sum_univ_three]
         rw [h21]; exact Submodule.smul_mem _ _ (hmem 0))
      | (have h20 : zornCommutator (planeSplit3 2) (planeSplit3 0) = (2 : ℝ) • planeSplit3 1 := by
           ext r
           · simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_a, zorn_smul_a, planeSplit3, zorn_cd_basis_1, zorn_cd_basis_4, zorn_cd_basis_5, ZornVec3.dot, Fin.sum_univ_three]; norm_num
           · fin_cases r <;> dsimp <;> simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_v, zorn_smul_v, planeSplit3, zorn_cd_basis_1, zorn_cd_basis_4, zorn_cd_basis_5, ZornVec3.cross, Fin.sum_univ_three]
           · fin_cases r <;> dsimp <;> simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_w, zorn_smul_w, planeSplit3, zorn_cd_basis_1, zorn_cd_basis_4, zorn_cd_basis_5, ZornVec3.cross, Fin.sum_univ_three]
           · simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_b, zorn_smul_b, planeSplit3, zorn_cd_basis_1, zorn_cd_basis_4, zorn_cd_basis_5, ZornVec3.dot, Fin.sum_univ_three]; norm_num
         rw [h20]; exact Submodule.smul_mem _ _ (hmem 1))
      | (have h02 : zornCommutator (planeSplit3 0) (planeSplit3 2) = (-2 : ℝ) • planeSplit3 1 := by
           ext r
           · simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_a, zorn_smul_a, zorn_neg_a, ZornVectorMatrix.smul, ZornVectorMatrix.neg, planeSplit3, zorn_cd_basis_1, zorn_cd_basis_4, zorn_cd_basis_5, ZornVec3.dot, Fin.sum_univ_three]; norm_num
           · fin_cases r <;> dsimp <;> simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_v, zorn_smul_v, zorn_neg_v, ZornVectorMatrix.smul, ZornVectorMatrix.neg, planeSplit3, zorn_cd_basis_1, zorn_cd_basis_4, zorn_cd_basis_5, ZornVec3.cross, Fin.sum_univ_three]
           · fin_cases r <;> dsimp <;> simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_w, zorn_smul_w, zorn_neg_w, ZornVectorMatrix.smul, ZornVectorMatrix.neg, planeSplit3, zorn_cd_basis_1, zorn_cd_basis_4, zorn_cd_basis_5, ZornVec3.cross, Fin.sum_univ_three]
           · simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_b, zorn_smul_b, zorn_neg_b, ZornVectorMatrix.smul, ZornVectorMatrix.neg, planeSplit3, zorn_cd_basis_1, zorn_cd_basis_4, zorn_cd_basis_5, ZornVec3.dot, Fin.sum_univ_three]; norm_num
         rw [h02]; exact Submodule.smul_mem _ _ (hmem 1))
  · exact plane_split3_associator
  · intro i j; fin_cases i <;> fin_cases j <;> dsimp <;>
      simp [planeSplit3, zornCdBasis, cdToZorn, SplitOctonionCD.basis, zorn_bilin44_eq_coord,
        ZornVec3.dot, Fin.sum_univ_three] <;> norm_num

private theorem plane_split3_pointwise_iff (M : Sl3) (p q : ZornVec3 ℝ) :
    splitDer M p q ∈ pointwiseStab planeSplit3 ↔
      M.1 0 0 = 0 ∧ M.1 0 1 = 0 ∧ M.1 0 2 = 0 ∧ M.1 1 0 = 0 ∧ M.1 2 0 = 0 ∧
      p = 0 ∧ q = 0 := by
  constructor
  · intro h
    have h1 := h 1
    have h0 := h 0
    have h1' : splitDer M p q ∈ stabDer imE4.1 := h1
    obtain ⟨hp, hq⟩ := (stab_e4_coords_iff M p q).mp h1'
    subst hp; subst hq
    have hv0 := congrArg (fun z : ZornVectorMatrix ℝ => z.v 0) h0
    have hv1 := congrArg (fun z : ZornVectorMatrix ℝ => z.v 1) h0
    have hv2 := congrArg (fun z : ZornVectorMatrix ℝ => z.v 2) h0
    have hw1 := congrArg (fun z : ZornVectorMatrix ℝ => z.w 1) h0
    have hw2 := congrArg (fun z : ZornVectorMatrix ℝ => z.w 2) h0
    simp [zornDerEval, splitDer, planeSplit3, zornCdBasis, cdToZorn, SplitOctonionCD.basis,
      splitDerivation_apply, matrixAction, offDiagonalAction, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three] at hv0 hv1 hv2 hw1 hw2
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, rfl, rfl⟩
  · rintro ⟨h00, h01, h02, h10, h20, rfl, rfl⟩ i
    fin_cases i <;>
    · ext r
      · simp [zornDerEval, splitDer, planeSplit3, zornCdBasis, cdToZorn, SplitOctonionCD.basis,
          splitDerivation_apply, matrixAction, offDiagonalAction, ZornVec3.dot]
      · fin_cases r <;>
          simp [zornDerEval, splitDer, planeSplit3, zornCdBasis, cdToZorn, SplitOctonionCD.basis,
            splitDerivation_apply, matrixAction, offDiagonalAction, Matrix.mulVec, dotProduct,
            ZornVec3.cross, Fin.sum_univ_three, h00, h01, h02, h10, h20]
      · fin_cases r <;>
          simp [zornDerEval, splitDer, planeSplit3, zornCdBasis, cdToZorn, SplitOctonionCD.basis,
            splitDerivation_apply, matrixAction, offDiagonalAction, Matrix.mulVec, dotProduct,
            ZornVec3.cross, Fin.sum_univ_three, h00, h01, h02, h10, h20]
      · simp [zornDerEval, splitDer, planeSplit3, zornCdBasis, cdToZorn, SplitOctonionCD.basis,
          splitDerivation_apply, matrixAction, offDiagonalAction, ZornVec3.dot]

private def sl2ToSl3 (A : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) : Sl3 :=
  ⟨!![0, 0, 0; 0, A.1 0 0, A.1 0 1; 0, A.1 1 0, A.1 1 1], by
    have htr : A.1 0 0 + A.1 1 1 = 0 := by
      have h := A.2; change Matrix.trace A.1 = 0 at h
      unfold Matrix.trace Matrix.diag at h
      simp [Fin.sum_univ_two] at h
      exact h
    change Matrix.trace !![0, 0, 0; 0, A.1 0 0, A.1 0 1; 0, A.1 1 0, A.1 1 1] = 0
    unfold Matrix.trace Matrix.diag
    simp [Fin.sum_univ_three]
    exact htr⟩

def planeSplit3PointwiseEquivSl2 :
    pointwiseStab planeSplit3 ≃ₗ⁅ℝ⁆ LieAlgebra.SpecialLinear.sl (Fin 2) ℝ where
  toFun D :=
    let M := (paramToSl3 (canonicalParameterLinearEquiv.symm D.1)).1
    ⟨!![M 1 1, M 1 2; M 2 1, -M 1 1], by
      change Matrix.trace !![M 1 1, M 1 2; M 2 1, -M 1 1] = 0
      unfold Matrix.trace Matrix.diag
      simp [Fin.sum_univ_two]⟩
  invFun A :=
    let M := sl2ToSl3 A
    ⟨splitDer M 0 0, (plane_split3_pointwise_iff M 0 0).mpr
      ⟨by simp [M, sl2ToSl3], by simp [M, sl2ToSl3], by simp [M, sl2ToSl3],
       by simp [M, sl2ToSl3], by simp [M, sl2ToSl3], rfl, rfl⟩⟩
  left_inv D := by
    apply Subtype.ext
    obtain ⟨M, p, q, hD⟩ := split_der_surjective D.1
    obtain ⟨h00, h01, h02, h10, h20, rfl, rfl⟩ :=
      (plane_split3_pointwise_iff M p q).mp (hD ▸ D.2)
    have h22 : M.1 2 2 = -M.1 1 1 := by
      have htr := M.2; change Matrix.trace M.1 = 0 at htr
      simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three, h00] at htr; linarith
    have hpr : canonicalParameterLinearEquiv.symm D.1 = splitToParam M 0 0 := by
      rw [hD, split_der_eq_canonical_param, LinearEquiv.symm_apply_apply]
    have hM' := (param_to_split_to_param M 0 0).1
    rw [← hpr] at hM'
    rw [hD]
    dsimp only [sl2ToSl3]
    rw [hM']
    congr 1
    apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;>
      simp [h00, h01, h02, h10, h20, h22]
  right_inv A := by
    apply Subtype.ext
    dsimp only
    let M := sl2ToSl3 A
    have hM' : (paramToSl3 (canonicalParameterLinearEquiv.symm (splitDer M 0 0))).1 = M.1 := by
      rw [split_der_eq_canonical_param, LinearEquiv.symm_apply_apply]
      exact congrArg Subtype.val (param_to_split_to_param M 0 0).1
    change !![(paramToSl3 (canonicalParameterLinearEquiv.symm (splitDer M 0 0))).1 1 1,
        (paramToSl3 (canonicalParameterLinearEquiv.symm (splitDer M 0 0))).1 1 2;
        (paramToSl3 (canonicalParameterLinearEquiv.symm (splitDer M 0 0))).1 2 1,
        -(paramToSl3 (canonicalParameterLinearEquiv.symm (splitDer M 0 0))).1 1 1] = A.1
    rw [hM']
    have h11 : A.1 1 1 = -A.1 0 0 := by
      have htr := A.2; change Matrix.trace A.1 = 0 at htr
      simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two] at htr; linarith
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, sl2ToSl3, h11]
  map_add' D E := by
    apply Subtype.ext
    have haddM := param_to_sl3_add (canonicalParameterLinearEquiv.symm D.1)
      (canonicalParameterLinearEquiv.symm E.1)
    ext i j; fin_cases i <;> fin_cases j <;> simp [haddM] <;> ring
  map_smul' r D := by
    apply Subtype.ext
    have hsmulM := param_to_sl3_smul r (canonicalParameterLinearEquiv.symm D.1)
    ext i j; fin_cases i <;> fin_cases j <;> simp [hsmulM] <;> ring
  map_lie' {D E} := by
    apply Subtype.ext
    obtain ⟨M, p, q, hD⟩ := split_der_surjective D.1
    obtain ⟨N, r, s, hE⟩ := split_der_surjective E.1
    obtain ⟨hM00, hM01, hM02, hM10, hM20, rfl, rfl⟩ :=
      (plane_split3_pointwise_iff M p q).mp (hD ▸ D.2)
    obtain ⟨hN00, hN01, hN02, hN10, hN20, rfl, rfl⟩ :=
      (plane_split3_pointwise_iff N r s).mp (hE ▸ E.2)
    have hM22 : M.1 2 2 = -M.1 1 1 := by
      have htr := M.2; change Matrix.trace M.1 = 0 at htr
      simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three, hM00] at htr; linarith
    have hN22 : N.1 2 2 = -N.1 1 1 := by
      have htr := N.2; change Matrix.trace N.1 = 0 at htr
      simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three, hN00] at htr; linarith
    have hprD : canonicalParameterLinearEquiv.symm D.1 = splitToParam M 0 0 := by
      rw [hD, split_der_eq_canonical_param, LinearEquiv.symm_apply_apply]
    have hprE : canonicalParameterLinearEquiv.symm E.1 = splitToParam N 0 0 := by
      rw [hE, split_der_eq_canonical_param, LinearEquiv.symm_apply_apply]
    have hbr : canonicalParameterLinearEquiv.symm (⁅D, E⁆ : pointwiseStab planeSplit3).1 =
        splitToParam (splitBracketMatrix M N 0 0 0 0) 0 0 := by
      change canonicalParameterLinearEquiv.symm ⁅D.1, E.1⁆ = _
      have hcr : ZornVec3.cross (0 : ZornVec3 ℝ) 0 = 0 := by
        ext k; fin_cases k <;> simp [ZornVec3.cross]
      rw [hD, hE, split_der_bracket, hcr]
      simp only [Matrix.mulVec_zero, _root_.sub_zero, _root_.smul_zero, _root_.neg_zero,
        _root_.add_zero, split_der_eq_canonical_param, LinearEquiv.symm_apply_apply]
    dsimp only
    rw [hbr, hprD, hprE, (param_to_split_to_param M 0 0).1, (param_to_split_to_param N 0 0).1,
      (param_to_split_to_param (splitBracketMatrix M N 0 0 0 0) 0 0).1]
    change _ = _ * _ - _ * _
    ext i j; fin_cases i <;> fin_cases j <;> dsimp <;>
      simp [splitBracketMatrix, Matrix.mul_apply, Fin.sum_univ_three,
        hM01, hM02, hM10, hM20, hM22, hN01, hN02, hN10, hN20, hN22] <;>
      ring

def sl2EquivSo21 : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ ≃ₗ⁅ℝ⁆ so21Subalgebra where
  toFun A :=
    let k := A.1 0 1 - A.1 1 0
    let b1 := A.1 0 1 + A.1 1 0
    let b2 := A.1 0 0 - A.1 1 1
    ⟨!![0, b1, b2; b1, 0, -k; b2, k, 0], by
      change !![0, b1, b2; b1, 0, -k; b2, k, 0]ᵀ * eta21Mat +
        eta21Mat * !![0, b1, b2; b1, 0, -k; b2, k, 0] = 0
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [eta21Mat, Matrix.mul_apply, Fin.sum_univ_three]⟩
  invFun M :=
    let a := (1 / 2 : ℝ) * M.1 0 2
    let b := (1 / 2 : ℝ) * (M.1 0 1 + M.1 2 1)
    let c := (1 / 2 : ℝ) * (M.1 0 1 - M.1 2 1)
    ⟨!![a, b; c, -a], by
      change Matrix.trace !![a, b; c, -a] = 0
      unfold Matrix.trace Matrix.diag
      simp [Fin.sum_univ_two]⟩
  left_inv A := by
    apply Subtype.ext
    have h11 : A.1 1 1 = -A.1 0 0 := by
      have htr := A.2; change Matrix.trace A.1 = 0 at htr
      simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two] at htr; linarith
    ext i j; fin_cases i <;> fin_cases j <;> simp [h11] <;> ring
  right_inv M := by
    apply Subtype.ext
    have hskew : M.1ᵀ * eta21Mat + eta21Mat * M.1 = 0 := M.2
    have h00' := congrFun (congrFun hskew 0) 0
    have h11' := congrFun (congrFun hskew 1) 1
    have h22' := congrFun (congrFun hskew 2) 2
    have h01' := congrFun (congrFun hskew 0) 1
    have h02' := congrFun (congrFun hskew 0) 2
    have h12' := congrFun (congrFun hskew 1) 2
    simp [eta21Mat, Matrix.mul_apply, Fin.sum_univ_three] at h00' h11' h22' h01' h02' h12'
    have h00 : M.1 0 0 = 0 := by linarith
    have h11 : M.1 1 1 = 0 := by linarith
    have h22 : M.1 2 2 = 0 := by linarith
    have h10 : M.1 1 0 = M.1 0 1 := by linarith
    have h20 : M.1 2 0 = M.1 0 2 := by linarith
    have h12 : M.1 1 2 = -M.1 2 1 := by linarith
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [h00, h11, h22, h10, h20, h12] <;> ring
  map_add' A B := by
    apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  map_smul' r A := by
    apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  map_lie' {A B} := by
    apply Subtype.ext
    have hA11 : A.1 1 1 = -A.1 0 0 := by
      have htr := A.2; change Matrix.trace A.1 = 0 at htr
      simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two] at htr; linarith
    have hB11 : B.1 1 1 = -B.1 0 0 := by
      have htr := B.2; change Matrix.trace B.1 = 0 at htr
      simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two] at htr; linarith
    have hbr : (⁅A, B⁆).1 = A.1 * B.1 - B.1 * A.1 := rfl
    change _ = _ * _ - _ * _
    simp only [hbr, Matrix.sub_apply]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hA11, hB11] <;>
      ring

def planeSplit3PointwiseEquivSo21 : pointwiseStab planeSplit3 ≃ₗ⁅ℝ⁆ so21Subalgebra :=
  planeSplit3PointwiseEquivSl2.trans sl2EquivSo21

theorem plane_split3_dimensions :
    Module.finrank ℝ (pointwiseStab planeSplit3) = 3 ∧
    Module.finrank ℝ (setwiseStab (Submodule.span ℝ (Set.range planeSplit3))) = 6 := by
  have hmem (x : ZornVectorMatrix ℝ) :
      x ∈ Submodule.span ℝ (Set.range planeSplit3) ↔
        x.b = -x.a ∧ x.v 1 = 0 ∧ x.v 2 = 0 ∧ x.w 1 = 0 ∧ x.w 2 = 0 := by
    constructor
    · intro hx
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨i, rfl⟩
        fin_cases i <;> simp [planeSplit3, zornCdBasis, cdToZorn, SplitOctonionCD.basis]
      · simp
      · rintro u v _ _ ⟨hb1, hv11, hv12, hw11, hw12⟩ ⟨hb2, hv21, hv22, hw21, hw22⟩
        exact ⟨by simp [hb1, hb2]; ring, by simp [hv11, hv21], by simp [hv12, hv22],
          by simp [hw11, hw21], by simp [hw12, hw22]⟩
      · rintro r u _ ⟨hb, hv1, hv2, hw1, hw2⟩
        exact ⟨by simp [hb], by simp [hv1], by simp [hv2],
          by simp [hw1], by simp [hw2]⟩
    · rintro ⟨hb, hv1, hv2, hw1, hw2⟩
      have hx : x = x.a • planeSplit3 1 +
          ((x.w 0 - x.v 0) / 2) • planeSplit3 0 +
          ((x.w 0 + x.v 0) / 2) • planeSplit3 2 := by
        ext k
        · simp [planeSplit3, zornCdBasis, cdToZorn, SplitOctonionCD.basis]
        · fin_cases k <;> dsimp <;>
            simp [planeSplit3, zorn_cd_basis_1, zorn_cd_basis_4, zorn_cd_basis_5, hv1, hv2] <;>
            ring
        · fin_cases k <;> dsimp <;>
            simp [planeSplit3, zorn_cd_basis_1, zorn_cd_basis_4, zorn_cd_basis_5, hw1, hw2] <;>
            ring
        · simp [planeSplit3, zorn_cd_basis_1, zorn_cd_basis_4, zorn_cd_basis_5, hb]
      rw [hx]
      exact Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))
  have hset_iff (M : Sl3) (p q : ZornVec3 ℝ) :
      splitDer M p q ∈ setwiseStab (Submodule.span ℝ (Set.range planeSplit3)) ↔
        M.1 0 1 = 0 ∧ M.1 0 2 = 0 ∧ M.1 1 0 = 0 ∧ M.1 2 0 = 0 ∧
        p 1 = 0 ∧ p 2 = 0 ∧ q 1 = 0 ∧ q 2 = 0 := by
    constructor
    · intro hset
      have h1 := (hmem _).mp (hset (planeSplit3 1) (Submodule.subset_span ⟨1, rfl⟩))
      have h0 := (hmem _).mp (hset (planeSplit3 0) (Submodule.subset_span ⟨0, rfl⟩))
      have h2 := (hmem _).mp (hset (planeSplit3 2) (Submodule.subset_span ⟨2, rfl⟩))
      simp [zornDerEval, splitDer, planeSplit3, zornCdBasis, cdToZorn, SplitOctonionCD.basis,
        splitDerivation_apply, matrixAction, offDiagonalAction, Matrix.mulVec, dotProduct,
        ZornVec3.cross, Fin.sum_univ_three] at h1 h0 h2
      refine ⟨by linarith, by linarith, by linarith, by linarith,
        by linarith, by linarith, by linarith, by linarith⟩
    · rintro ⟨h01, h02, h10, h20, hp1, hp2, hq1, hq2⟩ x hx
      obtain ⟨hb, hv1, hv2, hw1, hw2⟩ := (hmem x).mp hx
      rw [hmem]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [zornDerEval, splitDer, splitDerivation_apply, matrixAction, offDiagonalAction,
          Matrix.mulVec, dotProduct, ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three,
          hb, hv1, hv2, hw1, hw2, h01, h02, h10, h20, hp1, hp2, hq1, hq2]
  let eSet : setwiseStab (Submodule.span ℝ (Set.range planeSplit3)) ≃ₗ[ℝ] (Fin 6 → ℝ) :=
    { toFun := fun D =>
        let pr := canonicalParameterLinearEquiv.symm D.1
        let M := (paramToSl3 pr).1
        ![M 0 0, M 1 1, M 1 2, M 2 1, paramToP pr 0, paramToQ pr 0]
      invFun := fun v =>
        let M : Sl3 := ⟨!![v 0, 0, 0; 0, v 1, v 2; 0, v 3, -v 0 - v 1], by
          change Matrix.trace !![v 0, 0, 0; 0, v 1, v 2; 0, v 3, -v 0 - v 1] = 0
          unfold Matrix.trace Matrix.diag
          simp [Fin.sum_univ_three]⟩
        let p : ZornVec3 ℝ := ![v 4, 0, 0]
        let q : ZornVec3 ℝ := ![v 5, 0, 0]
        ⟨splitDer M p q, (hset_iff M p q).mpr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
      left_inv := fun D => by
        apply Subtype.ext
        obtain ⟨M, p, q, hD⟩ := split_der_surjective D.1
        obtain ⟨h01, h02, h10, h20, hp1, hp2, hq1, hq2⟩ := (hset_iff M p q).mp (hD ▸ D.2)
        have h22 : M.1 2 2 = -M.1 0 0 - M.1 1 1 := by
          have h := M.2; change Matrix.trace M.1 = 0 at h
          simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three] at h; linarith
        have hpr : canonicalParameterLinearEquiv.symm D.1 = splitToParam M p q := by
          rw [hD, split_der_eq_canonical_param, LinearEquiv.symm_apply_apply]
        dsimp only
        rw [hpr, (param_to_split_to_param M p q).1, (param_to_split_to_param M p q).2.1,
          (param_to_split_to_param M p q).2.2, hD]
        congr 1
        · apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;>
            simp [h01, h02, h10, h20, h22]
        · ext i; fin_cases i <;> simp [hp1, hp2]
        · ext i; fin_cases i <;> simp [hq1, hq2]
      right_inv := fun v => by
        dsimp only
        rw [split_der_eq_canonical_param, LinearEquiv.symm_apply_apply,
          (param_to_split_to_param _ _ _).1, (param_to_split_to_param _ _ _).2.1,
          (param_to_split_to_param _ _ _).2.2]
        funext i; fin_cases i <;> simp
      map_add' := fun D E => by
        have haddM := param_to_sl3_add (canonicalParameterLinearEquiv.symm D.1)
          (canonicalParameterLinearEquiv.symm E.1)
        have haddP := param_to_p_add (canonicalParameterLinearEquiv.symm D.1)
          (canonicalParameterLinearEquiv.symm E.1)
        have haddQ := param_to_q_add (canonicalParameterLinearEquiv.symm D.1)
          (canonicalParameterLinearEquiv.symm E.1)
        funext i; fin_cases i <;> simp [haddM, haddP, haddQ]
      map_smul' := fun r D => by
        have hsmulM := param_to_sl3_smul r (canonicalParameterLinearEquiv.symm D.1)
        have hsmulP := param_to_p_smul r (canonicalParameterLinearEquiv.symm D.1)
        have hsmulQ := param_to_q_smul r (canonicalParameterLinearEquiv.symm D.1)
        funext i; fin_cases i <;> simp [hsmulM, hsmulP, hsmulQ] }
  refine ⟨?_, ?_⟩
  · rw [planeSplit3PointwiseEquivSl2.toLinearEquiv.finrank_eq]
    let eSl2 : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ ≃ₗ[ℝ] (Fin 3 → ℝ) :=
      { toFun := fun A => ![A.1 0 0, A.1 0 1, A.1 1 0]
        invFun := fun v => ⟨!![v 0, v 1; v 2, -v 0], by
          change Matrix.trace !![v 0, v 1; v 2, -v 0] = 0
          unfold Matrix.trace Matrix.diag
          simp [Fin.sum_univ_two]⟩
        left_inv := fun A => by
          apply Subtype.ext
          have h11 : A.1 1 1 = -A.1 0 0 := by
            have h := A.2; change Matrix.trace A.1 = 0 at h
            simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two] at h; linarith
          ext i j; fin_cases i <;> fin_cases j <;> simp [h11]
        right_inv := fun v => by funext i; fin_cases i <;> simp
        map_add' := fun A B => by funext i; fin_cases i <;> simp
        map_smul' := fun r A => by funext i; fin_cases i <;> simp }
    rw [eSl2.finrank_eq]
    simp
  · rw [eSet.finrank_eq]
    simp

theorem candidate_mix3_refutation :
    candidateMix3 0 * candidateMix3 1 = zornCdBasis 3 - zornCdBasis 6 ∧
    candidateMix3 0 * candidateMix3 1 ∉
      Submodule.span ℝ ({ZornVectorMatrix.one} ∪ Set.range candidateMix3) ∧
    zornCommutator (candidateMix3 0) (candidateMix3 1) ∉
      Submodule.span ℝ (Set.range candidateMix3) ∧
    SplitOctonionZornCore.zornAssociator (candidateMix3 0) (candidateMix3 1) (candidateMix3 2) ≠ 0 ∧
    ¬ isAssociativeThreePlane candidateMix3 := by
  have hmul : candidateMix3 0 * candidateMix3 1 = zornCdBasis 3 - zornCdBasis 6 := by
    ext i
    · simp [candidateMix3, zornCdBasis, cdToZorn, SplitOctonionCD.basis, ZornVectorMatrix.mul,
        zorn_sub_a, ZornVec3.dot, Fin.sum_univ_three]
    · fin_cases i <;>
        simp [candidateMix3, zornCdBasis, cdToZorn, SplitOctonionCD.basis, ZornVectorMatrix.mul,
          zorn_sub_v, ZornVec3.cross] <;>
        norm_num
    · fin_cases i <;>
        simp [candidateMix3, zornCdBasis, cdToZorn, SplitOctonionCD.basis, ZornVectorMatrix.mul,
          zorn_sub_w, ZornVec3.cross] <;>
        norm_num
    · simp [candidateMix3, zornCdBasis, cdToZorn, SplitOctonionCD.basis, ZornVectorMatrix.mul,
        zorn_sub_b, ZornVec3.dot, Fin.sum_univ_three]
  have hspan_inv (x : ZornVectorMatrix ℝ)
      (hx : x ∈ Submodule.span ℝ ({ZornVectorMatrix.one} ∪ Set.range candidateMix3)) :
      x.v 1 + x.w 1 = 0 := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro y (rfl | ⟨i, rfl⟩)
      · simp [ZornVectorMatrix.one]
      · fin_cases i <;>
          simp [candidateMix3, zornCdBasis, cdToZorn, SplitOctonionCD.basis]
    · simp
    · intro u v _ _ hu hv
      change (u.v 1 + v.v 1) + (u.w 1 + v.w 1) = 0
      linarith
    · intro r u _ hu
      change r * u.v 1 + r * u.w 1 = 0
      rw [← _root_.mul_add, hu, MulZeroClass.mul_zero]
  have hnot1 : candidateMix3 0 * candidateMix3 1 ∉
      Submodule.span ℝ ({ZornVectorMatrix.one} ∪ Set.range candidateMix3) := by
    intro hmem
    have h0 := hspan_inv _ hmem
    rw [hmul] at h0
    simp [zorn_sub_v, zorn_sub_w, zornCdBasis, cdToZorn, SplitOctonionCD.basis] at h0
  have hnot2 : zornCommutator (candidateMix3 0) (candidateMix3 1) ∉
      Submodule.span ℝ (Set.range candidateMix3) := by
    intro hmem
    have hle : Submodule.span ℝ (Set.range candidateMix3) ≤
        Submodule.span ℝ ({ZornVectorMatrix.one} ∪ Set.range candidateMix3) :=
      Submodule.span_mono Set.subset_union_right
    have h0 := hspan_inv _ (hle hmem)
    simp [zornCommutator, zorn_sub_v, zorn_sub_w, candidateMix3, zornCdBasis, cdToZorn,
      SplitOctonionCD.basis, ZornVectorMatrix.mul, ZornVec3.cross] at h0
    norm_num at h0
  have hassoc : SplitOctonionZornCore.zornAssociator (candidateMix3 0) (candidateMix3 1) (candidateMix3 2) ≠ 0 := by
    intro h0
    have hv := congrArg (fun z : ZornVectorMatrix ℝ => z.v 0) h0
    simp [SplitOctonionZornCore.zornAssociator, zorn_sub_v, candidateMix3, zornCdBasis, cdToZorn,
      SplitOctonionCD.basis, ZornVectorMatrix.mul, ZornVec3.dot, ZornVec3.cross,
      Fin.sum_univ_three] at hv
  exact ⟨hmul, hnot1, hnot2, hassoc, fun h => hnot2 (h.2.2.1 0 1)⟩

private theorem plane_deg_pos_0 : planeDegPos 0 = ⟨0, ![-1, 0, 0], ![1, 0, 0], 0⟩ := by
  simpa [planeDegPos] using zorn_cd_basis_1

private theorem plane_deg_pos_1 : planeDegPos 1 = ⟨0, ![0, 0, 0], ![0, 2, 0], 0⟩ := by
  ext i
  · simp [planeDegPos, zorn_add_a, zorn_cd_basis_2, zorn_cd_basis_6]
  · fin_cases i <;> dsimp <;> simp [planeDegPos, zorn_add_v, zorn_cd_basis_2, zorn_cd_basis_6]
  · fin_cases i <;> dsimp <;> simp [planeDegPos, zorn_add_w, zorn_cd_basis_2, zorn_cd_basis_6] <;> norm_num
  · simp [planeDegPos, zorn_add_b, zorn_cd_basis_2, zorn_cd_basis_6]

private theorem plane_deg_pos_2 : planeDegPos 2 = ⟨0, ![0, 0, -2], ![0, 0, 0], 0⟩ := by
  ext i
  · simp [planeDegPos, zorn_sub_a, zorn_cd_basis_3, zorn_cd_basis_7]
  · fin_cases i <;> dsimp <;> simp [planeDegPos, zorn_sub_v, zorn_cd_basis_3, zorn_cd_basis_7] <;> norm_num
  · fin_cases i <;> dsimp <;> simp [planeDegPos, zorn_sub_w, zorn_cd_basis_3, zorn_cd_basis_7]
  · simp [planeDegPos, zorn_sub_b, zorn_cd_basis_3, zorn_cd_basis_7]

private theorem plane_deg_pos_associator_0 (j k : Fin 3) :
    _root_.InfoGeometry.PureMath.SplitOctonionZornCore.zornAssociator
      (planeDegPos 0) (planeDegPos j) (planeDegPos k) = 0 := by
  fin_cases j <;> fin_cases k <;> dsimp <;>
    (ext r
     · simp [SplitOctonionZornCore.zornAssociator, ZornVectorMatrix.mul, zorn_sub_a,
         plane_deg_pos_0, plane_deg_pos_1, plane_deg_pos_2, ZornVec3.dot, ZornVec3.cross,
         Fin.sum_univ_three]
     · fin_cases r <;> dsimp <;>
         simp [SplitOctonionZornCore.zornAssociator, ZornVectorMatrix.mul, zorn_sub_v,
           plane_deg_pos_0, plane_deg_pos_1, plane_deg_pos_2, ZornVec3.dot, ZornVec3.cross,
           Fin.sum_univ_three]
     · fin_cases r <;> dsimp <;>
         simp [SplitOctonionZornCore.zornAssociator, ZornVectorMatrix.mul, zorn_sub_w,
           plane_deg_pos_0, plane_deg_pos_1, plane_deg_pos_2, ZornVec3.dot, ZornVec3.cross,
           Fin.sum_univ_three]
     · simp [SplitOctonionZornCore.zornAssociator, ZornVectorMatrix.mul, zorn_sub_b,
         plane_deg_pos_0, plane_deg_pos_1, plane_deg_pos_2, ZornVec3.dot, ZornVec3.cross,
         Fin.sum_univ_three])

private theorem plane_deg_pos_associator_1 (j k : Fin 3) :
    _root_.InfoGeometry.PureMath.SplitOctonionZornCore.zornAssociator
      (planeDegPos 1) (planeDegPos j) (planeDegPos k) = 0 := by
  fin_cases j <;> fin_cases k <;> dsimp <;>
    (ext r
     · simp [SplitOctonionZornCore.zornAssociator, ZornVectorMatrix.mul, zorn_sub_a,
         plane_deg_pos_0, plane_deg_pos_1, plane_deg_pos_2, ZornVec3.dot, ZornVec3.cross,
         Fin.sum_univ_three]
     · fin_cases r <;> dsimp <;>
         simp [SplitOctonionZornCore.zornAssociator, ZornVectorMatrix.mul, zorn_sub_v,
           plane_deg_pos_0, plane_deg_pos_1, plane_deg_pos_2, ZornVec3.dot, ZornVec3.cross,
           Fin.sum_univ_three]
     · fin_cases r <;> dsimp <;>
         simp [SplitOctonionZornCore.zornAssociator, ZornVectorMatrix.mul, zorn_sub_w,
           plane_deg_pos_0, plane_deg_pos_1, plane_deg_pos_2, ZornVec3.dot, ZornVec3.cross,
           Fin.sum_univ_three]
     · simp [SplitOctonionZornCore.zornAssociator, ZornVectorMatrix.mul, zorn_sub_b,
         plane_deg_pos_0, plane_deg_pos_1, plane_deg_pos_2, ZornVec3.dot, ZornVec3.cross,
         Fin.sum_univ_three])

private theorem plane_deg_pos_associator_2 (j k : Fin 3) :
    _root_.InfoGeometry.PureMath.SplitOctonionZornCore.zornAssociator
      (planeDegPos 2) (planeDegPos j) (planeDegPos k) = 0 := by
  fin_cases j <;> fin_cases k <;> dsimp <;>
    (ext r
     · simp [SplitOctonionZornCore.zornAssociator, ZornVectorMatrix.mul, zorn_sub_a,
         plane_deg_pos_0, plane_deg_pos_1, plane_deg_pos_2, ZornVec3.dot, ZornVec3.cross,
         Fin.sum_univ_three]
     · fin_cases r <;> dsimp <;>
         simp [SplitOctonionZornCore.zornAssociator, ZornVectorMatrix.mul, zorn_sub_v,
           plane_deg_pos_0, plane_deg_pos_1, plane_deg_pos_2, ZornVec3.dot, ZornVec3.cross,
           Fin.sum_univ_three]
     · fin_cases r <;> dsimp <;>
         simp [SplitOctonionZornCore.zornAssociator, ZornVectorMatrix.mul, zorn_sub_w,
           plane_deg_pos_0, plane_deg_pos_1, plane_deg_pos_2, ZornVec3.dot, ZornVec3.cross,
           Fin.sum_univ_three]
     · simp [SplitOctonionZornCore.zornAssociator, ZornVectorMatrix.mul, zorn_sub_b,
         plane_deg_pos_0, plane_deg_pos_1, plane_deg_pos_2, ZornVec3.dot, ZornVec3.cross,
         Fin.sum_univ_three])

theorem plane_deg_pos_associative_and_gram :
    isAssociativeThreePlane planeDegPos ∧
    (∀ i j : Fin 3, zornBilin44 (planeDegPos i) (planeDegPos j) = if i = 0 ∧ j = 0 then 1 else 0) := by
  have hb1 : planeDegPos 1 = (2 : ℝ) • V 1 := by
    ext r; · simp [plane_deg_pos_1, V, zorn_smul_a]
    · fin_cases r <;> dsimp <;> simp [plane_deg_pos_1, V, ZornVec3.basis, zorn_smul_v]
    · fin_cases r <;> dsimp <;> simp [plane_deg_pos_1, V, ZornVec3.basis, zorn_smul_w] <;> norm_num
    · simp [plane_deg_pos_1, V, zorn_smul_b]
  have hb2 : planeDegPos 2 = (-2 : ℝ) • U 2 := by
    ext r; · simp [plane_deg_pos_2, U, zorn_smul_a, zorn_neg_a, ZornVectorMatrix.smul, ZornVectorMatrix.neg]
    · fin_cases r <;> dsimp <;> simp [plane_deg_pos_2, U, ZornVec3.basis, zorn_smul_v, zorn_neg_v, ZornVectorMatrix.smul, ZornVectorMatrix.neg] <;> norm_num
    · fin_cases r <;> dsimp <;> simp [plane_deg_pos_2, U, ZornVec3.basis, zorn_smul_w, zorn_neg_w, ZornVectorMatrix.smul, ZornVectorMatrix.neg]
    · simp [plane_deg_pos_2, U, zorn_smul_b, zorn_neg_b, ZornVectorMatrix.smul, ZornVectorMatrix.neg]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hv0 := congrArg (fun z : ZornVectorMatrix ℝ => z.v 0) hc
    have hw1 := congrArg (fun z : ZornVectorMatrix ℝ => z.w 1) hc
    have hv2 := congrArg (fun z : ZornVectorMatrix ℝ => z.v 2) hc
    simp [plane_deg_pos_0, plane_deg_pos_1, plane_deg_pos_2, Fin.sum_univ_three] at hv0 hw1 hv2
    fin_cases i <;> dsimp <;> linarith
  · intro i; fin_cases i <;> dsimp <;>
      simp [plane_deg_pos_0, plane_deg_pos_1, plane_deg_pos_2, ZornVectorMatrix.trace]
  · intro i j
    have hmem (k : Fin 3) : planeDegPos k ∈ Submodule.span ℝ (Set.range planeDegPos) :=
      Submodule.subset_span ⟨k, rfl⟩
    fin_cases i <;> fin_cases j <;> dsimp <;>
      first
      | (rw [show zornCommutator (planeDegPos 0) (planeDegPos 0) = 0 by simp [zornCommutator]]; exact Submodule.zero_mem _)
      | (rw [show zornCommutator (planeDegPos 1) (planeDegPos 1) = 0 by simp [zornCommutator]]; exact Submodule.zero_mem _)
      | (rw [show zornCommutator (planeDegPos 2) (planeDegPos 2) = 0 by simp [zornCommutator]]; exact Submodule.zero_mem _)
      | (have h01 : zornCommutator (planeDegPos 0) (planeDegPos 1) = (2 : ℝ) • planeDegPos 2 := by
           ext r; · simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_a, zorn_smul_a, plane_deg_pos_0, plane_deg_pos_1, plane_deg_pos_2, ZornVec3.dot, Fin.sum_univ_three]
           · fin_cases r <;> dsimp <;> simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_v, zorn_smul_v, plane_deg_pos_0, plane_deg_pos_1, plane_deg_pos_2, ZornVec3.cross] <;> norm_num
           · fin_cases r <;> dsimp <;> simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_w, zorn_smul_w, plane_deg_pos_0, plane_deg_pos_1, plane_deg_pos_2, ZornVec3.cross]
           · simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_b, zorn_smul_b, plane_deg_pos_0, plane_deg_pos_1, plane_deg_pos_2, ZornVec3.dot, Fin.sum_univ_three]
         rw [h01]; exact Submodule.smul_mem _ _ (hmem 2))
      | (have h10 : zornCommutator (planeDegPos 1) (planeDegPos 0) = (-2 : ℝ) • planeDegPos 2 := by
           ext r; · simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_a, zorn_smul_a, zorn_neg_a, ZornVectorMatrix.smul, ZornVectorMatrix.neg, plane_deg_pos_0, plane_deg_pos_1, plane_deg_pos_2, ZornVec3.dot, Fin.sum_univ_three]
           · fin_cases r <;> dsimp <;> simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_v, zorn_smul_v, zorn_neg_v, ZornVectorMatrix.smul, ZornVectorMatrix.neg, plane_deg_pos_0, plane_deg_pos_1, plane_deg_pos_2, ZornVec3.cross] <;> norm_num
           · fin_cases r <;> dsimp <;> simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_w, zorn_smul_w, zorn_neg_w, ZornVectorMatrix.smul, ZornVectorMatrix.neg, plane_deg_pos_0, plane_deg_pos_1, plane_deg_pos_2, ZornVec3.cross]
           · simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_b, zorn_smul_b, zorn_neg_b, ZornVectorMatrix.smul, ZornVectorMatrix.neg, plane_deg_pos_0, plane_deg_pos_1, plane_deg_pos_2, ZornVec3.dot, Fin.sum_univ_three]
         rw [h10]; exact Submodule.smul_mem _ _ (hmem 2))
      | (have h02 : zornCommutator (planeDegPos 0) (planeDegPos 2) = (-2 : ℝ) • planeDegPos 1 := by
           ext r; · simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_a, zorn_smul_a, zorn_neg_a, ZornVectorMatrix.smul, ZornVectorMatrix.neg, plane_deg_pos_0, plane_deg_pos_1, plane_deg_pos_2, ZornVec3.dot, Fin.sum_univ_three]
           · fin_cases r <;> dsimp <;> simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_v, zorn_smul_v, zorn_neg_v, ZornVectorMatrix.smul, ZornVectorMatrix.neg, plane_deg_pos_0, plane_deg_pos_1, plane_deg_pos_2, ZornVec3.cross]
           · fin_cases r <;> dsimp <;> simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_w, zorn_smul_w, zorn_neg_w, ZornVectorMatrix.smul, ZornVectorMatrix.neg, plane_deg_pos_0, plane_deg_pos_1, plane_deg_pos_2, ZornVec3.cross] <;> norm_num
           · simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_b, zorn_smul_b, zorn_neg_b, ZornVectorMatrix.smul, ZornVectorMatrix.neg, plane_deg_pos_0, plane_deg_pos_1, plane_deg_pos_2, ZornVec3.dot, Fin.sum_univ_three]
         rw [h02]; exact Submodule.smul_mem _ _ (hmem 1))
      | (have h20 : zornCommutator (planeDegPos 2) (planeDegPos 0) = (2 : ℝ) • planeDegPos 1 := by
           ext r; · simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_a, zorn_smul_a, plane_deg_pos_0, plane_deg_pos_1, plane_deg_pos_2, ZornVec3.dot, Fin.sum_univ_three]
           · fin_cases r <;> dsimp <;> simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_v, zorn_smul_v, plane_deg_pos_0, plane_deg_pos_1, plane_deg_pos_2, ZornVec3.cross]
           · fin_cases r <;> dsimp <;> simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_w, zorn_smul_w, plane_deg_pos_0, plane_deg_pos_1, plane_deg_pos_2, ZornVec3.cross] <;> norm_num
           · simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_b, zorn_smul_b, plane_deg_pos_0, plane_deg_pos_1, plane_deg_pos_2, ZornVec3.dot, Fin.sum_univ_three]
         rw [h20]; exact Submodule.smul_mem _ _ (hmem 1))
      | (have h12 : zornCommutator (planeDegPos 1) (planeDegPos 2) = 0 := by
           ext r; · simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_a, plane_deg_pos_0, plane_deg_pos_1, plane_deg_pos_2, ZornVec3.dot, Fin.sum_univ_three]
           · fin_cases r <;> dsimp <;> simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_v, plane_deg_pos_0, plane_deg_pos_1, plane_deg_pos_2, ZornVec3.cross]
           · fin_cases r <;> dsimp <;> simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_w, plane_deg_pos_0, plane_deg_pos_1, plane_deg_pos_2, ZornVec3.cross]
           · simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_b, plane_deg_pos_0, plane_deg_pos_1, plane_deg_pos_2, ZornVec3.dot, Fin.sum_univ_three]
         rw [h12]; exact Submodule.zero_mem _)
      | (have h21 : zornCommutator (planeDegPos 2) (planeDegPos 1) = 0 := by
           ext r; · simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_a, plane_deg_pos_0, plane_deg_pos_1, plane_deg_pos_2, ZornVec3.dot, Fin.sum_univ_three]
           · fin_cases r <;> dsimp <;> simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_v, plane_deg_pos_0, plane_deg_pos_1, plane_deg_pos_2, ZornVec3.cross]
           · fin_cases r <;> dsimp <;> simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_w, plane_deg_pos_0, plane_deg_pos_1, plane_deg_pos_2, ZornVec3.cross]
           · simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_b, plane_deg_pos_0, plane_deg_pos_1, plane_deg_pos_2, ZornVec3.dot, Fin.sum_univ_three]
         rw [h21]; exact Submodule.zero_mem _)
  · intro i j k
    fin_cases i
    · exact plane_deg_pos_associator_0 j k
    · exact plane_deg_pos_associator_1 j k
    · exact plane_deg_pos_associator_2 j k
  · intro i j; fin_cases i <;> fin_cases j <;> dsimp <;>
      simp [plane_deg_pos_0, plane_deg_pos_1, plane_deg_pos_2, zorn_bilin44_eq_coord,
        ZornVec3.dot, Fin.sum_univ_three] <;> norm_num

private theorem plane_deg_pos_pointwise_iff (M : Sl3) (p q : ZornVec3 ℝ) :
    splitDer M p q ∈ pointwiseStab planeDegPos ↔
      M.1 0 0 = 0 ∧ M.1 1 1 = 0 ∧ M.1 0 2 = 0 ∧ M.1 1 0 = 0 ∧ M.1 1 2 = 0 ∧
      p 0 = 0 ∧ p 1 = 0 ∧ p 2 = M.1 0 1 ∧ q 0 = 0 ∧ q 1 = -M.1 2 0 ∧ q 2 = 0 := by
  have htr : M.1 2 2 = -M.1 0 0 - M.1 1 1 := by
    have h := M.2; change Matrix.trace M.1 = 0 at h
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three] at h; linarith
  constructor
  · intro h
    obtain ⟨h00, hq0, hq1, hq2, hp1, hp2⟩ := (stab_e1_coords_iff M p q).mp (h 0)
    have h1 := h 1
    have h2 := h 2
    have h1a := congrArg ZornVectorMatrix.a h1
    have h1v0 := congrArg (fun z : ZornVectorMatrix ℝ => z.v 0) h1
    have h1v2 := congrArg (fun z : ZornVectorMatrix ℝ => z.v 2) h1
    have h1w0 := congrArg (fun z : ZornVectorMatrix ℝ => z.w 0) h1
    have h1w1 := congrArg (fun z : ZornVectorMatrix ℝ => z.w 1) h1
    have h1w2 := congrArg (fun z : ZornVectorMatrix ℝ => z.w 2) h1
    have h2v0 := congrArg (fun z : ZornVectorMatrix ℝ => z.v 0) h2
    have h2v1 := congrArg (fun z : ZornVectorMatrix ℝ => z.v 1) h2
    have h2v2 := congrArg (fun z : ZornVectorMatrix ℝ => z.v 2) h2
    simp [zornDerEval, splitDer, plane_deg_pos_0, plane_deg_pos_1, plane_deg_pos_2,
      splitDerivation_apply, matrixAction, offDiagonalAction, Matrix.mulVec, dotProduct,
      ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three, htr] at h1a h1v0 h1v2 h1w0 h1w1 h1w2 h2v0 h2v1 h2v2
    refine ⟨h00, by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h00, h11, h02, h10, h12, hp0, hp1, hp2, hq0, hq1, hq2⟩ i
    have h22 : M.1 2 2 = 0 := by rw [htr, h00, h11]; ring
    fin_cases i <;>
    · ext r
      · simp [zornDerEval, splitDer, plane_deg_pos_0, plane_deg_pos_1, plane_deg_pos_2,
          splitDerivation_apply, matrixAction, offDiagonalAction, ZornVec3.dot,
          Fin.sum_univ_three, hp0, hp1, hp2, hq0, hq1, hq2]
      · fin_cases r <;>
          simp [zornDerEval, splitDer, plane_deg_pos_0, plane_deg_pos_1, plane_deg_pos_2,
            splitDerivation_apply, matrixAction, offDiagonalAction, Matrix.mulVec, dotProduct,
            ZornVec3.cross, Fin.sum_univ_three, h00, h11, h22, h02, h10, h12,
            hp0, hp1, hp2, hq0, hq1, hq2]
      · fin_cases r <;>
          simp [zornDerEval, splitDer, plane_deg_pos_0, plane_deg_pos_1, plane_deg_pos_2,
            splitDerivation_apply, matrixAction, offDiagonalAction, Matrix.mulVec, dotProduct,
            ZornVec3.cross, Fin.sum_univ_three, h00, h11, h22, h02, h10, h12,
            hp0, hp1, hp2, hq0, hq1, hq2]
      · simp [zornDerEval, splitDer, plane_deg_pos_0, plane_deg_pos_1, plane_deg_pos_2,
          splitDerivation_apply, matrixAction, offDiagonalAction, ZornVec3.dot,
          Fin.sum_univ_three, hp0, hp1, hp2, hq0, hq1, hq2]

private def heisPosToSl3 (A : heisenberg3Subalgebra) : Sl3 :=
  ⟨!![0, A.1 0 1, 0; 0, 0, 0; -A.1 1 2, (4 : ℝ) * A.1 0 2, 0], by
    change Matrix.trace !![0, A.1 0 1, 0; 0, 0, 0; -A.1 1 2, (4 : ℝ) * A.1 0 2, 0] = 0
    unfold Matrix.trace Matrix.diag
    simp [Fin.sum_univ_three]⟩

def planeDegPosPointwiseEquivHeisenberg :
    pointwiseStab planeDegPos ≃ₗ⁅ℝ⁆ heisenberg3Subalgebra where
  toFun D :=
    let M := (paramToSl3 (canonicalParameterLinearEquiv.symm D.1)).1
    ⟨!![0, M 0 1, (1 / 4 : ℝ) * M 2 1; 0, 0, -M 2 0; 0, 0, 0], by
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  invFun A :=
    let M := heisPosToSl3 A
    let p : ZornVec3 ℝ := ![0, 0, A.1 0 1]
    let q : ZornVec3 ℝ := ![0, A.1 1 2, 0]
    ⟨splitDer M p q, (plane_deg_pos_pointwise_iff M p q).mpr
      ⟨by simp [M, heisPosToSl3], by simp [M, heisPosToSl3], by simp [M, heisPosToSl3],
       by simp [M, heisPosToSl3], by simp [M, heisPosToSl3], rfl, rfl,
       by simp [M, heisPosToSl3, p], rfl, by simp [M, heisPosToSl3, q], rfl⟩⟩
  left_inv D := by
    apply Subtype.ext
    obtain ⟨M, p, q, hD⟩ := split_der_surjective D.1
    obtain ⟨h00, h11, h02, h10, h12, hp0, hp1, hp2, hq0, hq1, hq2⟩ :=
      (plane_deg_pos_pointwise_iff M p q).mp (hD ▸ D.2)
    have h22 : M.1 2 2 = 0 := by
      have h := M.2; change Matrix.trace M.1 = 0 at h
      simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three, h00, h11] at h; linarith
    have hpr : canonicalParameterLinearEquiv.symm D.1 = splitToParam M p q := by
      rw [hD, split_der_eq_canonical_param, LinearEquiv.symm_apply_apply]
    have hM' := (param_to_split_to_param M p q).1
    rw [← hpr] at hM'
    rw [hD]
    dsimp only [heisPosToSl3]
    rw [hM']
    congr 1
    · apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;>
        simp [h00, h11, h22, h02, h10, h12] <;> ring
    · ext i; fin_cases i <;> simp [hp0, hp1, hp2]
    · ext i; fin_cases i <;> simp [hq0, hq1, hq2]
  right_inv A := by
    apply Subtype.ext
    rcases A.2 with ⟨a00, a10, a11, a20, a21, a22⟩
    dsimp only
    let M := heisPosToSl3 A
    let p : ZornVec3 ℝ := ![0, 0, A.1 0 1]
    let q : ZornVec3 ℝ := ![0, A.1 1 2, 0]
    have hM' : (paramToSl3 (canonicalParameterLinearEquiv.symm (splitDer M p q))).1 = M.1 := by
      rw [split_der_eq_canonical_param, LinearEquiv.symm_apply_apply]
      exact congrArg Subtype.val (param_to_split_to_param M p q).1
    change !![0, (paramToSl3 (canonicalParameterLinearEquiv.symm (splitDer M p q))).1 0 1,
        (1 / 4 : ℝ) * (paramToSl3 (canonicalParameterLinearEquiv.symm (splitDer M p q))).1 2 1;
        0, 0, -(paramToSl3 (canonicalParameterLinearEquiv.symm (splitDer M p q))).1 2 0;
        0, 0, 0] = A.1
    rw [hM']
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, heisPosToSl3, a00, a10, a11, a20, a21, a22] <;> ring
  map_add' D E := by
    apply Subtype.ext
    have haddM := param_to_sl3_add (canonicalParameterLinearEquiv.symm D.1)
      (canonicalParameterLinearEquiv.symm E.1)
    ext i j; fin_cases i <;> fin_cases j <;> simp [haddM] <;> ring
  map_smul' r D := by
    apply Subtype.ext
    have hsmulM := param_to_sl3_smul r (canonicalParameterLinearEquiv.symm D.1)
    ext i j; fin_cases i <;> fin_cases j <;> simp [hsmulM] <;> ring
  map_lie' {D E} := by
    apply Subtype.ext
    obtain ⟨M, p, q, hD⟩ := split_der_surjective D.1
    obtain ⟨N, r, s, hE⟩ := split_der_surjective E.1
    obtain ⟨hM00, hM11, hM02, hM10, hM12, hp0, hp1, hp2, hq0, hq1, hq2⟩ :=
      (plane_deg_pos_pointwise_iff M p q).mp (hD ▸ D.2)
    obtain ⟨hN00, hN11, hN02, hN10, hN12, hr0, hr1, hr2, hs0, hs1, hs2⟩ :=
      (plane_deg_pos_pointwise_iff N r s).mp (hE ▸ E.2)
    have hM22 : M.1 2 2 = 0 := by
      have h := M.2; change Matrix.trace M.1 = 0 at h
      simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three, hM00, hM11] at h; linarith
    have hN22 : N.1 2 2 = 0 := by
      have h := N.2; change Matrix.trace N.1 = 0 at h
      simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three, hN00, hN11] at h; linarith
    have hprD : canonicalParameterLinearEquiv.symm D.1 = splitToParam M p q := by
      rw [hD, split_der_eq_canonical_param, LinearEquiv.symm_apply_apply]
    have hprE : canonicalParameterLinearEquiv.symm E.1 = splitToParam N r s := by
      rw [hE, split_der_eq_canonical_param, LinearEquiv.symm_apply_apply]
    have hbr : canonicalParameterLinearEquiv.symm (⁅D, E⁆ : pointwiseStab planeDegPos).1 =
        splitToParam (splitBracketMatrix M N p q r s)
          (M.1 *ᵥ r - N.1 *ᵥ p - 2 • ZornVec3.cross q s)
          (-M.1ᵀ *ᵥ s + N.1ᵀ *ᵥ q + 2 • ZornVec3.cross p r) := by
      change canonicalParameterLinearEquiv.symm ⁅D.1, E.1⁆ = _
      rw [hD, hE, split_der_bracket, split_der_eq_canonical_param, LinearEquiv.symm_apply_apply]
    dsimp only
    rw [hbr, hprD, hprE, (param_to_split_to_param M p q).1, (param_to_split_to_param N r s).1,
      (param_to_split_to_param (splitBracketMatrix M N p q r s) _ _).1]
    change _ = _ * _ - _ * _
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [splitBracketMatrix, mixedMatrix, Matrix.mul_apply, ZornVec3.dot, Fin.sum_univ_three,
        hM00, hM11, hM22, hM02, hM10, hM12, hN00, hN11, hN22, hN02, hN10, hN12,
        hp0, hp1, hp2, hq0, hq1, hq2, hr0, hr1, hr2, hs0, hs1, hs2] <;>
      ring

private theorem plane_deg_neg_associator_0 (j k : Fin 3) :
    _root_.InfoGeometry.PureMath.SplitOctonionZornCore.zornAssociator
      (planeDegNeg 0) (planeDegNeg j) (planeDegNeg k) = 0 := by
  fin_cases j <;> fin_cases k <;> dsimp <;>
    (ext r
     · simp [SplitOctonionZornCore.zornAssociator, ZornVectorMatrix.mul, zorn_sub_a,
         planeDegNeg, zorn_cd_basis_4, U, V, ZornVec3.basis, ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three]
     · fin_cases r <;> dsimp <;>
         simp [SplitOctonionZornCore.zornAssociator, ZornVectorMatrix.mul, zorn_sub_v,
           planeDegNeg, zorn_cd_basis_4, U, V, ZornVec3.basis, ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three]
     · fin_cases r <;> dsimp <;>
         simp [SplitOctonionZornCore.zornAssociator, ZornVectorMatrix.mul, zorn_sub_w,
           planeDegNeg, zorn_cd_basis_4, U, V, ZornVec3.basis, ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three]
     · simp [SplitOctonionZornCore.zornAssociator, ZornVectorMatrix.mul, zorn_sub_b,
         planeDegNeg, zorn_cd_basis_4, U, V, ZornVec3.basis, ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three])

private theorem plane_deg_neg_associator_1 (j k : Fin 3) :
    _root_.InfoGeometry.PureMath.SplitOctonionZornCore.zornAssociator
      (planeDegNeg 1) (planeDegNeg j) (planeDegNeg k) = 0 := by
  fin_cases j <;> fin_cases k <;> dsimp <;>
    (ext r
     · simp [SplitOctonionZornCore.zornAssociator, ZornVectorMatrix.mul, zorn_sub_a,
         planeDegNeg, zorn_cd_basis_4, U, V, ZornVec3.basis, ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three]
     · fin_cases r <;> dsimp <;>
         simp [SplitOctonionZornCore.zornAssociator, ZornVectorMatrix.mul, zorn_sub_v,
           planeDegNeg, zorn_cd_basis_4, U, V, ZornVec3.basis, ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three]
     · fin_cases r <;> dsimp <;>
         simp [SplitOctonionZornCore.zornAssociator, ZornVectorMatrix.mul, zorn_sub_w,
           planeDegNeg, zorn_cd_basis_4, U, V, ZornVec3.basis, ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three]
     · simp [SplitOctonionZornCore.zornAssociator, ZornVectorMatrix.mul, zorn_sub_b,
         planeDegNeg, zorn_cd_basis_4, U, V, ZornVec3.basis, ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three])

private theorem plane_deg_neg_associator_2 (j k : Fin 3) :
    _root_.InfoGeometry.PureMath.SplitOctonionZornCore.zornAssociator
      (planeDegNeg 2) (planeDegNeg j) (planeDegNeg k) = 0 := by
  fin_cases j <;> fin_cases k <;> dsimp <;>
    (ext r
     · simp [SplitOctonionZornCore.zornAssociator, ZornVectorMatrix.mul, zorn_sub_a,
         planeDegNeg, zorn_cd_basis_4, U, V, ZornVec3.basis, ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three]
     · fin_cases r <;> dsimp <;>
         simp [SplitOctonionZornCore.zornAssociator, ZornVectorMatrix.mul, zorn_sub_v,
           planeDegNeg, zorn_cd_basis_4, U, V, ZornVec3.basis, ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three]
     · fin_cases r <;> dsimp <;>
         simp [SplitOctonionZornCore.zornAssociator, ZornVectorMatrix.mul, zorn_sub_w,
           planeDegNeg, zorn_cd_basis_4, U, V, ZornVec3.basis, ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three]
     · simp [SplitOctonionZornCore.zornAssociator, ZornVectorMatrix.mul, zorn_sub_b,
         planeDegNeg, zorn_cd_basis_4, U, V, ZornVec3.basis, ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three])

theorem plane_deg_neg_associative_and_gram :
    isAssociativeThreePlane planeDegNeg ∧
    (∀ i j : Fin 3, zornBilin44 (planeDegNeg i) (planeDegNeg j) = if i = 0 ∧ j = 0 then -1 else 0) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc i
    have ha := congrArg ZornVectorMatrix.a hc
    have hv := congrArg (fun z : ZornVectorMatrix ℝ => z.v 0) hc
    have hw := congrArg (fun z : ZornVectorMatrix ℝ => z.w 1) hc
    simp [planeDegNeg, zornCdBasis, cdToZorn, SplitOctonionCD.basis, U, V, ZornVec3.basis,
      Fin.sum_univ_three] at ha hv hw
    fin_cases i <;> assumption
  · intro i; fin_cases i <;>
      simp [planeDegNeg, zornCdBasis, cdToZorn, SplitOctonionCD.basis, U, V, ZornVectorMatrix.trace]
  · intro i j
    have hmem (k : Fin 3) : planeDegNeg k ∈ Submodule.span ℝ (Set.range planeDegNeg) :=
      Submodule.subset_span ⟨k, rfl⟩
    fin_cases i <;> fin_cases j <;> dsimp <;>
      first
      | (rw [show zornCommutator (planeDegNeg 0) (planeDegNeg 0) = 0 by simp [zornCommutator]]; exact Submodule.zero_mem _)
      | (rw [show zornCommutator (planeDegNeg 1) (planeDegNeg 1) = 0 by simp [zornCommutator]]; exact Submodule.zero_mem _)
      | (rw [show zornCommutator (planeDegNeg 2) (planeDegNeg 2) = 0 by simp [zornCommutator]]; exact Submodule.zero_mem _)
      | (have h01 : zornCommutator (planeDegNeg 0) (planeDegNeg 1) = (2 : ℝ) • planeDegNeg 1 := by
           ext r; · simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_a, zorn_smul_a, planeDegNeg, zorn_cd_basis_4, U, ZornVec3.dot, Fin.sum_univ_three]
           · fin_cases r <;> dsimp <;> simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_v, zorn_smul_v, planeDegNeg, zorn_cd_basis_4, U, ZornVec3.basis, ZornVec3.cross] <;> norm_num
           · fin_cases r <;> dsimp <;> simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_w, zorn_smul_w, planeDegNeg, zorn_cd_basis_4, U, ZornVec3.basis, ZornVec3.cross]
           · simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_b, zorn_smul_b, planeDegNeg, zorn_cd_basis_4, U, ZornVec3.dot, Fin.sum_univ_three]
         rw [h01]; exact Submodule.smul_mem _ _ (hmem 1))
      | (have h10 : zornCommutator (planeDegNeg 1) (planeDegNeg 0) = (-2 : ℝ) • planeDegNeg 1 := by
           ext r; · simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_a, zorn_smul_a, zorn_neg_a, ZornVectorMatrix.smul, ZornVectorMatrix.neg, planeDegNeg, zorn_cd_basis_4, U, ZornVec3.dot, Fin.sum_univ_three]
           · fin_cases r <;> dsimp <;> simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_v, zorn_smul_v, zorn_neg_v, ZornVectorMatrix.smul, ZornVectorMatrix.neg, planeDegNeg, zorn_cd_basis_4, U, ZornVec3.basis, ZornVec3.cross] <;> norm_num
           · fin_cases r <;> dsimp <;> simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_w, zorn_smul_w, zorn_neg_w, ZornVectorMatrix.smul, ZornVectorMatrix.neg, planeDegNeg, zorn_cd_basis_4, U, ZornVec3.basis, ZornVec3.cross]
           · simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_b, zorn_smul_b, zorn_neg_b, ZornVectorMatrix.smul, ZornVectorMatrix.neg, planeDegNeg, zorn_cd_basis_4, U, ZornVec3.dot, Fin.sum_univ_three]
         rw [h10]; exact Submodule.smul_mem _ _ (hmem 1))
      | (have h02 : zornCommutator (planeDegNeg 0) (planeDegNeg 2) = (-2 : ℝ) • planeDegNeg 2 := by
           ext r; · simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_a, zorn_smul_a, zorn_neg_a, ZornVectorMatrix.smul, ZornVectorMatrix.neg, planeDegNeg, zorn_cd_basis_4, V, ZornVec3.dot, Fin.sum_univ_three]
           · fin_cases r <;> dsimp <;> simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_v, zorn_smul_v, zorn_neg_v, ZornVectorMatrix.smul, ZornVectorMatrix.neg, planeDegNeg, zorn_cd_basis_4, V, ZornVec3.basis, ZornVec3.cross]
           · fin_cases r <;> dsimp <;> simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_w, zorn_smul_w, zorn_neg_w, ZornVectorMatrix.smul, ZornVectorMatrix.neg, planeDegNeg, zorn_cd_basis_4, V, ZornVec3.basis, ZornVec3.cross] <;> norm_num
           · simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_b, zorn_smul_b, zorn_neg_b, ZornVectorMatrix.smul, ZornVectorMatrix.neg, planeDegNeg, zorn_cd_basis_4, V, ZornVec3.dot, Fin.sum_univ_three]
         rw [h02]; exact Submodule.smul_mem _ _ (hmem 2))
      | (have h20 : zornCommutator (planeDegNeg 2) (planeDegNeg 0) = (2 : ℝ) • planeDegNeg 2 := by
           ext r; · simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_a, zorn_smul_a, planeDegNeg, zorn_cd_basis_4, V, ZornVec3.dot, Fin.sum_univ_three]
           · fin_cases r <;> dsimp <;> simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_v, zorn_smul_v, planeDegNeg, zorn_cd_basis_4, V, ZornVec3.basis, ZornVec3.cross]
           · fin_cases r <;> dsimp <;> simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_w, zorn_smul_w, planeDegNeg, zorn_cd_basis_4, V, ZornVec3.basis, ZornVec3.cross] <;> norm_num
           · simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_b, zorn_smul_b, planeDegNeg, zorn_cd_basis_4, V, ZornVec3.dot, Fin.sum_univ_three]
         rw [h20]; exact Submodule.smul_mem _ _ (hmem 2))
      | (have h12 : zornCommutator (planeDegNeg 1) (planeDegNeg 2) = 0 := by
           ext r; · simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_a, planeDegNeg, U, V, ZornVec3.basis, ZornVec3.dot, Fin.sum_univ_three]
           · fin_cases r <;> dsimp <;> simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_v, planeDegNeg, U, V, ZornVec3.basis, ZornVec3.cross]
           · fin_cases r <;> dsimp <;> simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_w, planeDegNeg, U, V, ZornVec3.basis, ZornVec3.cross]
           · simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_b, planeDegNeg, U, V, ZornVec3.basis, ZornVec3.dot, Fin.sum_univ_three]
         rw [h12]; exact Submodule.zero_mem _)
      | (have h21 : zornCommutator (planeDegNeg 2) (planeDegNeg 1) = 0 := by
           ext r; · simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_a, planeDegNeg, U, V, ZornVec3.basis, ZornVec3.dot, Fin.sum_univ_three]
           · fin_cases r <;> dsimp <;> simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_v, planeDegNeg, U, V, ZornVec3.basis, ZornVec3.cross]
           · fin_cases r <;> dsimp <;> simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_w, planeDegNeg, U, V, ZornVec3.basis, ZornVec3.cross]
           · simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_b, planeDegNeg, U, V, ZornVec3.basis, ZornVec3.dot, Fin.sum_univ_three]
         rw [h21]; exact Submodule.zero_mem _)
  · intro i j k
    fin_cases i
    · exact plane_deg_neg_associator_0 j k
    · exact plane_deg_neg_associator_1 j k
    · exact plane_deg_neg_associator_2 j k
  · intro i j; fin_cases i <;> fin_cases j <;>
      simp [planeDegNeg, zornCdBasis, cdToZorn, SplitOctonionCD.basis, U, V, ZornVec3.basis,
        zorn_bilin44_eq_coord, ZornVec3.dot, Fin.sum_univ_three]

private theorem plane_deg_neg_pointwise_iff (M : Sl3) (p q : ZornVec3 ℝ) :
    splitDer M p q ∈ pointwiseStab planeDegNeg ↔
      M.1 0 0 = 0 ∧ M.1 1 0 = 0 ∧ M.1 1 1 = 0 ∧ M.1 1 2 = 0 ∧ M.1 2 0 = 0 ∧
      p = 0 ∧ q = 0 := by
  constructor
  · intro h
    obtain ⟨hp, hq⟩ := (stab_e4_coords_iff M p q).mp (h 0)
    subst hp; subst hq
    have h1 := h 1; have h2 := h 2
    have hv0 := congrArg (fun z : ZornVectorMatrix ℝ => z.v 0) h1
    have hv1 := congrArg (fun z : ZornVectorMatrix ℝ => z.v 1) h1
    have hv2 := congrArg (fun z : ZornVectorMatrix ℝ => z.v 2) h1
    have hw1 := congrArg (fun z : ZornVectorMatrix ℝ => z.w 1) h2
    have hw2 := congrArg (fun z : ZornVectorMatrix ℝ => z.w 2) h2
    simp [zornDerEval, splitDer, planeDegNeg, U, V, ZornVec3.basis,
      splitDerivation_apply, matrixAction, offDiagonalAction, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three] at hv0 hv1 hv2 hw1 hw2
    exact ⟨hv0, hv1, by linarith, by linarith, hv2, rfl, rfl⟩
  · rintro ⟨h00, h10, h11, h12, h20, rfl, rfl⟩ i
    have h22 : M.1 2 2 = 0 := by
      have h := M.2; change Matrix.trace M.1 = 0 at h
      simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three, h00, h11] at h; linarith
    fin_cases i <;>
    · ext r
      · simp [zornDerEval, splitDer, planeDegNeg, zornCdBasis, cdToZorn, SplitOctonionCD.basis,
          U, V, ZornVec3.basis, splitDerivation_apply, matrixAction, offDiagonalAction, ZornVec3.dot]
      · fin_cases r <;>
          simp [zornDerEval, splitDer, planeDegNeg, zornCdBasis, cdToZorn, SplitOctonionCD.basis,
            U, V, ZornVec3.basis, splitDerivation_apply, matrixAction, offDiagonalAction,
            Matrix.mulVec, dotProduct, ZornVec3.cross, Fin.sum_univ_three, h00, h10, h11, h12, h20, h22]
      · fin_cases r <;>
          simp [zornDerEval, splitDer, planeDegNeg, zornCdBasis, cdToZorn, SplitOctonionCD.basis,
            U, V, ZornVec3.basis, splitDerivation_apply, matrixAction, offDiagonalAction,
            Matrix.mulVec, dotProduct, ZornVec3.cross, Fin.sum_univ_three, h00, h10, h11, h12, h20, h22]
      · simp [zornDerEval, splitDer, planeDegNeg, zornCdBasis, cdToZorn, SplitOctonionCD.basis,
          U, V, ZornVec3.basis, splitDerivation_apply, matrixAction, offDiagonalAction, ZornVec3.dot]

private def heisNegToSl3 (A : heisenberg3Subalgebra) : Sl3 :=
  ⟨!![0, A.1 0 2, A.1 0 1; 0, 0, 0; 0, A.1 1 2, 0], by
    change Matrix.trace !![0, A.1 0 2, A.1 0 1; 0, 0, 0; 0, A.1 1 2, 0] = 0
    unfold Matrix.trace Matrix.diag
    simp [Fin.sum_univ_three]⟩

def planeDegNegPointwiseEquivHeisenberg :
    pointwiseStab planeDegNeg ≃ₗ⁅ℝ⁆ heisenberg3Subalgebra where
  toFun D :=
    let M := (paramToSl3 (canonicalParameterLinearEquiv.symm D.1)).1
    ⟨!![0, M 0 2, M 0 1; 0, 0, M 2 1; 0, 0, 0], by
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  invFun A :=
    let M := heisNegToSl3 A
    ⟨splitDer M 0 0, (plane_deg_neg_pointwise_iff M 0 0).mpr
      ⟨by simp [M, heisNegToSl3], by simp [M, heisNegToSl3], by simp [M, heisNegToSl3],
       by simp [M, heisNegToSl3], by simp [M, heisNegToSl3], rfl, rfl⟩⟩
  left_inv D := by
    apply Subtype.ext
    obtain ⟨M, p, q, hD⟩ := split_der_surjective D.1
    obtain ⟨h00, h10, h11, h12, h20, rfl, rfl⟩ :=
      (plane_deg_neg_pointwise_iff M p q).mp (hD ▸ D.2)
    have h22 : M.1 2 2 = 0 := by
      have h := M.2; change Matrix.trace M.1 = 0 at h
      simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three, h00, h11] at h; linarith
    have hpr : canonicalParameterLinearEquiv.symm D.1 = splitToParam M 0 0 := by
      rw [hD, split_der_eq_canonical_param, LinearEquiv.symm_apply_apply]
    have hM' := (param_to_split_to_param M 0 0).1
    rw [← hpr] at hM'
    rw [hD]
    dsimp only [heisNegToSl3]
    rw [hM']
    congr 1
    apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;>
      simp [h00, h10, h11, h12, h20, h22]
  right_inv A := by
    apply Subtype.ext
    rcases A.2 with ⟨a00, a10, a11, a20, a21, a22⟩
    dsimp only
    let M := heisNegToSl3 A
    have hM' : (paramToSl3 (canonicalParameterLinearEquiv.symm (splitDer M 0 0))).1 = M.1 := by
      rw [split_der_eq_canonical_param, LinearEquiv.symm_apply_apply]
      exact congrArg Subtype.val (param_to_split_to_param M 0 0).1
    change !![0, (paramToSl3 (canonicalParameterLinearEquiv.symm (splitDer M 0 0))).1 0 2,
        (paramToSl3 (canonicalParameterLinearEquiv.symm (splitDer M 0 0))).1 0 1;
        0, 0, (paramToSl3 (canonicalParameterLinearEquiv.symm (splitDer M 0 0))).1 2 1;
        0, 0, 0] = A.1
    rw [hM']
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, heisNegToSl3, a00, a10, a11, a20, a21, a22]
  map_add' D E := by
    apply Subtype.ext
    have haddM := param_to_sl3_add (canonicalParameterLinearEquiv.symm D.1)
      (canonicalParameterLinearEquiv.symm E.1)
    ext i j; fin_cases i <;> fin_cases j <;> simp [haddM]
  map_smul' r D := by
    apply Subtype.ext
    have hsmulM := param_to_sl3_smul r (canonicalParameterLinearEquiv.symm D.1)
    ext i j; fin_cases i <;> fin_cases j <;> simp [hsmulM]
  map_lie' {D E} := by
    apply Subtype.ext
    obtain ⟨M, p, q, hD⟩ := split_der_surjective D.1
    obtain ⟨N, r, s, hE⟩ := split_der_surjective E.1
    obtain ⟨hM00, hM10, hM11, hM12, hM20, rfl, rfl⟩ :=
      (plane_deg_neg_pointwise_iff M p q).mp (hD ▸ D.2)
    obtain ⟨hN00, hN10, hN11, hN12, hN20, rfl, rfl⟩ :=
      (plane_deg_neg_pointwise_iff N r s).mp (hE ▸ E.2)
    have hM22 : M.1 2 2 = 0 := by
      have h := M.2; change Matrix.trace M.1 = 0 at h
      simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three, hM00, hM11] at h; linarith
    have hN22 : N.1 2 2 = 0 := by
      have h := N.2; change Matrix.trace N.1 = 0 at h
      simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three, hN00, hN11] at h; linarith
    have hprD : canonicalParameterLinearEquiv.symm D.1 = splitToParam M 0 0 := by
      rw [hD, split_der_eq_canonical_param, LinearEquiv.symm_apply_apply]
    have hprE : canonicalParameterLinearEquiv.symm E.1 = splitToParam N 0 0 := by
      rw [hE, split_der_eq_canonical_param, LinearEquiv.symm_apply_apply]
    have hbr : canonicalParameterLinearEquiv.symm (⁅D, E⁆ : pointwiseStab planeDegNeg).1 =
        splitToParam (splitBracketMatrix M N 0 0 0 0) 0 0 := by
      change canonicalParameterLinearEquiv.symm ⁅D.1, E.1⁆ = _
      have hcr : ZornVec3.cross (0 : ZornVec3 ℝ) 0 = 0 := by
        ext k; fin_cases k <;> simp [ZornVec3.cross]
      rw [hD, hE, split_der_bracket, hcr]
      simp only [Matrix.mulVec_zero, _root_.sub_zero, _root_.smul_zero, _root_.neg_zero,
        _root_.add_zero, split_der_eq_canonical_param, LinearEquiv.symm_apply_apply]
    dsimp only
    rw [hbr, hprD, hprE, (param_to_split_to_param M 0 0).1, (param_to_split_to_param N 0 0).1,
      (param_to_split_to_param (splitBracketMatrix M N 0 0 0 0) 0 0).1]
    change _ = _ * _ - _ * _
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [splitBracketMatrix, mixedMatrix, Matrix.mul_apply, Fin.sum_univ_three,
        hM00, hM10, hM11, hM12, hM20, hM22, hN00, hN10, hN11, hN12, hN20, hN22] <;>
      ring

private theorem plane_deg_null_associator_0 (j k : Fin 3) :
    _root_.InfoGeometry.PureMath.SplitOctonionZornCore.zornAssociator
      (planeDegNull 0) (planeDegNull j) (planeDegNull k) = 0 := by
  fin_cases j <;> fin_cases k <;> dsimp <;>
    (ext r
     · simp [SplitOctonionZornCore.zornAssociator, ZornVectorMatrix.mul, zorn_sub_a,
         planeDegNull, U, V, ZornVec3.basis, ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three]
     · fin_cases r <;> dsimp <;>
         simp [SplitOctonionZornCore.zornAssociator, ZornVectorMatrix.mul, zorn_sub_v,
           planeDegNull, U, V, ZornVec3.basis, ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three]
     · fin_cases r <;> dsimp <;>
         simp [SplitOctonionZornCore.zornAssociator, ZornVectorMatrix.mul, zorn_sub_w,
           planeDegNull, U, V, ZornVec3.basis, ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three]
     · simp [SplitOctonionZornCore.zornAssociator, ZornVectorMatrix.mul, zorn_sub_b,
         planeDegNull, U, V, ZornVec3.basis, ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three])

private theorem plane_deg_null_associator_1 (j k : Fin 3) :
    _root_.InfoGeometry.PureMath.SplitOctonionZornCore.zornAssociator
      (planeDegNull 1) (planeDegNull j) (planeDegNull k) = 0 := by
  fin_cases j <;> fin_cases k <;> dsimp <;>
    (ext r
     · simp [SplitOctonionZornCore.zornAssociator, ZornVectorMatrix.mul, zorn_sub_a,
         planeDegNull, U, V, ZornVec3.basis, ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three]
     · fin_cases r <;> dsimp <;>
         simp [SplitOctonionZornCore.zornAssociator, ZornVectorMatrix.mul, zorn_sub_v,
           planeDegNull, U, V, ZornVec3.basis, ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three]
     · fin_cases r <;> dsimp <;>
         simp [SplitOctonionZornCore.zornAssociator, ZornVectorMatrix.mul, zorn_sub_w,
           planeDegNull, U, V, ZornVec3.basis, ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three]
     · simp [SplitOctonionZornCore.zornAssociator, ZornVectorMatrix.mul, zorn_sub_b,
         planeDegNull, U, V, ZornVec3.basis, ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three])

private theorem plane_deg_null_associator_2 (j k : Fin 3) :
    _root_.InfoGeometry.PureMath.SplitOctonionZornCore.zornAssociator
      (planeDegNull 2) (planeDegNull j) (planeDegNull k) = 0 := by
  fin_cases j <;> fin_cases k <;> dsimp <;>
    (ext r
     · simp [SplitOctonionZornCore.zornAssociator, ZornVectorMatrix.mul, zorn_sub_a,
         planeDegNull, U, V, ZornVec3.basis, ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three]
     · fin_cases r <;> dsimp <;>
         simp [SplitOctonionZornCore.zornAssociator, ZornVectorMatrix.mul, zorn_sub_v,
           planeDegNull, U, V, ZornVec3.basis, ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three]
     · fin_cases r <;> dsimp <;>
         simp [SplitOctonionZornCore.zornAssociator, ZornVectorMatrix.mul, zorn_sub_w,
           planeDegNull, U, V, ZornVec3.basis, ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three]
     · simp [SplitOctonionZornCore.zornAssociator, ZornVectorMatrix.mul, zorn_sub_b,
         planeDegNull, U, V, ZornVec3.basis, ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three])

theorem plane_deg_null_associative_and_gram :
    isAssociativeThreePlane planeDegNull ∧
    (∀ i j : Fin 3, zornBilin44 (planeDegNull i) (planeDegNull j) = 0) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hv0 := congrArg (fun z : ZornVectorMatrix ℝ => z.v 0) hc
    have hv1 := congrArg (fun z : ZornVectorMatrix ℝ => z.v 1) hc
    have hw2 := congrArg (fun z : ZornVectorMatrix ℝ => z.w 2) hc
    simp [planeDegNull, U, V, ZornVec3.basis, Fin.sum_univ_three] at hv0 hv1 hw2
    fin_cases i <;> assumption
  · intro i; fin_cases i <;>
      simp [planeDegNull, U, V, ZornVectorMatrix.trace]
  · intro i j
    have hmem (k : Fin 3) : planeDegNull k ∈ Submodule.span ℝ (Set.range planeDegNull) :=
      Submodule.subset_span ⟨k, rfl⟩
    fin_cases i <;> fin_cases j <;> dsimp <;>
      first
      | (rw [show zornCommutator (planeDegNull 0) (planeDegNull 0) = 0 by simp [zornCommutator]]; exact Submodule.zero_mem _)
      | (rw [show zornCommutator (planeDegNull 1) (planeDegNull 1) = 0 by simp [zornCommutator]]; exact Submodule.zero_mem _)
      | (rw [show zornCommutator (planeDegNull 2) (planeDegNull 2) = 0 by simp [zornCommutator]]; exact Submodule.zero_mem _)
      | (have h01 : zornCommutator (planeDegNull 0) (planeDegNull 1) = (2 : ℝ) • planeDegNull 2 := by
           ext r; · simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_a, planeDegNull, U, V, ZornVec3.basis, ZornVec3.dot]
           · fin_cases r <;> dsimp <;> simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_v, planeDegNull, U, V, ZornVec3.basis, ZornVec3.cross] <;> norm_num
           · fin_cases r <;> dsimp <;> simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_w, zorn_smul_w, ZornVectorMatrix.smul, planeDegNull, U, V, ZornVec3.basis, ZornVec3.cross] <;> norm_num
           · simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_b, planeDegNull, U, V, ZornVec3.basis, ZornVec3.dot]
         rw [h01]; exact Submodule.smul_mem _ _ (hmem 2))
      | (have h10 : zornCommutator (planeDegNull 1) (planeDegNull 0) = (-2 : ℝ) • planeDegNull 2 := by
           ext r
           · simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_a, zorn_neg_a,
               ZornVectorMatrix.neg, planeDegNull, U, V, ZornVec3.basis, ZornVec3.dot]
           · fin_cases r <;> dsimp <;>
               simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_v, zorn_neg_v,
                 ZornVectorMatrix.neg, planeDegNull, U, V, ZornVec3.basis, ZornVec3.cross] <;>
               norm_num
           · fin_cases r <;> dsimp <;>
               simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_w, zorn_neg_w, zorn_smul_w,
                 ZornVectorMatrix.neg, ZornVectorMatrix.smul, planeDegNull, U, V, ZornVec3.basis,
                 ZornVec3.cross] <;>
               norm_num
           · simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_b, zorn_neg_b,
               ZornVectorMatrix.neg, planeDegNull, U, V, ZornVec3.basis, ZornVec3.dot]
         rw [h10]; exact Submodule.smul_mem _ _ (hmem 2))
      | (have h02 : zornCommutator (planeDegNull 0) (planeDegNull 2) = 0 := by
           ext r; · simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_a, planeDegNull, U, V, ZornVec3.basis, ZornVec3.dot, Fin.sum_univ_three]
           · fin_cases r <;> dsimp <;> simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_v, planeDegNull, U, V, ZornVec3.basis, ZornVec3.cross]
           · fin_cases r <;> dsimp <;> simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_w, planeDegNull, U, V, ZornVec3.basis, ZornVec3.cross]
           · simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_b, planeDegNull, U, V, ZornVec3.basis, ZornVec3.dot, Fin.sum_univ_three]
         rw [h02]; exact Submodule.zero_mem _)
      | (have h20 : zornCommutator (planeDegNull 2) (planeDegNull 0) = 0 := by
           ext r; · simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_a, planeDegNull, U, V, ZornVec3.basis, ZornVec3.dot, Fin.sum_univ_three]
           · fin_cases r <;> dsimp <;> simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_v, planeDegNull, U, V, ZornVec3.basis, ZornVec3.cross]
           · fin_cases r <;> dsimp <;> simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_w, planeDegNull, U, V, ZornVec3.basis, ZornVec3.cross]
           · simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_b, planeDegNull, U, V, ZornVec3.basis, ZornVec3.dot, Fin.sum_univ_three]
         rw [h20]; exact Submodule.zero_mem _)
      | (have h12 : zornCommutator (planeDegNull 1) (planeDegNull 2) = 0 := by
           ext r; · simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_a, planeDegNull, U, V, ZornVec3.basis, ZornVec3.dot, Fin.sum_univ_three]
           · fin_cases r <;> dsimp <;> simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_v, planeDegNull, U, V, ZornVec3.basis, ZornVec3.cross]
           · fin_cases r <;> dsimp <;> simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_w, planeDegNull, U, V, ZornVec3.basis, ZornVec3.cross]
           · simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_b, planeDegNull, U, V, ZornVec3.basis, ZornVec3.dot, Fin.sum_univ_three]
         rw [h12]; exact Submodule.zero_mem _)
      | (have h21 : zornCommutator (planeDegNull 2) (planeDegNull 1) = 0 := by
           ext r; · simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_a, planeDegNull, U, V, ZornVec3.basis, ZornVec3.dot, Fin.sum_univ_three]
           · fin_cases r <;> dsimp <;> simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_v, planeDegNull, U, V, ZornVec3.basis, ZornVec3.cross]
           · fin_cases r <;> dsimp <;> simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_w, planeDegNull, U, V, ZornVec3.basis, ZornVec3.cross]
           · simp [zornCommutator, ZornVectorMatrix.mul, zorn_sub_b, planeDegNull, U, V, ZornVec3.basis, ZornVec3.dot, Fin.sum_univ_three]
         rw [h21]; exact Submodule.zero_mem _)
  · intro i j k
    fin_cases i
    · exact plane_deg_null_associator_0 j k
    · exact plane_deg_null_associator_1 j k
    · exact plane_deg_null_associator_2 j k
  · intro i j; fin_cases i <;> fin_cases j <;>
      simp [planeDegNull, U, V, ZornVec3.basis, zorn_bilin44_eq_coord,
        ZornVec3.dot, Fin.sum_univ_three]

private theorem deg_null_pt_iff (M : Sl3) (p q : ZornVec3 ℝ) :
    splitDer M p q ∈ pointwiseStab planeDegNull ↔
      M.1 0 0 = 0 ∧ M.1 1 0 = 0 ∧ M.1 2 0 = 0 ∧
      M.1 0 1 = 0 ∧ M.1 1 1 = 0 ∧ M.1 2 1 = 0 ∧
      p 0 = 0 ∧ p 1 = 0 ∧ p 2 = 0 ∧ q 0 = 0 ∧ q 1 = 0 := by
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2
    have h0a := congrArg ZornVectorMatrix.a h0
    have h0v0 := congrArg (fun z : ZornVectorMatrix ℝ => z.v 0) h0
    have h0v1 := congrArg (fun z : ZornVectorMatrix ℝ => z.v 1) h0
    have h0v2 := congrArg (fun z : ZornVectorMatrix ℝ => z.v 2) h0
    have h0w1 := congrArg (fun z : ZornVectorMatrix ℝ => z.w 1) h0
    have h0w2 := congrArg (fun z : ZornVectorMatrix ℝ => z.w 2) h0
    have h1a := congrArg ZornVectorMatrix.a h1
    have h1v0 := congrArg (fun z : ZornVectorMatrix ℝ => z.v 0) h1
    have h1v1 := congrArg (fun z : ZornVectorMatrix ℝ => z.v 1) h1
    have h1v2 := congrArg (fun z : ZornVectorMatrix ℝ => z.v 2) h1
    have h1w2 := congrArg (fun z : ZornVectorMatrix ℝ => z.w 2) h1
    simp [zornDerEval, splitDer, planeDegNull, U, V, ZornVec3.basis,
      splitDerivation_apply, matrixAction, offDiagonalAction, Matrix.mulVec, dotProduct,
      ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three] at h0a h0v0 h0v1 h0v2 h0w1 h0w2 h1a h1v0 h1v1 h1v2 h1w2
    refine ⟨h0v0, h0v1, h0v2, h1v0, h1v1, h1v2,
      by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h00, h10, h20, h01, h11, h21, hp0, hp1, hp2, hq0, hq1⟩ i
    have h22 : M.1 2 2 = 0 := by
      have h := M.2; change Matrix.trace M.1 = 0 at h
      simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three, h00, h11] at h; linarith
    fin_cases i <;>
    · ext r
      · simp [zornDerEval, splitDer, planeDegNull, U, V, ZornVec3.basis,
          splitDerivation_apply, matrixAction, offDiagonalAction, ZornVec3.dot,
          Fin.sum_univ_three, hp0, hp1, hp2, hq0, hq1]
      · fin_cases r <;>
          simp [zornDerEval, splitDer, planeDegNull, U, V, ZornVec3.basis,
            splitDerivation_apply, matrixAction, offDiagonalAction, Matrix.mulVec, dotProduct,
            ZornVec3.cross, Fin.sum_univ_three, h00, h10, h20, h01, h11, h21, h22,
            hp0, hp1, hp2, hq0, hq1]
      · fin_cases r <;>
          simp [zornDerEval, splitDer, planeDegNull, U, V, ZornVec3.basis,
            splitDerivation_apply, matrixAction, offDiagonalAction, Matrix.mulVec, dotProduct,
            ZornVec3.cross, Fin.sum_univ_three, h00, h10, h20, h01, h11, h21, h22,
            hp0, hp1, hp2, hq0, hq1]
      · simp [zornDerEval, splitDer, planeDegNull, U, V, ZornVec3.basis,
          splitDerivation_apply, matrixAction, offDiagonalAction, ZornVec3.dot,
          Fin.sum_univ_three, hp0, hp1, hp2, hq0, hq1]

private theorem deg_null_pt_finrank : Module.finrank ℝ (pointwiseStab planeDegNull) = 3 := by
  let eN : pointwiseStab planeDegNull ≃ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun D =>
        let pr := canonicalParameterLinearEquiv.symm D.1
        ![(paramToSl3 pr).1 0 2, (paramToSl3 pr).1 1 2, paramToQ pr 2]
      invFun := fun v =>
        let M : Sl3 := ⟨!![0, 0, v 0; 0, 0, v 1; 0, 0, 0], by
          change Matrix.trace !![0, 0, v 0; 0, 0, v 1; 0, 0, 0] = 0
          unfold Matrix.trace Matrix.diag
          simp [Fin.sum_univ_three]⟩
        let q : ZornVec3 ℝ := ![0, 0, v 2]
        ⟨splitDer M 0 q, (deg_null_pt_iff M 0 q).mpr
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
      left_inv := fun D => by
        apply Subtype.ext
        obtain ⟨M, p, q, hD⟩ := split_der_surjective D.1
        obtain ⟨h00, h10, h20, h01, h11, h21, hp0, hp1, hp2, hq0, hq1⟩ :=
          (deg_null_pt_iff M p q).mp (hD ▸ D.2)
        have h22 : M.1 2 2 = 0 := by
          have h := M.2; change Matrix.trace M.1 = 0 at h
          simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three, h00, h11] at h; linarith
        have hpr : canonicalParameterLinearEquiv.symm D.1 = splitToParam M p q := by
          rw [hD, split_der_eq_canonical_param, LinearEquiv.symm_apply_apply]
        dsimp only
        rw [hpr, (param_to_split_to_param M p q).1, (param_to_split_to_param M p q).2.2, hD]
        congr 1
        · apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;>
            simp [h00, h10, h20, h01, h11, h21, h22]
        · ext i; fin_cases i <;> simp [hp0, hp1, hp2]
        · ext i; fin_cases i <;> simp [hq0, hq1]
      right_inv := fun v => by
        dsimp only
        let M : Sl3 := ⟨!![0, 0, v 0; 0, 0, v 1; 0, 0, 0], by
          change Matrix.trace !![0, 0, v 0; 0, 0, v 1; 0, 0, 0] = 0
          unfold Matrix.trace Matrix.diag
          simp [Fin.sum_univ_three]⟩
        let q : ZornVec3 ℝ := ![0, 0, v 2]
        rw [split_der_eq_canonical_param, LinearEquiv.symm_apply_apply,
          (param_to_split_to_param M 0 q).1, (param_to_split_to_param M 0 q).2.2]
        funext i; fin_cases i <;> simp [M, q]
      map_add' := fun D E => by
        have haddM := param_to_sl3_add (canonicalParameterLinearEquiv.symm D.1)
          (canonicalParameterLinearEquiv.symm E.1)
        have haddQ := param_to_q_add (canonicalParameterLinearEquiv.symm D.1)
          (canonicalParameterLinearEquiv.symm E.1)
        funext i; fin_cases i <;> simp [haddM, haddQ]
      map_smul' := fun r D => by
        have hsmulM := param_to_sl3_smul r (canonicalParameterLinearEquiv.symm D.1)
        have hsmulQ := param_to_q_smul r (canonicalParameterLinearEquiv.symm D.1)
        funext i; fin_cases i <;> simp [hsmulM, hsmulQ] }
  rw [eN.finrank_eq]; simp

private theorem deg_null_abelian : ∀ X Y : pointwiseStab planeDegNull, ⁅X, Y⁆ = 0 := by
  intro X Y
  apply Subtype.ext
  obtain ⟨M, p, q, hX⟩ := split_der_surjective X.1
  obtain ⟨N, r, s, hY⟩ := split_der_surjective Y.1
  obtain ⟨hM00, hM10, hM20, hM01, hM11, hM21, hp0, hp1, hp2, hq0, hq1⟩ :=
    (deg_null_pt_iff M p q).mp (hX ▸ X.2)
  obtain ⟨hN00, hN10, hN20, hN01, hN11, hN21, hr0, hr1, hr2, hs0, hs1⟩ :=
    (deg_null_pt_iff N r s).mp (hY ▸ Y.2)
  have hM22 : M.1 2 2 = 0 := by
    have h := M.2; change Matrix.trace M.1 = 0 at h
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three, hM00, hM11] at h; linarith
  have hN22 : N.1 2 2 = 0 := by
    have h := N.2; change Matrix.trace N.1 = 0 at h
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three, hN00, hN11] at h; linarith
  change ⁅X.1, Y.1⁆ = 0
  rw [hX, hY, split_der_bracket, ← split_der_zero]
  congr 1
  · apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;>
      simp [splitBracketMatrix, mixedMatrix, Matrix.mul_apply, ZornVec3.dot,
        Fin.sum_univ_three, hM00, hM10, hM20, hM01, hM11, hM21, hM22,
        hN00, hN10, hN20, hN01, hN11, hN21, hN22, hp0, hp1, hp2, hq0, hq1,
        hr0, hr1, hr2, hs0, hs1]
  · ext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, ZornVec3.cross, Fin.sum_univ_three,
        hM00, hM10, hM20, hM01, hM11, hM21, hM22, hN00, hN10, hN20, hN01, hN11, hN21, hN22,
        hp0, hp1, hp2, hq0, hq1, hr0, hr1, hr2, hs0, hs1]
  · ext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, ZornVec3.cross, Fin.sum_univ_three,
        hM00, hM10, hM20, hM01, hM11, hM21, hM22, hN00, hN10, hN20, hN01, hN11, hN21, hN22,
        hp0, hp1, hp2, hq0, hq1, hr0, hr1, hr2, hs0, hs1]

private theorem deg_set_pos_finrank :
    Module.finrank ℝ (setwiseStab (Submodule.span ℝ (Set.range planeDegPos))) = 7 := by
  have hmem (x : ZornVectorMatrix ℝ) :
      x ∈ Submodule.span ℝ (Set.range planeDegPos) ↔
        x.a = 0 ∧ x.b = 0 ∧ x.w 0 = -x.v 0 ∧ x.v 1 = 0 ∧ x.w 2 = 0 := by
    constructor
    · intro hx
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨i, rfl⟩
        fin_cases i <;> dsimp <;>
          simp [plane_deg_pos_0, plane_deg_pos_1, plane_deg_pos_2]
      · simp
      · rintro u v _ _ ⟨ha1, hb1, hw1, hv1, hw1'⟩ ⟨ha2, hb2, hw2, hv2, hw2'⟩
        exact ⟨by simp [ha1, ha2], by simp [hb1, hb2], by simp [hw1, hw2]; ring,
          by simp [hv1, hv2], by simp [hw1', hw2']⟩
      · rintro r u _ ⟨ha, hb, hw, hv, hw'⟩
        exact ⟨by simp [ha], by simp [hb], by simp [hw], by simp [hv], by simp [hw']⟩
    · rintro ⟨ha, hb, hw0, hv1, hw2⟩
      have hx : x = (-x.v 0) • planeDegPos 0 + (x.w 1 / 2) • planeDegPos 1 +
          (-x.v 2 / 2) • planeDegPos 2 := by
        ext k
        · simp [zorn_add_a, zorn_smul_a, zorn_neg_a, ZornVectorMatrix.smul, ZornVectorMatrix.neg,
            plane_deg_pos_0, plane_deg_pos_1, plane_deg_pos_2, ha]
        · fin_cases k <;> dsimp <;>
            simp [zorn_add_v, zorn_smul_v, zorn_neg_v, ZornVectorMatrix.smul, ZornVectorMatrix.neg,
              plane_deg_pos_0, plane_deg_pos_1, plane_deg_pos_2, hv1] <;> ring
        · fin_cases k <;> dsimp <;>
            simp [zorn_add_w, zorn_smul_w, zorn_neg_w, ZornVectorMatrix.smul, ZornVectorMatrix.neg,
              plane_deg_pos_0, plane_deg_pos_1, plane_deg_pos_2, hw0, hw2] <;> ring
        · simp [zorn_add_b, zorn_smul_b, zorn_neg_b, ZornVectorMatrix.smul, ZornVectorMatrix.neg,
            plane_deg_pos_0, plane_deg_pos_1, plane_deg_pos_2, hb]
      rw [hx]
      exact Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))
  have hiff (M : Sl3) (p q : ZornVec3 ℝ) :
      splitDer M p q ∈ setwiseStab (Submodule.span ℝ (Set.range planeDegPos)) ↔
        M.1 0 0 = 0 ∧ M.1 0 2 = 0 ∧ M.1 1 0 = 0 ∧ M.1 1 2 = 0 ∧
        p 1 = 0 ∧ q 0 = -p 0 ∧ q 2 = 0 := by
    constructor
    · intro hset
      have h0 := (hmem _).mp (hset (planeDegPos 0) (Submodule.subset_span ⟨0, rfl⟩))
      have h1 := (hmem _).mp (hset (planeDegPos 1) (Submodule.subset_span ⟨1, rfl⟩))
      have h2 := (hmem _).mp (hset (planeDegPos 2) (Submodule.subset_span ⟨2, rfl⟩))
      simp [zornDerEval, splitDer, plane_deg_pos_0, plane_deg_pos_1, plane_deg_pos_2,
        splitDerivation_apply, matrixAction, offDiagonalAction, Matrix.mulVec, dotProduct,
        ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three] at h0 h1 h2
      refine ⟨by linarith, by linarith, by linarith, by linarith,
        by linarith, by linarith, by linarith⟩
    · rintro ⟨h00, h02, h10, h12, hp1, hq0, hq2⟩ x hx
      obtain ⟨ha, hb, hw0, hv1, hw2⟩ := (hmem x).mp hx
      have h22 : M.1 2 2 = -M.1 1 1 := by
        have h := M.2; change Matrix.trace M.1 = 0 at h
        simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three, h00] at h; linarith
      rw [hmem]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [zornDerEval, splitDer, splitDerivation_apply, matrixAction, offDiagonalAction,
          Matrix.mulVec, dotProduct, ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three,
          ha, hb, hw0, hv1, hw2, h00, h02, h10, h12, h22, hp1, hq0, hq2] <;>
        ring
  let eS : setwiseStab (Submodule.span ℝ (Set.range planeDegPos)) ≃ₗ[ℝ] (Fin 7 → ℝ) :=
    { toFun := fun D =>
        let pr := canonicalParameterLinearEquiv.symm D.1
        let M := (paramToSl3 pr).1
        ![M 1 1, M 0 1, M 2 0, M 2 1, paramToP pr 0, paramToP pr 2, paramToQ pr 1]
      invFun := fun v =>
        let M : Sl3 := ⟨!![0, v 1, 0; 0, v 0, 0; v 2, v 3, -v 0], by
          change Matrix.trace !![0, v 1, 0; 0, v 0, 0; v 2, v 3, -v 0] = 0
          unfold Matrix.trace Matrix.diag
          simp [Fin.sum_univ_three]⟩
        let p : ZornVec3 ℝ := ![v 4, 0, v 5]
        let q : ZornVec3 ℝ := ![-v 4, v 6, 0]
        ⟨splitDer M p q, (hiff M p q).mpr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
      left_inv := fun D => by
        apply Subtype.ext
        obtain ⟨M, p, q, hD⟩ := split_der_surjective D.1
        obtain ⟨h00, h02, h10, h12, hp1, hq0, hq2⟩ := (hiff M p q).mp (hD ▸ D.2)
        have h22 : M.1 2 2 = -M.1 1 1 := by
          have h := M.2; change Matrix.trace M.1 = 0 at h
          simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three, h00] at h; linarith
        have hpr : canonicalParameterLinearEquiv.symm D.1 = splitToParam M p q := by
          rw [hD, split_der_eq_canonical_param, LinearEquiv.symm_apply_apply]
        dsimp only
        rw [hpr, (param_to_split_to_param M p q).1, (param_to_split_to_param M p q).2.1,
          (param_to_split_to_param M p q).2.2, hD]
        congr 1
        · apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;>
            simp [h00, h02, h10, h12, h22]
        · ext i; fin_cases i <;> simp [hp1]
        · ext i; fin_cases i <;> simp [hq0, hq2]
      right_inv := fun v => by
        dsimp only
        let M : Sl3 := ⟨!![0, v 1, 0; 0, v 0, 0; v 2, v 3, -v 0], by
          change Matrix.trace !![0, v 1, 0; 0, v 0, 0; v 2, v 3, -v 0] = 0
          unfold Matrix.trace Matrix.diag
          simp [Fin.sum_univ_three]⟩
        let p : ZornVec3 ℝ := ![v 4, 0, v 5]
        let q : ZornVec3 ℝ := ![-v 4, v 6, 0]
        rw [split_der_eq_canonical_param, LinearEquiv.symm_apply_apply,
          (param_to_split_to_param M p q).1, (param_to_split_to_param M p q).2.1,
          (param_to_split_to_param M p q).2.2]
        funext i; fin_cases i <;> simp [M, p, q]
      map_add' := fun D E => by
        have haddM := param_to_sl3_add (canonicalParameterLinearEquiv.symm D.1)
          (canonicalParameterLinearEquiv.symm E.1)
        have haddP := param_to_p_add (canonicalParameterLinearEquiv.symm D.1)
          (canonicalParameterLinearEquiv.symm E.1)
        have haddQ := param_to_q_add (canonicalParameterLinearEquiv.symm D.1)
          (canonicalParameterLinearEquiv.symm E.1)
        funext i; fin_cases i <;> simp [haddM, haddP, haddQ]
      map_smul' := fun r D => by
        have hsmulM := param_to_sl3_smul r (canonicalParameterLinearEquiv.symm D.1)
        have hsmulP := param_to_p_smul r (canonicalParameterLinearEquiv.symm D.1)
        have hsmulQ := param_to_q_smul r (canonicalParameterLinearEquiv.symm D.1)
        funext i; fin_cases i <;> simp [hsmulM, hsmulP, hsmulQ] }
  rw [eS.finrank_eq]; simp

private theorem deg_set_neg_finrank :
    Module.finrank ℝ (setwiseStab (Submodule.span ℝ (Set.range planeDegNeg))) = 7 := by
  have hmem (x : ZornVectorMatrix ℝ) :
      x ∈ Submodule.span ℝ (Set.range planeDegNeg) ↔
        x.b = -x.a ∧ x.v 1 = 0 ∧ x.v 2 = 0 ∧ x.w 0 = 0 ∧ x.w 2 = 0 := by
    constructor
    · intro hx
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨i, rfl⟩
        fin_cases i <;> simp [planeDegNeg, zornCdBasis, cdToZorn, SplitOctonionCD.basis,
          U, V, ZornVec3.basis]
      · simp
      · rintro u v _ _ ⟨hb1, hv11, hv12, hw10, hw12⟩ ⟨hb2, hv21, hv22, hw20, hw22⟩
        exact ⟨by simp [hb1, hb2]; ring, by simp [hv11, hv21], by simp [hv12, hv22],
          by simp [hw10, hw20], by simp [hw12, hw22]⟩
      · rintro r u _ ⟨hb, hv1, hv2, hw0, hw2⟩
        exact ⟨by simp [hb], by simp [hv1], by simp [hv2],
          by simp [hw0], by simp [hw2]⟩
    · rintro ⟨hb, hv1, hv2, hw0, hw2⟩
      have hx : x = x.a • planeDegNeg 0 + x.v 0 • planeDegNeg 1 + x.w 1 • planeDegNeg 2 := by
        ext k
        · simp [planeDegNeg, zornCdBasis, cdToZorn, SplitOctonionCD.basis, U, V]
        · fin_cases k <;>
            simp [planeDegNeg, zornCdBasis, cdToZorn, SplitOctonionCD.basis, U, V,
              ZornVec3.basis, hv1, hv2]
        · fin_cases k <;>
            simp [planeDegNeg, zornCdBasis, cdToZorn, SplitOctonionCD.basis, U, V,
              ZornVec3.basis, hw0, hw2]
        · simp [planeDegNeg, zornCdBasis, cdToZorn, SplitOctonionCD.basis, U, V, hb]
      rw [hx]
      exact Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))
  have hiff (M : Sl3) (p q : ZornVec3 ℝ) :
      splitDer M p q ∈ setwiseStab (Submodule.span ℝ (Set.range planeDegNeg)) ↔
        M.1 1 0 = 0 ∧ M.1 2 0 = 0 ∧ M.1 1 2 = 0 ∧
        p 1 = 0 ∧ p 2 = 0 ∧ q 0 = 0 ∧ q 2 = 0 := by
    constructor
    · intro hset
      have h0 := (hmem _).mp (hset (planeDegNeg 0) (Submodule.subset_span ⟨0, rfl⟩))
      have h1 := (hmem _).mp (hset (planeDegNeg 1) (Submodule.subset_span ⟨1, rfl⟩))
      have h2 := (hmem _).mp (hset (planeDegNeg 2) (Submodule.subset_span ⟨2, rfl⟩))
      simp [zornDerEval, splitDer, planeDegNeg, zornCdBasis, cdToZorn, SplitOctonionCD.basis,
        U, V, ZornVec3.basis, splitDerivation_apply, matrixAction, offDiagonalAction,
        Matrix.mulVec, dotProduct, ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three] at h0 h1 h2
      norm_num at h0 h1 h2
      refine ⟨by linarith, by linarith, by linarith,
        by linarith, by linarith, by linarith, by linarith⟩
    · rintro ⟨h10, h20, h12, hp1, hp2, hq0, hq2⟩ x hx
      obtain ⟨hb, hv1, hv2, hw0, hw2⟩ := (hmem x).mp hx
      rw [hmem]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [zornDerEval, splitDer, splitDerivation_apply, matrixAction, offDiagonalAction,
          Matrix.mulVec, dotProduct, ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three,
          hb, hv1, hv2, hw0, hw2, h10, h20, h12, hp1, hp2, hq0, hq2]
  let eS : setwiseStab (Submodule.span ℝ (Set.range planeDegNeg)) ≃ₗ[ℝ] (Fin 7 → ℝ) :=
    { toFun := fun D =>
        let pr := canonicalParameterLinearEquiv.symm D.1
        let M := (paramToSl3 pr).1
        ![M 0 0, M 1 1, M 0 1, M 0 2, M 2 1, paramToP pr 0, paramToQ pr 1]
      invFun := fun v =>
        let M : Sl3 := ⟨!![v 0, v 2, v 3; 0, v 1, 0; 0, v 4, -v 0 - v 1], by
          change Matrix.trace !![v 0, v 2, v 3; 0, v 1, 0; 0, v 4, -v 0 - v 1] = 0
          unfold Matrix.trace Matrix.diag
          simp [Fin.sum_univ_three]⟩
        let p : ZornVec3 ℝ := ![v 5, 0, 0]
        let q : ZornVec3 ℝ := ![0, v 6, 0]
        ⟨splitDer M p q, (hiff M p q).mpr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
      left_inv := fun D => by
        apply Subtype.ext
        obtain ⟨M, p, q, hD⟩ := split_der_surjective D.1
        obtain ⟨h10, h20, h12, hp1, hp2, hq0, hq2⟩ := (hiff M p q).mp (hD ▸ D.2)
        have h22 : M.1 2 2 = -M.1 0 0 - M.1 1 1 := by
          have h := M.2; change Matrix.trace M.1 = 0 at h
          simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three] at h; linarith
        have hpr : canonicalParameterLinearEquiv.symm D.1 = splitToParam M p q := by
          rw [hD, split_der_eq_canonical_param, LinearEquiv.symm_apply_apply]
        dsimp only
        rw [hpr, (param_to_split_to_param M p q).1, (param_to_split_to_param M p q).2.1,
          (param_to_split_to_param M p q).2.2, hD]
        congr 1
        · apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;>
            simp [h10, h20, h12, h22]
        · ext i; fin_cases i <;> simp [hp1, hp2]
        · ext i; fin_cases i <;> simp [hq0, hq2]
      right_inv := fun v => by
        dsimp only
        let M : Sl3 := ⟨!![v 0, v 2, v 3; 0, v 1, 0; 0, v 4, -v 0 - v 1], by
          change Matrix.trace !![v 0, v 2, v 3; 0, v 1, 0; 0, v 4, -v 0 - v 1] = 0
          unfold Matrix.trace Matrix.diag
          simp [Fin.sum_univ_three]⟩
        let p : ZornVec3 ℝ := ![v 5, 0, 0]
        let q : ZornVec3 ℝ := ![0, v 6, 0]
        rw [split_der_eq_canonical_param, LinearEquiv.symm_apply_apply,
          (param_to_split_to_param M p q).1, (param_to_split_to_param M p q).2.1,
          (param_to_split_to_param M p q).2.2]
        funext i; fin_cases i <;> simp [M, p, q]
      map_add' := fun D E => by
        have haddM := param_to_sl3_add (canonicalParameterLinearEquiv.symm D.1)
          (canonicalParameterLinearEquiv.symm E.1)
        have haddP := param_to_p_add (canonicalParameterLinearEquiv.symm D.1)
          (canonicalParameterLinearEquiv.symm E.1)
        have haddQ := param_to_q_add (canonicalParameterLinearEquiv.symm D.1)
          (canonicalParameterLinearEquiv.symm E.1)
        funext i; fin_cases i <;> simp [haddM, haddP, haddQ]
      map_smul' := fun r D => by
        have hsmulM := param_to_sl3_smul r (canonicalParameterLinearEquiv.symm D.1)
        have hsmulP := param_to_p_smul r (canonicalParameterLinearEquiv.symm D.1)
        have hsmulQ := param_to_q_smul r (canonicalParameterLinearEquiv.symm D.1)
        funext i; fin_cases i <;> simp [hsmulM, hsmulP, hsmulQ] }
  rw [eS.finrank_eq]; simp

private theorem deg_set_null_finrank :
    Module.finrank ℝ (setwiseStab (Submodule.span ℝ (Set.range planeDegNull))) = 9 := by
  have hmem (x : ZornVectorMatrix ℝ) :
      x ∈ Submodule.span ℝ (Set.range planeDegNull) ↔
        x.a = 0 ∧ x.b = 0 ∧ x.v 2 = 0 ∧ x.w 0 = 0 ∧ x.w 1 = 0 := by
    constructor
    · intro hx
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨i, rfl⟩
        fin_cases i <;> simp [planeDegNull, U, V, ZornVec3.basis]
      · simp
      · rintro u v _ _ ⟨ha1, hb1, hv1, hw10, hw11⟩ ⟨ha2, hb2, hv2, hw20, hw21⟩
        exact ⟨by simp [ha1, ha2], by simp [hb1, hb2], by simp [hv1, hv2],
          by simp [hw10, hw20], by simp [hw11, hw21]⟩
      · rintro r u _ ⟨ha, hb, hv2, hw0, hw1⟩
        exact ⟨by simp [ha], by simp [hb], by simp [hv2], by simp [hw0], by simp [hw1]⟩
    · rintro ⟨ha, hb, hv2, hw0, hw1⟩
      have hx : x = x.v 0 • planeDegNull 0 + x.v 1 • planeDegNull 1 + x.w 2 • planeDegNull 2 := by
        ext k
        · simp [planeDegNull, U, V, ha]
        · fin_cases k <;> simp [planeDegNull, U, V, ZornVec3.basis, hv2]
        · fin_cases k <;> simp [planeDegNull, U, V, ZornVec3.basis, hw0, hw1]
        · simp [planeDegNull, U, V, hb]
      rw [hx]
      exact Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))
  have hiff (M : Sl3) (p q : ZornVec3 ℝ) :
      splitDer M p q ∈ setwiseStab (Submodule.span ℝ (Set.range planeDegNull)) ↔
        M.1 2 0 = 0 ∧ M.1 2 1 = 0 ∧ p 2 = 0 ∧ q 0 = 0 ∧ q 1 = 0 := by
    constructor
    · intro hset
      have h0 := (hmem _).mp (hset (planeDegNull 0) (Submodule.subset_span ⟨0, rfl⟩))
      have h1 := (hmem _).mp (hset (planeDegNull 1) (Submodule.subset_span ⟨1, rfl⟩))
      have h2 := (hmem _).mp (hset (planeDegNull 2) (Submodule.subset_span ⟨2, rfl⟩))
      simp [zornDerEval, splitDer, planeDegNull, U, V, ZornVec3.basis,
        splitDerivation_apply, matrixAction, offDiagonalAction, Matrix.mulVec, dotProduct,
        ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three] at h0 h1 h2
      refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
    · rintro ⟨h20, h21, hp2, hq0, hq1⟩ x hx
      obtain ⟨ha, hb, hv2, hw0, hw1⟩ := (hmem x).mp hx
      rw [hmem]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [zornDerEval, splitDer, splitDerivation_apply, matrixAction, offDiagonalAction,
          Matrix.mulVec, dotProduct, ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three,
          ha, hb, hv2, hw0, hw1, h20, h21, hp2, hq0, hq1]
  let eS : setwiseStab (Submodule.span ℝ (Set.range planeDegNull)) ≃ₗ[ℝ] (Fin 9 → ℝ) :=
    { toFun := fun D =>
        let pr := canonicalParameterLinearEquiv.symm D.1
        let M := (paramToSl3 pr).1
        ![M 0 0, M 1 1, M 0 1, M 0 2, M 1 0, M 1 2, paramToP pr 0, paramToP pr 1, paramToQ pr 2]
      invFun := fun v =>
        let M : Sl3 := ⟨!![v 0, v 2, v 3; v 4, v 1, v 5; 0, 0, -v 0 - v 1], by
          change Matrix.trace !![v 0, v 2, v 3; v 4, v 1, v 5; 0, 0, -v 0 - v 1] = 0
          unfold Matrix.trace Matrix.diag
          simp [Fin.sum_univ_three]⟩
        let p : ZornVec3 ℝ := ![v 6, v 7, 0]
        let q : ZornVec3 ℝ := ![0, 0, v 8]
        ⟨splitDer M p q, (hiff M p q).mpr ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
      left_inv := fun D => by
        apply Subtype.ext
        obtain ⟨M, p, q, hD⟩ := split_der_surjective D.1
        obtain ⟨h20, h21, hp2, hq0, hq1⟩ := (hiff M p q).mp (hD ▸ D.2)
        have h22 : M.1 2 2 = -M.1 0 0 - M.1 1 1 := by
          have h := M.2; change Matrix.trace M.1 = 0 at h
          simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three] at h; linarith
        have hpr : canonicalParameterLinearEquiv.symm D.1 = splitToParam M p q := by
          rw [hD, split_der_eq_canonical_param, LinearEquiv.symm_apply_apply]
        dsimp only
        rw [hpr, (param_to_split_to_param M p q).1, (param_to_split_to_param M p q).2.1,
          (param_to_split_to_param M p q).2.2, hD]
        congr 1
        · apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;>
            simp [h20, h21, h22]
        · ext i; fin_cases i <;> simp [hp2]
        · ext i; fin_cases i <;> simp [hq0, hq1]
      right_inv := fun v => by
        dsimp only
        let M : Sl3 := ⟨!![v 0, v 2, v 3; v 4, v 1, v 5; 0, 0, -v 0 - v 1], by
          change Matrix.trace !![v 0, v 2, v 3; v 4, v 1, v 5; 0, 0, -v 0 - v 1] = 0
          unfold Matrix.trace Matrix.diag
          simp [Fin.sum_univ_three]⟩
        let p : ZornVec3 ℝ := ![v 6, v 7, 0]
        let q : ZornVec3 ℝ := ![0, 0, v 8]
        rw [split_der_eq_canonical_param, LinearEquiv.symm_apply_apply,
          (param_to_split_to_param M p q).1, (param_to_split_to_param M p q).2.1,
          (param_to_split_to_param M p q).2.2]
        funext i; fin_cases i <;> simp [M, p, q]
      map_add' := fun D E => by
        have haddM := param_to_sl3_add (canonicalParameterLinearEquiv.symm D.1)
          (canonicalParameterLinearEquiv.symm E.1)
        have haddP := param_to_p_add (canonicalParameterLinearEquiv.symm D.1)
          (canonicalParameterLinearEquiv.symm E.1)
        have haddQ := param_to_q_add (canonicalParameterLinearEquiv.symm D.1)
          (canonicalParameterLinearEquiv.symm E.1)
        funext i; fin_cases i <;> simp [haddM, haddP, haddQ]
      map_smul' := fun r D => by
        have hsmulM := param_to_sl3_smul r (canonicalParameterLinearEquiv.symm D.1)
        have hsmulP := param_to_p_smul r (canonicalParameterLinearEquiv.symm D.1)
        have hsmulQ := param_to_q_smul r (canonicalParameterLinearEquiv.symm D.1)
        funext i; fin_cases i <;> simp [hsmulM, hsmulP, hsmulQ] }
  rw [eS.finrank_eq]; simp

theorem degenerate_three_plane_stabilizer_summary :
    Module.finrank ℝ (pointwiseStab planeDegPos) = 3 ∧
    Module.finrank ℝ (setwiseStab (Submodule.span ℝ (Set.range planeDegPos))) = 7 ∧
    Module.finrank ℝ (pointwiseStab planeDegNeg) = 3 ∧
    Module.finrank ℝ (setwiseStab (Submodule.span ℝ (Set.range planeDegNeg))) = 7 ∧
    Module.finrank ℝ (pointwiseStab planeDegNull) = 3 ∧
    (∀ X Y : pointwiseStab planeDegNull, ⁅X, Y⁆ = 0) ∧
    Module.finrank ℝ (setwiseStab (Submodule.span ℝ (Set.range planeDegNull))) = 9 ∧
    IsEmpty (pointwiseStab planeDegPos ≃ₗ⁅ℝ⁆ e2Subalgebra) ∧
    IsEmpty (pointwiseStab planeDegNeg ≃ₗ⁅ℝ⁆ e2Subalgebra) ∧
    IsEmpty (pointwiseStab planeDegNull ≃ₗ⁅ℝ⁆ e2Subalgebra) := by
  have hheis_dim : Module.finrank ℝ heisenberg3Subalgebra = 3 := by
    let eH : heisenberg3Subalgebra ≃ₗ[ℝ] (Fin 3 → ℝ) :=
      { toFun := fun A => ![A.1 0 1, A.1 1 2, A.1 0 2]
        invFun := fun v => ⟨!![0, v 0, v 2; 0, 0, v 1; 0, 0, 0], by
          refine ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
        left_inv := fun A => by
          rcases A.2 with ⟨a00, a10, a11, a20, a21, a22⟩
          apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;>
            simp [a00, a10, a11, a20, a21, a22]
        right_inv := fun v => by funext i; fin_cases i <;> simp
        map_add' := fun A B => by funext i; fin_cases i <;> simp
        map_smul' := fun r A => by funext i; fin_cases i <;> simp }
    rw [eH.finrank_eq]; simp
  have h_pt_pos : Module.finrank ℝ (pointwiseStab planeDegPos) = 3 := by
    rw [planeDegPosPointwiseEquivHeisenberg.toLinearEquiv.finrank_eq, hheis_dim]
  have h_pt_neg : Module.finrank ℝ (pointwiseStab planeDegNeg) = 3 := by
    rw [planeDegNegPointwiseEquivHeisenberg.toLinearEquiv.finrank_eq, hheis_dim]
  have h_no_e2_pos : IsEmpty (pointwiseStab planeDegPos ≃ₗ⁅ℝ⁆ e2Subalgebra) :=
    ⟨fun e => heisenberg3_not_iso_e2.false (planeDegPosPointwiseEquivHeisenberg.symm.trans e)⟩
  have h_no_e2_neg : IsEmpty (pointwiseStab planeDegNeg ≃ₗ⁅ℝ⁆ e2Subalgebra) :=
    ⟨fun e => heisenberg3_not_iso_e2.false (planeDegNegPointwiseEquivHeisenberg.symm.trans e)⟩
  have h_no_e2_null : IsEmpty (pointwiseStab planeDegNull ≃ₗ⁅ℝ⁆ e2Subalgebra) := by
    refine ⟨fun e => ?_⟩
    have h0 : ⁅(⟨e2RotZ, e2_gens_mem_e2_subalgebra.1⟩ : e2Subalgebra),
        (⟨e2Shear1, e2_gens_mem_e2_subalgebra.2.1⟩ : e2Subalgebra)⁆ = (0 : e2Subalgebra) := by
      have h1 := congrArg e (deg_null_abelian
        (e.symm (⟨e2RotZ, e2_gens_mem_e2_subalgebra.1⟩ : e2Subalgebra))
        (e.symm (⟨e2Shear1, e2_gens_mem_e2_subalgebra.2.1⟩ : e2Subalgebra)))
      simpa [LieEquiv.map_lie] using h1
    rcases wigner_little_groups_5graded.2.1 with ⟨h01, _, _, _⟩
    have h02 := congrArg (fun M : e2Subalgebra => M.1 0 2) h0
    change (lieBracketMat e2RotZ e2Shear1) 0 2 = 0 at h02
    rw [h01] at h02
    norm_num [e2Shear2] at h02
  exact ⟨h_pt_pos, deg_set_pos_finrank, h_pt_neg, deg_set_neg_finrank, deg_null_pt_finrank,
    deg_null_abelian, deg_set_null_finrank, h_no_e2_pos, h_no_e2_neg, h_no_e2_null⟩

end AssociativeThreePlanes

section NoncommutativityWitnesses

theorem mat3_int_noncomm_witness :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℤ, A * B ≠ B * A := by
  let A : Matrix (Fin 3) (Fin 3) ℤ := Matrix.single 0 1 1
  let B : Matrix (Fin 3) (Fin 3) ℤ := Matrix.single 1 2 1
  refine ⟨A, B, ?_⟩
  intro h
  have h02 := congrFun (congrFun h 0) 2
  norm_num [A, B, Matrix.mul_apply, Fin.sum_univ_three] at h02

theorem mat3_complex_noncomm_witness :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℂ, A * B ≠ B * A := by
  refine ⟨su21GenMat 0, su21GenMat 1, ?_⟩
  intro h
  have h00 := congrArg Complex.im (congrFun (congrFun h 0) 0)
  norm_num [su21GenMat, Matrix.mul_apply, Fin.sum_univ_three] at h00

theorem mat3_real_noncomm_witness :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℝ, A * B ≠ B * A := by
  refine ⟨so3Gen1, so3Gen2, ?_⟩
  intro h
  have h01 := congrFun (congrFun h 0) 1
  norm_num [so3Gen1, so3Gen2, Matrix.mul_apply, Fin.sum_univ_three] at h01

theorem mat5_real_noncomm_witness :
    ∃ A B : Matrix (Fin 5) (Fin 5) ℝ, A * B ≠ B * A := by
  let A : Matrix (Fin 5) (Fin 5) ℝ := Matrix.single 0 1 1
  let B : Matrix (Fin 5) (Fin 5) ℝ := Matrix.single 1 2 1
  refine ⟨A, B, ?_⟩
  intro h
  have h02 := congrFun (congrFun h 0) 2
  norm_num [A, B, Matrix.mul_apply, Fin.sum_univ_five] at h02

theorem mat8_rat_noncomm_witness :
    ∃ A B : Matrix (Fin 8) (Fin 8) ℚ, A * B ≠ B * A := by
  refine ⟨quatI1Rat, quatI2Rat, ?_⟩
  intro h
  have h00 : (quatI1Rat * quatI2Rat) 0 0 = (quatI2Rat * quatI1Rat) 0 0 :=
    congrFun (congrFun h 0) 0
  have h12 : quatI1 * quatI2 ≠ quatI2 * quatI1 := mat8_int_noncomm_witness
  apply h12
  ext i j
  have hij := congrFun (congrFun h i) j
  rw [quatI1Rat, quatI2Rat, ← mat8_int_to_rat_mul, ← mat8_int_to_rat_mul] at hij
  simp only [mat8IntToRat, Matrix.map_apply, eq_intCast, Int.cast_inj] at hij
  exact hij

theorem mat8_real_noncomm_witness :
    ∃ A B : Matrix (Fin 8) (Fin 8) ℝ, A * B ≠ B * A := by
  let A : Matrix (Fin 8) (Fin 8) ℝ := Matrix.single 0 1 1
  let B : Matrix (Fin 8) (Fin 8) ℝ := Matrix.single 1 2 1
  refine ⟨A, B, ?_⟩
  intro h
  have h02 := congrFun (congrFun h 0) 2
  norm_num [A, B, Matrix.mul_apply, Fin.sum_univ_eight] at h02

end NoncommutativityWitnesses

end

end InfoGeometry.PureMath.G22OrbitsAndAssociativePlanes
