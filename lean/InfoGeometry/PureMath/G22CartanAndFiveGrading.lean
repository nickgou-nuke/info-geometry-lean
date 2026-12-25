/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Lie.Killing
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import InfoGeometry.PureMath.SplitOctonionZornCore
import InfoGeometry.Algebra.Zorn.SplitDerivation
import InfoGeometry.Lie.CanonicalZornDerivation
import InfoGeometry.Lie.CanonicalZornDerivationDimension
import InfoGeometry.Lie.CanonicalZornRootPairing
import InfoGeometry.Lie.CanonicalZornIsKilling
import InfoGeometry.Exceptional.SplitOctonionG2FiveGrading
import InfoGeometry.PureMath.NarainSpacetimeDrazin

/-!
# Cartan Involution, Killing Signature (8,6), (2,4) Casimirs, and 5-Grading of g_{2(2)}
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.PureMath.G22CartanAndFiveGrading

open scoped BigOperators
open Matrix
open InfoGeometry.Algebra
open InfoGeometry.Algebra.ZornVectorMatrix
open InfoGeometry.Lie.CanonicalZornDerivation
open InfoGeometry.Lie.CanonicalZornDerivationDimension
open InfoGeometry.Lie.CanonicalZornCartanAdjointAction
open InfoGeometry.Lie.CanonicalZornCartanAdjointRootDecomposition
open InfoGeometry.Lie.CanonicalZornRootPairing
open InfoGeometry.Lie.CanonicalZornIsKilling
open InfoGeometry.Lie.SplitOctonionAxialCartanErlangen
open InfoGeometry.Exceptional.SplitOctonionG2FiveGrading
open InfoGeometry.PureMath.SplitOctonionZornCore
open InfoGeometry.PureMath.NarainSpacetimeDrazin

abbrev Der := InfoGeometry.Lie.CanonicalZornDerivation.canonicalZornDerivations
abbrev Sl3 := LieAlgebra.SpecialLinear.sl (Fin 3) ℝ

section SplitCoordinatesAndCartanInvolution

/-- Canonical Cartan reflection `S_zorn(a, v, w, b) = (b, -w, -v, a)` on `ZornVectorMatrix`. -/
def zornCartanFlip {R : Type*} [Ring R] (X : ZornVectorMatrix R) : ZornVectorMatrix R :=
  ⟨X.b, -X.w, -X.v, X.a⟩

theorem zorn_cartan_flip_involutive {R : Type*} [Ring R] (X : ZornVectorMatrix R) :
    zornCartanFlip (zornCartanFlip X) = X := by
  ext i
  · rfl
  · fin_cases i <;> simp [zornCartanFlip]
  · fin_cases i <;> simp [zornCartanFlip]
  · rfl

theorem zorn_cartan_flip_add {R : Type*} [Ring R] (X Y : ZornVectorMatrix R) :
    zornCartanFlip (ZornVectorMatrix.add X Y) =
      ZornVectorMatrix.add (zornCartanFlip X) (zornCartanFlip Y) := by
  ext i
  · rfl
  · fin_cases i <;> simp [zornCartanFlip, ZornVectorMatrix.add] <;> abel
  · fin_cases i <;> simp [zornCartanFlip, ZornVectorMatrix.add] <;> abel
  · rfl

theorem zorn_cartan_flip_smul {R : Type*} [CommRing R] (r : R) (X : ZornVectorMatrix R) :
    zornCartanFlip (ZornVectorMatrix.smul r X) =
      ZornVectorMatrix.smul r (zornCartanFlip X) := by
  ext i
  · rfl
  · fin_cases i <;> simp [zornCartanFlip, ZornVectorMatrix.smul]
  · fin_cases i <;> simp [zornCartanFlip, ZornVectorMatrix.smul]
  · rfl

theorem zorn_cartan_flip_mul {R : Type*} [CommRing R] (X Y : ZornVectorMatrix R) :
    zornCartanFlip (ZornVectorMatrix.mul X Y) =
      ZornVectorMatrix.mul (zornCartanFlip X) (zornCartanFlip Y) := by
  ext i
  · simp [zornCartanFlip, ZornVectorMatrix.mul, ZornVec3.dot, Fin.sum_univ_three]
    ring
  · fin_cases i <;>
    · simp [zornCartanFlip, ZornVectorMatrix.mul, ZornVec3.cross]
      ring
  · fin_cases i <;>
    · simp [zornCartanFlip, ZornVectorMatrix.mul, ZornVec3.cross]
      ring
  · simp [zornCartanFlip, ZornVectorMatrix.mul, ZornVec3.dot, Fin.sum_univ_three]
    ring

theorem zorn_cartan_flip_bilin44 (X Y : ZornVectorMatrix ℝ) :
    zornBilin44 (zornCartanFlip X) (zornCartanFlip Y) = zornBilin44 X Y := by
  simp [zorn_bilin44_eq_coord, zornCartanFlip, ZornVec3.dot, Fin.sum_univ_three]
  ring

/-- Negated transpose on `sl(3, R)`. -/
def sl3NegTranspose {R : Type*} [CommRing R] (M : LieAlgebra.SpecialLinear.sl (Fin 3) R) :
    LieAlgebra.SpecialLinear.sl (Fin 3) R :=
  ⟨-M.1ᵀ, by
    change Matrix.trace (-M.1ᵀ) = 0
    rw [Matrix.trace_neg, Matrix.trace_transpose]
    have hM : Matrix.trace M.1 = 0 := M.2
    rw [hM, neg_zero]⟩

@[simp] theorem sl3_neg_transpose_val {R : Type*} [CommRing R]
    (M : LieAlgebra.SpecialLinear.sl (Fin 3) R) :
    (sl3NegTranspose M).1 = -M.1ᵀ := rfl

/-- Cartan involution on `ZornVectorMatrix.Derivation` induced by `zornCartanFlip`. -/
def cartanInvolutionVDer {R : Type*} [CommRing R]
    (D : ZornVectorMatrix.Derivation (R := R)) :
    ZornVectorMatrix.Derivation (R := R) where
  toFun X := zornCartanFlip (D (zornCartanFlip X))
  map_add' X Y := by
    rw [zorn_cartan_flip_add, D.map_add, zorn_cartan_flip_add]
  map_smul' r X := by
    rw [zorn_cartan_flip_smul, D.map_smul, zorn_cartan_flip_smul]
  map_mul' X Y := by
    rw [zorn_cartan_flip_mul, D.map_mul, zorn_cartan_flip_add,
      zorn_cartan_flip_mul, zorn_cartan_flip_mul,
      zorn_cartan_flip_involutive, zorn_cartan_flip_involutive]

@[simp] theorem cartan_involution_vder_apply {R : Type*} [CommRing R]
    (D : ZornVectorMatrix.Derivation (R := R)) (X : ZornVectorMatrix R) :
    cartanInvolutionVDer D X = zornCartanFlip (D (zornCartanFlip X)) := rfl

theorem cartan_involution_vder_involutive {R : Type*} [CommRing R]
    (D : ZornVectorMatrix.Derivation (R := R)) :
    cartanInvolutionVDer (cartanInvolutionVDer D) = D := by
  apply ZornVectorMatrix.Derivation.ext
  intro X
  simp [cartan_involution_vder_apply, zorn_cartan_flip_involutive]

theorem cartan_involution_vder_split {R : Type*} [CommRing R]
    (M : LieAlgebra.SpecialLinear.sl (Fin 3) R) (p q : ZornVec3 R) :
    cartanInvolutionVDer (splitDerivation M p q) =
      splitDerivation (sl3NegTranspose M) (-q) (-p) := by
  apply ZornVectorMatrix.Derivation.ext
  intro X
  ext i
  · simp [cartan_involution_vder_apply, zornCartanFlip, splitDerivation_apply,
      matrixAction, offDiagonalAction, ZornVec3.dot, Fin.sum_univ_three]
  · fin_cases i <;>
    · simp [cartan_involution_vder_apply, zornCartanFlip, splitDerivation_apply,
        matrixAction, offDiagonalAction, sl3NegTranspose, Matrix.mulVec, dotProduct,
        ZornVec3.cross, Fin.sum_univ_three]
      ring
  · fin_cases i <;>
    · simp [cartan_involution_vder_apply, zornCartanFlip, splitDerivation_apply,
        matrixAction, offDiagonalAction, sl3NegTranspose, Matrix.mulVec, dotProduct,
        ZornVec3.cross, Fin.sum_univ_three]
      ring
  · simp [cartan_involution_vder_apply, zornCartanFlip, splitDerivation_apply,
      matrixAction, offDiagonalAction, ZornVec3.dot, Fin.sum_univ_three]

/-- Lie algebra automorphism `θ` on `ZornVectorMatrix.Derivation`. -/
def cartanInvolutionVDerEquiv {R : Type*} [CommRing R] :
    ZornVectorMatrix.Derivation (R := R) ≃ₗ⁅R⁆ ZornVectorMatrix.Derivation (R := R) where
  toFun := cartanInvolutionVDer
  invFun := cartanInvolutionVDer
  left_inv := cartan_involution_vder_involutive
  right_inv := cartan_involution_vder_involutive
  map_add' D E := by
    apply ZornVectorMatrix.Derivation.ext
    intro X
    exact zorn_cartan_flip_add (D (zornCartanFlip X)) (E (zornCartanFlip X))
  map_smul' r D := by
    apply ZornVectorMatrix.Derivation.ext
    intro X
    exact zorn_cartan_flip_smul r (D (zornCartanFlip X))
  map_lie' {D E} := by
    apply ZornVectorMatrix.Derivation.ext
    intro X
    change zornCartanFlip (ZornVectorMatrix.add (D (E (zornCartanFlip X)))
        (ZornVectorMatrix.neg (E (D (zornCartanFlip X))))) =
      ZornVectorMatrix.add (zornCartanFlip (D (zornCartanFlip (zornCartanFlip (E (zornCartanFlip X))))))
        (ZornVectorMatrix.neg (zornCartanFlip (E (zornCartanFlip (zornCartanFlip (D (zornCartanFlip X)))))))
    rw [zorn_cartan_flip_involutive, zorn_cartan_flip_involutive, zorn_cartan_flip_add]
    congr 1

/-- Cartan involution `θ` on canonical derivations `Der = canonicalZornDerivations`. -/
def cartanInvolution : Der ≃ₗ⁅ℝ⁆ Der :=
  (vectorCanonicalLieEquiv.symm.trans cartanInvolutionVDerEquiv).trans vectorCanonicalLieEquiv

/-- Canonical embedding of `splitDerivation M p q` into `Der`. -/
def splitDer (M : Sl3) (p q : ZornVec3 ℝ) : Der :=
  vectorCanonicalLieEquiv (splitDerivation M p q)

theorem split_der_injective :
    Function.Injective (fun t : Sl3 × ZornVec3 ℝ × ZornVec3 ℝ => splitDer t.1 t.2.1 t.2.2) := by
  intro t₁ t₂ h
  apply splitDerivation_injective
  exact vectorCanonicalLieEquiv.injective h

private lemma split_der_inj {M N : Sl3} {p q r s : ZornVec3 ℝ}
    (h : splitDer M p q = splitDer N r s) : M = N ∧ p = r ∧ q = s := by
  have ht : (M, p, q) = (N, r, s) := split_der_injective h
  exact ⟨congrArg Prod.fst ht, congrArg (fun t => t.2.1) ht, congrArg (fun t => t.2.2) ht⟩

private lemma split_der_congr {M₁ M₂ : Sl3} {p₁ p₂ q₁ q₂ : ZornVec3 ℝ}
    (hM : M₁ = M₂) (hp : p₁ = p₂) (hq : q₁ = q₂) :
    splitDer M₁ p₁ q₁ = splitDer M₂ p₂ q₂ := by
  subst hM hp hq
  rfl

theorem split_der_add (M N : Sl3) (p q r s : ZornVec3 ℝ) :
    splitDer M p q + splitDer N r s = splitDer (M + N) (p + r) (q + s) := by
  apply vectorCanonicalLieEquiv.symm.injective
  rw [map_add]
  change splitDerivation M p q + splitDerivation N r s = splitDerivation (M + N) (p + r) (q + s)
  apply ZornVectorMatrix.Derivation.ext
  intro X
  change ZornVectorMatrix.add (splitDerivation M p q X) (splitDerivation N r s X) = _
  ext i
  · simp [splitDerivation_apply, matrixAction, offDiagonalAction, ZornVec3.dot, Fin.sum_univ_three]
    ring
  · fin_cases i <;>
    · simp [splitDerivation_apply, matrixAction, offDiagonalAction, Matrix.mulVec, dotProduct,
        ZornVec3.cross, Fin.sum_univ_three]
      ring
  · fin_cases i <;>
    · simp [splitDerivation_apply, matrixAction, offDiagonalAction, Matrix.mulVec, dotProduct,
        ZornVec3.cross, Fin.sum_univ_three]
      ring
  · simp [splitDerivation_apply, matrixAction, offDiagonalAction, ZornVec3.dot, Fin.sum_univ_three]
    ring

theorem split_der_smul (c : ℝ) (M : Sl3) (p q : ZornVec3 ℝ) :
    c • splitDer M p q = splitDer (c • M) (c • p) (c • q) := by
  apply vectorCanonicalLieEquiv.symm.injective
  rw [map_smul]
  change c • splitDerivation M p q = splitDerivation (c • M) (c • p) (c • q)
  apply ZornVectorMatrix.Derivation.ext
  intro X
  change ZornVectorMatrix.smul c (splitDerivation M p q X) = _
  ext i
  · simp [splitDerivation_apply, matrixAction, offDiagonalAction, ZornVec3.dot, Fin.sum_univ_three]
    ring
  · fin_cases i <;>
    · simp [splitDerivation_apply, matrixAction, offDiagonalAction, Matrix.mulVec, dotProduct,
        ZornVec3.cross, Fin.sum_univ_three]
      ring
  · fin_cases i <;>
    · simp [splitDerivation_apply, matrixAction, offDiagonalAction, Matrix.mulVec, dotProduct,
        ZornVec3.cross, Fin.sum_univ_three]
      ring
  · simp [splitDerivation_apply, matrixAction, offDiagonalAction, ZornVec3.dot, Fin.sum_univ_three]
    ring

theorem split_der_neg (M : Sl3) (p q : ZornVec3 ℝ) :
    -splitDer M p q = splitDer (-M) (-p) (-q) := by
  rw [← neg_one_smul ℝ (splitDer M p q)]
  simpa using split_der_smul (-1 : ℝ) M p q

theorem split_der_sub (M N : Sl3) (p q r s : ZornVec3 ℝ) :
    splitDer M p q - splitDer N r s = splitDer (M - N) (p - r) (q - s) := by
  rw [_root_.sub_eq_add_neg, split_der_neg, split_der_add, _root_.sub_eq_add_neg,
    _root_.sub_eq_add_neg, _root_.sub_eq_add_neg]

theorem split_der_zero : splitDer (0 : Sl3) (0 : ZornVec3 ℝ) (0 : ZornVec3 ℝ) = 0 := by
  simpa using (split_der_smul (0 : ℝ) (0 : Sl3) (0 : ZornVec3 ℝ) (0 : ZornVec3 ℝ)).symm

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

private lemma fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> simp

theorem split_der_bracket (M N : Sl3) (p q r s : ZornVec3 ℝ) :
    ⁅splitDer M p q, splitDer N r s⁆ =
      splitDer (splitBracketMatrix M N p q r s)
        (M.1 *ᵥ r - N.1 *ᵥ p - 2 • ZornVec3.cross q s)
        (-M.1ᵀ *ᵥ s + N.1ᵀ *ᵥ q + 2 • ZornVec3.cross p r) := by
  have hv :
      (-M.1ᵀ *ᵥ s + N.1ᵀ *ᵥ q + 2 • ZornVec3.cross p r) =
      (-(M.1ᵀ *ᵥ s) + N.1ᵀ *ᵥ q + 2 • ZornVec3.cross p r) := by
    ext a
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [hv]
  change ⁅vectorCanonicalLieEquiv (splitDerivation M p q),
      vectorCanonicalLieEquiv (splitDerivation N r s)⁆ =
    vectorCanonicalLieEquiv (splitDerivation _ _ _)
  rw [← vectorCanonicalLieEquiv.map_lie, splitDerivation_bracket]

@[simp] theorem cartan_involution_involutive (D : Der) :
    cartanInvolution (cartanInvolution D) = D := by
  simp [cartanInvolution, cartanInvolutionVDerEquiv, cartan_involution_vder_involutive]

theorem cartan_involution_split (M : Sl3) (p q : ZornVec3 ℝ) :
    cartanInvolution (splitDer M p q) = splitDer (sl3NegTranspose M) (-q) (-p) := by
  simp [cartanInvolution, splitDer, cartanInvolutionVDerEquiv, cartan_involution_vder_split]

/-- Explicit `8 × 8` matrix action of `splitDerivation M p q` on `zornToFinCoord X`. -/
def splitDerivationMat8 (M : Sl3) (p q : ZornVec3 ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  !![0,        0,      -q 0,       -q 1,       -q 2,       p 0,       p 1,       p 2;
     0,        0,       q 0,        q 1,        q 2,      -p 0,      -p 1,      -p 2;
    -p 0,    p 0,   M.1 0 0,    M.1 0 1,    M.1 0 2,         0,    -q 2,       q 1;
    -p 1,    p 1,   M.1 1 0,    M.1 1 1,    M.1 1 2,       q 2,       0,      -q 0;
    -p 2,    p 2,   M.1 2 0,    M.1 2 1,    M.1 2 2,      -q 1,     q 0,         0;
     q 0,   -q 0,         0,       p 2,       -p 1, -M.1 0 0,  -M.1 1 0,  -M.1 2 0;
     q 1,   -q 1,      -p 2,         0,        p 0, -M.1 0 1,  -M.1 1 1,  -M.1 2 1;
     q 2,   -q 2,       p 1,      -p 0,          0, -M.1 0 2,  -M.1 1 2,  -M.1 2 2]

theorem split_derivation_mat8_mul_vec (M : Sl3) (p q : ZornVec3 ℝ) (X : ZornVectorMatrix ℝ) :
    splitDerivationMat8 M p q *ᵥ zornToFinCoord X =
      zornToFinCoord (splitDerivation M p q X) := by
  ext i
  fin_cases i <;>
    simp [splitDerivationMat8, zornToFinCoord, splitDerivation_apply, matrixAction,
      offDiagonalAction, Matrix.mulVec, dotProduct, ZornVec3.dot, ZornVec3.cross,
      Fin.sum_univ_eight, Fin.sum_univ_three] <;>
    ring

/-- Coordinate conversion `Params → Sl3`. -/
def paramToSl3 (p : Params) : Sl3 :=
  ⟨!![p 6 + p 13, -p 5, -p 11;
      -p 1,       -p 6, -p 12;
      -p 2,       -p 7, -p 13], by
    change Matrix.trace (!![p 6 + p 13, -p 5, -p 11;
      -p 1, -p 6, -p 12; -p 2, -p 7, -p 13] : Matrix (Fin 3) (Fin 3) ℝ) = 0
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three]⟩

/-- Coordinate conversion `Params → ZornVec3 ℝ` (upper vector). -/
def paramToP (p : Params) : ZornVec3 ℝ := ![-p 10, p 9, -p 4]

/-- Coordinate conversion `Params → ZornVec3 ℝ` (lower vector). -/
def paramToQ (p : Params) : ZornVec3 ℝ := ![-p 0, -p 3, -p 8]

/-- Inverse coordinate conversion `(M, p, q) → Params`. -/
def splitToParam (M : Sl3) (p q : ZornVec3 ℝ) : Params :=
  ![-q 0, -M.1 1 0, -M.1 2 0, -q 1, -p 2, -M.1 0 1, -M.1 1 1,
    -M.1 2 1, -q 2, p 1, -p 0, -M.1 0 2, -M.1 1 2, -M.1 2 2]

theorem parameter_derivation_eq_split (p : Params) :
    parameterDerivation p = splitDerivation (paramToSl3 p) (paramToP p) (paramToQ p) := by
  apply ZornVectorMatrix.Derivation.ext
  intro X
  ext i
  · simp [parameterDerivation, parameterAction, splitDerivation_apply, matrixAction,
      offDiagonalAction, paramToSl3, paramToP, paramToQ, ZornVec3.dot, Fin.sum_univ_three]
    ring
  · fin_cases i <;>
    · simp [parameterDerivation, parameterAction, splitDerivation_apply, matrixAction,
        offDiagonalAction, paramToSl3, paramToP, paramToQ, Matrix.mulVec, dotProduct,
        ZornVec3.cross, Fin.sum_univ_three]
      ring
  · fin_cases i <;>
    · simp [parameterDerivation, parameterAction, splitDerivation_apply, matrixAction,
        offDiagonalAction, paramToSl3, paramToP, paramToQ, Matrix.mulVec, dotProduct,
        ZornVec3.cross, Fin.sum_univ_three]
      ring
  · simp [parameterDerivation, parameterAction, splitDerivation_apply, matrixAction,
      offDiagonalAction, paramToSl3, paramToP, paramToQ, ZornVec3.dot, Fin.sum_univ_three]
    ring

theorem canonical_param_eq_split_der (p : Params) :
    canonicalParameterLinearEquiv p = splitDer (paramToSl3 p) (paramToP p) (paramToQ p) := by
  change vectorCanonicalLinearEquiv (parameterDerivation p) =
    vectorCanonicalLinearEquiv (splitDerivation (paramToSl3 p) (paramToP p) (paramToQ p))
  congr 1
  exact parameter_derivation_eq_split p

theorem param_to_split_to_param (M : Sl3) (p q : ZornVec3 ℝ) :
    paramToSl3 (splitToParam M p q) = M ∧
      paramToP (splitToParam M p q) = p ∧
      paramToQ (splitToParam M p q) = q := by
  have hM : M.1 0 0 = -M.1 1 1 - M.1 2 2 := by
    have htr : Matrix.trace M.1 = 0 := M.2
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three] at htr
    linarith
  refine ⟨?_, ?_, ?_⟩
  · apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [paramToSl3, splitToParam, hM]; ring
  · ext i
    fin_cases i <;> simp [paramToP, splitToParam]
  · ext i
    fin_cases i <;> simp [paramToQ, splitToParam]

theorem split_to_param_to_split (x : Params) :
    splitToParam (paramToSl3 x) (paramToP x) (paramToQ x) = x := by
  funext i
  fin_cases i <;> simp [splitToParam, paramToSl3, paramToP, paramToQ]

theorem split_der_eq_canonical_param (M : Sl3) (p q : ZornVec3 ℝ) :
    splitDer M p q = canonicalParameterLinearEquiv (splitToParam M p q) := by
  rw [canonical_param_eq_split_der]
  rcases param_to_split_to_param M p q with ⟨hM, hp, hq⟩
  rw [hM, hp, hq]

theorem split_der_surjective (D : Der) :
    ∃ (M : Sl3) (p q : ZornVec3 ℝ), D = splitDer M p q := by
  let x := canonicalParameterLinearEquiv.symm D
  refine ⟨paramToSl3 x, paramToP x, paramToQ x, ?_⟩
  rw [← canonical_param_eq_split_der]
  exact (canonicalParameterLinearEquiv.apply_symm_apply D).symm

/-- Cartan involution on `Params`. -/
def cartanInvolutionParams : Params →ₗ[ℝ] Params where
  toFun p :=
    ![-p 10, -p 5, -p 11, p 9, -p 8, -p 1, -p 6, -p 12, -p 4, p 3, -p 0, -p 2, -p 7, -p 13]
  map_add' p q := by
    funext i
    fin_cases i <;> simp [_root_.add_comm]
  map_smul' r p := by
    funext i
    fin_cases i <;> simp

theorem cartan_involution_params_compat (p : Params) :
    cartanInvolution (canonicalParameterLinearEquiv p) =
      canonicalParameterLinearEquiv (cartanInvolutionParams p) := by
  rw [canonical_param_eq_split_der, cartan_involution_split,
    split_der_eq_canonical_param]
  congr 1
  funext i
  fin_cases i <;>
    simp [splitToParam, sl3NegTranspose, paramToSl3, paramToP, paramToQ,
      cartanInvolutionParams]

end SplitCoordinatesAndCartanInvolution

section KillingFormAndCartanDecomposition

private def adSplitParams (M : Sl3) (p q : ZornVec3 ℝ) : Module.End ℝ Params where
  toFun x :=
    splitToParam (splitBracketMatrix M (paramToSl3 x) p q (paramToP x) (paramToQ x))
      (M.1 *ᵥ paramToP x - (paramToSl3 x).1 *ᵥ p - 2 • ZornVec3.cross q (paramToQ x))
      (-M.1ᵀ *ᵥ paramToQ x + (paramToSl3 x).1ᵀ *ᵥ q + 2 • ZornVec3.cross p (paramToP x))
  map_add' x y := by
    have hsum :
        (canonicalParameterLinearEquiv.symm
          ⁅splitDer M p q, canonicalParameterLinearEquiv (x + y)⁆) =
        canonicalParameterLinearEquiv.symm
          ⁅splitDer M p q, canonicalParameterLinearEquiv x⁆ +
        canonicalParameterLinearEquiv.symm
          ⁅splitDer M p q, canonicalParameterLinearEquiv y⁆ := by
      rw [map_add, lie_add, map_add]
    have hev (z : Params) :
        canonicalParameterLinearEquiv.symm
            ⁅splitDer M p q, canonicalParameterLinearEquiv z⁆ =
          splitToParam (splitBracketMatrix M (paramToSl3 z) p q (paramToP z) (paramToQ z))
            (M.1 *ᵥ paramToP z - (paramToSl3 z).1 *ᵥ p - 2 • ZornVec3.cross q (paramToQ z))
            (-M.1ᵀ *ᵥ paramToQ z + (paramToSl3 z).1ᵀ *ᵥ q + 2 • ZornVec3.cross p (paramToP z)) := by
      rw [canonical_param_eq_split_der, split_der_bracket, split_der_eq_canonical_param,
        LinearEquiv.symm_apply_apply]
    simpa only [hev] using hsum
  map_smul' r x := by
    have hsm :
        (canonicalParameterLinearEquiv.symm
          ⁅splitDer M p q, canonicalParameterLinearEquiv (r • x)⁆) =
        r • canonicalParameterLinearEquiv.symm
          ⁅splitDer M p q, canonicalParameterLinearEquiv x⁆ := by
      rw [map_smul, lie_smul, map_smul]
    have hev (z : Params) :
        canonicalParameterLinearEquiv.symm
            ⁅splitDer M p q, canonicalParameterLinearEquiv z⁆ =
          splitToParam (splitBracketMatrix M (paramToSl3 z) p q (paramToP z) (paramToQ z))
            (M.1 *ᵥ paramToP z - (paramToSl3 z).1 *ᵥ p - 2 • ZornVec3.cross q (paramToQ z))
            (-M.1ᵀ *ᵥ paramToQ z + (paramToSl3 z).1ᵀ *ᵥ q + 2 • ZornVec3.cross p (paramToP z)) := by
      rw [canonical_param_eq_split_der, split_der_bracket, split_der_eq_canonical_param,
        LinearEquiv.symm_apply_apply]
    simpa only [hev, RingHom.id_apply] using hsm

private theorem conj_ad_split_der (M : Sl3) (p q : ZornVec3 ℝ) :
    canonicalParameterLinearEquiv.symm.conj (LieAlgebra.ad ℝ Der (splitDer M p q)) =
      adSplitParams M p q := by
  ext x
  rw [LinearEquiv.conj_apply, LinearMap.comp_apply]
  dsimp
  rw [canonical_param_eq_split_der, split_der_bracket,
    split_der_eq_canonical_param, LinearEquiv.symm_apply_apply]
  rfl

/-- Exact algebraic formula for the `14 × 14` Killing form on `Der` in `splitDer` coordinates. -/
private lemma killing_diag_0_to_4 (M N : Sl3) (p q r s : ZornVec3 ℝ)
    (hM : M.1 2 2 = -M.1 0 0 - M.1 1 1) (hN : N.1 2 2 = -N.1 0 0 - N.1 1 1) :
    let t := fun i => (adSplitParams M p q (adSplitParams N r s (Pi.single i (1 : ℝ)))) i
    t 0 = M.1 0 0 * N.1 0 0 + M.1 1 0 * N.1 0 1 + M.1 2 0 * N.1 0 2 +
        4 * p 1 * s 1 + 4 * p 2 * s 2 + 2 * q 0 * r 0 + 3 * q 1 * r 1 + 3 * q 2 * r 2 ∧
      t 1 = M.1 0 0 * N.1 0 0 - M.1 0 0 * N.1 1 1 + 2 * M.1 1 0 * N.1 0 1 -
        M.1 1 1 * N.1 0 0 + M.1 1 1 * N.1 1 1 + M.1 1 2 * N.1 2 1 + M.1 2 0 * N.1 0 2 +
        3 * p 1 * s 1 + 3 * q 0 * r 0 ∧
      t 2 = 4 * M.1 0 0 * N.1 0 0 + 2 * M.1 0 0 * N.1 1 1 + M.1 1 0 * N.1 0 1 +
        2 * M.1 1 1 * N.1 0 0 + M.1 1 1 * N.1 1 1 + 2 * M.1 2 0 * N.1 0 2 + M.1 2 1 * N.1 1 2 +
        3 * p 2 * s 2 + 3 * q 0 * r 0 ∧
      t 3 = M.1 0 1 * N.1 1 0 + M.1 1 1 * N.1 1 1 + M.1 2 1 * N.1 1 2 +
        4 * p 0 * s 0 + 4 * p 2 * s 2 + 3 * q 0 * r 0 + 2 * q 1 * r 1 + 3 * q 2 * r 2 ∧
      t 4 = M.1 0 0 * N.1 0 0 + M.1 0 0 * N.1 1 1 + M.1 1 1 * N.1 0 0 +
        M.1 1 1 * N.1 1 1 + M.1 2 0 * N.1 0 2 + M.1 2 1 * N.1 1 2 +
        3 * p 0 * s 0 + 3 * p 1 * s 1 + 2 * p 2 * s 2 + 4 * q 0 * r 0 + 4 * q 1 * r 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · dsimp [adSplitParams]
    simp [splitToParam, splitBracketMatrix, mixedMatrix, paramToSl3, paramToP, paramToQ,
      Matrix.mulVec, Matrix.vecMul, Matrix.mul_apply, dotProduct, ZornVec3.dot, ZornVec3.cross,
      Fin.sum_univ_three, hM, hN]; ring

private lemma killing_diag_5_to_9 (M N : Sl3) (p q r s : ZornVec3 ℝ)
    (hM : M.1 2 2 = -M.1 0 0 - M.1 1 1) (hN : N.1 2 2 = -N.1 0 0 - N.1 1 1) :
    let t := fun i => (adSplitParams M p q (adSplitParams N r s (Pi.single i (1 : ℝ)))) i
    t 5 = M.1 0 0 * N.1 0 0 - M.1 0 0 * N.1 1 1 + 2 * M.1 0 1 * N.1 1 0 +
        M.1 0 2 * N.1 2 0 - M.1 1 1 * N.1 0 0 + M.1 1 1 * N.1 1 1 + M.1 2 1 * N.1 1 2 +
        3 * p 0 * s 0 + 3 * q 1 * r 1 ∧
      t 6 = 2 * M.1 0 1 * N.1 1 0 + 2 * M.1 1 0 * N.1 0 1 + M.1 1 2 * N.1 2 1 +
        M.1 2 1 * N.1 1 2 + p 0 * s 0 + 2 * p 1 * s 1 + q 0 * r 0 + 2 * q 1 * r 1 ∧
      t 7 = M.1 0 0 * N.1 0 0 + 2 * M.1 0 0 * N.1 1 1 + M.1 0 1 * N.1 1 0 +
        2 * M.1 1 1 * N.1 0 0 + 4 * M.1 1 1 * N.1 1 1 + M.1 2 0 * N.1 0 2 +
        2 * M.1 2 1 * N.1 1 2 + 3 * p 2 * s 2 + 3 * q 1 * r 1 ∧
      t 8 = M.1 0 0 * N.1 0 0 + M.1 0 0 * N.1 1 1 + M.1 0 2 * N.1 2 0 +
        M.1 1 1 * N.1 0 0 + M.1 1 1 * N.1 1 1 + M.1 1 2 * N.1 2 1 +
        4 * p 0 * s 0 + 4 * p 1 * s 1 + 3 * q 0 * r 0 + 3 * q 1 * r 1 + 2 * q 2 * r 2 ∧
      t 9 = M.1 1 0 * N.1 0 1 + M.1 1 1 * N.1 1 1 + M.1 1 2 * N.1 2 1 +
        3 * p 0 * s 0 + 2 * p 1 * s 1 + 3 * p 2 * s 2 + 4 * q 0 * r 0 + 4 * q 2 * r 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · dsimp [adSplitParams]
    simp [splitToParam, splitBracketMatrix, mixedMatrix, paramToSl3, paramToP, paramToQ,
      Matrix.mulVec, Matrix.vecMul, Matrix.mul_apply, dotProduct, ZornVec3.dot, ZornVec3.cross,
      Fin.sum_univ_three, hM, hN]; ring

private lemma killing_diag_10_to_13 (M N : Sl3) (p q r s : ZornVec3 ℝ)
    (hM : M.1 2 2 = -M.1 0 0 - M.1 1 1) (hN : N.1 2 2 = -N.1 0 0 - N.1 1 1) :
    let t := fun i => (adSplitParams M p q (adSplitParams N r s (Pi.single i (1 : ℝ)))) i
    t 10 = M.1 0 0 * N.1 0 0 + M.1 0 1 * N.1 1 0 + M.1 0 2 * N.1 2 0 +
        2 * p 0 * s 0 + 3 * p 1 * s 1 + 3 * p 2 * s 2 + 4 * q 1 * r 1 + 4 * q 2 * r 2 ∧
      t 11 = 4 * M.1 0 0 * N.1 0 0 + 2 * M.1 0 0 * N.1 1 1 + M.1 0 1 * N.1 1 0 +
        2 * M.1 0 2 * N.1 2 0 + 2 * M.1 1 1 * N.1 0 0 + M.1 1 1 * N.1 1 1 +
        M.1 1 2 * N.1 2 1 + 3 * p 0 * s 0 + 3 * q 2 * r 2 ∧
      t 12 = M.1 0 0 * N.1 0 0 + 2 * M.1 0 0 * N.1 1 1 + M.1 0 2 * N.1 2 0 +
        M.1 1 0 * N.1 0 1 + 2 * M.1 1 1 * N.1 0 0 + 4 * M.1 1 1 * N.1 1 1 +
        2 * M.1 1 2 * N.1 2 1 + 3 * p 1 * s 1 + 3 * q 2 * r 2 ∧
      t 13 = 2 * M.1 0 2 * N.1 2 0 + M.1 1 2 * N.1 2 1 + 2 * M.1 2 0 * N.1 0 2 +
        M.1 2 1 * N.1 1 2 + p 0 * s 0 + 2 * p 2 * s 2 + q 0 * r 0 + 2 * q 2 * r 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · dsimp [adSplitParams]
    simp [splitToParam, splitBracketMatrix, mixedMatrix, paramToSl3, paramToP, paramToQ,
      Matrix.mulVec, Matrix.vecMul, Matrix.mul_apply, dotProduct, ZornVec3.dot, ZornVec3.cross,
      Fin.sum_univ_three, hM, hN]; ring

theorem killing_form_split_der (M N : Sl3) (p q r s : ZornVec3 ℝ) :
    killingForm ℝ Der (splitDer M p q) (splitDer N r s) =
      8 * Matrix.trace (M.1 * N.1) + 24 * (ZornVec3.dot p s + ZornVec3.dot q r) := by
  have hM : M.1 2 2 = -M.1 0 0 - M.1 1 1 := by
    have h := M.2
    change Matrix.trace M.1 = 0 at h
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three] at h
    linarith
  have hN : N.1 2 2 = -N.1 0 0 - N.1 1 1 := by
    have h := N.2
    change Matrix.trace N.1 = 0 at h
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three] at h
    linarith
  rw [killingForm_apply_apply]
  change LinearMap.trace ℝ Der
    ((LieAlgebra.ad ℝ Der (splitDer M p q)) ∘ₗ (LieAlgebra.ad ℝ Der (splitDer N r s))) = _
  rw [← LinearMap.trace_conj' _ canonicalParameterLinearEquiv.symm, LinearEquiv.conj_comp,
    conj_ad_split_der, conj_ad_split_der,
    LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin 14))]
  change ∑ i : Fin 14,
    (LinearMap.toMatrix (Pi.basisFun ℝ (Fin 14)) (Pi.basisFun ℝ (Fin 14))
      (adSplitParams M p q ∘ₗ adSplitParams N r s)) i i = _
  let t : Fin 14 → ℝ := fun i =>
    (adSplitParams M p q (adSplitParams N r s (Pi.single i (1 : ℝ)))) i
  have hentry (i : Fin 14) :
      (LinearMap.toMatrix (Pi.basisFun ℝ (Fin 14)) (Pi.basisFun ℝ (Fin 14))
        (adSplitParams M p q ∘ₗ adSplitParams N r s)) i i = t i := by
    rw [LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr]
    rfl
  have hsum14 : (∑ i : Fin 14, t i) =
      t 0 + t 1 + t 2 + t 3 + t 4 + t 5 + t 6 + t 7 + t 8 + t 9 + t 10 + t 11 + t 12 + t 13 := by
    simp [Fin.sum_univ_succ]
    ring
  dsimp only [t] at hsum14
  rcases killing_diag_0_to_4 M N p q r s hM hN with ⟨ht0, ht1, ht2, ht3, ht4⟩
  rcases killing_diag_5_to_9 M N p q r s hM hN with ⟨ht5, ht6, ht7, ht8, ht9⟩
  rcases killing_diag_10_to_13 M N p q r s hM hN with ⟨ht10, ht11, ht12, ht13⟩
  simp_rw [hentry]
  rw [hsum14]
  dsimp only at ht0 ht1 ht2 ht3 ht4 ht5 ht6 ht7 ht8 ht9 ht10 ht11 ht12 ht13
  rw [ht0, ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9, ht10, ht11, ht12, ht13]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, ZornVec3.dot, Fin.sum_univ_three,
    hM, hN]
  ring

/-- Compact Cartan subalgebra `k = {D ∈ Der | θ(D) = D}`. -/
def cartanK : LieSubalgebra ℝ Der where
  carrier := {D | cartanInvolution D = D}
  zero_mem' := by simp
  add_mem' {D E} hD hE := by
    change cartanInvolution (D + E) = D + E
    rw [map_add, hD, hE]
  smul_mem' r {D} hD := by
    change cartanInvolution (r • D) = r • D
    rw [map_smul, hD]
  lie_mem' {D E} hD hE := by
    change cartanInvolution ⁅D, E⁆ = ⁅D, E⁆
    rw [LieEquiv.map_lie, hD, hE]

/-- Noncompact Cartan complement `p = {D ∈ Der | θ(D) = -D}`. -/
def cartanP : Submodule ℝ Der :=
  Module.End.eigenspace (cartanInvolution : Module.End ℝ Der) (-1)

@[simp] theorem mem_cartan_k_iff (D : Der) : D ∈ cartanK ↔ cartanInvolution D = D := Iff.rfl

@[simp] theorem mem_cartan_p_iff (D : Der) : D ∈ cartanP ↔ cartanInvolution D = -D := by
  rw [cartanP, Module.End.mem_eigenspace_iff, neg_one_smul]
  rfl

theorem cartan_k_bracket_mem_cartan_k {D E : Der} (hD : D ∈ cartanK) (hE : E ∈ cartanK) :
    ⁅D, E⁆ ∈ cartanK :=
  cartanK.lie_mem hD hE

theorem cartan_k_bracket_cartan_p_mem_cartan_p {D E : Der} (hD : D ∈ cartanK) (hE : E ∈ cartanP) :
    ⁅D, E⁆ ∈ cartanP := by
  rw [mem_cartan_p_iff, LieEquiv.map_lie, hD, (mem_cartan_p_iff E).mp hE, lie_neg]

theorem cartan_p_bracket_cartan_p_mem_cartan_k {D E : Der} (hD : D ∈ cartanP) (hE : E ∈ cartanP) :
    ⁅D, E⁆ ∈ cartanK := by
  rw [mem_cartan_k_iff, LieEquiv.map_lie, (mem_cartan_p_iff D).mp hD,
    (mem_cartan_p_iff E).mp hE, neg_lie, lie_neg, neg_neg]

theorem is_compl_cartan_k_cartan_p : IsCompl (cartanK : Submodule ℝ Der) cartanP := by
  refine ⟨?_, ?_⟩
  · rw [Submodule.disjoint_def]
    intro D hDk hDp
    have hk : cartanInvolution D = D := hDk
    have hp : cartanInvolution D = -D := (mem_cartan_p_iff D).mp hDp
    have h2 : (2 : ℝ) • D = 0 := by
      calc
        (2 : ℝ) • D = D + D := two_smul ℝ D
        _ = cartanInvolution D - cartanInvolution D := by
            nth_rw 1 [hk]
            rw [_root_.sub_eq_add_neg, hp, neg_neg]
        _ = 0 := sub_self _
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  · rw [codisjoint_iff, eq_top_iff]
    intro D _
    let Dk : Der := (1 / 2 : ℝ) • (D + cartanInvolution D)
    let Dp : Der := (1 / 2 : ℝ) • (D - cartanInvolution D)
    have hDk : Dk ∈ (cartanK : Submodule ℝ Der) := by
      change cartanInvolution Dk = Dk
      change cartanInvolution ((1 / 2 : ℝ) • (D + cartanInvolution D)) =
        (1 / 2 : ℝ) • (D + cartanInvolution D)
      rw [map_smul, map_add, cartan_involution_involutive, _root_.add_comm]
    have hDp : Dp ∈ cartanP := by
      rw [mem_cartan_p_iff]
      change cartanInvolution ((1 / 2 : ℝ) • (D - cartanInvolution D)) =
        -((1 / 2 : ℝ) • (D - cartanInvolution D))
      rw [map_smul, map_sub, cartan_involution_involutive, ← smul_neg, neg_sub]
    have hsum : Dk + Dp = D := by
      dsimp [Dk, Dp]
      rw [← _root_.smul_add, add_add_sub_cancel, ← two_smul ℝ D, smul_smul]
      norm_num
    have hmem : Dk + Dp ∈ (cartanK : Submodule ℝ Der) ⊔ cartanP :=
      Submodule.add_mem _ (Submodule.mem_sup_left hDk) (Submodule.mem_sup_right hDp)
    rwa [hsum] at hmem

theorem mem_cartan_k_split_der_iff (M : Sl3) (p q : ZornVec3 ℝ) :
    splitDer M p q ∈ cartanK ↔ M.1ᵀ = -M.1 ∧ q = -p := by
  rw [mem_cartan_k_iff, cartan_involution_split]
  constructor
  · intro h
    rcases split_der_inj h with ⟨hM, hp, _⟩
    refine ⟨?_, ?_⟩
    · have hM' : -M.1ᵀ = M.1 := congrArg Subtype.val hM
      exact neg_eq_iff_eq_neg.mp hM'
    · exact neg_eq_iff_eq_neg.mp hp
  · rintro ⟨hM, hq⟩
    apply split_der_congr
    · apply Subtype.ext
      change -M.1ᵀ = M.1
      rw [hM, neg_neg]
    · rw [hq, neg_neg]
    · rw [hq]

theorem mem_cartan_p_split_der_iff (M : Sl3) (p q : ZornVec3 ℝ) :
    splitDer M p q ∈ cartanP ↔ M.1ᵀ = M.1 ∧ q = p := by
  rw [mem_cartan_p_iff, cartan_involution_split, split_der_neg]
  constructor
  · intro h
    rcases split_der_inj h with ⟨hM, hp, _⟩
    refine ⟨?_, ?_⟩
    · have hM' : -M.1ᵀ = -M.1 := congrArg Subtype.val hM
      exact neg_inj.mp hM'
    · exact neg_inj.mp hp
  · rintro ⟨hM, hq⟩
    apply split_der_congr
    · apply Subtype.ext
      change -M.1ᵀ = -M.1
      rw [hM]
    · rw [hq]
    · rw [hq]

theorem killing_form_cartan_k_neg_def {D : Der} (hD : D ∈ cartanK) (hne : D ≠ 0) :
    killingForm ℝ Der D D < 0 := by
  obtain ⟨M, p, q, rfl⟩ := split_der_surjective D
  obtain ⟨hM, hq⟩ := (mem_cartan_k_split_der_iff M p q).mp hD
  rw [hq] at hne ⊢
  rw [killing_form_split_der]
  have htr : Matrix.trace (M.1 * M.1) = -(∑ i : Fin 3, ∑ j : Fin 3, (M.1 i j) ^ 2) := by
    have hMM : M.1 * M.1 = -(M.1ᵀ * M.1) := by
      nth_rw 1 [← neg_neg M.1, ← hM, _root_.neg_mul]
    rw [hMM, Matrix.trace_neg]
    congr 1
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
    exact Finset.sum_comm
  have hdot : ZornVec3.dot p (-p) + ZornVec3.dot (-p) p =
      -(2 * ∑ i : Fin 3, (p i) ^ 2) := by
    simp [ZornVec3.dot, Fin.sum_univ_three]
    ring
  rw [htr, hdot]
  have h1 : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, (M.1 i j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have h2 : 0 ≤ ∑ i : Fin 3, (p i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hnz : 0 < (∑ i : Fin 3, ∑ j : Fin 3, (M.1 i j) ^ 2) + ∑ i : Fin 3, (p i) ^ 2 := by
    by_contra hle
    push Not at hle
    have hsq1 : ∑ i : Fin 3, ∑ j : Fin 3, (M.1 i j) ^ 2 = 0 := by linarith
    have hsq2 : ∑ i : Fin 3, (p i) ^ 2 = 0 := by linarith
    have hM0 : M = 0 := by
      apply Subtype.ext
      ext i j
      have hij : (M.1 i j) ^ 2 ≤ ∑ a : Fin 3, ∑ b : Fin 3, (M.1 a b) ^ 2 := by
        refine le_trans ?_ (Finset.single_le_sum (fun a _ =>
          Finset.sum_nonneg fun b _ => sq_nonneg (M.1 a b)) (Finset.mem_univ i))
        exact Finset.single_le_sum (fun b _ => sq_nonneg (M.1 i b)) (Finset.mem_univ j)
      have h0 : (M.1 i j) ^ 2 = 0 := le_antisymm (hsq1 ▸ hij) (sq_nonneg _)
      exact sq_eq_zero_iff.mp h0
    have hp0 : p = 0 := by
      ext i
      have hi : (p i) ^ 2 ≤ ∑ a : Fin 3, (p a) ^ 2 :=
        Finset.single_le_sum (fun a _ => sq_nonneg (p a)) (Finset.mem_univ i)
      have h0 : (p i) ^ 2 = 0 := le_antisymm (hsq2 ▸ hi) (sq_nonneg _)
      exact sq_eq_zero_iff.mp h0
    exact hne (by rw [hM0, hp0, neg_zero, split_der_zero])
  linarith

theorem killing_form_cartan_p_pos_def {D : Der} (hD : D ∈ cartanP) (hne : D ≠ 0) :
    0 < killingForm ℝ Der D D := by
  obtain ⟨M, p, q, rfl⟩ := split_der_surjective D
  obtain ⟨hM, hq⟩ := (mem_cartan_p_split_der_iff M p q).mp hD
  rw [hq] at hne ⊢
  rw [killing_form_split_der]
  have htr : Matrix.trace (M.1 * M.1) = ∑ i : Fin 3, ∑ j : Fin 3, (M.1 i j) ^ 2 := by
    have hMM : M.1 * M.1 = M.1ᵀ * M.1 := by nth_rw 1 [← hM]
    rw [hMM]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
    exact Finset.sum_comm
  have hdot : ZornVec3.dot p p + ZornVec3.dot p p = 2 * ∑ i : Fin 3, (p i) ^ 2 := by
    simp [ZornVec3.dot, Fin.sum_univ_three]
    ring
  rw [htr, hdot]
  have h1 : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, (M.1 i j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have h2 : 0 ≤ ∑ i : Fin 3, (p i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hnz : 0 < (∑ i : Fin 3, ∑ j : Fin 3, (M.1 i j) ^ 2) + ∑ i : Fin 3, (p i) ^ 2 := by
    by_contra hle
    push Not at hle
    have hsq1 : ∑ i : Fin 3, ∑ j : Fin 3, (M.1 i j) ^ 2 = 0 := by linarith
    have hsq2 : ∑ i : Fin 3, (p i) ^ 2 = 0 := by linarith
    have hM0 : M = 0 := by
      apply Subtype.ext
      ext i j
      have hij : (M.1 i j) ^ 2 ≤ ∑ a : Fin 3, ∑ b : Fin 3, (M.1 a b) ^ 2 := by
        refine le_trans ?_ (Finset.single_le_sum (fun a _ =>
          Finset.sum_nonneg fun b _ => sq_nonneg (M.1 a b)) (Finset.mem_univ i))
        exact Finset.single_le_sum (fun b _ => sq_nonneg (M.1 i b)) (Finset.mem_univ j)
      have h0 : (M.1 i j) ^ 2 = 0 := le_antisymm (hsq1 ▸ hij) (sq_nonneg _)
      exact sq_eq_zero_iff.mp h0
    have hp0 : p = 0 := by
      ext i
      have hi : (p i) ^ 2 ≤ ∑ a : Fin 3, (p a) ^ 2 :=
        Finset.single_le_sum (fun a _ => sq_nonneg (p a)) (Finset.mem_univ i)
      have h0 : (p i) ^ 2 = 0 := le_antisymm (hsq2 ▸ hi) (sq_nonneg _)
      exact sq_eq_zero_iff.mp h0
    exact hne (by rw [hM0, hp0, split_der_zero])
  linarith

theorem killing_form_cartan_k_cartan_p_orth {D E : Der} (hD : D ∈ cartanK) (hE : E ∈ cartanP) :
    killingForm ℝ Der D E = 0 := by
  obtain ⟨M, p, q, rfl⟩ := split_der_surjective D
  obtain ⟨N, r, s, rfl⟩ := split_der_surjective E
  obtain ⟨hM, hq⟩ := (mem_cartan_k_split_der_iff M p q).mp hD
  obtain ⟨hN, hs⟩ := (mem_cartan_p_split_der_iff N r s).mp hE
  rw [hq, hs, killing_form_split_der]
  have htr : Matrix.trace (M.1 * N.1) = 0 := by
    have h1 : Matrix.trace (M.1 * N.1) = -Matrix.trace (M.1 * N.1) := by
      calc
        Matrix.trace (M.1 * N.1) = Matrix.trace ((M.1 * N.1)ᵀ) := (Matrix.trace_transpose _).symm
        _ = Matrix.trace (N.1ᵀ * M.1ᵀ) := by rw [Matrix.transpose_mul]
        _ = Matrix.trace (N.1 * (-M.1)) := by rw [hN, hM]
        _ = -Matrix.trace (N.1 * M.1) := by rw [Matrix.mul_neg, Matrix.trace_neg]
        _ = -Matrix.trace (M.1 * N.1) := by rw [Matrix.trace_mul_comm]
    linarith
  have hdot : ZornVec3.dot p r + ZornVec3.dot (-p) r = 0 := by
    simp [ZornVec3.dot, Fin.sum_univ_three]
  rw [htr, hdot]
  simp

end KillingFormAndCartanDecomposition

section Flag2RationalSU2Decomposition

/-- Standard `so(3)` basis in `sl(3, ℝ)` satisfying `[J_i, J_j] = ε_{ijk} J_k`. -/
def so3BasisSl3 (i : Fin 3) : Sl3 :=
  match i with
  | 0 => ⟨so3Gen1, by
      change Matrix.trace so3Gen1 = 0
      simp [so3Gen1, Matrix.trace, Matrix.diag, Fin.sum_univ_three]⟩
  | 1 => ⟨so3Gen2, by
      change Matrix.trace so3Gen2 = 0
      simp [so3Gen2, Matrix.trace, Matrix.diag, Fin.sum_univ_three]⟩
  | 2 => ⟨so3Gen3, by
      change Matrix.trace so3Gen3 = 0
      simp [so3Gen3, Matrix.trace, Matrix.diag, Fin.sum_univ_three]⟩

/-- Diagonal `so(3)` generators `K_i` in `cartanK`. -/
def genK (i : Fin 3) : Der := splitDer (so3BasisSl3 i) 0 0

/-- Off-diagonal compact generators `L_i` in `cartanK`. -/
def genL (i : Fin 3) : Der := splitDer 0 (Pi.single i (1 : ℝ)) (-Pi.single i (1 : ℝ))

/-- Rational `su(2)_A` generators `A_i = (1/4)(K_i - L_i)`. -/
def su2AGen (i : Fin 3) : Der := (1 / 4 : ℝ) • (genK i - genL i)

/-- Rational `su(2)_B` generators `B_i = (1/4)(3 K_i + L_i)`. -/
def su2BGen (i : Fin 3) : Der := (1 / 4 : ℝ) • ((3 : ℝ) • genK i + genL i)

theorem gen_k_mem_cartan_k (i : Fin 3) : genK i ∈ cartanK := by
  rw [genK, mem_cartan_k_split_der_iff]
  refine ⟨?_, by simp⟩
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [so3BasisSl3, so3Gen1, so3Gen2, so3Gen3]

theorem gen_l_mem_cartan_k (i : Fin 3) : genL i ∈ cartanK := by
  rw [genL, mem_cartan_k_split_der_iff]
  exact ⟨by simp, rfl⟩

theorem su2a_gen_mem_cartan_k (i : Fin 3) : su2AGen i ∈ cartanK :=
  cartanK.smul_mem _ (cartanK.sub_mem (gen_k_mem_cartan_k i) (gen_l_mem_cartan_k i))

theorem su2b_gen_mem_cartan_k (i : Fin 3) : su2BGen i ∈ cartanK :=
  cartanK.smul_mem _ (cartanK.add_mem (cartanK.smul_mem _ (gen_k_mem_cartan_k i))
    (gen_l_mem_cartan_k i))

theorem su2a_gen_eq_split_der (i : Fin 3) :
    su2AGen i = splitDer ((1 / 4 : ℝ) • so3BasisSl3 i)
      (-(1 / 4 : ℝ) • Pi.single i (1 : ℝ)) ((1 / 4 : ℝ) • Pi.single i (1 : ℝ)) := by
  rw [su2AGen, genK, genL, split_der_sub, split_der_smul]
  apply split_der_congr
  · apply Subtype.ext; ext k l; simp
  · ext k; fin_cases k <;> fin_cases i <;> simp [Pi.single_apply] <;> norm_num
  · ext k; fin_cases k <;> fin_cases i <;> simp [Pi.single_apply] <;> norm_num

theorem su2b_gen_eq_split_der (i : Fin 3) :
    su2BGen i = splitDer ((3 / 4 : ℝ) • so3BasisSl3 i)
      ((1 / 4 : ℝ) • Pi.single i (1 : ℝ)) (-(1 / 4 : ℝ) • Pi.single i (1 : ℝ)) := by
  rw [su2BGen, genK, genL, split_der_smul, split_der_add, split_der_smul]
  apply split_der_congr
  · apply Subtype.ext
    rw [_root_.add_zero]
    change (1 / 4 : ℝ) • ((3 : ℝ) • (so3BasisSl3 i).1) = (3 / 4 : ℝ) • (so3BasisSl3 i).1
    rw [smul_smul]
    norm_num
  · ext k; fin_cases k <;> fin_cases i <;> simp [Pi.single_apply] <;> norm_num
  · ext k; fin_cases k <;> fin_cases i <;> simp [Pi.single_apply] <;> norm_num

private theorem gen_k_bracket_01 : ⁅genK 0, genK 1⁆ = genK 2 := by
  rw [genK, genK, genK, split_der_bracket]
  apply split_der_congr
  · apply Subtype.ext; ext a b; fin_cases a <;> fin_cases b <;>
      simp [splitBracketMatrix, so3BasisSl3, so3Gen1, so3Gen2, so3Gen3]
  · ext a; simp
  · ext a; simp

private theorem gen_k_bracket_12 : ⁅genK 1, genK 2⁆ = genK 0 := by
  rw [genK, genK, genK, split_der_bracket]
  apply split_der_congr
  · apply Subtype.ext; ext a b; fin_cases a <;> fin_cases b <;>
      simp [splitBracketMatrix, so3BasisSl3, so3Gen1, so3Gen2, so3Gen3]
  · ext a; simp
  · ext a; simp

private theorem gen_k_bracket_20 : ⁅genK 2, genK 0⁆ = genK 1 := by
  rw [genK, genK, genK, split_der_bracket]
  apply split_der_congr
  · apply Subtype.ext; ext a b; fin_cases a <;> fin_cases b <;>
      simp [splitBracketMatrix, so3BasisSl3, so3Gen1, so3Gen2, so3Gen3]
  · ext a; simp
  · ext a; simp

private theorem gen_k_bracket_gen_l_self (i : Fin 3) : ⁅genK i, genL i⁆ = 0 := by
  rw [genK, genL, split_der_bracket, ← split_der_zero]
  apply split_der_congr
  · apply Subtype.ext; ext a b; fin_cases i <;> fin_cases a <;> fin_cases b <;>
      simp [splitBracketMatrix, mixedMatrix, so3BasisSl3, so3Gen1, so3Gen2, so3Gen3,
        ZornVec3.dot, Fin.sum_univ_three]
  · ext a; fin_cases i <;> fin_cases a <;>
      simp [so3BasisSl3, so3Gen1, so3Gen2, so3Gen3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · ext a; fin_cases i <;> fin_cases a <;>
      simp [so3BasisSl3, so3Gen1, so3Gen2, so3Gen3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private theorem gen_k_bracket_gen_l_01 : ⁅genK 0, genL 1⁆ = genL 2 := by
  rw [genK, genL, genL, split_der_bracket]
  apply split_der_congr
  · apply Subtype.ext; ext a b; fin_cases a <;> fin_cases b <;>
      simp [splitBracketMatrix, mixedMatrix, so3BasisSl3, so3Gen1, ZornVec3.dot, Fin.sum_univ_three]
  · ext a; fin_cases a <;>
      simp [so3BasisSl3, so3Gen1, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · ext a; fin_cases a <;>
      simp [so3BasisSl3, so3Gen1, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private theorem gen_k_bracket_gen_l_10 : ⁅genK 1, genL 0⁆ = -genL 2 := by
  rw [genK, genL, genL, split_der_bracket, split_der_neg]
  apply split_der_congr
  · apply Subtype.ext; ext a b; fin_cases a <;> fin_cases b <;>
      simp [splitBracketMatrix, mixedMatrix, so3BasisSl3, so3Gen2, ZornVec3.dot, Fin.sum_univ_three]
  · ext a; fin_cases a <;>
      simp [so3BasisSl3, so3Gen2, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · ext a; fin_cases a <;>
      simp [so3BasisSl3, so3Gen2, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private theorem gen_k_bracket_gen_l_12 : ⁅genK 1, genL 2⁆ = genL 0 := by
  rw [genK, genL, genL, split_der_bracket]
  apply split_der_congr
  · apply Subtype.ext; ext a b; fin_cases a <;> fin_cases b <;>
      simp [splitBracketMatrix, mixedMatrix, so3BasisSl3, so3Gen2, ZornVec3.dot, Fin.sum_univ_three]
  · ext a; fin_cases a <;>
      simp [so3BasisSl3, so3Gen2, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · ext a; fin_cases a <;>
      simp [so3BasisSl3, so3Gen2, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private theorem gen_k_bracket_gen_l_21 : ⁅genK 2, genL 1⁆ = -genL 0 := by
  rw [genK, genL, genL, split_der_bracket, split_der_neg]
  apply split_der_congr
  · apply Subtype.ext; ext a b; fin_cases a <;> fin_cases b <;>
      simp [splitBracketMatrix, mixedMatrix, so3BasisSl3, so3Gen3, ZornVec3.dot, Fin.sum_univ_three]
  · ext a; fin_cases a <;>
      simp [so3BasisSl3, so3Gen3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · ext a; fin_cases a <;>
      simp [so3BasisSl3, so3Gen3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private theorem gen_k_bracket_gen_l_20 : ⁅genK 2, genL 0⁆ = genL 1 := by
  rw [genK, genL, genL, split_der_bracket]
  apply split_der_congr
  · apply Subtype.ext; ext a b; fin_cases a <;> fin_cases b <;>
      simp [splitBracketMatrix, mixedMatrix, so3BasisSl3, so3Gen3, ZornVec3.dot, Fin.sum_univ_three]
  · ext a; fin_cases a <;>
      simp [so3BasisSl3, so3Gen3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · ext a; fin_cases a <;>
      simp [so3BasisSl3, so3Gen3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private theorem gen_k_bracket_gen_l_02 : ⁅genK 0, genL 2⁆ = -genL 1 := by
  rw [genK, genL, genL, split_der_bracket, split_der_neg]
  apply split_der_congr
  · apply Subtype.ext; ext a b; fin_cases a <;> fin_cases b <;>
      simp [splitBracketMatrix, mixedMatrix, so3BasisSl3, so3Gen1, ZornVec3.dot, Fin.sum_univ_three]
  · ext a; fin_cases a <;>
      simp [so3BasisSl3, so3Gen1, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · ext a; fin_cases a <;>
      simp [so3BasisSl3, so3Gen1, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private theorem gen_l_bracket_01 : ⁅genL 0, genL 1⁆ = (3 : ℝ) • genK 2 - (2 : ℝ) • genL 2 := by
  rw [genL, genL, genK, genL, split_der_bracket, split_der_smul, split_der_smul, split_der_sub]
  apply split_der_congr
  · apply Subtype.ext; ext a b; fin_cases a <;> fin_cases b <;>
      simp [splitBracketMatrix, mixedMatrix, so3BasisSl3, so3Gen3, ZornVec3.dot,
        Fin.sum_univ_three] <;> try norm_num
  · ext a; fin_cases a <;> simp [ZornVec3.cross] <;> try norm_num
  · ext a; fin_cases a <;> simp [ZornVec3.cross] <;> try norm_num

private theorem gen_l_bracket_12 : ⁅genL 1, genL 2⁆ = (3 : ℝ) • genK 0 - (2 : ℝ) • genL 0 := by
  rw [genL, genL, genK, genL, split_der_bracket, split_der_smul, split_der_smul, split_der_sub]
  apply split_der_congr
  · apply Subtype.ext; ext a b; fin_cases a <;> fin_cases b <;>
      simp [splitBracketMatrix, mixedMatrix, so3BasisSl3, so3Gen1, ZornVec3.dot,
        Fin.sum_univ_three] <;> try norm_num
  · ext a; fin_cases a <;> simp [ZornVec3.cross] <;> try norm_num
  · ext a; fin_cases a <;> simp [ZornVec3.cross] <;> try norm_num

private theorem gen_l_bracket_20 : ⁅genL 2, genL 0⁆ = (3 : ℝ) • genK 1 - (2 : ℝ) • genL 1 := by
  rw [genL, genL, genK, genL, split_der_bracket, split_der_smul, split_der_smul, split_der_sub]
  apply split_der_congr
  · apply Subtype.ext; ext a b; fin_cases a <;> fin_cases b <;>
      simp [splitBracketMatrix, mixedMatrix, so3BasisSl3, so3Gen2, ZornVec3.dot,
        Fin.sum_univ_three] <;> try norm_num
  · ext a; fin_cases a <;> simp [ZornVec3.cross] <;> try norm_num
  · ext a; fin_cases a <;> simp [ZornVec3.cross] <;> try norm_num

theorem su2a_bracket_01 : ⁅su2AGen 0, su2AGen 1⁆ = su2AGen 2 := by
  unfold su2AGen
  simp only [smul_lie, lie_smul, sub_lie, lie_sub]
  rw [gen_k_bracket_01, gen_k_bracket_gen_l_01, ← lie_skew (genL 0) (genK 1),
    gen_k_bracket_gen_l_10, neg_neg, gen_l_bracket_01]
  module

theorem su2a_bracket_12 : ⁅su2AGen 1, su2AGen 2⁆ = su2AGen 0 := by
  unfold su2AGen
  simp only [smul_lie, lie_smul, sub_lie, lie_sub]
  rw [gen_k_bracket_12, gen_k_bracket_gen_l_12, ← lie_skew (genL 1) (genK 2),
    gen_k_bracket_gen_l_21, neg_neg, gen_l_bracket_12]
  module

theorem su2a_bracket_20 : ⁅su2AGen 2, su2AGen 0⁆ = su2AGen 1 := by
  unfold su2AGen
  simp only [smul_lie, lie_smul, sub_lie, lie_sub]
  rw [gen_k_bracket_20, gen_k_bracket_gen_l_20, ← lie_skew (genL 2) (genK 0),
    gen_k_bracket_gen_l_02, neg_neg, gen_l_bracket_20]
  module

theorem su2b_bracket_01 : ⁅su2BGen 0, su2BGen 1⁆ = su2BGen 2 := by
  unfold su2BGen
  simp only [smul_lie, lie_smul, add_lie, lie_add]
  rw [gen_k_bracket_01, gen_k_bracket_gen_l_01, ← lie_skew (genL 0) (genK 1),
    gen_k_bracket_gen_l_10, neg_neg, gen_l_bracket_01]
  module

theorem su2b_bracket_12 : ⁅su2BGen 1, su2BGen 2⁆ = su2BGen 0 := by
  unfold su2BGen
  simp only [smul_lie, lie_smul, add_lie, lie_add]
  rw [gen_k_bracket_12, gen_k_bracket_gen_l_12, ← lie_skew (genL 1) (genK 2),
    gen_k_bracket_gen_l_21, neg_neg, gen_l_bracket_12]
  module

theorem su2b_bracket_20 : ⁅su2BGen 2, su2BGen 0⁆ = su2BGen 1 := by
  unfold su2BGen
  simp only [smul_lie, lie_smul, add_lie, lie_add]
  rw [gen_k_bracket_20, gen_k_bracket_gen_l_20, ← lie_skew (genL 2) (genK 0),
    gen_k_bracket_gen_l_02, neg_neg, gen_l_bracket_20]
  module

theorem su2a_su2b_commute (i j : Fin 3) : ⁅su2AGen i, su2BGen j⁆ = 0 := by
  unfold su2AGen su2BGen
  simp only [smul_lie, lie_smul, sub_lie, lie_add]
  rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl
  · simp [gen_k_bracket_gen_l_self, ← lie_skew (genL 0) (genK 0)]
  · rw [gen_k_bracket_01, gen_k_bracket_gen_l_01, ← lie_skew (genL 0) (genK 1),
      gen_k_bracket_gen_l_10, neg_neg, gen_l_bracket_01]
    module
  · rw [← lie_skew (genK 0) (genK 2), gen_k_bracket_20, gen_k_bracket_gen_l_02,
      ← lie_skew (genL 0) (genK 2), gen_k_bracket_gen_l_20,
      ← lie_skew (genL 0) (genL 2), gen_l_bracket_20]
    module
  · rw [← lie_skew (genK 1) (genK 0), gen_k_bracket_01,
      ← lie_skew (genL 1) (genK 0), gen_k_bracket_gen_l_01, gen_k_bracket_gen_l_10,
      ← lie_skew (genL 1) (genL 0), gen_l_bracket_01]
    module
  · simp [gen_k_bracket_gen_l_self, ← lie_skew (genL 1) (genK 1)]
  · rw [gen_k_bracket_12, gen_k_bracket_gen_l_12, ← lie_skew (genL 1) (genK 2),
      gen_k_bracket_gen_l_21, neg_neg, gen_l_bracket_12]
    module
  · rw [gen_k_bracket_20, gen_k_bracket_gen_l_20, ← lie_skew (genL 2) (genK 0),
      gen_k_bracket_gen_l_02, neg_neg, gen_l_bracket_20]
    module
  · rw [← lie_skew (genK 2) (genK 1), gen_k_bracket_12,
      ← lie_skew (genL 2) (genK 1), gen_k_bracket_gen_l_12, gen_k_bracket_gen_l_21,
      ← lie_skew (genL 2) (genL 1), gen_l_bracket_12]
    module
  · simp [gen_k_bracket_gen_l_self, ← lie_skew (genL 2) (genK 2)]

/-- `su(2)_A` generators as elements of `cartanK`. -/
def su2AK (i : Fin 3) : cartanK := ⟨su2AGen i, su2a_gen_mem_cartan_k i⟩

/-- `su(2)_B` generators as elements of `cartanK`. -/
def su2BK (i : Fin 3) : cartanK := ⟨su2BGen i, su2b_gen_mem_cartan_k i⟩

theorem su2ak_su2bk_linear_independent :
    LinearIndependent ℝ (Sum.elim su2AK su2BK : Fin 3 ⊕ Fin 3 → cartanK) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc x
  have hder : (∑ i : Fin 3, c (Sum.inl i) • su2AGen i) +
      (∑ j : Fin 3, c (Sum.inr j) • su2BGen j) = 0 := by
    have hc' := congrArg Subtype.val hc
    simpa [Fintype.sum_sum_type, su2AK, su2BK] using hc'
  have ha0 : (∑ i : Fin 3, c (Sum.inl i) • su2AGen i) +
      (∑ j : Fin 3, c (Sum.inr j) • su2BGen j) =
      splitDer (∑ i : Fin 3, ((1 / 4 : ℝ) * c (Sum.inl i) +
          (3 / 4 : ℝ) * c (Sum.inr i)) • so3BasisSl3 i)
        (fun k => -(1 / 4 : ℝ) * c (Sum.inl k) + (1 / 4 : ℝ) * c (Sum.inr k))
        (fun k => (1 / 4 : ℝ) * c (Sum.inl k) - (1 / 4 : ℝ) * c (Sum.inr k)) := by
    simp only [Fin.sum_univ_three, su2a_gen_eq_split_der, su2b_gen_eq_split_der,
      split_der_smul, split_der_add]
    apply split_der_congr
    · apply Subtype.ext; ext a b; fin_cases a <;> fin_cases b <;>
        simp [so3BasisSl3, so3Gen1, so3Gen2, so3Gen3] <;> ring
    · ext k; fin_cases k <;> simp <;> ring
    · ext k; fin_cases k <;> simp <;> ring
  rw [ha0, ← split_der_zero] at hder
  rcases split_der_inj hder with ⟨hM, hp, _⟩
  have hM' := congrArg Subtype.val hM
  rcases x with i | j
  · have hpi := congrFun hp i
    simp only [Pi.zero_apply] at hpi
    rcases fin3_cases i with rfl | rfl | rfl
    · have hm := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 2 1) hM'
      simp [Fin.sum_univ_three, SetLike.val_smul,
        so3BasisSl3, so3Gen1, so3Gen2, so3Gen3] at hm
      linarith
    · have hm := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 2) hM'
      simp [Fin.sum_univ_three, SetLike.val_smul,
        so3BasisSl3, so3Gen1, so3Gen2, so3Gen3] at hm
      linarith
    · have hm := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 1 0) hM'
      simp [Fin.sum_univ_three, SetLike.val_smul,
        so3BasisSl3, so3Gen1, so3Gen2, so3Gen3] at hm
      linarith
  · have hpi := congrFun hp j
    simp only [Pi.zero_apply] at hpi
    rcases fin3_cases j with rfl | rfl | rfl
    · have hm := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 2 1) hM'
      simp [Fin.sum_univ_three, SetLike.val_smul,
        so3BasisSl3, so3Gen1, so3Gen2, so3Gen3] at hm
      linarith
    · have hm := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 2) hM'
      simp [Fin.sum_univ_three, SetLike.val_smul,
        so3BasisSl3, so3Gen1, so3Gen2, so3Gen3] at hm
      linarith
    · have hm := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 1 0) hM'
      simp [Fin.sum_univ_three, SetLike.val_smul,
        so3BasisSl3, so3Gen1, so3Gen2, so3Gen3] at hm
      linarith

theorem cartan_k_span_eq_top :
    Submodule.span ℝ (Set.range (Sum.elim su2AK su2BK : Fin 3 ⊕ Fin 3 → cartanK)) = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨D, hD⟩ _
  obtain ⟨M, p, q, rfl⟩ := split_der_surjective D
  obtain ⟨hM, hq⟩ := (mem_cartan_k_split_der_iff M p q).mp hD
  subst hq
  let m0 : ℝ := M.1 2 1
  let m1 : ℝ := M.1 0 2
  let m2 : ℝ := M.1 1 0
  have hM_eq : M = m0 • so3BasisSl3 0 + m1 • so3BasisSl3 1 + m2 • so3BasisSl3 2 := by
    apply Subtype.ext
    ext i j
    have hij (i j : Fin 3) : M.1 i j = -M.1 j i :=
      congrFun (congrFun hM j) i
    fin_cases i <;> fin_cases j
    · have h00 := hij 0 0; simp [so3BasisSl3, so3Gen1, so3Gen2, so3Gen3]; linarith
    · have h01 := hij 0 1; simp [so3BasisSl3, so3Gen1, so3Gen2, so3Gen3, m2]; linarith
    · simp [so3BasisSl3, so3Gen1, so3Gen2, so3Gen3, m1]
    · simp [so3BasisSl3, so3Gen1, so3Gen2, so3Gen3, m2]
    · have h11 := hij 1 1; simp [so3BasisSl3, so3Gen1, so3Gen2, so3Gen3]; linarith
    · have h12 := hij 1 2; simp [so3BasisSl3, so3Gen1, so3Gen2, so3Gen3, m0]; linarith
    · have h20 := hij 2 0; simp [so3BasisSl3, so3Gen1, so3Gen2, so3Gen3, m1]; linarith
    · simp [so3BasisSl3, so3Gen1, so3Gen2, so3Gen3, m0]
    · have h22 := hij 2 2; simp [so3BasisSl3, so3Gen1, so3Gen2, so3Gen3]; linarith
  have hK_eq : (⟨splitDer M p (-p), hD⟩ : cartanK) =
      (m0 • ⟨genK 0, gen_k_mem_cartan_k 0⟩ + m1 • ⟨genK 1, gen_k_mem_cartan_k 1⟩ +
        m2 • ⟨genK 2, gen_k_mem_cartan_k 2⟩) +
      (p 0 • ⟨genL 0, gen_l_mem_cartan_k 0⟩ + p 1 • ⟨genL 1, gen_l_mem_cartan_k 1⟩ +
        p 2 • ⟨genL 2, gen_l_mem_cartan_k 2⟩) := by
    apply Subtype.ext
    change splitDer M p (-p) =
      (m0 • genK 0 + m1 • genK 1 + m2 • genK 2) +
        (p 0 • genL 0 + p 1 • genL 1 + p 2 • genL 2)
    rw [hM_eq]
    simp only [genK, genL, split_der_smul, split_der_add]
    apply split_der_congr
    · simp
    · ext k; fin_cases k <;> simp
    · ext k; fin_cases k <;> simp
  have hgenK (i : Fin 3) : (⟨genK i, gen_k_mem_cartan_k i⟩ : cartanK) =
      su2AK i + su2BK i := by
    apply Subtype.ext
    change genK i = su2AGen i + su2BGen i
    unfold su2AGen su2BGen
    module
  have hgenL (i : Fin 3) : (⟨genL i, gen_l_mem_cartan_k i⟩ : cartanK) =
      -(3 : ℝ) • su2AK i + su2BK i := by
    apply Subtype.ext
    change genL i = -(3 : ℝ) • su2AGen i + su2BGen i
    unfold su2AGen su2BGen
    module
  rw [hK_eq, hgenK 0, hgenK 1, hgenK 2, hgenL 0, hgenL 1, hgenL 2]
  have memA (i : Fin 3) :
      su2AK i ∈ Submodule.span ℝ (Set.range (Sum.elim su2AK su2BK)) :=
    Submodule.subset_span ⟨Sum.inl i, rfl⟩
  have memB (i : Fin 3) :
      su2BK i ∈ Submodule.span ℝ (Set.range (Sum.elim su2AK su2BK)) :=
    Submodule.subset_span ⟨Sum.inr i, rfl⟩
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.add_mem _ (memA 0) (memB 0)))
    (Submodule.smul_mem _ _ (Submodule.add_mem _ (memA 1) (memB 1))))
    (Submodule.smul_mem _ _ (Submodule.add_mem _ (memA 2) (memB 2))))
    (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (memA 0)) (memB 0)))
      (Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (memA 1)) (memB 1))))
      (Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (memA 2)) (memB 2))))

theorem finrank_cartan_k : Module.finrank ℝ cartanK = 6 := by
  have hcard : Fintype.card (Fin 3 ⊕ Fin 3) = 6 := by decide
  rw [← hcard]
  exact Module.finrank_eq_card_basis
    (Module.Basis.mk su2ak_su2bk_linear_independent (le_of_eq cartan_k_span_eq_top.symm))

theorem finrank_cartan_p : Module.finrank ℝ cartanP = 8 := by
  have h := Submodule.finrank_add_eq_of_isCompl is_compl_cartan_k_cartan_p
  change Module.finrank ℝ cartanK + Module.finrank ℝ cartanP =
    Module.finrank ℝ Der at h
  rw [finrank_cartan_k, finrank_canonicalZornDerivations] at h
  linarith

private theorem su2ak_bracket_table (i j : Fin 3) :
    ⁅su2AK i, su2AK j⁆ =
      if i = 0 ∧ j = 1 then su2AK 2
      else if i = 1 ∧ j = 2 then su2AK 0
      else if i = 2 ∧ j = 0 then su2AK 1
      else if i = 1 ∧ j = 0 then -su2AK 2
      else if i = 2 ∧ j = 1 then -su2AK 0
      else if i = 0 ∧ j = 2 then -su2AK 1
      else 0 := by
  rcases fin3_cases i with rfl | rfl | rfl <;>
    rcases fin3_cases j with rfl | rfl | rfl <;>
    apply Subtype.ext <;> simp only [LieSubalgebra.coe_bracket, su2AK]
  · exact lie_self _
  · exact su2a_bracket_01
  · rw [← lie_skew (su2AGen 0) (su2AGen 2), su2a_bracket_20]; rfl
  · rw [← lie_skew (su2AGen 1) (su2AGen 0), su2a_bracket_01]; rfl
  · exact lie_self _
  · exact su2a_bracket_12
  · exact su2a_bracket_20
  · rw [← lie_skew (su2AGen 2) (su2AGen 1), su2a_bracket_12]; rfl
  · exact lie_self _

private theorem su2bk_bracket_table (i j : Fin 3) :
    ⁅su2BK i, su2BK j⁆ =
      if i = 0 ∧ j = 1 then su2BK 2
      else if i = 1 ∧ j = 2 then su2BK 0
      else if i = 2 ∧ j = 0 then su2BK 1
      else if i = 1 ∧ j = 0 then -su2BK 2
      else if i = 2 ∧ j = 1 then -su2BK 0
      else if i = 0 ∧ j = 2 then -su2BK 1
      else 0 := by
  rcases fin3_cases i with rfl | rfl | rfl <;>
    rcases fin3_cases j with rfl | rfl | rfl <;>
    apply Subtype.ext <;> simp only [LieSubalgebra.coe_bracket, su2BK]
  · exact lie_self _
  · exact su2b_bracket_01
  · rw [← lie_skew (su2BGen 0) (su2BGen 2), su2b_bracket_20]; rfl
  · rw [← lie_skew (su2BGen 1) (su2BGen 0), su2b_bracket_01]; rfl
  · exact lie_self _
  · exact su2b_bracket_12
  · exact su2b_bracket_20
  · rw [← lie_skew (su2BGen 2) (su2BGen 1), su2b_bracket_12]; rfl
  · exact lie_self _

/-- First compact simple ideal `su(2)_A ≤ cartanK`. -/
def su2AIdeal : LieIdeal ℝ cartanK where
  toSubmodule := Submodule.span ℝ (Set.range su2AK)
  lie_mem {X Y} hY := by
    have hX : X ∈ (⊤ : Submodule ℝ cartanK) := trivial
    rw [← cartan_k_span_eq_top] at hX
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hY
    · rintro _ ⟨j, rfl⟩
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hX
      · rintro _ ⟨i | i, rfl⟩
        · simp only [Sum.elim_inl]
          rw [su2ak_bracket_table]
          split_ifs <;> try exact Submodule.zero_mem _
          all_goals try exact Submodule.neg_mem _ (Submodule.subset_span ⟨_, rfl⟩)
          all_goals exact Submodule.subset_span ⟨_, rfl⟩
        · simp only [Sum.elim_inr]
          have h0 : ⁅su2BK i, su2AK j⁆ = 0 := by
            apply Subtype.ext
            change ⁅su2BGen i, su2AGen j⁆ = 0
            rw [← lie_skew, su2a_su2b_commute, neg_zero]
          rw [h0]
          exact Submodule.zero_mem _
      · rw [zero_lie]; exact Submodule.zero_mem _
      · intro a b _ _ ha hb; rw [add_lie]; exact Submodule.add_mem _ ha hb
      · intro r a _ ha; rw [smul_lie]; exact Submodule.smul_mem _ r ha
    · rw [lie_zero]; exact Submodule.zero_mem _
    · intro a b _ _ ha hb; rw [lie_add]; exact Submodule.add_mem _ ha hb
    · intro r a _ ha; rw [lie_smul]; exact Submodule.smul_mem _ r ha

/-- Second compact simple ideal `su(2)_B ≤ cartanK`. -/
def su2BIdeal : LieIdeal ℝ cartanK where
  toSubmodule := Submodule.span ℝ (Set.range su2BK)
  lie_mem {X Y} hY := by
    have hX : X ∈ (⊤ : Submodule ℝ cartanK) := trivial
    rw [← cartan_k_span_eq_top] at hX
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hY
    · rintro _ ⟨j, rfl⟩
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hX
      · rintro _ ⟨i | i, rfl⟩
        · simp only [Sum.elim_inl]
          have h0 : ⁅su2AK i, su2BK j⁆ = 0 := by
            apply Subtype.ext
            exact su2a_su2b_commute i j
          rw [h0]
          exact Submodule.zero_mem _
        · simp only [Sum.elim_inr]
          rw [su2bk_bracket_table]
          split_ifs <;> try exact Submodule.zero_mem _
          all_goals try exact Submodule.neg_mem _ (Submodule.subset_span ⟨_, rfl⟩)
          all_goals exact Submodule.subset_span ⟨_, rfl⟩
      · rw [zero_lie]; exact Submodule.zero_mem _
      · intro a b _ _ ha hb; rw [add_lie]; exact Submodule.add_mem _ ha hb
      · intro r a _ ha; rw [smul_lie]; exact Submodule.smul_mem _ r ha
    · rw [lie_zero]; exact Submodule.zero_mem _
    · intro a b _ _ ha hb; rw [lie_add]; exact Submodule.add_mem _ ha hb
    · intro r a _ ha; rw [lie_smul]; exact Submodule.smul_mem _ r ha

theorem finrank_su2a_ideal : Module.finrank ℝ su2AIdeal = 3 := by
  have hli : LinearIndependent ℝ su2AK :=
    su2ak_su2bk_linear_independent.comp Sum.inl Sum.inl_injective
  change Module.finrank ℝ (Submodule.span ℝ (Set.range su2AK)) = 3
  rw [finrank_span_eq_card hli]
  simp

theorem finrank_su2b_ideal : Module.finrank ℝ su2BIdeal = 3 := by
  have hli : LinearIndependent ℝ su2BK :=
    su2ak_su2bk_linear_independent.comp Sum.inr Sum.inr_injective
  change Module.finrank ℝ (Submodule.span ℝ (Set.range su2BK)) = 3
  rw [finrank_span_eq_card hli]
  simp

theorem is_compl_su2a_su2b :
    IsCompl (su2AIdeal : Submodule ℝ cartanK) (su2BIdeal : Submodule ℝ cartanK) := by
  have hsup : (su2AIdeal : Submodule ℝ cartanK) ⊔ (su2BIdeal : Submodule ℝ cartanK) = ⊤ := by
    rw [← cartan_k_span_eq_top]
    change Submodule.span ℝ (Set.range su2AK) ⊔ Submodule.span ℝ (Set.range su2BK) = _
    rw [← Submodule.span_union, Set.Sum.elim_range]
  have hdisj : Disjoint (su2AIdeal : Submodule ℝ cartanK) (su2BIdeal : Submodule ℝ cartanK) := by
    have hcard := Submodule.finrank_sup_add_finrank_inf_eq
      (su2AIdeal : Submodule ℝ cartanK) (su2BIdeal : Submodule ℝ cartanK)
    rw [hsup, finrank_top, finrank_cartan_k] at hcard
    change 6 + Module.finrank ℝ
        ↥((su2AIdeal : Submodule ℝ cartanK) ⊓ (su2BIdeal : Submodule ℝ cartanK)) =
      Module.finrank ℝ su2AIdeal + Module.finrank ℝ su2BIdeal at hcard
    rw [finrank_su2a_ideal, finrank_su2b_ideal] at hcard
    have hinf0 : Module.finrank ℝ
        ↥((su2AIdeal : Submodule ℝ cartanK) ⊓ (su2BIdeal : Submodule ℝ cartanK)) = 0 := by
      omega
    rw [disjoint_iff]
    exact Submodule.finrank_eq_zero.mp hinf0
  exact ⟨hdisj, codisjoint_iff.mpr hsup⟩

/-- Adjoint action of an element of `cartanK` restricted to `cartanP`. -/
def adOnP (D : Der) (hD : D ∈ cartanK) : Module.End ℝ cartanP where
  toFun E := ⟨⁅D, E.1⁆, cartan_k_bracket_cartan_p_mem_cartan_p hD E.2⟩
  map_add' E₁ E₂ := by apply Subtype.ext; exact lie_add D E₁.1 E₂.1
  map_smul' r E := by apply Subtype.ext; exact lie_smul r D E.1

/-- Quadratic Casimir of `su(2)_A` on `cartanP`. -/
def casimirAOnP : Module.End ℝ cartanP :=
  ∑ i : Fin 3, adOnP (su2AGen i) (su2a_gen_mem_cartan_k i) ^ 2

/-- Quadratic Casimir of `su(2)_B` on `cartanP`. -/
def casimirBOnP : Module.End ℝ cartanP :=
  ∑ i : Fin 3, adOnP (su2BGen i) (su2b_gen_mem_cartan_k i) ^ 2

private def adA0Mat (M : Sl3) (p : ZornVec3 ℝ) : Sl3 :=
  ⟨!![-p 0, -(1 / 4 : ℝ) * M.1 0 2 - (3 / 4 : ℝ) * p 1,
        (1 / 4 : ℝ) * M.1 0 1 - (3 / 4 : ℝ) * p 2;
      -(1 / 4 : ℝ) * M.1 0 2 - (3 / 4 : ℝ) * p 1,
        -(1 / 2 : ℝ) * M.1 1 2 + (1 / 2 : ℝ) * p 0,
        (1 / 4 : ℝ) * M.1 0 0 + (1 / 2 : ℝ) * M.1 1 1;
      (1 / 4 : ℝ) * M.1 0 1 - (3 / 4 : ℝ) * p 2,
        (1 / 4 : ℝ) * M.1 0 0 + (1 / 2 : ℝ) * M.1 1 1,
        (1 / 2 : ℝ) * M.1 1 2 + (1 / 2 : ℝ) * p 0], by
    change Matrix.trace (!![-p 0, -(1 / 4 : ℝ) * M.1 0 2 - (3 / 4 : ℝ) * p 1,
        (1 / 4 : ℝ) * M.1 0 1 - (3 / 4 : ℝ) * p 2;
      -(1 / 4 : ℝ) * M.1 0 2 - (3 / 4 : ℝ) * p 1,
        -(1 / 2 : ℝ) * M.1 1 2 + (1 / 2 : ℝ) * p 0,
        (1 / 4 : ℝ) * M.1 0 0 + (1 / 2 : ℝ) * M.1 1 1;
      (1 / 4 : ℝ) * M.1 0 1 - (3 / 4 : ℝ) * p 2,
        (1 / 4 : ℝ) * M.1 0 0 + (1 / 2 : ℝ) * M.1 1 1,
        (1 / 2 : ℝ) * M.1 1 2 + (1 / 2 : ℝ) * p 0] : Matrix (Fin 3) (Fin 3) ℝ) = 0
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three]; ring⟩

private def adA0Vec (M : Sl3) (p : ZornVec3 ℝ) : ZornVec3 ℝ :=
  ![(1 / 4 : ℝ) * M.1 0 0,
    (1 / 4 : ℝ) * M.1 0 1 + (1 / 4 : ℝ) * p 2,
    (1 / 4 : ℝ) * M.1 0 2 - (1 / 4 : ℝ) * p 1]

private def adA1Mat (M : Sl3) (p : ZornVec3 ℝ) : Sl3 :=
  ⟨!![(1 / 2 : ℝ) * M.1 0 2 + (1 / 2 : ℝ) * p 1,
        (1 / 4 : ℝ) * M.1 1 2 - (3 / 4 : ℝ) * p 0,
        -(1 / 2 : ℝ) * M.1 0 0 - (1 / 4 : ℝ) * M.1 1 1;
      (1 / 4 : ℝ) * M.1 1 2 - (3 / 4 : ℝ) * p 0, -p 1,
        -(1 / 4 : ℝ) * M.1 0 1 - (3 / 4 : ℝ) * p 2;
      -(1 / 2 : ℝ) * M.1 0 0 - (1 / 4 : ℝ) * M.1 1 1,
        -(1 / 4 : ℝ) * M.1 0 1 - (3 / 4 : ℝ) * p 2,
        -(1 / 2 : ℝ) * M.1 0 2 + (1 / 2 : ℝ) * p 1], by
    change Matrix.trace (!![(1 / 2 : ℝ) * M.1 0 2 + (1 / 2 : ℝ) * p 1,
        (1 / 4 : ℝ) * M.1 1 2 - (3 / 4 : ℝ) * p 0,
        -(1 / 2 : ℝ) * M.1 0 0 - (1 / 4 : ℝ) * M.1 1 1;
      (1 / 4 : ℝ) * M.1 1 2 - (3 / 4 : ℝ) * p 0, -p 1,
        -(1 / 4 : ℝ) * M.1 0 1 - (3 / 4 : ℝ) * p 2;
      -(1 / 2 : ℝ) * M.1 0 0 - (1 / 4 : ℝ) * M.1 1 1,
        -(1 / 4 : ℝ) * M.1 0 1 - (3 / 4 : ℝ) * p 2,
        -(1 / 2 : ℝ) * M.1 0 2 + (1 / 2 : ℝ) * p 1] : Matrix (Fin 3) (Fin 3) ℝ) = 0
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three]; ring⟩

private def adA1Vec (M : Sl3) (p : ZornVec3 ℝ) : ZornVec3 ℝ :=
  ![(1 / 4 : ℝ) * M.1 0 1 - (1 / 4 : ℝ) * p 2,
    (1 / 4 : ℝ) * M.1 1 1,
    (1 / 4 : ℝ) * M.1 1 2 + (1 / 4 : ℝ) * p 0]

private def adA2Mat (M : Sl3) (p : ZornVec3 ℝ) : Sl3 :=
  ⟨!![-(1 / 2 : ℝ) * M.1 0 1 + (1 / 2 : ℝ) * p 2,
        (1 / 4 : ℝ) * M.1 0 0 - (1 / 4 : ℝ) * M.1 1 1,
        -(1 / 4 : ℝ) * M.1 1 2 - (3 / 4 : ℝ) * p 0;
      (1 / 4 : ℝ) * M.1 0 0 - (1 / 4 : ℝ) * M.1 1 1,
        (1 / 2 : ℝ) * M.1 0 1 + (1 / 2 : ℝ) * p 2,
        (1 / 4 : ℝ) * M.1 0 2 - (3 / 4 : ℝ) * p 1;
      -(1 / 4 : ℝ) * M.1 1 2 - (3 / 4 : ℝ) * p 0,
        (1 / 4 : ℝ) * M.1 0 2 - (3 / 4 : ℝ) * p 1, -p 2], by
    change Matrix.trace (!![-(1 / 2 : ℝ) * M.1 0 1 + (1 / 2 : ℝ) * p 2,
        (1 / 4 : ℝ) * M.1 0 0 - (1 / 4 : ℝ) * M.1 1 1,
        -(1 / 4 : ℝ) * M.1 1 2 - (3 / 4 : ℝ) * p 0;
      (1 / 4 : ℝ) * M.1 0 0 - (1 / 4 : ℝ) * M.1 1 1,
        (1 / 2 : ℝ) * M.1 0 1 + (1 / 2 : ℝ) * p 2,
        (1 / 4 : ℝ) * M.1 0 2 - (3 / 4 : ℝ) * p 1;
      -(1 / 4 : ℝ) * M.1 1 2 - (3 / 4 : ℝ) * p 0,
        (1 / 4 : ℝ) * M.1 0 2 - (3 / 4 : ℝ) * p 1, -p 2] : Matrix (Fin 3) (Fin 3) ℝ) = 0
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three]; ring⟩

private def adA2Vec (M : Sl3) (p : ZornVec3 ℝ) : ZornVec3 ℝ :=
  ![(1 / 4 : ℝ) * M.1 0 2 + (1 / 4 : ℝ) * p 1,
    (1 / 4 : ℝ) * M.1 1 2 - (1 / 4 : ℝ) * p 0,
    -(1 / 4 : ℝ) * M.1 0 0 - (1 / 4 : ℝ) * M.1 1 1]

private lemma ad_a0_mat_symm (M : Sl3) (p : ZornVec3 ℝ) :
    (adA0Mat M p).1ᵀ = (adA0Mat M p).1 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [adA0Mat]

private lemma ad_a1_mat_symm (M : Sl3) (p : ZornVec3 ℝ) :
    (adA1Mat M p).1ᵀ = (adA1Mat M p).1 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [adA1Mat]

private lemma ad_a2_mat_symm (M : Sl3) (p : ZornVec3 ℝ) :
    (adA2Mat M p).1ᵀ = (adA2Mat M p).1 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [adA2Mat]

private lemma ad_su2a_0_on_p (M : Sl3) (hM : M.1ᵀ = M.1) (p : ZornVec3 ℝ) :
    ⁅su2AGen 0, splitDer M p p⁆ = splitDer (adA0Mat M p) (adA0Vec M p) (adA0Vec M p) := by
  have hMtr : M.1 2 2 = -M.1 0 0 - M.1 1 1 := by
    have h := M.2; change Matrix.trace M.1 = 0 at h
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three] at h; linarith
  have hsym (a b : Fin 3) : M.1 a b = M.1 b a := congrFun (congrFun hM b) a
  rw [su2a_gen_eq_split_der 0, split_der_bracket]
  apply split_der_congr
  · apply Subtype.ext; ext a b; fin_cases a <;> fin_cases b <;>
      simp [adA0Mat, splitBracketMatrix, mixedMatrix, so3BasisSl3, so3Gen1, Matrix.mulVec,
        Matrix.vecMul, Matrix.mul_apply, dotProduct, ZornVec3.dot, Fin.sum_univ_three,
        hMtr, hsym 0 1, hsym 0 2, hsym 1 2] <;> ring
  · ext a; fin_cases a <;>
      simp [adA0Vec, so3BasisSl3, so3Gen1, Matrix.mulVec, Matrix.vecMul, dotProduct, ZornVec3.cross,
        Fin.sum_univ_three, hMtr, hsym 0 1, hsym 0 2, hsym 1 2] <;> ring
  · ext a; fin_cases a <;>
      simp [adA0Vec, so3BasisSl3, so3Gen1, Matrix.mulVec, Matrix.vecMul, dotProduct,
        ZornVec3.cross, Fin.sum_univ_three, hMtr, hsym 0 1, hsym 0 2, hsym 1 2] <;> ring

private lemma ad_su2a_1_on_p (M : Sl3) (hM : M.1ᵀ = M.1) (p : ZornVec3 ℝ) :
    ⁅su2AGen 1, splitDer M p p⁆ = splitDer (adA1Mat M p) (adA1Vec M p) (adA1Vec M p) := by
  have hMtr : M.1 2 2 = -M.1 0 0 - M.1 1 1 := by
    have h := M.2; change Matrix.trace M.1 = 0 at h
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three] at h; linarith
  have hsym (a b : Fin 3) : M.1 a b = M.1 b a := congrFun (congrFun hM b) a
  rw [su2a_gen_eq_split_der 1, split_der_bracket]
  apply split_der_congr
  · apply Subtype.ext; ext a b; fin_cases a <;> fin_cases b <;>
      simp [adA1Mat, splitBracketMatrix, mixedMatrix, so3BasisSl3, so3Gen2, Matrix.mulVec,
        Matrix.vecMul, Matrix.mul_apply, dotProduct, ZornVec3.dot, Fin.sum_univ_three,
        hMtr, hsym 0 1, hsym 0 2, hsym 1 2] <;> ring
  · ext a; fin_cases a <;>
      simp [adA1Vec, so3BasisSl3, so3Gen2, Matrix.mulVec, Matrix.vecMul, dotProduct, ZornVec3.cross,
        Fin.sum_univ_three, hMtr, hsym 0 1, hsym 0 2, hsym 1 2] <;> ring
  · ext a; fin_cases a <;>
      simp [adA1Vec, so3BasisSl3, so3Gen2, Matrix.mulVec, Matrix.vecMul, dotProduct,
        ZornVec3.cross, Fin.sum_univ_three, hMtr, hsym 0 1, hsym 0 2, hsym 1 2] <;> ring

private lemma ad_su2a_2_on_p (M : Sl3) (hM : M.1ᵀ = M.1) (p : ZornVec3 ℝ) :
    ⁅su2AGen 2, splitDer M p p⁆ = splitDer (adA2Mat M p) (adA2Vec M p) (adA2Vec M p) := by
  have hMtr : M.1 2 2 = -M.1 0 0 - M.1 1 1 := by
    have h := M.2; change Matrix.trace M.1 = 0 at h
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three] at h; linarith
  have hsym (a b : Fin 3) : M.1 a b = M.1 b a := congrFun (congrFun hM b) a
  rw [su2a_gen_eq_split_der 2, split_der_bracket]
  apply split_der_congr
  · apply Subtype.ext; ext a b; fin_cases a <;> fin_cases b <;>
      simp [adA2Mat, splitBracketMatrix, mixedMatrix, so3BasisSl3, so3Gen3, Matrix.mulVec,
        Matrix.vecMul, Matrix.mul_apply, dotProduct, ZornVec3.dot, Fin.sum_univ_three,
        hMtr, hsym 0 1, hsym 0 2, hsym 1 2] <;> ring
  · ext a; fin_cases a <;>
      simp [adA2Vec, so3BasisSl3, so3Gen3, Matrix.mulVec, Matrix.vecMul, dotProduct, ZornVec3.cross,
        Fin.sum_univ_three, hMtr, hsym 0 1, hsym 0 2, hsym 1 2] <;> ring
  · ext a; fin_cases a <;>
      simp [adA2Vec, so3BasisSl3, so3Gen3, Matrix.mulVec, Matrix.vecMul, dotProduct,
        ZornVec3.cross, Fin.sum_univ_three, hMtr, hsym 0 1, hsym 0 2, hsym 1 2] <;> ring

private def adB0Mat (M : Sl3) (p : ZornVec3 ℝ) : Sl3 :=
  ⟨!![p 0, -(3 / 4 : ℝ) * M.1 0 2 + (3 / 4 : ℝ) * p 1,
        (3 / 4 : ℝ) * M.1 0 1 + (3 / 4 : ℝ) * p 2;
      -(3 / 4 : ℝ) * M.1 0 2 + (3 / 4 : ℝ) * p 1,
        -(3 / 2 : ℝ) * M.1 1 2 - (1 / 2 : ℝ) * p 0,
        (3 / 4 : ℝ) * M.1 0 0 + (3 / 2 : ℝ) * M.1 1 1;
      (3 / 4 : ℝ) * M.1 0 1 + (3 / 4 : ℝ) * p 2,
        (3 / 4 : ℝ) * M.1 0 0 + (3 / 2 : ℝ) * M.1 1 1,
        (3 / 2 : ℝ) * M.1 1 2 - (1 / 2 : ℝ) * p 0], by
    change Matrix.trace (!![p 0, -(3 / 4 : ℝ) * M.1 0 2 + (3 / 4 : ℝ) * p 1,
        (3 / 4 : ℝ) * M.1 0 1 + (3 / 4 : ℝ) * p 2;
      -(3 / 4 : ℝ) * M.1 0 2 + (3 / 4 : ℝ) * p 1,
        -(3 / 2 : ℝ) * M.1 1 2 - (1 / 2 : ℝ) * p 0,
        (3 / 4 : ℝ) * M.1 0 0 + (3 / 2 : ℝ) * M.1 1 1;
      (3 / 4 : ℝ) * M.1 0 1 + (3 / 4 : ℝ) * p 2,
        (3 / 4 : ℝ) * M.1 0 0 + (3 / 2 : ℝ) * M.1 1 1,
        (3 / 2 : ℝ) * M.1 1 2 - (1 / 2 : ℝ) * p 0] : Matrix (Fin 3) (Fin 3) ℝ) = 0
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three]; ring⟩

private def adB0Vec (M : Sl3) (p : ZornVec3 ℝ) : ZornVec3 ℝ :=
  ![-(1 / 4 : ℝ) * M.1 0 0,
    -(1 / 4 : ℝ) * M.1 0 1 - (5 / 4 : ℝ) * p 2,
    -(1 / 4 : ℝ) * M.1 0 2 + (5 / 4 : ℝ) * p 1]

private def adB1Mat (M : Sl3) (p : ZornVec3 ℝ) : Sl3 :=
  ⟨!![(3 / 2 : ℝ) * M.1 0 2 - (1 / 2 : ℝ) * p 1,
        (3 / 4 : ℝ) * M.1 1 2 + (3 / 4 : ℝ) * p 0,
        -(3 / 2 : ℝ) * M.1 0 0 - (3 / 4 : ℝ) * M.1 1 1;
      (3 / 4 : ℝ) * M.1 1 2 + (3 / 4 : ℝ) * p 0, p 1,
        -(3 / 4 : ℝ) * M.1 0 1 + (3 / 4 : ℝ) * p 2;
      -(3 / 2 : ℝ) * M.1 0 0 - (3 / 4 : ℝ) * M.1 1 1,
        -(3 / 4 : ℝ) * M.1 0 1 + (3 / 4 : ℝ) * p 2,
        -(3 / 2 : ℝ) * M.1 0 2 - (1 / 2 : ℝ) * p 1], by
    change Matrix.trace (!![(3 / 2 : ℝ) * M.1 0 2 - (1 / 2 : ℝ) * p 1,
        (3 / 4 : ℝ) * M.1 1 2 + (3 / 4 : ℝ) * p 0,
        -(3 / 2 : ℝ) * M.1 0 0 - (3 / 4 : ℝ) * M.1 1 1;
      (3 / 4 : ℝ) * M.1 1 2 + (3 / 4 : ℝ) * p 0, p 1,
        -(3 / 4 : ℝ) * M.1 0 1 + (3 / 4 : ℝ) * p 2;
      -(3 / 2 : ℝ) * M.1 0 0 - (3 / 4 : ℝ) * M.1 1 1,
        -(3 / 4 : ℝ) * M.1 0 1 + (3 / 4 : ℝ) * p 2,
        -(3 / 2 : ℝ) * M.1 0 2 - (1 / 2 : ℝ) * p 1] : Matrix (Fin 3) (Fin 3) ℝ) = 0
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three]; ring⟩

private def adB1Vec (M : Sl3) (p : ZornVec3 ℝ) : ZornVec3 ℝ :=
  ![-(1 / 4 : ℝ) * M.1 0 1 + (5 / 4 : ℝ) * p 2,
    -(1 / 4 : ℝ) * M.1 1 1,
    -(1 / 4 : ℝ) * M.1 1 2 - (5 / 4 : ℝ) * p 0]

private def adB2Mat (M : Sl3) (p : ZornVec3 ℝ) : Sl3 :=
  ⟨!![-(3 / 2 : ℝ) * M.1 0 1 - (1 / 2 : ℝ) * p 2,
        (3 / 4 : ℝ) * M.1 0 0 - (3 / 4 : ℝ) * M.1 1 1,
        -(3 / 4 : ℝ) * M.1 1 2 + (3 / 4 : ℝ) * p 0;
      (3 / 4 : ℝ) * M.1 0 0 - (3 / 4 : ℝ) * M.1 1 1,
        (3 / 2 : ℝ) * M.1 0 1 - (1 / 2 : ℝ) * p 2,
        (3 / 4 : ℝ) * M.1 0 2 + (3 / 4 : ℝ) * p 1;
      -(3 / 4 : ℝ) * M.1 1 2 + (3 / 4 : ℝ) * p 0,
        (3 / 4 : ℝ) * M.1 0 2 + (3 / 4 : ℝ) * p 1, p 2], by
    change Matrix.trace (!![-(3 / 2 : ℝ) * M.1 0 1 - (1 / 2 : ℝ) * p 2,
        (3 / 4 : ℝ) * M.1 0 0 - (3 / 4 : ℝ) * M.1 1 1,
        -(3 / 4 : ℝ) * M.1 1 2 + (3 / 4 : ℝ) * p 0;
      (3 / 4 : ℝ) * M.1 0 0 - (3 / 4 : ℝ) * M.1 1 1,
        (3 / 2 : ℝ) * M.1 0 1 - (1 / 2 : ℝ) * p 2,
        (3 / 4 : ℝ) * M.1 0 2 + (3 / 4 : ℝ) * p 1;
      -(3 / 4 : ℝ) * M.1 1 2 + (3 / 4 : ℝ) * p 0,
        (3 / 4 : ℝ) * M.1 0 2 + (3 / 4 : ℝ) * p 1, p 2] : Matrix (Fin 3) (Fin 3) ℝ) = 0
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three]; ring⟩

private def adB2Vec (M : Sl3) (p : ZornVec3 ℝ) : ZornVec3 ℝ :=
  ![-(1 / 4 : ℝ) * M.1 0 2 - (5 / 4 : ℝ) * p 1,
    -(1 / 4 : ℝ) * M.1 1 2 + (5 / 4 : ℝ) * p 0,
    (1 / 4 : ℝ) * M.1 0 0 + (1 / 4 : ℝ) * M.1 1 1]

private lemma ad_b0_mat_symm (M : Sl3) (p : ZornVec3 ℝ) :
    (adB0Mat M p).1ᵀ = (adB0Mat M p).1 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [adB0Mat]

private lemma ad_b1_mat_symm (M : Sl3) (p : ZornVec3 ℝ) :
    (adB1Mat M p).1ᵀ = (adB1Mat M p).1 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [adB1Mat]

private lemma ad_b2_mat_symm (M : Sl3) (p : ZornVec3 ℝ) :
    (adB2Mat M p).1ᵀ = (adB2Mat M p).1 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [adB2Mat]

private lemma ad_su2b_0_on_p (M : Sl3) (hM : M.1ᵀ = M.1) (p : ZornVec3 ℝ) :
    ⁅su2BGen 0, splitDer M p p⁆ = splitDer (adB0Mat M p) (adB0Vec M p) (adB0Vec M p) := by
  have hMtr : M.1 2 2 = -M.1 0 0 - M.1 1 1 := by
    have h := M.2; change Matrix.trace M.1 = 0 at h
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three] at h; linarith
  have hsym (a b : Fin 3) : M.1 a b = M.1 b a := congrFun (congrFun hM b) a
  rw [su2b_gen_eq_split_der 0, split_der_bracket]
  apply split_der_congr
  · apply Subtype.ext; ext a b; fin_cases a <;> fin_cases b <;>
      simp [adB0Mat, splitBracketMatrix, mixedMatrix, so3BasisSl3, so3Gen1, Matrix.mulVec,
        Matrix.vecMul, Matrix.mul_apply, dotProduct, ZornVec3.dot, Fin.sum_univ_three,
        hMtr, hsym 0 1, hsym 0 2, hsym 1 2] <;> ring
  · ext a; fin_cases a <;>
      simp [adB0Vec, so3BasisSl3, so3Gen1, Matrix.mulVec, Matrix.vecMul, dotProduct, ZornVec3.cross,
        Fin.sum_univ_three, hMtr, hsym 0 1, hsym 0 2, hsym 1 2] <;> ring
  · ext a; fin_cases a <;>
      simp [adB0Vec, so3BasisSl3, so3Gen1, Matrix.mulVec, Matrix.vecMul, dotProduct,
        ZornVec3.cross, Fin.sum_univ_three, hMtr, hsym 0 1, hsym 0 2, hsym 1 2] <;> ring

private lemma ad_su2b_1_on_p (M : Sl3) (hM : M.1ᵀ = M.1) (p : ZornVec3 ℝ) :
    ⁅su2BGen 1, splitDer M p p⁆ = splitDer (adB1Mat M p) (adB1Vec M p) (adB1Vec M p) := by
  have hMtr : M.1 2 2 = -M.1 0 0 - M.1 1 1 := by
    have h := M.2; change Matrix.trace M.1 = 0 at h
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three] at h; linarith
  have hsym (a b : Fin 3) : M.1 a b = M.1 b a := congrFun (congrFun hM b) a
  rw [su2b_gen_eq_split_der 1, split_der_bracket]
  apply split_der_congr
  · apply Subtype.ext; ext a b; fin_cases a <;> fin_cases b <;>
      simp [adB1Mat, splitBracketMatrix, mixedMatrix, so3BasisSl3, so3Gen2, Matrix.mulVec,
        Matrix.vecMul, Matrix.mul_apply, dotProduct, ZornVec3.dot, Fin.sum_univ_three,
        hMtr, hsym 0 1, hsym 0 2, hsym 1 2] <;> ring
  · ext a; fin_cases a <;>
      simp [adB1Vec, so3BasisSl3, so3Gen2, Matrix.mulVec, Matrix.vecMul, dotProduct, ZornVec3.cross,
        Fin.sum_univ_three, hMtr, hsym 0 1, hsym 0 2, hsym 1 2] <;> ring
  · ext a; fin_cases a <;>
      simp [adB1Vec, so3BasisSl3, so3Gen2, Matrix.mulVec, Matrix.vecMul, dotProduct,
        ZornVec3.cross, Fin.sum_univ_three, hMtr, hsym 0 1, hsym 0 2, hsym 1 2] <;> ring

private lemma ad_su2b_2_on_p (M : Sl3) (hM : M.1ᵀ = M.1) (p : ZornVec3 ℝ) :
    ⁅su2BGen 2, splitDer M p p⁆ = splitDer (adB2Mat M p) (adB2Vec M p) (adB2Vec M p) := by
  have hMtr : M.1 2 2 = -M.1 0 0 - M.1 1 1 := by
    have h := M.2; change Matrix.trace M.1 = 0 at h
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three] at h; linarith
  have hsym (a b : Fin 3) : M.1 a b = M.1 b a := congrFun (congrFun hM b) a
  rw [su2b_gen_eq_split_der 2, split_der_bracket]
  apply split_der_congr
  · apply Subtype.ext; ext a b; fin_cases a <;> fin_cases b <;>
      simp [adB2Mat, splitBracketMatrix, mixedMatrix, so3BasisSl3, so3Gen3, Matrix.mulVec,
        Matrix.vecMul, Matrix.mul_apply, dotProduct, ZornVec3.dot, Fin.sum_univ_three,
        hMtr, hsym 0 1, hsym 0 2, hsym 1 2] <;> ring
  · ext a; fin_cases a <;>
      simp [adB2Vec, so3BasisSl3, so3Gen3, Matrix.mulVec, Matrix.vecMul, dotProduct, ZornVec3.cross,
        Fin.sum_univ_three, hMtr, hsym 0 1, hsym 0 2, hsym 1 2] <;> ring
  · ext a; fin_cases a <;>
      simp [adB2Vec, so3BasisSl3, so3Gen3, Matrix.mulVec, Matrix.vecMul, dotProduct,
        ZornVec3.cross, Fin.sum_univ_three, hMtr, hsym 0 1, hsym 0 2, hsym 1 2] <;> ring

/-- Flag 2: `C_A|_p = -(3/4) I_8` (`spin = 1/2`, dimension `2`). -/
theorem casimir_a_on_p_eq :
    casimirAOnP = (-3 / 4 : ℝ) • (1 : Module.End ℝ cartanP) := by
  apply LinearMap.ext
  rintro ⟨E, hE⟩
  obtain ⟨M, p, q, rfl⟩ := split_der_surjective E
  obtain ⟨hM, hq⟩ := (mem_cartan_p_split_der_iff M p q).mp hE
  have hE' : splitDer M p p ∈ cartanP :=
    (mem_cartan_p_split_der_iff M p p).mpr ⟨hM, rfl⟩
  have hsub : (⟨splitDer M p q, hE⟩ : cartanP) = ⟨splitDer M p p, hE'⟩ :=
    Subtype.ext (split_der_congr rfl rfl hq)
  have hMtr : M.1 2 2 = -M.1 0 0 - M.1 1 1 := by
    have h := M.2; change Matrix.trace M.1 = 0 at h
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three] at h; linarith
  have hsym (a b : Fin 3) : M.1 a b = M.1 b a := congrFun (congrFun hM b) a
  have hsq (i : Fin 3) :
      ((adOnP (su2AGen i) (su2a_gen_mem_cartan_k i) ^ 2)
        ⟨splitDer M p p, hE'⟩).1 =
      ⁅su2AGen i, ⁅su2AGen i, splitDer M p p⁆⁆ := rfl
  apply Subtype.ext
  rw [hsub]
  change (∑ i : Fin 3, ((adOnP (su2AGen i) (su2a_gen_mem_cartan_k i) ^ 2)
      ⟨splitDer M p p, hE'⟩).1) = (-3 / 4 : ℝ) • splitDer M p p
  simp_rw [hsq, Fin.sum_univ_three]
  rw [ad_su2a_0_on_p M hM p, ad_su2a_0_on_p _ (ad_a0_mat_symm M p) _,
    ad_su2a_1_on_p M hM p, ad_su2a_1_on_p _ (ad_a1_mat_symm M p) _,
    ad_su2a_2_on_p M hM p, ad_su2a_2_on_p _ (ad_a2_mat_symm M p) _,
    split_der_add, split_der_add, split_der_smul]
  apply split_der_congr
  · apply Subtype.ext; ext a b; fin_cases a <;> fin_cases b <;>
      simp [adA0Mat, adA0Vec, adA1Mat, adA1Vec, adA2Mat, adA2Vec,
        hMtr, hsym 0 1, hsym 0 2, hsym 1 2] <;> ring
  · ext a; fin_cases a <;>
      simp [adA0Mat, adA0Vec, adA1Mat, adA1Vec, adA2Mat, adA2Vec,
        hMtr, hsym 0 1, hsym 0 2, hsym 1 2] <;> ring
  · ext a; fin_cases a <;>
      simp [adA0Mat, adA0Vec, adA1Mat, adA1Vec, adA2Mat, adA2Vec,
        hMtr, hsym 0 1, hsym 0 2, hsym 1 2] <;> ring

/-- Flag 2: `C_B|_p = -(15/4) I_8` (`spin = 3/2`, dimension `4`). -/
theorem casimir_b_on_p_eq :
    casimirBOnP = (-15 / 4 : ℝ) • (1 : Module.End ℝ cartanP) := by
  apply LinearMap.ext
  rintro ⟨E, hE⟩
  obtain ⟨M, p, q, rfl⟩ := split_der_surjective E
  obtain ⟨hM, hq⟩ := (mem_cartan_p_split_der_iff M p q).mp hE
  have hE' : splitDer M p p ∈ cartanP :=
    (mem_cartan_p_split_der_iff M p p).mpr ⟨hM, rfl⟩
  have hsub : (⟨splitDer M p q, hE⟩ : cartanP) = ⟨splitDer M p p, hE'⟩ :=
    Subtype.ext (split_der_congr rfl rfl hq)
  have hMtr : M.1 2 2 = -M.1 0 0 - M.1 1 1 := by
    have h := M.2; change Matrix.trace M.1 = 0 at h
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three] at h; linarith
  have hsym (a b : Fin 3) : M.1 a b = M.1 b a := congrFun (congrFun hM b) a
  have hsq (i : Fin 3) :
      ((adOnP (su2BGen i) (su2b_gen_mem_cartan_k i) ^ 2)
        ⟨splitDer M p p, hE'⟩).1 =
      ⁅su2BGen i, ⁅su2BGen i, splitDer M p p⁆⁆ := rfl
  apply Subtype.ext
  rw [hsub]
  change (∑ i : Fin 3, ((adOnP (su2BGen i) (su2b_gen_mem_cartan_k i) ^ 2)
      ⟨splitDer M p p, hE'⟩).1) = (-15 / 4 : ℝ) • splitDer M p p
  simp_rw [hsq, Fin.sum_univ_three]
  rw [ad_su2b_0_on_p M hM p, ad_su2b_0_on_p _ (ad_b0_mat_symm M p) _,
    ad_su2b_1_on_p M hM p, ad_su2b_1_on_p _ (ad_b1_mat_symm M p) _,
    ad_su2b_2_on_p M hM p, ad_su2b_2_on_p _ (ad_b2_mat_symm M p) _,
    split_der_add, split_der_add, split_der_smul]
  apply split_der_congr
  · apply Subtype.ext; ext a b; fin_cases a <;> fin_cases b <;>
      simp [adB0Mat, adB0Vec, adB1Mat, adB1Vec, adB2Mat, adB2Vec,
        hMtr, hsym 0 1, hsym 0 2, hsym 1 2] <;> ring
  · ext a; fin_cases a <;>
      simp [adB0Mat, adB0Vec, adB1Mat, adB1Vec, adB2Mat, adB2Vec,
        hMtr, hsym 0 1, hsym 0 2, hsym 1 2] <;> ring
  · ext a; fin_cases a <;>
      simp [adB0Mat, adB0Vec, adB1Mat, adB1Vec, adB2Mat, adB2Vec,
        hMtr, hsym 0 1, hsym 0 2, hsym 1 2] <;> ring

private lemma cross_zero_collinear (u v : ZornVec3 ℝ) (huv : ZornVec3.cross u v = 0)
    (hv : v ≠ 0) : ∃ c : ℝ, u = c • v := by
  have h0 : u 1 * v 2 - u 2 * v 1 = 0 := congrFun huv 0
  have h1 : u 2 * v 0 - u 0 * v 2 = 0 := congrFun huv 1
  have h2 : u 0 * v 1 - u 1 * v 0 = 0 := congrFun huv 2
  have hdot : 0 < ZornVec3.dot v v := by
    by_contra hle
    push Not at hle
    have h0' : (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 = 0 := by
      have hnn : 0 ≤ (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 := by positivity
      simp only [ZornVec3.dot, Fin.sum_univ_three] at hle
      linarith
    have hv0 : 0 ≤ (v 0) ^ 2 := sq_nonneg _
    have hv1 : 0 ≤ (v 1) ^ 2 := sq_nonneg _
    have hv2 : 0 ≤ (v 2) ^ 2 := sq_nonneg _
    apply hv
    ext i
    fin_cases i
    · exact sq_eq_zero_iff.mp (by dsimp; linarith)
    · exact sq_eq_zero_iff.mp (by dsimp; linarith)
    · exact sq_eq_zero_iff.mp (by dsimp; linarith)
  have hdne : ZornVec3.dot v v ≠ 0 := ne_of_gt hdot
  refine ⟨ZornVec3.dot u v / ZornVec3.dot v v, ?_⟩
  ext i
  rcases fin3_cases i with rfl | rfl | rfl
  · rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hdne]
    simp only [ZornVec3.dot, Fin.sum_univ_three]
    linear_combination v 1 * h2 - v 2 * h1
  · rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hdne]
    simp only [ZornVec3.dot, Fin.sum_univ_three]
    linear_combination v 2 * h0 - v 0 * h2
  · rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hdne]
    simp only [ZornVec3.dot, Fin.sum_univ_three]
    linear_combination v 0 * h1 - v 1 * h0

/-- Rank-2 / two-ideal refutation of `(2,2,2)`: `cartanK` admits no three linearly
independent mutually commuting elements. -/
theorem cartan_k_no_three_commuting_lin_indep :
    ¬ ∃ X : Fin 3 → cartanK,
      LinearIndependent ℝ X ∧ ∀ i j : Fin 3, ⁅X i, X j⁆ = 0 := by
  rintro ⟨X, hli, hcomm⟩
  let B : Module.Basis (Fin 3 ⊕ Fin 3) ℝ cartanK :=
    Module.Basis.mk su2ak_su2bk_linear_independent (le_of_eq cartan_k_span_eq_top.symm)
  let a : Fin 3 → ZornVec3 ℝ := fun k i => B.repr (X k) (Sum.inl i)
  let b : Fin 3 → ZornVec3 ℝ := fun k i => B.repr (X k) (Sum.inr i)
  have hX_repr (k : Fin 3) :
      X k = ∑ i : Fin 3, a k i • su2AK i + ∑ i : Fin 3, b k i • su2BK i := by
    have hsum := (B.sum_repr (X k)).symm
    rw [Fintype.sum_sum_type] at hsum
    simpa [B, a, b] using hsum
  have hcross (k m : Fin 3) :
      ZornVec3.cross (a k) (a m) = 0 ∧ ZornVec3.cross (b k) (b m) = 0 := by
    have hkm : ⁅X k, X m⁆ = 0 := hcomm k m
    rw [hX_repr k, hX_repr m, add_lie, lie_add, lie_add] at hkm
    have hab (u v : Fin 3 → ℝ) :
        ⁅∑ i : Fin 3, u i • su2AK i, ∑ j : Fin 3, v j • su2BK j⁆ = 0 := by
      simp only [sum_lie, lie_sum, smul_lie, lie_smul]
      have hij (i j : Fin 3) : ⁅su2AK i, su2BK j⁆ = 0 :=
        Subtype.ext (su2a_su2b_commute i j)
      simp [hij]
    have hba (u v : Fin 3 → ℝ) :
        ⁅∑ i : Fin 3, u i • su2BK i, ∑ j : Fin 3, v j • su2AK j⁆ = 0 := by
      simp only [sum_lie, lie_sum, smul_lie, lie_smul]
      have hij (i j : Fin 3) : ⁅su2BK i, su2AK j⁆ = 0 := by
        rw [← lie_skew]
        have h0 : ⁅su2AK j, su2BK i⁆ = 0 := Subtype.ext (su2a_su2b_commute j i)
        simp [h0]
      simp [hij]
    have haa (u v : ZornVec3 ℝ) :
        ⁅∑ i : Fin 3, u i • su2AK i, ∑ j : Fin 3, v j • su2AK j⁆ =
          ∑ r : Fin 3, (ZornVec3.cross u v r) • su2AK r := by
      simp only [Fin.sum_univ_three, add_lie, lie_add, smul_lie, lie_smul,
        su2ak_bracket_table, ZornVec3.cross]
      norm_num
      module
    have hbb (u v : ZornVec3 ℝ) :
        ⁅∑ i : Fin 3, u i • su2BK i, ∑ j : Fin 3, v j • su2BK j⁆ =
          ∑ r : Fin 3, (ZornVec3.cross u v r) • su2BK r := by
      simp only [Fin.sum_univ_three, add_lie, lie_add, smul_lie, lie_smul,
        su2bk_bracket_table, ZornVec3.cross]
      norm_num
      module
    rw [hab, hba, _root_.add_zero, _root_.zero_add, haa, hbb] at hkm
    have h0 : ∑ r : Fin 3 ⊕ Fin 3,
        Sum.elim (ZornVec3.cross (a k) (a m)) (ZornVec3.cross (b k) (b m)) r • B r = 0 := by
      rw [Fintype.sum_sum_type]
      simpa [B] using hkm
    have hc := Fintype.linearIndependent_iff.mp B.linearIndependent _ h0
    exact ⟨funext fun r => hc (Sum.inl r), funext fun r => hc (Sum.inr r)⟩
  have hcol_a : ∃ a0 : ZornVec3 ℝ, ∀ k : Fin 3, ∃ c : ℝ, a k = c • a0 := by
    by_cases ha : ∀ k : Fin 3, a k = 0
    · exact ⟨0, fun k => ⟨0, by rw [ha k, _root_.zero_smul]⟩⟩
    · push Not at ha
      obtain ⟨k0, hk0⟩ := ha
      exact ⟨a k0, fun k => cross_zero_collinear (a k) (a k0) (hcross k k0).1 hk0⟩
  have hcol_b : ∃ b0 : ZornVec3 ℝ, ∀ k : Fin 3, ∃ c : ℝ, b k = c • b0 := by
    by_cases hb : ∀ k : Fin 3, b k = 0
    · exact ⟨0, fun k => ⟨0, by rw [hb k, _root_.zero_smul]⟩⟩
    · push Not at hb
      obtain ⟨k0, hk0⟩ := hb
      exact ⟨b k0, fun k => cross_zero_collinear (b k) (b k0) (hcross k k0).2 hk0⟩
  obtain ⟨a0, ha0⟩ := hcol_a
  obtain ⟨b0, hb0⟩ := hcol_b
  let u0 : cartanK := ∑ i : Fin 3, a0 i • su2AK i
  let v0 : cartanK := ∑ i : Fin 3, b0 i • su2BK i
  classical
  let S : Finset cartanK := {u0, v0}
  have hspan : Submodule.span ℝ (Set.range X) ≤ Submodule.span ℝ (S : Set cartanK) := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    obtain ⟨ca, hca⟩ := ha0 k
    obtain ⟨cb, hcb⟩ := hb0 k
    have hXk : X k = ca • u0 + cb • v0 := by
      rw [hX_repr k, hca, hcb]
      simp only [u0, v0, Finset.smul_sum, smul_smul, Pi.smul_apply, smul_eq_mul]
    rw [hXk]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [S])))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [S])))
  have hdim := Submodule.finrank_mono hspan
  rw [finrank_span_eq_card hli, Fintype.card_fin] at hdim
  have hdim2 : Module.finrank ℝ (Submodule.span ℝ (S : Set cartanK)) ≤ 2 :=
    (finrank_span_le_card (S : Set cartanK)).trans (by simpa [S] using Finset.card_le_two)
  omega

/-- No three nontrivial pairwise-disjoint commuting ideals can exist in `cartanK`. -/
theorem cartan_k_no_three_commuting_ideals :
    ¬ ∃ I : Fin 3 → LieIdeal ℝ cartanK,
      (∀ i, I i ≠ ⊥) ∧
      (∀ i j, i ≠ j → (∀ x ∈ I i, ∀ y ∈ I j, ⁅x, y⁆ = 0)) ∧
      (∀ x : Fin 3 → cartanK, (∀ i, x i ∈ I i) → (∑ i, x i = 0) → ∀ i, x i = 0) := by
  rintro ⟨I, hne, hcomm, hind⟩
  have hpick : ∀ i : Fin 3, ∃ x : cartanK, x ∈ I i ∧ x ≠ 0 := by
    intro i
    refine Submodule.exists_mem_ne_zero_of_ne_bot ?_
    intro hbot
    apply hne i
    ext x
    change x ∈ (I i : LieSubmodule ℝ cartanK cartanK).toSubmodule ↔
      x ∈ (⊥ : LieSubmodule ℝ cartanK cartanK).toSubmodule
    rw [hbot]
    rfl
  choose x hx_mem hx_ne using hpick
  refine cartan_k_no_three_commuting_lin_indep ⟨x, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hci : c i • x i = 0 :=
      hind (fun j => c j • x j) (fun j => Submodule.smul_mem _ _ (hx_mem j)) hc i
    exact (smul_eq_zero.mp hci).resolve_right (hx_ne i)
  · intro i j
    by_cases hij : i = j
    · subst hij; exact lie_self _
    · exact hcomm i j hij _ (hx_mem i) _ (hx_mem j)

/-- Explicit `(su2A, su2B, p)` basis of `Der`. -/
def kpBasis : Fin 14 → Der
  | 0 => su2AGen 0
  | 1 => su2AGen 1
  | 2 => su2AGen 2
  | 3 => su2BGen 0
  | 4 => su2BGen 1
  | 5 => su2BGen 2
  | 6 => splitDer ⟨!![1, 0, 0; 0, -1, 0; 0, 0, 0], by
      change Matrix.trace (!![1, 0, 0; 0, -1, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℝ) = 0
      simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three]⟩ 0 0
  | 7 => splitDer ⟨!![1, 0, 0; 0, 1, 0; 0, 0, -2], by
      change Matrix.trace (!![1, 0, 0; 0, 1, 0; 0, 0, -2] : Matrix (Fin 3) (Fin 3) ℝ) = 0
      simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three]; norm_num⟩ 0 0
  | 8 => splitDer ⟨!![0, 1, 0; 1, 0, 0; 0, 0, 0], by
      change Matrix.trace (!![0, 1, 0; 1, 0, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℝ) = 0
      simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three]⟩ 0 0
  | 9 => splitDer ⟨!![0, 0, 1; 0, 0, 0; 1, 0, 0], by
      change Matrix.trace (!![0, 0, 1; 0, 0, 0; 1, 0, 0] : Matrix (Fin 3) (Fin 3) ℝ) = 0
      simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three]⟩ 0 0
  | 10 => splitDer ⟨!![0, 0, 0; 0, 0, 1; 0, 1, 0], by
      change Matrix.trace (!![0, 0, 0; 0, 0, 1; 0, 1, 0] : Matrix (Fin 3) (Fin 3) ℝ) = 0
      simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three]⟩ 0 0
  | 11 => splitDer 0 ![1, 0, 0] ![1, 0, 0]
  | 12 => splitDer 0 ![0, 1, 0] ![0, 1, 0]
  | 13 => splitDer 0 ![0, 0, 1] ![0, 0, 1]

/-- Diagonal Killing matrix `diag(-4,-4,-4, -12,-12,-12, 16,48,16,16,16, 48,48,48)` showing `(8+, 6-)`. -/
def killingMatrix14 : Matrix (Fin 14) (Fin 14) ℝ :=
  Matrix.diagonal ![-4, -4, -4, -12, -12, -12, 16, 48, 16, 16, 16, 48, 48, 48]

private def kpSl3 : Fin 14 → Sl3
  | 0 => (1 / 4 : ℝ) • so3BasisSl3 0
  | 1 => (1 / 4 : ℝ) • so3BasisSl3 1
  | 2 => (1 / 4 : ℝ) • so3BasisSl3 2
  | 3 => (3 / 4 : ℝ) • so3BasisSl3 0
  | 4 => (3 / 4 : ℝ) • so3BasisSl3 1
  | 5 => (3 / 4 : ℝ) • so3BasisSl3 2
  | 6 => ⟨!![1, 0, 0; 0, -1, 0; 0, 0, 0], by
      change Matrix.trace (!![1, 0, 0; 0, -1, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℝ) = 0
      simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three]⟩
  | 7 => ⟨!![1, 0, 0; 0, 1, 0; 0, 0, -2], by
      change Matrix.trace (!![1, 0, 0; 0, 1, 0; 0, 0, -2] : Matrix (Fin 3) (Fin 3) ℝ) = 0
      simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three]; norm_num⟩
  | 8 => ⟨!![0, 1, 0; 1, 0, 0; 0, 0, 0], by
      change Matrix.trace (!![0, 1, 0; 1, 0, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℝ) = 0
      simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three]⟩
  | 9 => ⟨!![0, 0, 1; 0, 0, 0; 1, 0, 0], by
      change Matrix.trace (!![0, 0, 1; 0, 0, 0; 1, 0, 0] : Matrix (Fin 3) (Fin 3) ℝ) = 0
      simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three]⟩
  | 10 => ⟨!![0, 0, 0; 0, 0, 1; 0, 1, 0], by
      change Matrix.trace (!![0, 0, 0; 0, 0, 1; 0, 1, 0] : Matrix (Fin 3) (Fin 3) ℝ) = 0
      simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three]⟩
  | 11 => 0
  | 12 => 0
  | 13 => 0

private def kpP : Fin 14 → ZornVec3 ℝ
  | 0 => -(1 / 4 : ℝ) • Pi.single 0 (1 : ℝ)
  | 1 => -(1 / 4 : ℝ) • Pi.single 1 (1 : ℝ)
  | 2 => -(1 / 4 : ℝ) • Pi.single 2 (1 : ℝ)
  | 3 => (1 / 4 : ℝ) • Pi.single 0 (1 : ℝ)
  | 4 => (1 / 4 : ℝ) • Pi.single 1 (1 : ℝ)
  | 5 => (1 / 4 : ℝ) • Pi.single 2 (1 : ℝ)
  | 6 => 0
  | 7 => 0
  | 8 => 0
  | 9 => 0
  | 10 => 0
  | 11 => ![1, 0, 0]
  | 12 => ![0, 1, 0]
  | 13 => ![0, 0, 1]

private def kpQ : Fin 14 → ZornVec3 ℝ
  | 0 => (1 / 4 : ℝ) • Pi.single 0 (1 : ℝ)
  | 1 => (1 / 4 : ℝ) • Pi.single 1 (1 : ℝ)
  | 2 => (1 / 4 : ℝ) • Pi.single 2 (1 : ℝ)
  | 3 => -(1 / 4 : ℝ) • Pi.single 0 (1 : ℝ)
  | 4 => -(1 / 4 : ℝ) • Pi.single 1 (1 : ℝ)
  | 5 => -(1 / 4 : ℝ) • Pi.single 2 (1 : ℝ)
  | 6 => 0
  | 7 => 0
  | 8 => 0
  | 9 => 0
  | 10 => 0
  | 11 => ![1, 0, 0]
  | 12 => ![0, 1, 0]
  | 13 => ![0, 0, 1]

private lemma kp_basis_eq_split (i : Fin 14) :
    kpBasis i = splitDer (kpSl3 i) (kpP i) (kpQ i) := by
  fin_cases i <;> dsimp only [kpBasis, kpSl3, kpP, kpQ]
  · exact su2a_gen_eq_split_der 0
  · exact su2a_gen_eq_split_der 1
  · exact su2a_gen_eq_split_der 2
  · exact su2b_gen_eq_split_der 0
  · exact su2b_gen_eq_split_der 1
  · exact su2b_gen_eq_split_der 2
  all_goals rfl

private lemma trace_so3_basis_mul (a b : Fin 3) :
    Matrix.trace ((so3BasisSl3 a).1 * (so3BasisSl3 b).1) = if a = b then -2 else 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [so3BasisSl3, so3Gen1, so3Gen2, so3Gen3, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Fin.sum_univ_three]

private lemma trace_anti_sym_zero {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : Aᵀ = -A) (hB : Bᵀ = B) : Matrix.trace (A * B) = 0 := by
  have h : Matrix.trace (A * B) = -Matrix.trace (A * B) := by
    calc
      Matrix.trace (A * B) = Matrix.trace ((A * B)ᵀ) := (Matrix.trace_transpose _).symm
      _ = Matrix.trace (Bᵀ * Aᵀ) := by rw [Matrix.transpose_mul]
      _ = Matrix.trace (B * (-A)) := by rw [hB, hA]
      _ = -Matrix.trace (B * A) := by rw [Matrix.mul_neg, Matrix.trace_neg]
      _ = -Matrix.trace (A * B) := by rw [Matrix.trace_mul_comm]
  linarith

private lemma kp_sl3_anti {i : Fin 14} (hi : i.val < 6) : (kpSl3 i).1ᵀ = -(kpSl3 i).1 := by
  fin_cases i
  all_goals
    first
    | exact absurd hi (by decide)
    | (ext a b; fin_cases a <;> fin_cases b <;>
        simp [kpSl3, so3BasisSl3, so3Gen1, so3Gen2, so3Gen3])

private lemma kp_sl3_sym {i : Fin 14} (hi1 : 6 ≤ i.val) (hi2 : i.val ≤ 10) :
    (kpSl3 i).1ᵀ = (kpSl3 i).1 := by
  fin_cases i
  all_goals
    first
    | exact absurd hi1 (by decide)
    | exact absurd hi2 (by decide)
    | (ext a b; fin_cases a <;> fin_cases b <;> simp [kpSl3])

private lemma kp_sl3_high_zero {i : Fin 14} (hi : 11 ≤ i.val) : kpSl3 i = 0 := by
  fin_cases i
  all_goals
    first
    | exact absurd hi (by decide)
    | rfl

private lemma kp_pq_mid_zero {i : Fin 14} (hi1 : 6 ≤ i.val) (hi2 : i.val ≤ 10) :
    kpP i = 0 ∧ kpQ i = 0 := by
  fin_cases i
  all_goals
    first
    | exact absurd hi1 (by decide)
    | exact absurd hi2 (by decide)
    | exact ⟨rfl, rfl⟩

private lemma kp_pq_low_opp {i : Fin 14} (hi : i.val < 6) : kpQ i = -kpP i := by
  fin_cases i
  all_goals
    first
    | exact absurd hi (by decide)
    | (ext a; simp [kpP, kpQ])

private lemma kp_pq_high_eq {i : Fin 14} (hi : 11 ≤ i.val) : kpQ i = kpP i := by
  fin_cases i
  all_goals
    first
    | exact absurd hi (by decide)
    | rfl

private lemma killing_matrix14_block_05_05 {i j : Fin 14} (hi : i.val < 6) (hj : j.val < 6) :
    8 * Matrix.trace ((kpSl3 i).1 * (kpSl3 j).1) +
        24 * (ZornVec3.dot (kpP i) (kpQ j) + ZornVec3.dot (kpQ i) (kpP j)) =
      killingMatrix14 i j := by
  fin_cases i
  all_goals
    first
    | exact absurd hi (by decide)
    | (fin_cases j
       all_goals
         first
         | exact absurd hj (by decide)
         | (simp only [kpSl3, kpP, kpQ, killingMatrix14, Matrix.diagonal_apply,
              SetLike.val_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
            simp only [trace_so3_basis_mul, ZornVec3.dot, Fin.sum_univ_three, Pi.single_apply,
              Pi.neg_apply, Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_succ]
            norm_num))

private lemma killing_matrix14_block_610_610 {i j : Fin 14}
    (hi1 : 6 ≤ i.val) (hi2 : i.val ≤ 10) (hj1 : 6 ≤ j.val) (hj2 : j.val ≤ 10) :
    8 * Matrix.trace ((kpSl3 i).1 * (kpSl3 j).1) +
        24 * (ZornVec3.dot (kpP i) (kpQ j) + ZornVec3.dot (kpQ i) (kpP j)) =
      killingMatrix14 i j := by
  rcases kp_pq_mid_zero hi1 hi2 with ⟨hpi, hqi⟩
  rcases kp_pq_mid_zero hj1 hj2 with ⟨hpj, hqj⟩
  rw [hpi, hqi, hpj, hqj]
  have hdot : ZornVec3.dot (0 : ZornVec3 ℝ) 0 = 0 := by simp [ZornVec3.dot]
  rw [hdot, _root_.add_zero, _root_.MulZeroClass.mul_zero, _root_.add_zero]
  fin_cases i
  all_goals
    first
    | exact absurd hi1 (by decide)
    | exact absurd hi2 (by decide)
    | (fin_cases j
       all_goals
         first
         | exact absurd hj1 (by decide)
         | exact absurd hj2 (by decide)
         | (simp [kpSl3, killingMatrix14, Matrix.diagonal_apply, Fin.ext_iff, Matrix.trace,
              Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num))

private lemma killing_matrix14_block_1113_1113 {i j : Fin 14}
    (hi : 11 ≤ i.val) (hj : 11 ≤ j.val) :
    8 * Matrix.trace ((kpSl3 i).1 * (kpSl3 j).1) +
        24 * (ZornVec3.dot (kpP i) (kpQ j) + ZornVec3.dot (kpQ i) (kpP j)) =
      killingMatrix14 i j := by
  rw [kp_sl3_high_zero hi, kp_sl3_high_zero hj]
  have htr : Matrix.trace ((0 : Sl3).1 * (0 : Sl3).1) = 0 := by simp
  rw [htr, _root_.MulZeroClass.mul_zero, _root_.zero_add]
  fin_cases i
  all_goals
    first
    | exact absurd hi (by decide)
    | (fin_cases j
       all_goals
         first
         | exact absurd hj (by decide)
         | (simp [kpP, kpQ, killingMatrix14, Matrix.diagonal_apply, Fin.ext_iff, ZornVec3.dot,
              Fin.sum_univ_three] <;> norm_num))

theorem killing_matrix14_eq (i j : Fin 14) :
    killingForm ℝ Der (kpBasis i) (kpBasis j) = killingMatrix14 i j := by
  rw [kp_basis_eq_split i, kp_basis_eq_split j, killing_form_split_der]
  have hi_lt : i.val < 14 := i.isLt
  have hj_lt : j.val < 14 := j.isLt
  by_cases hij : i = j
  · subst hij
    by_cases hi6 : i.val < 6
    · exact killing_matrix14_block_05_05 hi6 hi6
    · by_cases hi11 : 11 ≤ i.val
      · exact killing_matrix14_block_1113_1113 hi11 hi11
      · exact killing_matrix14_block_610_610 (by omega) (by omega) (by omega) (by omega)
  · have hk0 : killingMatrix14 i j = 0 := by
      simp [killingMatrix14, Matrix.diagonal_apply_ne _ hij]
    rw [hk0]
    by_cases hi6 : i.val < 6 <;> by_cases hj6 : j.val < 6
    · rw [← hk0]; exact killing_matrix14_block_05_05 hi6 hj6
    · by_cases hj11 : 11 ≤ j.val
      · rw [kp_sl3_high_zero hj11, ZeroMemClass.coe_zero, Matrix.mul_zero, Matrix.trace_zero,
          _root_.MulZeroClass.mul_zero, _root_.zero_add, kp_pq_low_opp hi6, kp_pq_high_eq hj11]
        have hdot : ZornVec3.dot (kpP i) (kpP j) + ZornVec3.dot (-kpP i) (kpP j) = 0 := by
          simp [ZornVec3.dot, Fin.sum_univ_three]
        rw [hdot, _root_.MulZeroClass.mul_zero]
      · rcases kp_pq_mid_zero (i := j) (by omega) (by omega) with ⟨hpj, hqj⟩
        rw [trace_anti_sym_zero (kp_sl3_anti hi6) (kp_sl3_sym (i := j) (by omega) (by omega)),
          hpj, hqj]
        simp [ZornVec3.dot]
    · by_cases hi11 : 11 ≤ i.val
      · rw [kp_sl3_high_zero hi11, ZeroMemClass.coe_zero, Matrix.zero_mul, Matrix.trace_zero,
          _root_.MulZeroClass.mul_zero, _root_.zero_add, kp_pq_high_eq hi11, kp_pq_low_opp hj6]
        have hdot : ZornVec3.dot (kpP i) (-kpP j) + ZornVec3.dot (kpP i) (kpP j) = 0 := by
          simp [ZornVec3.dot, Fin.sum_univ_three]
          ring
        rw [hdot, _root_.MulZeroClass.mul_zero]
      · rcases kp_pq_mid_zero (i := i) (by omega) (by omega) with ⟨hpi, hqi⟩
        have htr : Matrix.trace ((kpSl3 i).1 * (kpSl3 j).1) = 0 := by
          rw [Matrix.trace_mul_comm]
          exact trace_anti_sym_zero (kp_sl3_anti hj6) (kp_sl3_sym (i := i) (by omega) (by omega))
        rw [htr, hpi, hqi]
        simp [ZornVec3.dot]
    · by_cases hi11 : 11 ≤ i.val <;> by_cases hj11 : 11 ≤ j.val
      · rw [← hk0]; exact killing_matrix14_block_1113_1113 hi11 hj11
      · rcases kp_pq_mid_zero (i := j) (by omega) (by omega) with ⟨hpj, hqj⟩
        rw [kp_sl3_high_zero hi11, ZeroMemClass.coe_zero, Matrix.zero_mul, Matrix.trace_zero,
          hpj, hqj]
        simp [ZornVec3.dot]
      · rcases kp_pq_mid_zero (i := i) (by omega) (by omega) with ⟨hpi, hqi⟩
        rw [kp_sl3_high_zero hj11, ZeroMemClass.coe_zero, Matrix.mul_zero, Matrix.trace_zero,
          hpi, hqi]
        simp [ZornVec3.dot]
      · rw [← hk0]
        exact killing_matrix14_block_610_610 (by omega) (by omega) (by omega) (by omega)

theorem killing_matrix14_signature :
    killingMatrix14.det ≠ 0 ∧
      (Finset.univ.filter fun i : Fin 14 => 0 < killingMatrix14 i i).card = 8 ∧
      (Finset.univ.filter fun i : Fin 14 => killingMatrix14 i i < 0).card = 6 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [killingMatrix14, Matrix.det_diagonal]
    simp [Fin.prod_univ_succ]
  · simp only [Finset.card_filter, Fin.sum_univ_succ, Fin.sum_univ_zero, killingMatrix14,
      Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Matrix.cons_val_succ]
    norm_num
  · simp only [Finset.card_filter, Fin.sum_univ_succ, Fin.sum_univ_zero, killingMatrix14,
      Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Matrix.cons_val_succ]
    norm_num

end Flag2RationalSU2Decomposition

section Flag3RootFiveGradingAndWignerEmbeddings

/-- Elementary `3 × 3` matrix `E_{ij}`. -/
def sl3Elem (i j : Fin 3) (hij : i ≠ j) : Sl3 :=
  ⟨Matrix.single i j (1 : ℝ), by
    change Matrix.trace (Matrix.single i j (1 : ℝ)) = 0
    simp [Matrix.trace, Matrix.diag, Matrix.single]
    exact hij.symm⟩

/-- Contact grading element `H_contact = diag(1, 0, -1)` in `Der`. -/
def hContactDer : Der := axialCartanLieEquiv contactCartan

theorem h_contact_der_eq_split_der :
    hContactDer = splitDer ⟨!![1, 0, 0; 0, 0, 0; 0, 0, -1], by
        change Matrix.trace (!![1, 0, 0; 0, 0, 0; 0, 0, -1] : Matrix (Fin 3) (Fin 3) ℝ) = 0
        simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three]⟩ 0 0 := by
  apply Subtype.ext
  apply LinearMap.ext
  intro Z
  apply InfoGeometry.Algebra.Zorn.CanonicalVectorMatrixBridge.canonicalVectorEquiv.injective
  have h1 :
      InfoGeometry.Algebra.Zorn.CanonicalVectorMatrixBridge.canonicalVectorEquiv
        (hContactDer.1 Z) =
      InfoGeometry.Algebra.Zorn.CanonicalVectorMatrixBridge.canonicalVectorEquiv
        (InfoGeometry.Lie.SplitOctonionAxialCartanDerivation.axialCartanEnd contactCartan.1 Z) := rfl
  have h2 :
      InfoGeometry.Algebra.Zorn.CanonicalVectorMatrixBridge.canonicalVectorEquiv
        ((splitDer ⟨!![1, 0, 0; 0, 0, 0; 0, 0, -1], by
          change Matrix.trace (!![1, 0, 0; 0, 0, 0; 0, 0, -1] : Matrix (Fin 3) (Fin 3) ℝ) = 0
          simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three]⟩ 0 0).1 Z) =
      splitDerivation ⟨!![1, 0, 0; 0, 0, 0; 0, 0, -1], by
          change Matrix.trace (!![1, 0, 0; 0, 0, 0; 0, 0, -1] : Matrix (Fin 3) (Fin 3) ℝ) = 0
          simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three]⟩ 0 0
        (InfoGeometry.Algebra.Zorn.CanonicalVectorMatrixBridge.canonicalVectorEquiv Z) := by
    change InfoGeometry.Algebra.Zorn.CanonicalVectorMatrixBridge.canonicalVectorEquiv
        (InfoGeometry.Algebra.Zorn.CanonicalVectorMatrixBridge.canonicalVectorEquiv.symm _) = _
    exact Equiv.apply_symm_apply _ _
  rw [h1, h2]
  ext i
  · simp [InfoGeometry.Lie.SplitOctonionAxialCartanDerivation.axialCartanEnd,
      contactCartan, tracelessWeightEquiv, splitDerivation_apply,
      matrixAction, offDiagonalAction, ZornVec3.dot,
      InfoGeometry.Algebra.Zorn.CanonicalVectorMatrixBridge.canonicalVectorEquiv]
  · fin_cases i <;>
    · simp [InfoGeometry.Lie.SplitOctonionAxialCartanDerivation.axialCartanEnd,
        contactCartan, tracelessWeightEquiv, splitDerivation_apply,
        matrixAction, offDiagonalAction, dotProduct, Fin.sum_univ_three,
        InfoGeometry.Algebra.Zorn.CanonicalVectorMatrixBridge.canonicalVectorEquiv]
  · fin_cases i <;>
    · simp [InfoGeometry.Lie.SplitOctonionAxialCartanDerivation.axialCartanEnd,
        contactCartan, tracelessWeightEquiv, splitDerivation_apply,
        matrixAction, offDiagonalAction, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        InfoGeometry.Algebra.Zorn.CanonicalVectorMatrixBridge.canonicalVectorEquiv]
  · simp [InfoGeometry.Lie.SplitOctonionAxialCartanDerivation.axialCartanEnd,
      contactCartan, tracelessWeightEquiv, splitDerivation_apply,
      matrixAction, offDiagonalAction, ZornVec3.dot,
      InfoGeometry.Algebra.Zorn.CanonicalVectorMatrixBridge.canonicalVectorEquiv]

/-- Ordered basis `(E_{01}, E_{12}, p_0, q_2)` of `gradeSpace 1`. -/
def g1Basis (i : Fin 4) : Der :=
  match i with
  | 0 => splitDer (sl3Elem 0 1 (by decide)) 0 0
  | 1 => splitDer (sl3Elem 1 2 (by decide)) 0 0
  | 2 => splitDer 0 (Pi.single 0 (1 : ℝ)) 0
  | 3 => splitDer 0 0 (Pi.single 2 (1 : ℝ))

/-- Generator `E_{02}` of `gradeSpace 2`. -/
def g2E02 : Der := splitDer (sl3Elem 0 2 (by decide)) 0 0

theorem g1_basis_eq_root_derivation (i : Fin 4) :
    (i = 0 → g1Basis 0 = -rootDerivation 5) ∧
    (i = 1 → g1Basis 1 = -rootDerivation 12) ∧
    (i = 2 → g1Basis 2 = -rootDerivation 10) ∧
    (i = 3 → g1Basis 3 = -rootDerivation 8) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro _ <;> apply canonicalParameterLinearEquiv.symm.injective
  · rw [g1Basis, split_der_eq_canonical_param, LinearEquiv.symm_apply_apply,
      rootDerivation, map_neg, LinearEquiv.symm_apply_apply]
    funext k; fin_cases k <;> simp [splitToParam, sl3Elem, parameterUnit]
  · rw [g1Basis, split_der_eq_canonical_param, LinearEquiv.symm_apply_apply,
      rootDerivation, map_neg, LinearEquiv.symm_apply_apply]
    funext k; fin_cases k <;> simp [splitToParam, sl3Elem, parameterUnit]
  · rw [g1Basis, split_der_eq_canonical_param, LinearEquiv.symm_apply_apply,
      rootDerivation, map_neg, LinearEquiv.symm_apply_apply]
    funext k; fin_cases k <;> simp [splitToParam, parameterUnit]
  · rw [g1Basis, split_der_eq_canonical_param, LinearEquiv.symm_apply_apply,
      rootDerivation, map_neg, LinearEquiv.symm_apply_apply]
    funext k; fin_cases k <;> simp [splitToParam, parameterUnit]

theorem g2_e02_eq_neg_root_derivation11 : g2E02 = -rootDerivation 11 := by
  apply canonicalParameterLinearEquiv.symm.injective
  rw [g2E02, split_der_eq_canonical_param, LinearEquiv.symm_apply_apply,
    rootDerivation, map_neg, LinearEquiv.symm_apply_apply]
  funext k; fin_cases k <;> simp [splitToParam, sl3Elem, parameterUnit]

theorem g1_basis_mem_grade_space_one (i : Fin 4) : g1Basis i ∈ gradeSpace 1 := by
  have h0 : g1Basis 0 ∈ gradeSpace 1 := by
    rw [(g1_basis_eq_root_derivation 0).1 rfl]
    exact Submodule.neg_mem _ (rootDerivation_mem_gradeSpace 5)
  have h1 : g1Basis 1 ∈ gradeSpace 1 := by
    rw [(g1_basis_eq_root_derivation 1).2.1 rfl]
    exact Submodule.neg_mem _ (rootDerivation_mem_gradeSpace 12)
  have h2 : g1Basis 2 ∈ gradeSpace 1 := by
    rw [(g1_basis_eq_root_derivation 2).2.2.1 rfl]
    exact Submodule.neg_mem _ (rootDerivation_mem_gradeSpace 10)
  have h3 : g1Basis 3 ∈ gradeSpace 1 := by
    rw [(g1_basis_eq_root_derivation 3).2.2.2 rfl]
    exact Submodule.neg_mem _ (rootDerivation_mem_gradeSpace 8)
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

theorem g2_e02_mem_grade_space_two : g2E02 ∈ gradeSpace 2 := by
  rw [g2_e02_eq_neg_root_derivation11]
  exact Submodule.neg_mem _ (rootDerivation_mem_gradeSpace 11)

theorem g2_e02_ne_zero : g2E02 ≠ 0 := by
  rw [g2_e02_eq_neg_root_derivation11]
  exact neg_ne_zero.mpr (rootDerivation_ne_zero 11)

theorem g1_basis_linear_independent : LinearIndependent ℝ g1Basis := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h5 := congrArg (fun D : Der => canonicalParameterLinearEquiv.symm D 5) hc
  have h12 := congrArg (fun D : Der => canonicalParameterLinearEquiv.symm D 12) hc
  have h10 := congrArg (fun D : Der => canonicalParameterLinearEquiv.symm D 10) hc
  have h8 := congrArg (fun D : Der => canonicalParameterLinearEquiv.symm D 8) hc
  simp only [Fin.sum_univ_four] at h5 h12 h10 h8
  rw [(g1_basis_eq_root_derivation 0).1 rfl, (g1_basis_eq_root_derivation 1).2.1 rfl,
    (g1_basis_eq_root_derivation 2).2.2.1 rfl,
    (g1_basis_eq_root_derivation 3).2.2.2 rfl] at h5 h12 h10 h8
  simp only [map_add, map_smul, map_neg, map_zero, Pi.add_apply,
    Pi.smul_apply, Pi.neg_apply, Pi.zero_apply, rootDerivation,
    LinearEquiv.symm_apply_apply, parameterUnit] at h5 h12 h10 h8
  norm_num at h5 h12 h10 h8
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;> linarith

theorem g1_basis_span_eq_grade_space_one :
    Submodule.span ℝ (Set.range g1Basis) = gradeSpace 1 := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact g1_basis_mem_grade_space_one i
  · rw [finrank_span_eq_card g1_basis_linear_independent, Fintype.card_fin]
    exact contact_dimensions.2.2.2.1.symm

theorem g2_e02_span_eq_grade_space_two :
    (ℝ ∙ g2E02) = gradeSpace 2 := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [Submodule.span_singleton_le_iff_mem]
    exact g2_e02_mem_grade_space_two
  · rw [finrank_span_singleton g2_e02_ne_zero]
    exact contact_dimensions.2.2.2.2.symm

/-- Symplectic form `Ω = diag([[0,1],[-1,0]], [[0,3],[-3,0]])` on `gradeSpace 1`. -/
def heisenbergOmega : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0,  1, 0,  0;
    -1,  0, 0,  0;
     0,  0, 0,  3;
     0,  0, -3, 0]

theorem heisenberg_omega_skew : heisenbergOmegaᵀ = -heisenbergOmega := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [heisenbergOmega]

theorem heisenberg_omega_det : heisenbergOmega.det = 9 := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, heisenbergOmega, Matrix.det_fin_three, Fin.succAbove]
  norm_num

private lemma g1_bracket_eq_omega_lt {i j : Fin 4} (hij : i < j) :
    ⁅g1Basis i, g1Basis j⁆ = heisenbergOmega i j • g2E02 := by
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
    (try exact absurd hij (by decide))
  · rw [g1Basis, g1Basis, split_der_bracket, g2E02]
    have hom : heisenbergOmega 0 1 = 1 := rfl
    rw [hom, _root_.one_smul]
    apply split_der_congr
    · apply Subtype.ext; ext a b; fin_cases a <;> fin_cases b <;>
        simp [splitBracketMatrix, mixedMatrix, sl3Elem, Matrix.single, Matrix.mul_apply,
          Fin.sum_univ_three]
    · ext a; simp [Matrix.mulVec]
    · ext a; simp [Matrix.mulVec]
  · have hom : heisenbergOmega 0 2 = 0 := rfl
    rw [g1Basis, g1Basis, split_der_bracket, hom, _root_.zero_smul, ← split_der_zero]
    apply split_der_congr
    · apply Subtype.ext; ext a b; fin_cases a <;> fin_cases b <;>
        simp [splitBracketMatrix, mixedMatrix, sl3Elem, Matrix.single, ZornVec3.dot,
          Fin.sum_univ_three]
    · ext a; fin_cases a <;>
        simp [sl3Elem, Matrix.single, Matrix.mulVec, dotProduct, ZornVec3.cross,
          Fin.sum_univ_three]
    · ext a; simp [Matrix.mulVec, ZornVec3.cross]
  · have hom : heisenbergOmega 0 3 = 0 := rfl
    rw [g1Basis, g1Basis, split_der_bracket, hom, _root_.zero_smul, ← split_der_zero]
    apply split_der_congr
    · apply Subtype.ext; ext a b; fin_cases a <;> fin_cases b <;>
        simp [splitBracketMatrix, mixedMatrix, sl3Elem, Matrix.single, ZornVec3.dot,
          Fin.sum_univ_three]
    · ext a; simp [Matrix.mulVec, ZornVec3.cross]
    · ext a; fin_cases a <;>
        simp [sl3Elem, Matrix.single, Matrix.single_apply, Matrix.transpose_apply,
          Function.swap, Pi.neg_apply, Matrix.neg_apply, Matrix.mulVec, Matrix.vecMul,
          dotProduct, ZornVec3.cross, Fin.sum_univ_three, Fin.reduceEq]
  · have hom : heisenbergOmega 1 2 = 0 := rfl
    rw [g1Basis, g1Basis, split_der_bracket, hom, _root_.zero_smul, ← split_der_zero]
    apply split_der_congr
    · apply Subtype.ext; ext a b; fin_cases a <;> fin_cases b <;>
        simp [splitBracketMatrix, mixedMatrix, sl3Elem, Matrix.single, ZornVec3.dot,
          Fin.sum_univ_three]
    · ext a; fin_cases a <;>
        simp [sl3Elem, Matrix.single, Matrix.mulVec, dotProduct, ZornVec3.cross,
          Fin.sum_univ_three]
    · ext a; simp [Matrix.mulVec, ZornVec3.cross]
  · have hom : heisenbergOmega 1 3 = 0 := rfl
    rw [g1Basis, g1Basis, split_der_bracket, hom, _root_.zero_smul, ← split_der_zero]
    apply split_der_congr
    · apply Subtype.ext; ext a b; fin_cases a <;> fin_cases b <;>
        simp [splitBracketMatrix, mixedMatrix, sl3Elem, Matrix.single, ZornVec3.dot,
          Fin.sum_univ_three]
    · ext a; simp [Matrix.mulVec, ZornVec3.cross]
    · ext a; fin_cases a <;>
        simp [sl3Elem, Matrix.single, Matrix.single_apply, Matrix.transpose_apply,
          Function.swap, Pi.neg_apply, Matrix.neg_apply, Matrix.mulVec, Matrix.vecMul,
          dotProduct, ZornVec3.cross, Fin.sum_univ_three, Fin.reduceEq]
  · rw [g1Basis, g1Basis, split_der_bracket, g2E02, split_der_smul]
    have hom : heisenbergOmega 2 3 = 3 := rfl
    rw [hom]
    apply split_der_congr
    · apply Subtype.ext; ext a b; fin_cases a <;> fin_cases b <;>
        simp [splitBracketMatrix, mixedMatrix, sl3Elem, Matrix.single, ZornVec3.dot,
          Fin.sum_univ_three] <;> try norm_num
    · ext a; fin_cases a <;> simp [ZornVec3.cross]
    · ext a; fin_cases a <;> simp [ZornVec3.cross]

theorem g1_bracket_eq_omega (i j : Fin 4) :
    ⁅g1Basis i, g1Basis j⁆ = heisenbergOmega i j • g2E02 := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact g1_bracket_eq_omega_lt hij
  · rw [lie_self]
    have hd : heisenbergOmega i i = 0 := by
      rcases fin4_cases i with rfl | rfl | rfl | rfl <;> rfl
    rw [hd, _root_.zero_smul]
  · rw [← lie_skew (g1Basis i) (g1Basis j), g1_bracket_eq_omega_lt hji]
    have hsk : heisenbergOmega i j = -heisenbergOmega j i := by
      have h := congrFun (congrFun heisenberg_omega_skew j) i
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
      exact h
    rw [hsk, neg_smul]

/-- Flag 3a: `[g_{+1}, g_{+1}] = g_{+2}` (non-abelian 5D Heisenberg algebra). -/
theorem grade1_bracket_eq_grade2 :
    Submodule.span ℝ {D : Der | ∃ X ∈ gradeSpace 1, ∃ Y ∈ gradeSpace 1, D = ⁅X, Y⁆} =
      gradeSpace 2 := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨X, hX, Y, hY, rfl⟩
    have hb := bracket_mem_gradeSpace hX hY
    norm_num only at hb
    exact hb
  · rw [← g2_e02_span_eq_grade_space_two, Submodule.span_singleton_le_iff_mem]
    refine Submodule.subset_span ⟨g1Basis 0, g1_basis_mem_grade_space_one 0,
      g1Basis 1, g1_basis_mem_grade_space_one 1, ?_⟩
    rw [g1_bracket_eq_omega 0 1]
    simp [heisenbergOmega]

theorem grade1_nonabelian_witness :
    ⁅g1Basis 0, g1Basis 1⁆ = g2E02 ∧ ⁅g1Basis 0, g1Basis 1⁆ ≠ 0 := by
  have h : ⁅g1Basis 0, g1Basis 1⁆ = g2E02 := by
    rw [g1_bracket_eq_omega 0 1]
    simp [heisenbergOmega]
  exact ⟨h, h ▸ g2_e02_ne_zero⟩

/-- `so(3)` submodule of `Matrix (Fin 3) (Fin 3) ℝ`. -/
def so3Subalgebra : Submodule ℝ (Matrix (Fin 3) (Fin 3) ℝ) where
  carrier := {M | Mᵀ = -M}
  zero_mem' := by simp
  add_mem' {A B} hA hB := by
    change (A + B)ᵀ = -(A + B)
    rw [Matrix.transpose_add, hA, hB, neg_add]
  smul_mem' r {A} hA := by
    change (r • A)ᵀ = -(r • A)
    rw [Matrix.transpose_smul, hA, smul_neg]

/-- Lie algebra carrier for `so(3)` inside `Matrix (Fin 3) (Fin 3) ℝ`. -/
abbrev So3Lie := ↥so3Subalgebra

private lemma so3_bracket_mem {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A ∈ so3Subalgebra) (hB : B ∈ so3Subalgebra) :
    A * B - B * A ∈ so3Subalgebra := by
  change (A * B - B * A)ᵀ = -(A * B - B * A)
  rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, hA, hB]
  simp [_root_.neg_mul, _root_.mul_neg, _root_.sub_eq_add_neg, _root_.add_comm]

instance : Bracket So3Lie So3Lie where
  bracket A B := ⟨A.1 * B.1 - B.1 * A.1, so3_bracket_mem A.2 B.2⟩

instance : LieRing So3Lie where
  add_lie A B C := by
    apply Subtype.ext
    change (A.1 + B.1) * C.1 - C.1 * (A.1 + B.1) =
      (A.1 * C.1 - C.1 * A.1) + (B.1 * C.1 - C.1 * B.1)
    noncomm_ring
  lie_add A B C := by
    apply Subtype.ext
    change A.1 * (B.1 + C.1) - (B.1 + C.1) * A.1 =
      (A.1 * B.1 - B.1 * A.1) + (A.1 * C.1 - C.1 * A.1)
    noncomm_ring
  lie_self A := by
    apply Subtype.ext
    change A.1 * A.1 - A.1 * A.1 = 0
    exact sub_self _
  leibniz_lie A B C := by
    apply Subtype.ext
    change A.1 * (B.1 * C.1 - C.1 * B.1) - (B.1 * C.1 - C.1 * B.1) * A.1 =
      ((A.1 * B.1 - B.1 * A.1) * C.1 - C.1 * (A.1 * B.1 - B.1 * A.1)) +
        (B.1 * (A.1 * C.1 - C.1 * A.1) - (A.1 * C.1 - C.1 * A.1) * B.1)
    noncomm_ring

instance : LieAlgebra ℝ So3Lie where
  lie_smul r A B := by
    apply Subtype.ext
    change A.1 * (r • B.1) - (r • B.1) * A.1 = r • (A.1 * B.1 - B.1 * A.1)
    simp [Matrix.mul_smul, Matrix.smul_mul, smul_sub]

theorem so3_gens_mem_so3_subalgebra :
    so3Gen1 ∈ so3Subalgebra ∧ so3Gen2 ∈ so3Subalgebra ∧ so3Gen3 ∈ so3Subalgebra := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [so3Subalgebra, so3Gen1, so3Gen2, so3Gen3]

/-- Injective Lie homomorphism `so(3) →ₗ⁅ℝ⁆ Der` via `sl(3, ℝ)`. -/
def so3ToDer : So3Lie →ₗ⁅ℝ⁆ Der where
  toFun M := splitDer ⟨M.1, by
    change Matrix.trace M.1 = 0
    have htr : Matrix.trace M.1 = -Matrix.trace M.1 := by
      calc
        Matrix.trace M.1 = Matrix.trace M.1ᵀ := (Matrix.trace_transpose _).symm
        _ = Matrix.trace (-M.1) := by rw [M.2]
        _ = -Matrix.trace M.1 := Matrix.trace_neg _
    linarith⟩ 0 0
  map_add' M N := by
    rw [split_der_add]
    apply split_der_congr
    · apply Subtype.ext; rfl
    · ext x; simp
    · ext x; simp
  map_smul' r M := by
    rw [split_der_smul]
    apply split_der_congr
    · apply Subtype.ext; rfl
    · ext x; simp
    · ext x; simp
  map_lie' {M N} := by
    rw [split_der_bracket]
    apply split_der_congr
    · apply Subtype.ext
      change M.1 * N.1 - N.1 * M.1 = (splitBracketMatrix _ _ 0 0 0 0).1
      simp [splitBracketMatrix, mixedMatrix]
    · ext x; simp [Matrix.mulVec]
    · ext x; simp [Matrix.mulVec]

theorem so3_to_der_injective : Function.Injective so3ToDer := by
  intro M N h
  dsimp only [so3ToDer] at h
  rcases split_der_inj h with ⟨hM, _, _⟩
  apply Subtype.ext
  exact congrArg (fun X : Sl3 => X.1) hM

/-- Injective Lie homomorphism `so(3) →ₗ⁅ℝ⁆ Der` onto `su(2)_A ≤ cartanK`. -/
def so3ToSu2A : So3Lie →ₗ⁅ℝ⁆ Der where
  toFun M := M.1 2 1 • su2AGen 0 + M.1 0 2 • su2AGen 1 + M.1 1 0 • su2AGen 2
  map_add' M N := by simp [_root_.add_smul]; abel
  map_smul' r M := by simp [_root_.smul_add, smul_smul]
  map_lie' {M N} := by
    have hskew (A : So3Lie) (a b : Fin 3) : A.1 a b = -A.1 b a :=
      congrFun (congrFun A.2 b) a
    have h00 := hskew M 0 0
    have h11 := hskew M 1 1
    have h22 := hskew M 2 2
    have hN00 := hskew N 0 0
    have hN11 := hskew N 1 1
    have hN22 := hskew N 2 2
    have hM00 : M.1 0 0 = 0 := by linarith
    have hM11 : M.1 1 1 = 0 := by linarith
    have hM22 : M.1 2 2 = 0 := by linarith
    have hN00' : N.1 0 0 = 0 := by linarith
    have hN11' : N.1 1 1 = 0 := by linarith
    have hN22' : N.1 2 2 = 0 := by linarith
    have hM01 : M.1 0 1 = -M.1 1 0 := hskew M 0 1
    have hM12 : M.1 1 2 = -M.1 2 1 := hskew M 1 2
    have hM20 : M.1 2 0 = -M.1 0 2 := hskew M 2 0
    have hN01 : N.1 0 1 = -N.1 1 0 := hskew N 0 1
    have hN12 : N.1 1 2 = -N.1 2 1 := hskew N 1 2
    have hN20 : N.1 2 0 = -N.1 0 2 := hskew N 2 0
    change (M.1 * N.1 - N.1 * M.1) 2 1 • su2AGen 0 +
        (M.1 * N.1 - N.1 * M.1) 0 2 • su2AGen 1 +
        (M.1 * N.1 - N.1 * M.1) 1 0 • su2AGen 2 = _
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three]
    simp only [hM00, hM11, hM22, hN00', hN11', hN22', hM01, hM12, hM20, hN01, hN12, hN20]
    simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, _root_.smul_zero,
      _root_.add_zero, _root_.zero_add, su2a_bracket_01, su2a_bracket_12, su2a_bracket_20,
      ← lie_skew (su2AGen 1) (su2AGen 0), ← lie_skew (su2AGen 2) (su2AGen 1),
      ← lie_skew (su2AGen 0) (su2AGen 2)]
    module

theorem so3_to_su2a_injective : Function.Injective so3ToSu2A := by
  intro M N h
  have hli : LinearIndependent ℝ su2AK :=
    su2ak_su2bk_linear_independent.comp Sum.inl Sum.inl_injective
  have hdiff : (M.1 2 1 - N.1 2 1) • su2AK 0 + (M.1 0 2 - N.1 0 2) • su2AK 1 +
      (M.1 1 0 - N.1 1 0) • su2AK 2 = 0 := by
    have hs := sub_eq_zero.mpr h
    change M.1 2 1 • su2AGen 0 + M.1 0 2 • su2AGen 1 + M.1 1 0 • su2AGen 2 -
        (N.1 2 1 • su2AGen 0 + N.1 0 2 • su2AGen 1 + N.1 1 0 • su2AGen 2) = 0 at hs
    have hs' : (M.1 2 1 - N.1 2 1) • su2AGen 0 + (M.1 0 2 - N.1 0 2) • su2AGen 1 +
        (M.1 1 0 - N.1 1 0) • su2AGen 2 = 0 := by
      rw [← hs]
      module
    exact Subtype.ext hs'
  have hsum :
      ∑ i : Fin 3, ![M.1 2 1 - N.1 2 1, M.1 0 2 - N.1 0 2, M.1 1 0 - N.1 1 0] i • su2AK i = 0 := by
    simpa [Fin.sum_univ_three] using hdiff
  have hc := Fintype.linearIndependent_iff.mp hli _ hsum
  have h21 : M.1 2 1 = N.1 2 1 := sub_eq_zero.mp (hc 0)
  have h02 : M.1 0 2 = N.1 0 2 := sub_eq_zero.mp (hc 1)
  have h10 : M.1 1 0 = N.1 1 0 := sub_eq_zero.mp (hc 2)
  apply Subtype.ext
  ext i j
  have hskew (A : So3Lie) (a b : Fin 3) : A.1 a b = -A.1 b a :=
    congrFun (congrFun A.2 b) a
  rcases fin3_cases i with rfl | rfl | rfl <;>
    rcases fin3_cases j with rfl | rfl | rfl
  · linarith [hskew M 0 0, hskew N 0 0]
  · linarith [hskew M 0 1, hskew N 0 1]
  · exact h02
  · exact h10
  · linarith [hskew M 1 1, hskew N 1 1]
  · linarith [hskew M 1 2, hskew N 1 2]
  · linarith [hskew M 2 0, hskew N 2 0]
  · exact h21
  · linarith [hskew M 2 2, hskew N 2 2]

/-- Metric `diag(-1, 1, 1)` for `so(2,1)`. -/
def eta21Mat : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![-1, 1, 1]

/-- `so(2,1)` submodule of `Matrix (Fin 3) (Fin 3) ℝ`. -/
def so21Subalgebra : Submodule ℝ (Matrix (Fin 3) (Fin 3) ℝ) where
  carrier := {M | Mᵀ * eta21Mat + eta21Mat * M = 0}
  zero_mem' := by simp
  add_mem' {A B} hA hB := by
    change (A + B)ᵀ * eta21Mat + eta21Mat * (A + B) = 0
    rw [Matrix.transpose_add, _root_.add_mul, _root_.mul_add,
      show Aᵀ * eta21Mat + Bᵀ * eta21Mat + (eta21Mat * A + eta21Mat * B) =
        (Aᵀ * eta21Mat + eta21Mat * A) + (Bᵀ * eta21Mat + eta21Mat * B) by abel,
      hA, hB, _root_.add_zero]
  smul_mem' r {A} hA := by
    change (r • A)ᵀ * eta21Mat + eta21Mat * (r • A) = 0
    rw [Matrix.transpose_smul, smul_mul_assoc, mul_smul_comm, ← _root_.smul_add, hA, _root_.smul_zero]

/-- `so(2,1)` Lie algebra carrier `↥so21Subalgebra`. -/
abbrev So21Lie := ↥so21Subalgebra

private lemma so21_bracket_mem {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A ∈ so21Subalgebra) (hB : B ∈ so21Subalgebra) :
    A * B - B * A ∈ so21Subalgebra := by
  change (A * B - B * A)ᵀ * eta21Mat + eta21Mat * (A * B - B * A) = 0
  have hA' : Aᵀ * eta21Mat = -eta21Mat * A := by
    have := eq_neg_of_add_eq_zero_left hA
    simpa [_root_.neg_mul] using this
  have hB' : Bᵀ * eta21Mat = -eta21Mat * B := by
    have := eq_neg_of_add_eq_zero_left hB
    simpa [_root_.neg_mul] using this
  rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, _root_.sub_mul, _root_.mul_sub]
  calc
    Bᵀ * Aᵀ * eta21Mat - Aᵀ * Bᵀ * eta21Mat + (eta21Mat * (A * B) - eta21Mat * (B * A)) =
        Bᵀ * (Aᵀ * eta21Mat) - Aᵀ * (Bᵀ * eta21Mat) +
          (eta21Mat * A * B - eta21Mat * B * A) := by
      simp only [Matrix.mul_assoc]
    _ = Bᵀ * (-eta21Mat * A) - Aᵀ * (-eta21Mat * B) +
          (eta21Mat * A * B - eta21Mat * B * A) := by
      rw [hA', hB']
    _ = -(Bᵀ * eta21Mat) * A + (Aᵀ * eta21Mat) * B +
          (eta21Mat * A * B - eta21Mat * B * A) := by
      simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, sub_neg_eq_add]
    _ = 0 := by
      rw [hA', hB']
      simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
      abel

instance : Bracket So21Lie So21Lie where
  bracket A B := ⟨A.1 * B.1 - B.1 * A.1, so21_bracket_mem A.2 B.2⟩

instance : LieRing So21Lie where
  add_lie A B C := by
    apply Subtype.ext
    change (A.1 + B.1) * C.1 - C.1 * (A.1 + B.1) =
      (A.1 * C.1 - C.1 * A.1) + (B.1 * C.1 - C.1 * B.1)
    noncomm_ring
  lie_add A B C := by
    apply Subtype.ext
    change A.1 * (B.1 + C.1) - (B.1 + C.1) * A.1 =
      (A.1 * B.1 - B.1 * A.1) + (A.1 * C.1 - C.1 * A.1)
    noncomm_ring
  lie_self A := by
    apply Subtype.ext
    change A.1 * A.1 - A.1 * A.1 = 0
    exact sub_self _
  leibniz_lie A B C := by
    apply Subtype.ext
    change A.1 * (B.1 * C.1 - C.1 * B.1) - (B.1 * C.1 - C.1 * B.1) * A.1 =
      ((A.1 * B.1 - B.1 * A.1) * C.1 - C.1 * (A.1 * B.1 - B.1 * A.1)) +
        (B.1 * (A.1 * C.1 - C.1 * A.1) - (A.1 * C.1 - C.1 * A.1) * B.1)
    noncomm_ring

instance : LieAlgebra ℝ So21Lie where
  lie_smul r A B := by
    apply Subtype.ext
    change A.1 * (r • B.1) - (r • B.1) * A.1 = r • (A.1 * B.1 - B.1 * A.1)
    simp [Matrix.mul_smul, Matrix.smul_mul, smul_sub]

theorem so21_gens_mem_so21_subalgebra :
    so21Gen0 ∈ so21Subalgebra ∧ so21Gen1 ∈ so21Subalgebra ∧ so21Gen2 ∈ so21Subalgebra := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [so21Subalgebra, eta21Mat, so21Gen0, so21Gen1, so21Gen2, Matrix.mul_apply,
      Fin.sum_univ_three]

/-- `sl(2,ℝ)` basis inside `gradeSpace 0`: `H_sl2 = diag(-1,2,-1), E_sl2 = p_1, F_sl2 = q_1`. -/
def sl2Grade0H : Der :=
  splitDer ⟨!![-1, 0, 0; 0, 2, 0; 0, 0, -1], by
    change Matrix.trace (!![-1, 0, 0; 0, 2, 0; 0, 0, -1] : Matrix (Fin 3) (Fin 3) ℝ) = 0
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three]; norm_num⟩ 0 0

def sl2Grade0E : Der := splitDer 0 ![0, 1, 0] 0

def sl2Grade0F : Der := splitDer 0 0 ![0, 1, 0]

theorem sl2_grade0_mem_grade_space_zero :
    sl2Grade0H ∈ gradeSpace 0 ∧ sl2Grade0E ∈ gradeSpace 0 ∧ sl2Grade0F ∈ gradeSpace 0 := by
  have hH : sl2Grade0H = -(2 : ℝ) • rootDerivation 6 + rootDerivation 13 := by
    apply canonicalParameterLinearEquiv.symm.injective
    rw [sl2Grade0H, split_der_eq_canonical_param, LinearEquiv.symm_apply_apply,
      map_add, map_smul, rootDerivation, rootDerivation, LinearEquiv.symm_apply_apply]
    funext k; fin_cases k <;> simp [splitToParam, parameterUnit] <;> norm_num
  have hE : sl2Grade0E = rootDerivation 9 := by
    apply canonicalParameterLinearEquiv.symm.injective
    rw [sl2Grade0E, split_der_eq_canonical_param, LinearEquiv.symm_apply_apply,
      rootDerivation, LinearEquiv.symm_apply_apply]
    funext k; fin_cases k <;> simp [splitToParam, parameterUnit]
  have hF : sl2Grade0F = -rootDerivation 3 := by
    apply canonicalParameterLinearEquiv.symm.injective
    rw [sl2Grade0F, split_der_eq_canonical_param, LinearEquiv.symm_apply_apply,
      map_neg, rootDerivation, LinearEquiv.symm_apply_apply]
    funext k; fin_cases k <;> simp [splitToParam, parameterUnit]
  refine ⟨?_, ?_, ?_⟩
  · rw [hH]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (rootDerivation_mem_gradeSpace 6))
      (rootDerivation_mem_gradeSpace 13)
  · rw [hE]; exact rootDerivation_mem_gradeSpace 9
  · rw [hF]; exact Submodule.neg_mem _ (rootDerivation_mem_gradeSpace 3)

theorem sl2_grade0_relations :
    ⁅sl2Grade0H, sl2Grade0E⁆ = (2 : ℝ) • sl2Grade0E ∧
    ⁅sl2Grade0H, sl2Grade0F⁆ = -(2 : ℝ) • sl2Grade0F ∧
    ⁅sl2Grade0E, sl2Grade0F⁆ = sl2Grade0H := by
  refine ⟨?_, ?_, ?_⟩
  · rw [sl2Grade0H, sl2Grade0E, split_der_bracket, split_der_smul]
    apply split_der_congr
    · apply Subtype.ext; ext a b; fin_cases a <;> fin_cases b <;>
        simp [splitBracketMatrix, mixedMatrix, ZornVec3.dot, Fin.sum_univ_three]
    · ext a; fin_cases a <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> try norm_num
    · ext a; simp [Matrix.mulVec, ZornVec3.cross]
  · rw [sl2Grade0H, sl2Grade0F, split_der_bracket, split_der_smul]
    apply split_der_congr
    · apply Subtype.ext; ext a b; fin_cases a <;> fin_cases b <;>
        simp [splitBracketMatrix, mixedMatrix, ZornVec3.dot, Fin.sum_univ_three]
    · ext a; simp [Matrix.mulVec, ZornVec3.cross]
    · ext a; fin_cases a <;>
        simp [Matrix.mulVec, Matrix.vecMul, dotProduct, Fin.sum_univ_three] <;> try norm_num
  · rw [sl2Grade0E, sl2Grade0F, split_der_bracket]
    apply split_der_congr
    · apply Subtype.ext; ext a b; fin_cases a <;> fin_cases b <;>
        simp [splitBracketMatrix, mixedMatrix, ZornVec3.dot, Fin.sum_univ_three] <;> try norm_num
    · ext a; fin_cases a <;> simp [ZornVec3.cross]
    · ext a; fin_cases a <;> simp [ZornVec3.cross]

/-- `so(2,1)` triple inside `gradeSpace 0`. -/
def grade0So21K : Der := (1 / 2 : ℝ) • (sl2Grade0E - sl2Grade0F)
def grade0So21B1 : Der := (1 / 2 : ℝ) • (sl2Grade0E + sl2Grade0F)
def grade0So21B2 : Der := (1 / 2 : ℝ) • sl2Grade0H

theorem grade0_so21_relations :
    ⁅grade0So21K, grade0So21B1⁆ = grade0So21B2 ∧
    ⁅grade0So21B1, grade0So21B2⁆ = -grade0So21K ∧
    ⁅grade0So21B2, grade0So21K⁆ = grade0So21B1 := by
  rcases sl2_grade0_relations with ⟨hHE, hHF, hEF⟩
  refine ⟨?_, ?_, ?_⟩
  · unfold grade0So21K grade0So21B1 grade0So21B2
    rw [smul_lie, lie_smul, sub_lie, lie_add, lie_add, lie_self, lie_self,
      ← lie_skew sl2Grade0F sl2Grade0E, hEF]
    module
  · unfold grade0So21K grade0So21B1 grade0So21B2
    rw [smul_lie, lie_smul, add_lie, ← lie_skew sl2Grade0E sl2Grade0H,
      ← lie_skew sl2Grade0F sl2Grade0H, hHE, hHF]
    module
  · unfold grade0So21K grade0So21B1 grade0So21B2
    rw [smul_lie, lie_smul, lie_sub, hHE, hHF]
    module

private lemma so21_matrix_coords (A : So21Lie) :
    A.1 0 0 = 0 ∧ A.1 1 1 = 0 ∧ A.1 2 2 = 0 ∧
    A.1 1 0 = A.1 0 1 ∧ A.1 2 0 = A.1 0 2 ∧ A.1 1 2 = -A.1 2 1 := by
  have h00 := congrFun (congrFun A.2 0) 0
  have h11 := congrFun (congrFun A.2 1) 1
  have h22 := congrFun (congrFun A.2 2) 2
  have h01 := congrFun (congrFun A.2 0) 1
  have h02 := congrFun (congrFun A.2 0) 2
  have h12 := congrFun (congrFun A.2 1) 2
  simp [eta21Mat, Matrix.mul_apply, Fin.sum_univ_three] at h00 h11 h22 h01 h02 h12
  have c00 : A.1 0 0 = 0 := by linarith
  have c11 : A.1 1 1 = 0 := by linarith
  have c22 : A.1 2 2 = 0 := by linarith
  have c10 : A.1 1 0 = A.1 0 1 := by linarith
  have c20 : A.1 2 0 = A.1 0 2 := by linarith
  have c12 : A.1 1 2 = -A.1 2 1 := by linarith
  exact ⟨c00, c11, c22, c10, c20, c12⟩

/-- Injective Lie homomorphism `so(2,1) →ₗ⁅ℝ⁆ Der` landing in `gradeSpace 0`. -/
def so21Grade0Hom : So21Lie →ₗ⁅ℝ⁆ Der where
  toFun M := M.1 2 1 • grade0So21K + M.1 0 1 • grade0So21B1 + M.1 0 2 • grade0So21B2
  map_add' M N := by simp [_root_.add_smul]; abel
  map_smul' r M := by simp [_root_.smul_add, smul_smul]
  map_lie' {M N} := by
    rcases so21_matrix_coords M with ⟨hM00, hM11, hM22, hM10, hM20, hM12⟩
    rcases so21_matrix_coords N with ⟨hN00, hN11, hN22, hN10, hN20, hN12⟩
    rcases grade0_so21_relations with ⟨hKB1, hB1B2, hB2K⟩
    change (M.1 * N.1 - N.1 * M.1) 2 1 • grade0So21K +
        (M.1 * N.1 - N.1 * M.1) 0 1 • grade0So21B1 +
        (M.1 * N.1 - N.1 * M.1) 0 2 • grade0So21B2 = _
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three]
    simp only [hM00, hM11, hM22, hM10, hM20, hM12, hN00, hN11, hN22, hN10, hN20, hN12]
    simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, _root_.smul_zero,
      _root_.add_zero, _root_.zero_add, hKB1, hB1B2, hB2K,
      ← lie_skew grade0So21B1 grade0So21K, ← lie_skew grade0So21B2 grade0So21B1,
      ← lie_skew grade0So21K grade0So21B2]
    module

theorem so21_grade0_hom_range_le :
    ∀ M : So21Lie, so21Grade0Hom M ∈ gradeSpace 0 := by
  intro M
  rcases sl2_grade0_mem_grade_space_zero with ⟨hH, hE, hF⟩
  have hK : grade0So21K ∈ gradeSpace 0 :=
    Submodule.smul_mem _ _ (Submodule.sub_mem _ hE hF)
  have hB1 : grade0So21B1 ∈ gradeSpace 0 :=
    Submodule.smul_mem _ _ (Submodule.add_mem _ hE hF)
  have hB2 : grade0So21B2 ∈ gradeSpace 0 :=
    Submodule.smul_mem _ _ hH
  exact Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ hK) (Submodule.smul_mem _ _ hB1))
    (Submodule.smul_mem _ _ hB2)

theorem so21_grade0_hom_injective : Function.Injective so21Grade0Hom := by
  intro M N h
  have hM := congrArg (fun D : Der => canonicalParameterLinearEquiv.symm D) (sub_eq_zero.mpr h)
  have h9 := congrFun hM 9
  have h3 := congrFun hM 3
  have h6 := congrFun hM 6
  simp only [so21Grade0Hom, grade0So21K, grade0So21B1, grade0So21B2, sl2Grade0H, sl2Grade0E,
    sl2Grade0F, split_der_eq_canonical_param, LinearEquiv.symm_apply_apply, map_sub,
    map_add, map_smul, map_zero, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
    splitToParam] at h9 h3 h6
  norm_num at h9 h3 h6
  have h21 : M.1 2 1 = N.1 2 1 := by linarith
  have h01 : M.1 0 1 = N.1 0 1 := by linarith
  have h02 : M.1 0 2 = N.1 0 2 := by linarith
  rcases so21_matrix_coords M with ⟨hM00, hM11, hM22, hM10, hM20, hM12⟩
  rcases so21_matrix_coords N with ⟨hN00, hN11, hN22, hN10, hN20, hN12⟩
  apply Subtype.ext
  ext i j
  rcases fin3_cases i with rfl | rfl | rfl <;>
    rcases fin3_cases j with rfl | rfl | rfl <;> linarith

/-- Cross-grade `sl(2,ℝ)` triple `(H_contact, E_{01}+E_{12}, 2(E_{10}+E_{21}))`. -/
def crossSl2Fp : Der := splitDer (sl3Elem 0 1 (by decide) + sl3Elem 1 2 (by decide)) 0 0

def crossSl2Fm : Der := splitDer ((2 : ℝ) • (sl3Elem 1 0 (by decide) + sl3Elem 2 1 (by decide))) 0 0

theorem cross_sl2_mem_grades :
    hContactDer ∈ gradeSpace 0 ∧ crossSl2Fp ∈ gradeSpace 1 ∧ crossSl2Fm ∈ gradeSpace (-1) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hContactDer, gradeSpace, Module.End.mem_eigenspace_iff]
    simp only [Int.cast_zero, _root_.zero_smul]
    change ⁅(axialCartanLieEquiv contactCartan : Der), (axialCartanLieEquiv contactCartan : Der)⁆ = 0
    exact lie_self _
  · have hfp : crossSl2Fp = g1Basis 0 + g1Basis 1 := by
      rw [g1Basis, g1Basis, split_der_add]
      apply split_der_congr <;> simp [crossSl2Fp]
    rw [hfp]
    exact Submodule.add_mem _ (g1_basis_mem_grade_space_one 0) (g1_basis_mem_grade_space_one 1)
  · have hm : crossSl2Fm = (-2 : ℝ) • (rootDerivation 1 + rootDerivation 7) := by
      apply canonicalParameterLinearEquiv.symm.injective
      rw [crossSl2Fm, split_der_eq_canonical_param, LinearEquiv.symm_apply_apply,
        map_smul, map_add, rootDerivation, rootDerivation, LinearEquiv.symm_apply_apply]
      funext k; fin_cases k <;> simp [splitToParam, sl3Elem, parameterUnit] <;> try norm_num
    rw [hm]
    have h1 : rootDerivation 1 ∈ gradeSpace (-1) := by
      simpa only [show rootGrade 1 = -1 from rfl] using rootDerivation_mem_gradeSpace 1
    have h7 : rootDerivation 7 ∈ gradeSpace (-1) := by
      simpa only [show rootGrade 7 = -1 from rfl] using rootDerivation_mem_gradeSpace 7
    exact Submodule.smul_mem _ (-2 : ℝ) (Submodule.add_mem _ h1 h7)

theorem cross_sl2_relations :
    ⁅hContactDer, crossSl2Fp⁆ = crossSl2Fp ∧
    ⁅hContactDer, crossSl2Fm⁆ = -crossSl2Fm ∧
    ⁅crossSl2Fp, crossSl2Fm⁆ = (2 : ℝ) • hContactDer := by
  refine ⟨?_, ?_, ?_⟩
  · rw [h_contact_der_eq_split_der, crossSl2Fp, split_der_bracket]
    apply split_der_congr
    · apply Subtype.ext; ext a b; fin_cases a <;> fin_cases b <;>
        simp [splitBracketMatrix, mixedMatrix, sl3Elem, Matrix.single, Matrix.mul_apply,
          Fin.sum_univ_three] <;> try norm_num
    · ext a; simp [Matrix.mulVec]
    · ext a; simp [Matrix.mulVec]
  · rw [h_contact_der_eq_split_der, crossSl2Fm, split_der_bracket, split_der_neg]
    apply split_der_congr
    · apply Subtype.ext; ext a b; fin_cases a <;> fin_cases b <;>
        simp [splitBracketMatrix, mixedMatrix, sl3Elem, Matrix.single, Matrix.mul_apply,
          Fin.sum_univ_three] <;> try norm_num
    · ext a; simp [Matrix.mulVec]
    · ext a; simp [Matrix.mulVec]
  · rw [crossSl2Fp, crossSl2Fm, h_contact_der_eq_split_der, split_der_bracket, split_der_smul]
    apply split_der_congr
    · apply Subtype.ext; ext a b; fin_cases a <;> fin_cases b <;>
        simp [splitBracketMatrix, mixedMatrix, sl3Elem, Matrix.single, Matrix.mul_apply,
          Fin.sum_univ_three] <;> try norm_num
    · ext a; simp [Matrix.mulVec]
    · ext a; simp [Matrix.mulVec]

/-- Cross-grade `so(2,1)` generators in `Der`. -/
def crossSo21K : Der := (1 / 2 : ℝ) • (crossSl2Fp - crossSl2Fm)
def crossSo21B1 : Der := (1 / 2 : ℝ) • (crossSl2Fp + crossSl2Fm)
def crossSo21B2 : Der := hContactDer

theorem cross_so21_relations :
    ⁅crossSo21K, crossSo21B1⁆ = crossSo21B2 ∧
    ⁅crossSo21B1, crossSo21B2⁆ = -crossSo21K ∧
    ⁅crossSo21B2, crossSo21K⁆ = crossSo21B1 := by
  rcases cross_sl2_relations with ⟨hHFp, hHFm, hFF⟩
  refine ⟨?_, ?_, ?_⟩
  · unfold crossSo21K crossSo21B1 crossSo21B2
    rw [smul_lie, lie_smul, sub_lie, lie_add, lie_add, lie_self, lie_self,
      ← lie_skew crossSl2Fm crossSl2Fp, hFF]
    module
  · unfold crossSo21K crossSo21B1 crossSo21B2
    rw [smul_lie, add_lie, ← lie_skew crossSl2Fp hContactDer,
      ← lie_skew crossSl2Fm hContactDer, hHFp, hHFm]
    module
  · unfold crossSo21K crossSo21B1 crossSo21B2
    rw [lie_smul, lie_sub, hHFp, hHFm]
    module

/-- Injective cross-grade Lie homomorphism `so(2,1) →ₗ⁅ℝ⁆ Der`. -/
def so21CrossGradeHom : So21Lie →ₗ⁅ℝ⁆ Der where
  toFun M := M.1 2 1 • crossSo21K + M.1 0 1 • crossSo21B1 + M.1 0 2 • crossSo21B2
  map_add' M N := by simp [_root_.add_smul]; abel
  map_smul' r M := by simp [_root_.smul_add, smul_smul]
  map_lie' {M N} := by
    rcases so21_matrix_coords M with ⟨hM00, hM11, hM22, hM10, hM20, hM12⟩
    rcases so21_matrix_coords N with ⟨hN00, hN11, hN22, hN10, hN20, hN12⟩
    rcases cross_so21_relations with ⟨hKB1, hB1B2, hB2K⟩
    change (M.1 * N.1 - N.1 * M.1) 2 1 • crossSo21K +
        (M.1 * N.1 - N.1 * M.1) 0 1 • crossSo21B1 +
        (M.1 * N.1 - N.1 * M.1) 0 2 • crossSo21B2 = _
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three]
    simp only [hM00, hM11, hM22, hM10, hM20, hM12, hN00, hN11, hN22, hN10, hN20, hN12]
    simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, _root_.smul_zero,
      _root_.add_zero, _root_.zero_add, hKB1, hB1B2, hB2K,
      ← lie_skew crossSo21B1 crossSo21K, ← lie_skew crossSo21B2 crossSo21B1,
      ← lie_skew crossSo21K crossSo21B2]
    module

theorem so21_cross_grade_hom_injective : Function.Injective so21CrossGradeHom := by
  intro M N h
  have hM := congrArg (fun D : Der => canonicalParameterLinearEquiv.symm D) (sub_eq_zero.mpr h)
  have h5 := congrFun hM 5
  have h1 := congrFun hM 1
  have h13 := congrFun hM 13
  simp only [so21CrossGradeHom, crossSo21K, crossSo21B1, crossSo21B2, crossSl2Fp, crossSl2Fm,
    h_contact_der_eq_split_der, split_der_eq_canonical_param, LinearEquiv.symm_apply_apply,
    map_sub, map_add, map_smul, map_zero, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
    Pi.zero_apply, splitToParam, sl3Elem] at h5 h1 h13
  norm_num at h5 h1 h13
  have h21 : M.1 2 1 = N.1 2 1 := by linarith
  have h01 : M.1 0 1 = N.1 0 1 := by linarith
  have h02 : M.1 0 2 = N.1 0 2 := by linarith
  rcases so21_matrix_coords M with ⟨hM00, hM11, hM22, hM10, hM20, hM12⟩
  rcases so21_matrix_coords N with ⟨hN00, hN11, hN22, hN10, hN20, hN12⟩
  apply Subtype.ext
  ext i j
  rcases fin3_cases i with rfl | rfl | rfl <;>
    rcases fin3_cases j with rfl | rfl | rfl <;> linarith

/-- `e(2) = so(2) ⋉ ℝ²` submodule in `Matrix (Fin 4) (Fin 4) ℝ`. -/
def e2Subalgebra : Submodule ℝ (Matrix (Fin 4) (Fin 4) ℝ) where
  carrier := {M | ∃ a b c : ℝ, M = a • e2RotZ + b • e2Shear1 + c • e2Shear2}
  zero_mem' := ⟨0, 0, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a₁, b₁, c₁, rfl⟩ ⟨a₂, b₂, c₂, rfl⟩
    exact ⟨a₁ + a₂, b₁ + b₂, c₁ + c₂, by simp only [_root_.add_smul]; abel⟩
  smul_mem' r := by
    rintro _ ⟨a, b, c, rfl⟩
    exact ⟨r * a, r * b, r * c, by simp only [_root_.smul_add, smul_smul]⟩

/-- `e(2)` Lie algebra carrier `↥e2Subalgebra`. -/
abbrev E2Lie := ↥e2Subalgebra

private lemma e2_bracket_mem {A B : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : A ∈ e2Subalgebra) (hB : B ∈ e2Subalgebra) :
    A * B - B * A ∈ e2Subalgebra := by
  rcases hA with ⟨a₁, b₁, c₁, rfl⟩
  rcases hB with ⟨a₂, b₂, c₂, rfl⟩
  refine ⟨0, c₁ * a₂ - a₁ * c₂, a₁ * b₂ - b₁ * a₂, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [e2RotZ, e2Shear1, e2Shear2, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

instance : Bracket E2Lie E2Lie where
  bracket A B := ⟨A.1 * B.1 - B.1 * A.1, e2_bracket_mem A.2 B.2⟩

instance : LieRing E2Lie where
  add_lie A B C := by
    apply Subtype.ext
    change (A.1 + B.1) * C.1 - C.1 * (A.1 + B.1) =
      (A.1 * C.1 - C.1 * A.1) + (B.1 * C.1 - C.1 * B.1)
    noncomm_ring
  lie_add A B C := by
    apply Subtype.ext
    change A.1 * (B.1 + C.1) - (B.1 + C.1) * A.1 =
      (A.1 * B.1 - B.1 * A.1) + (A.1 * C.1 - C.1 * A.1)
    noncomm_ring
  lie_self A := by
    apply Subtype.ext
    change A.1 * A.1 - A.1 * A.1 = 0
    exact sub_self _
  leibniz_lie A B C := by
    apply Subtype.ext
    change A.1 * (B.1 * C.1 - C.1 * B.1) - (B.1 * C.1 - C.1 * B.1) * A.1 =
      ((A.1 * B.1 - B.1 * A.1) * C.1 - C.1 * (A.1 * B.1 - B.1 * A.1)) +
        (B.1 * (A.1 * C.1 - C.1 * A.1) - (A.1 * C.1 - C.1 * A.1) * B.1)
    noncomm_ring

instance : LieAlgebra ℝ E2Lie where
  lie_smul r A B := by
    apply Subtype.ext
    change A.1 * (r • B.1) - (r • B.1) * A.1 = r • (A.1 * B.1 - B.1 * A.1)
    simp [Matrix.mul_smul, Matrix.smul_mul, smul_sub]

theorem e2_gens_mem_e2_subalgebra :
    e2RotZ ∈ e2Subalgebra ∧ e2Shear1 ∈ e2Subalgebra ∧ e2Shear2 ∈ e2Subalgebra :=
  ⟨⟨1, 0, 0, by simp⟩, ⟨0, 1, 0, by simp⟩, ⟨0, 0, 1, by simp⟩⟩

/-- Generators `(E_{10}-E_{01}, E_{02}, E_{12})` of `e(2) ↪ sl_3(ℝ) ≤ g_{2(2)}`. -/
def e2DerR : Der := splitDer (sl3Elem 1 0 (by decide) - sl3Elem 0 1 (by decide)) 0 0
def e2DerT1 : Der := g2E02
def e2DerT2 : Der := g1Basis 1

theorem e2_der_relations :
    ⁅e2DerR, e2DerT1⁆ = e2DerT2 ∧
    ⁅e2DerR, e2DerT2⁆ = -e2DerT1 ∧
    ⁅e2DerT1, e2DerT2⁆ = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [e2DerR, e2DerT1, g2E02, e2DerT2, g1Basis, split_der_bracket]
    apply split_der_congr
    · apply Subtype.ext; ext a b; fin_cases a <;> fin_cases b <;>
        simp [splitBracketMatrix, mixedMatrix, sl3Elem, Matrix.single, Matrix.mul_apply,
          Fin.sum_univ_three] <;> try norm_num
    · ext a; simp [Matrix.mulVec]
    · ext a; simp [Matrix.mulVec]
  · rw [e2DerR, e2DerT2, g1Basis, e2DerT1, g2E02, split_der_bracket, split_der_neg]
    apply split_der_congr
    · apply Subtype.ext; ext a b; fin_cases a <;> fin_cases b <;>
        simp [splitBracketMatrix, mixedMatrix, sl3Elem, Matrix.single, Matrix.mul_apply,
          Fin.sum_univ_three] <;> try norm_num
    · ext a; simp [Matrix.mulVec]
    · ext a; simp [Matrix.mulVec]
  · rw [e2DerT1, g2E02, e2DerT2, g1Basis, split_der_bracket, ← split_der_zero]
    apply split_der_congr
    · apply Subtype.ext; ext a b; fin_cases a <;> fin_cases b <;>
        simp [splitBracketMatrix, mixedMatrix, sl3Elem, Matrix.single, Matrix.mul_apply,
          Fin.sum_univ_three]
    · ext a; simp [Matrix.mulVec]
    · ext a; simp [Matrix.mulVec]

/-- Injective Lie homomorphism `e(2) →ₗ⁅ℝ⁆ Der` via `sl(3, ℝ) ≤ g_{2(2)}`. -/
def e2ToDer : E2Lie →ₗ⁅ℝ⁆ Der where
  toFun M := M.1 2 1 • e2DerR + M.1 0 1 • e2DerT1 + M.1 0 2 • e2DerT2
  map_add' M N := by simp [_root_.add_smul]; abel
  map_smul' r M := by simp [_root_.smul_add, smul_smul]
  map_lie' {M N} := by
    rcases M.2 with ⟨a₁, b₁, c₁, hM⟩
    rcases N.2 with ⟨a₂, b₂, c₂, hN⟩
    have ha1 : M.1 2 1 = a₁ := by rw [hM]; simp [e2RotZ, e2Shear1, e2Shear2]
    have hb1 : M.1 0 1 = b₁ := by rw [hM]; simp [e2RotZ, e2Shear1, e2Shear2]
    have hc1 : M.1 0 2 = c₁ := by rw [hM]; simp [e2RotZ, e2Shear1, e2Shear2]
    have ha2 : N.1 2 1 = a₂ := by rw [hN]; simp [e2RotZ, e2Shear1, e2Shear2]
    have hb2 : N.1 0 1 = b₂ := by rw [hN]; simp [e2RotZ, e2Shear1, e2Shear2]
    have hc2 : N.1 0 2 = c₂ := by rw [hN]; simp [e2RotZ, e2Shear1, e2Shear2]
    have hbr : (⁅M, N⁆ : E2Lie).1 =
        (a₁ * b₂ - b₁ * a₂) • e2Shear2 + (c₁ * a₂ - a₁ * c₂) • e2Shear1 := by
      change M.1 * N.1 - N.1 * M.1 = _
      rw [hM, hN]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [e2RotZ, e2Shear1, e2Shear2, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
    have hbr21 : (⁅M, N⁆ : E2Lie).1 2 1 = 0 := by
      rw [hbr]; simp [e2Shear1, e2Shear2]
    have hbr01 : (⁅M, N⁆ : E2Lie).1 0 1 = c₁ * a₂ - a₁ * c₂ := by
      rw [hbr]; simp [e2Shear1, e2Shear2]
    have hbr02 : (⁅M, N⁆ : E2Lie).1 0 2 = a₁ * b₂ - b₁ * a₂ := by
      rw [hbr]; simp [e2Shear1, e2Shear2]
    rw [hbr21, hbr01, hbr02, ha1, hb1, hc1, ha2, hb2, hc2]
    rcases e2_der_relations with ⟨hRT1, hRT2, hT12⟩
    simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, _root_.smul_zero,
      _root_.add_zero, _root_.zero_add, hRT1, hRT2, hT12,
      ← lie_skew e2DerT1 e2DerR, ← lie_skew e2DerT2 e2DerR, ← lie_skew e2DerT2 e2DerT1]
    module

theorem e2_to_der_injective : Function.Injective e2ToDer := by
  intro M N h
  have hdiff := congrArg (fun D : Der => canonicalParameterLinearEquiv.symm D) (sub_eq_zero.mpr h)
  have h1 := congrFun hdiff 1
  have h11 := congrFun hdiff 11
  have h12 := congrFun hdiff 12
  simp only [e2ToDer, e2DerR, e2DerT1, e2DerT2, g2E02, g1Basis,
    split_der_eq_canonical_param, LinearEquiv.symm_apply_apply, map_sub, map_add, map_smul,
    map_zero, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, splitToParam,
    sl3Elem] at h1 h11 h12
  norm_num at h1 h11 h12
  rcases M.2 with ⟨a₁, b₁, c₁, hM⟩
  rcases N.2 with ⟨a₂, b₂, c₂, hN⟩
  have ha1 : M.1 2 1 = a₁ := by rw [hM]; simp [e2RotZ, e2Shear1, e2Shear2]
  have hb1 : M.1 0 1 = b₁ := by rw [hM]; simp [e2RotZ, e2Shear1, e2Shear2]
  have hc1 : M.1 0 2 = c₁ := by rw [hM]; simp [e2RotZ, e2Shear1, e2Shear2]
  have ha2 : N.1 2 1 = a₂ := by rw [hN]; simp [e2RotZ, e2Shear1, e2Shear2]
  have hb2 : N.1 0 1 = b₂ := by rw [hN]; simp [e2RotZ, e2Shear1, e2Shear2]
  have hc2 : N.1 0 2 = c₂ := by rw [hN]; simp [e2RotZ, e2Shear1, e2Shear2]
  apply Subtype.ext
  rw [hM, hN, show a₁ = a₂ by linarith, show b₁ = b₂ by linarith, show c₁ = c₂ by linarith]

private def adRGrade1Mat (a b c d : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![a - 3 * b,          0, -3 * d,          0;
              0, a + 3 * b,      0,      3 * c;
             -c,         0,  a - b,     -2 * d;
              0,         d, -2 * c,      a + b]

private lemma ad_r_grade1_det (a b c d : ℝ) :
    (adRGrade1Mat a b c d * adRGrade1Mat a b c d + (1 : Matrix (Fin 4) (Fin 4) ℝ)).det =
      ((a ^ 2 - 9 * (b ^ 2 + c * d) - 1) ^ 2 + 4 * a ^ 2) *
        ((a ^ 2 - (b ^ 2 + c * d) - 1) ^ 2 + 4 * a ^ 2) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove,
    Fin.isValue, adRGrade1Mat, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_one,
    Fin.reduceEq, ↓reduceIte]
  norm_num
  ring

private lemma heisenberg_no_go_r1 (b c d : ℝ) (hr : b ^ 2 + c * d = -1)
    (u : Fin 4 → ℝ)
    (hsq : (adRGrade1Mat 0 b c d * adRGrade1Mat 0 b c d + 1) *ᵥ u = 0)
    (hnull : dotProduct u (heisenbergOmega *ᵥ (adRGrade1Mat 0 b c d *ᵥ u)) = 0) :
    u = 0 := by
  have hc0 : c ≠ 0 := by
    intro hc
    rw [hc, _root_.MulZeroClass.zero_mul, _root_.add_zero] at hr
    nlinarith [sq_nonneg b]
  have hd : d = (-1 - b ^ 2) / c := by
    field_simp [hc0]
    linarith
  have h1 := congrFun hsq 1
  have h3 := congrFun hsq 3
  simp [adRGrade1Mat, Matrix.mulVec, Matrix.mul_apply, dotProduct, Fin.sum_univ_four, hd] at h1 h3
  have hu2 : 3 * c ^ 2 * u 2 = (3 * b ^ 2 - 1) * u 1 + 6 * b * c * u 3 := by
    field_simp [hc0] at h1
    linarith
  have hu0 : c ^ 3 * u 0 =
      (2 * b ^ 3 + 2 * b) * u 1 + (3 * b ^ 2 + 3) * c * u 3 := by
    field_simp [hc0] at h3
    linarith
  have hqf : 3 * c ^ 3 * dotProduct u (heisenbergOmega *ᵥ (adRGrade1Mat 0 b c d *ᵥ u)) =
      4 * (9 * (b * u 1 + c * u 3) ^ 2 + (u 1) ^ 2) := by
    simp [adRGrade1Mat, heisenbergOmega, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hd]
    field_simp [hc0]
    linear_combination
      18 * (b * u 1 + c * u 3) * hu0 -
      2 * (6 * b ^ 2 * u 1 + 3 * b * c * u 3 + 3 * c ^ 2 * u 2 + 2 * u 1) * hu2
  rw [hnull, _root_.MulZeroClass.mul_zero] at hqf
  have hu1_0 : u 1 = 0 := by
    nlinarith [sq_nonneg (b * u 1 + c * u 3), sq_nonneg (u 1)]
  have hbu3_0 : b * u 1 + c * u 3 = 0 := by
    nlinarith [sq_nonneg (b * u 1 + c * u 3), sq_nonneg (u 1)]
  have hu3_0 : u 3 = 0 := by
    rw [hu1_0, _root_.MulZeroClass.mul_zero, _root_.zero_add] at hbu3_0
    exact (mul_eq_zero.mp hbu3_0).resolve_left hc0
  have hu2_0 : u 2 = 0 := by
    rw [hu1_0, hu3_0, _root_.MulZeroClass.mul_zero, _root_.MulZeroClass.mul_zero,
      _root_.add_zero] at hu2
    exact (mul_eq_zero.mp hu2).resolve_left (by positivity)
  have hu0_0 : u 0 = 0 := by
    rw [hu1_0, hu3_0, _root_.MulZeroClass.mul_zero, _root_.MulZeroClass.mul_zero,
      _root_.add_zero] at hu0
    exact (mul_eq_zero.mp hu0).resolve_left (pow_ne_zero 3 hc0)
  ext i
  fin_cases i <;> assumption

private lemma heisenberg_no_go_r1_9 (b c d : ℝ) (hr : 9 * (b ^ 2 + c * d) = -1)
    (u : Fin 4 → ℝ)
    (hsq : (adRGrade1Mat 0 b c d * adRGrade1Mat 0 b c d + 1) *ᵥ u = 0)
    (hnull : dotProduct u (heisenbergOmega *ᵥ (adRGrade1Mat 0 b c d *ᵥ u)) = 0) :
    u = 0 := by
  have hc0 : c ≠ 0 := by
    intro hc
    rw [hc, _root_.MulZeroClass.zero_mul, _root_.add_zero] at hr
    nlinarith [sq_nonneg b]
  have hd : d = (-1 / 9 - b ^ 2) / c := by
    field_simp [hc0]
    linarith
  have hcd : c * d = -1 / 9 - b ^ 2 := by
    rw [hd]
    exact mul_div_cancel₀ _ hc0
  have h9cd : 9 * c * d = -1 - 9 * b ^ 2 := by
    linear_combination 9 * hcd
  have h1 := congrFun hsq 1
  have h3 := congrFun hsq 3
  simp [adRGrade1Mat, Matrix.mulVec, Matrix.mul_apply, dotProduct, Fin.sum_univ_four] at h1 h3
  have hu1 : (9 * b ^ 2 + 1) * u 1 = 9 * c ^ 2 * u 2 - 18 * b * c * u 3 := by
    linear_combination (3 / 2 : ℝ) * h1 - (1 / 2 : ℝ) * u 1 * h9cd
  have hu0 : 9 * c ^ 2 * u 0 = -(9 * b ^ 2 + 1) * u 3 + 18 * b * c * u 2 := by
    have h3s : 2 * c * (9 * c ^ 2 * u 0 + (9 * b ^ 2 + 1) * u 3 - 18 * b * c * u 2) = 0 := by
      linear_combination 9 * c * h3 - (4 * b * u 1 + 7 * c * u 3) * h9cd + 4 * b * hu1
    have h3z := (mul_eq_zero.mp h3s).resolve_left (by
      intro h2c
      exact hc0 (by linarith))
    linarith
  have hqf : 9 * c ^ 2 * (9 * b ^ 2 + 1) *
        dotProduct u (heisenbergOmega *ᵥ (adRGrade1Mat 0 b c d *ᵥ u)) =
      -(12 * c * (9 * (b * u 3 - c * u 2) ^ 2 + (u 3) ^ 2)) := by
    simp [adRGrade1Mat, heisenbergOmega, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    linear_combination
      6 * (9 * b ^ 2 + 1) * (b * u 1 + c * u 3) * hu0 +
      6 * (-9 * b ^ 3 * u 3 + 9 * b ^ 2 * c * u 2 - b * u 3 - c * u 2) * hu1 +
      6 * (9 * b ^ 2 + 1) * c * (u 1 * u 2 + u 3 ^ 2) * h9cd
  rw [hnull, _root_.MulZeroClass.mul_zero] at hqf
  have hsum0 : 9 * (b * u 3 - c * u 2) ^ 2 + (u 3) ^ 2 = 0 := by
    have h12 : (12 * c) * (9 * (b * u 3 - c * u 2) ^ 2 + (u 3) ^ 2) = 0 := by linarith
    exact (mul_eq_zero.mp h12).resolve_left (by positivity)
  have hu3_0 : u 3 = 0 := by nlinarith [sq_nonneg (b * u 3 - c * u 2), sq_nonneg (u 3)]
  have hcu2_0 : b * u 3 - c * u 2 = 0 := by
    nlinarith [sq_nonneg (b * u 3 - c * u 2), sq_nonneg (u 3)]
  have hu2_0 : u 2 = 0 := by
    rw [hu3_0, _root_.MulZeroClass.mul_zero, zero_sub, neg_eq_zero] at hcu2_0
    exact (mul_eq_zero.mp hcu2_0).resolve_left hc0
  have hb1 : 9 * b ^ 2 + 1 ≠ 0 := by positivity
  have hu1_0 : u 1 = 0 := by
    rw [hu2_0, hu3_0, _root_.MulZeroClass.mul_zero, _root_.MulZeroClass.mul_zero,
      _root_.sub_zero] at hu1
    exact (mul_eq_zero.mp hu1).resolve_left hb1
  have hu0_0 : u 0 = 0 := by
    rw [hu2_0, hu3_0, _root_.MulZeroClass.mul_zero, _root_.MulZeroClass.mul_zero,
      _root_.add_zero] at hu0
    exact (mul_eq_zero.mp hu0).resolve_left (by positivity)
  ext i
  fin_cases i <;> assumption

private lemma g0_basis_decomp {R : Der} (hR : R ∈ gradeSpace 0) :
    ∃ a b c d : ℝ,
      R = a • hContactDer + b • sl2Grade0H + c • sl2Grade0E + d • sl2Grade0F := by
  have hmem := (mem_gradeSpace_iff 0 R).mp hR
  let p := canonicalParameterLinearEquiv.symm R
  have hp0 : p 0 = 0 := hmem 0 (by decide)
  have hp1 : p 1 = 0 := hmem 1 (by decide)
  have hp2 : p 2 = 0 := hmem 2 (by decide)
  have hp4 : p 4 = 0 := hmem 4 (by decide)
  have hp5 : p 5 = 0 := hmem 5 (by decide)
  have hp7 : p 7 = 0 := hmem 7 (by decide)
  have hp8 : p 8 = 0 := hmem 8 (by decide)
  have hp10 : p 10 = 0 := hmem 10 (by decide)
  have hp11 : p 11 = 0 := hmem 11 (by decide)
  have hp12 : p 12 = 0 := hmem 12 (by decide)
  let a : ℝ := p 13 + p 6 / 2
  let b : ℝ := -p 6 / 2
  let c : ℝ := p 9
  let d : ℝ := -p 3
  refine ⟨a, b, c, d, ?_⟩
  apply canonicalParameterLinearEquiv.symm.injective
  rw [h_contact_der_eq_split_der, sl2Grade0H, sl2Grade0E, sl2Grade0F,
    map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
    split_der_eq_canonical_param, split_der_eq_canonical_param,
    split_der_eq_canonical_param, split_der_eq_canonical_param,
    LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  funext i
  fin_cases i <;>
    simp [p, a, b, c, d, splitToParam, hp0, hp1, hp2, hp4, hp5, hp7, hp8, hp10, hp11, hp12] <;>
    try ring

private lemma ad_r_on_g1_basis (a b c d : ℝ) (u : Fin 4 → ℝ) :
    ⁅a • hContactDer + b • sl2Grade0H + c • sl2Grade0E + d • sl2Grade0F,
      ∑ j : Fin 4, u j • g1Basis j⁆ =
      ∑ i : Fin 4, (adRGrade1Mat a b c d *ᵥ u) i • g1Basis i := by
  have hc (j : Fin 4) : ⁅hContactDer, g1Basis j⁆ = g1Basis j := by
    have hm := (Module.End.mem_eigenspace_iff.mp (g1_basis_mem_grade_space_one j))
    simpa [hContactDer, adCartan_apply, one_smul] using hm
  have hH0 : ⁅sl2Grade0H, g1Basis 0⁆ = -(3 : ℝ) • g1Basis 0 := by
    rw [sl2Grade0H, g1Basis, split_der_bracket, split_der_smul]
    apply split_der_congr
    · apply Subtype.ext; ext p q; fin_cases p <;> fin_cases q <;>
        simp [splitBracketMatrix, mixedMatrix, sl3Elem, Matrix.single, Matrix.mul_apply,
          Fin.sum_univ_three] <;> norm_num
    · ext p; simp [Matrix.mulVec]
    · ext p; simp [Matrix.mulVec]
  have hH1 : ⁅sl2Grade0H, g1Basis 1⁆ = (3 : ℝ) • g1Basis 1 := by
    rw [sl2Grade0H, g1Basis, split_der_bracket, split_der_smul]
    apply split_der_congr
    · apply Subtype.ext; ext p q; fin_cases p <;> fin_cases q <;>
        simp [splitBracketMatrix, mixedMatrix, sl3Elem, Matrix.single, Matrix.mul_apply,
          Fin.sum_univ_three] <;> norm_num
    · ext p; simp [Matrix.mulVec]
    · ext p; simp [Matrix.mulVec]
  have hH2 : ⁅sl2Grade0H, g1Basis 2⁆ = -g1Basis 2 := by
    rw [sl2Grade0H, g1Basis, split_der_bracket, split_der_neg]
    apply split_der_congr
    · apply Subtype.ext; ext p q; fin_cases p <;> fin_cases q <;>
        simp [splitBracketMatrix, mixedMatrix, ZornVec3.dot, Fin.sum_univ_three]
    · ext p; fin_cases p <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> try norm_num
    · ext p; fin_cases p <;>
        simp [Matrix.mulVec, Matrix.vecMul, dotProduct, Fin.sum_univ_three, ZornVec3.cross]
  have hH3 : ⁅sl2Grade0H, g1Basis 3⁆ = g1Basis 3 := by
    rw [sl2Grade0H, g1Basis, split_der_bracket]
    apply split_der_congr
    · apply Subtype.ext; ext p q; fin_cases p <;> fin_cases q <;>
        simp [splitBracketMatrix, mixedMatrix, ZornVec3.dot, Fin.sum_univ_three]
    · ext p; simp [Matrix.mulVec, Matrix.vecMul, ZornVec3.cross]
    · ext p; fin_cases p <;>
        simp [Matrix.mulVec, Matrix.vecMul, Function.swap, Matrix.neg_apply, Pi.neg_apply,
          dotProduct, Fin.sum_univ_three] <;> try norm_num
  have hE0 : ⁅sl2Grade0E, g1Basis 0⁆ = -g1Basis 2 := by
    simp only [sl2Grade0E, g1Basis]
    rw [split_der_bracket, split_der_neg]
    apply split_der_congr
    · apply Subtype.ext; ext p q; fin_cases p <;> fin_cases q <;>
        simp [splitBracketMatrix, mixedMatrix, ZornVec3.dot, Fin.sum_univ_three]
    · ext p; fin_cases p <;>
        simp [sl3Elem, Matrix.single, Matrix.single_apply, Matrix.mulVec, dotProduct,
          ZornVec3.cross, Fin.sum_univ_three]
    · ext p; simp [Matrix.mulVec, Matrix.vecMul, ZornVec3.cross]
  have hE1 : ⁅sl2Grade0E, g1Basis 1⁆ = 0 := by
    rw [sl2Grade0E, g1Basis, split_der_bracket, ← split_der_zero]
    apply split_der_congr
    · apply Subtype.ext; ext p q; fin_cases p <;> fin_cases q <;>
        simp [splitBracketMatrix, mixedMatrix, ZornVec3.dot, Fin.sum_univ_three]
    · ext p; fin_cases p <;>
        simp [sl3Elem, Matrix.single, Matrix.single_apply, Matrix.mulVec, dotProduct,
          ZornVec3.cross, Fin.sum_univ_three]
    · ext p; simp [Matrix.mulVec, Matrix.vecMul, ZornVec3.cross]
  have hE2 : ⁅sl2Grade0E, g1Basis 2⁆ = -(2 : ℝ) • g1Basis 3 := by
    simp only [sl2Grade0E, g1Basis]
    rw [split_der_bracket, split_der_smul]
    apply split_der_congr
    · apply Subtype.ext; ext p q; fin_cases p <;> fin_cases q <;>
        simp [splitBracketMatrix, mixedMatrix, ZornVec3.dot, Fin.sum_univ_three]
    · ext p; simp [Matrix.mulVec, ZornVec3.cross]
    · ext p; fin_cases p <;> simp [Matrix.mulVec, Matrix.vecMul, ZornVec3.cross, Pi.single_apply] <;> try norm_num
  have hE3 : ⁅sl2Grade0E, g1Basis 3⁆ = (3 : ℝ) • g1Basis 1 := by
    simp only [sl2Grade0E, g1Basis]
    rw [split_der_bracket, split_der_smul]
    apply split_der_congr
    · apply Subtype.ext; ext p q; fin_cases p <;> fin_cases q <;>
        simp [splitBracketMatrix, mixedMatrix, sl3Elem, Matrix.single, Matrix.single_apply,
          ZornVec3.dot, Fin.sum_univ_three] <;> try norm_num
    · ext p; simp [Matrix.mulVec, ZornVec3.cross]
    · ext p; simp [Matrix.mulVec, Matrix.vecMul, ZornVec3.cross]
  have hF0 : ⁅sl2Grade0F, g1Basis 0⁆ = 0 := by
    rw [sl2Grade0F, g1Basis, split_der_bracket, ← split_der_zero]
    apply split_der_congr
    · apply Subtype.ext; ext p q; fin_cases p <;> fin_cases q <;>
        simp [splitBracketMatrix, mixedMatrix, ZornVec3.dot, Fin.sum_univ_three]
    · ext p; simp [Matrix.mulVec, ZornVec3.cross]
    · ext p; fin_cases p <;>
        simp [sl3Elem, Matrix.single, Matrix.single_apply, Matrix.mulVec, Matrix.vecMul,
          dotProduct, ZornVec3.cross, Fin.sum_univ_three]
  have hF1 : ⁅sl2Grade0F, g1Basis 1⁆ = g1Basis 3 := by
    simp only [sl2Grade0F, g1Basis]
    rw [split_der_bracket]
    apply split_der_congr
    · apply Subtype.ext; ext p q; fin_cases p <;> fin_cases q <;>
        simp [splitBracketMatrix, mixedMatrix, ZornVec3.dot, Fin.sum_univ_three]
    · ext p; simp [Matrix.mulVec, ZornVec3.cross]
    · ext p; fin_cases p <;>
        simp [sl3Elem, Matrix.single, Matrix.single_apply, Matrix.mulVec, Matrix.vecMul,
          dotProduct, ZornVec3.cross, Fin.sum_univ_three]
  have hF2 : ⁅sl2Grade0F, g1Basis 2⁆ = -(3 : ℝ) • g1Basis 0 := by
    simp only [sl2Grade0F, g1Basis]
    rw [split_der_bracket, split_der_smul]
    apply split_der_congr
    · apply Subtype.ext; ext p q; fin_cases p <;> fin_cases q <;>
        simp [splitBracketMatrix, mixedMatrix, sl3Elem, Matrix.single, Matrix.single_apply,
          ZornVec3.dot, Fin.sum_univ_three] <;> try norm_num
    · ext p; simp [Matrix.mulVec, ZornVec3.cross]
    · ext p; simp [Matrix.mulVec, Matrix.vecMul, ZornVec3.cross]
  have hF3 : ⁅sl2Grade0F, g1Basis 3⁆ = -(2 : ℝ) • g1Basis 2 := by
    simp only [sl2Grade0F, g1Basis]
    rw [split_der_bracket, split_der_smul]
    apply split_der_congr
    · apply Subtype.ext; ext p q; fin_cases p <;> fin_cases q <;>
        simp [splitBracketMatrix, mixedMatrix, ZornVec3.dot, Fin.sum_univ_three]
    · ext p; fin_cases p <;> simp [Matrix.mulVec, ZornVec3.cross, Pi.single_apply] <;> try norm_num
    · ext p; simp [Matrix.mulVec, Matrix.vecMul, ZornVec3.cross]
  simp only [Fin.sum_univ_four, add_lie, lie_add, smul_lie, lie_smul, hc,
    hH0, hE0, hF0, hH1, hE1, hF1, hH2, hE2, hF2, hH3, hE3, hF3]
  simp [adRGrade1Mat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  module

private lemma g1_basis_bracket_bilin (x y : Fin 4 → ℝ) :
    ⁅∑ i : Fin 4, x i • g1Basis i, ∑ j : Fin 4, y j • g1Basis j⁆ =
      dotProduct x (heisenbergOmega *ᵥ y) • g2E02 := by
  simp only [sum_lie, lie_sum, smul_lie, lie_smul, g1_bracket_eq_omega, smul_smul]
  simp [Fin.sum_univ_four, dotProduct, Matrix.mulVec, heisenbergOmega]
  module

private lemma ad_r_on_g2 (a b c d : ℝ) :
    ⁅a • hContactDer + b • sl2Grade0H + c • sl2Grade0E + d • sl2Grade0F, g2E02⁆ =
      (2 * a) • g2E02 := by
  have hc2 : ⁅hContactDer, g2E02⁆ = (2 : ℝ) • g2E02 := by
    have hm := (Module.End.mem_eigenspace_iff.mp g2_e02_mem_grade_space_two)
    simpa [hContactDer, adCartan_apply] using hm
  have hH2 : ⁅sl2Grade0H, g2E02⁆ = 0 := by
    rw [sl2Grade0H, g2E02, split_der_bracket, ← split_der_zero]
    apply split_der_congr
    · apply Subtype.ext; ext p q; fin_cases p <;> fin_cases q <;>
        simp [splitBracketMatrix, mixedMatrix, sl3Elem, Matrix.single, Matrix.mul_apply,
          Fin.sum_univ_three]
    · ext p; simp [Matrix.mulVec]
    · ext p; simp [Matrix.mulVec]
  have hE2 : ⁅sl2Grade0E, g2E02⁆ = 0 := by
    rw [sl2Grade0E, g2E02, split_der_bracket, ← split_der_zero]
    apply split_der_congr
    · apply Subtype.ext; ext p q; fin_cases p <;> fin_cases q <;>
        simp [splitBracketMatrix, mixedMatrix, sl3Elem, Matrix.single, ZornVec3.dot,
          Fin.sum_univ_three]
    · ext p; fin_cases p <;>
        simp [sl3Elem, Matrix.single, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · ext p; simp [Matrix.mulVec, ZornVec3.cross]
  have hF2 : ⁅sl2Grade0F, g2E02⁆ = 0 := by
    rw [sl2Grade0F, g2E02, split_der_bracket, ← split_der_zero]
    apply split_der_congr
    · apply Subtype.ext; ext p q; fin_cases p <;> fin_cases q <;>
        simp [splitBracketMatrix, mixedMatrix, sl3Elem, Matrix.single, ZornVec3.dot,
          Fin.sum_univ_three]
    · ext p; simp [Matrix.mulVec, ZornVec3.cross]
    · ext p; fin_cases p <;>
        simp [sl3Elem, Matrix.single, Matrix.single_apply, Matrix.transpose_apply,
          Function.swap, Pi.neg_apply, Matrix.neg_apply, Matrix.mulVec, Matrix.vecMul,
          dotProduct, Fin.sum_univ_three, Fin.reduceEq]
  simp only [add_lie, smul_lie, hc2, hH2, hE2, hF2, _root_.smul_zero, _root_.add_zero,
    smul_smul, mul_comm a 2]

private lemma grade1_grade2_direct_sum (v : Fin 4 → ℝ) (k : ℝ)
    (hvk : (∑ i : Fin 4, v i • g1Basis i) + k • g2E02 = 0) : v = 0 ∧ k = 0 := by
  have hsum1 : (∑ i : Fin 4, v i • g1Basis i) ∈ gradeSpace 1 :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (g1_basis_mem_grade_space_one i)
  have hsum2 : k • g2E02 ∈ gradeSpace 2 :=
    Submodule.smul_mem _ _ g2_e02_mem_grade_space_two
  have hdisj : Disjoint (gradeSpace 1) (gradeSpace 2) :=
    gradeSpaces_independent.pairwiseDisjoint (by decide : (1 : ℤ) ≠ 2)
  have heq : (∑ i : Fin 4, v i • g1Basis i) = -(k • g2E02) := eq_neg_of_add_eq_zero_left hvk
  have h10 : (∑ i : Fin 4, v i • g1Basis i) = 0 := by
    have hm1 : (∑ i : Fin 4, v i • g1Basis i) ∈ gradeSpace 1 ⊓ gradeSpace 2 :=
      ⟨hsum1, heq.symm ▸ Submodule.neg_mem _ hsum2⟩
    rw [disjoint_iff.mp hdisj] at hm1
    exact hm1
  have h20 : k • g2E02 = 0 := by rw [h10, _root_.zero_add] at hvk; exact hvk
  exact ⟨funext fun i => Fintype.linearIndependent_iff.mp g1_basis_linear_independent v h10 i,
    (smul_eq_zero.mp h20).resolve_right g2_e02_ne_zero⟩

private lemma ad_r_det_zero_imp (a b c d : ℝ)
    (hdet0 :
      (adRGrade1Mat a b c d * adRGrade1Mat a b c d + (1 : Matrix (Fin 4) (Fin 4) ℝ)).det = 0) :
    a = 0 ∧ (b ^ 2 + c * d = -1 ∨ 9 * (b ^ 2 + c * d) = -1) := by
  rw [ad_r_grade1_det] at hdet0
  have ha0 : a = 0 := by
    rcases mul_eq_zero.mp hdet0 with hf1 | hf2
    · have : a ^ 2 = 0 := by nlinarith [sq_nonneg (a ^ 2 - 9 * (b ^ 2 + c * d) - 1)]
      exact sq_eq_zero_iff.mp this
    · have : a ^ 2 = 0 := by nlinarith [sq_nonneg (a ^ 2 - (b ^ 2 + c * d) - 1)]
      exact sq_eq_zero_iff.mp this
  subst ha0
  refine ⟨rfl, ?_⟩
  rcases mul_eq_zero.mp hdet0 with hf1 | hf2
  · right
    have hsqz : (-(9 * (b ^ 2 + c * d)) - 1) ^ 2 = 0 := by
      simpa [zero_pow (by decide : 2 ≠ 0)] using hf1
    exact neg_eq_iff_eq_neg.mp (sub_eq_zero.mp (sq_eq_zero_iff.mp hsqz))
  · left
    have hsqz : (-(b ^ 2 + c * d) - 1) ^ 2 = 0 := by
      simpa [zero_pow (by decide : 2 ≠ 0)] using hf2
    exact neg_eq_iff_eq_neg.mp (sub_eq_zero.mp (sq_eq_zero_iff.mp hsqz))

private lemma heisenberg_e2_grade_reduction (a b c d : ℝ)
    (T₁ T₂ : Der)
    (hT1 : T₁ ∈ gradeSpace 1 ⊔ gradeSpace 2)
    (hT2 : T₂ ∈ gradeSpace 1 ⊔ gradeSpace 2)
    (hli : LinearIndependent ℝ ![T₁, T₂])
    (hRT1 : ⁅a • hContactDer + b • sl2Grade0H + c • sl2Grade0E + d • sl2Grade0F, T₁⁆ = T₂)
    (hRT2 : ⁅a • hContactDer + b • sl2Grade0H + c • sl2Grade0E + d • sl2Grade0F, T₂⁆ = -T₁)
    (hT12 : ⁅T₁, T₂⁆ = 0) :
    ∃ x₁ : Fin 4 → ℝ,
      x₁ ≠ 0 ∧
      (adRGrade1Mat a b c d * adRGrade1Mat a b c d + 1) *ᵥ x₁ = 0 ∧
      dotProduct x₁ (heisenbergOmega *ᵥ (adRGrade1Mat a b c d *ᵥ x₁)) = 0 := by
  rw [← g1_basis_span_eq_grade_space_one, ← g2_e02_span_eq_grade_space_two,
    Submodule.mem_sup] at hT1 hT2
  rcases hT1 with ⟨u₁, hu₁, z₁, hz₁, rfl⟩
  rcases hT2 with ⟨u₂, hu₂, z₂, hz₂, rfl⟩
  obtain ⟨x₁, hx₁⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hu₁
  obtain ⟨x₂, hx₂⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hu₂
  obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.mp hz₁
  obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.mp hz₂
  have hu₁_eq : u₁ = ∑ i : Fin 4, x₁ i • g1Basis i := hx₁.symm
  have hu₂_eq : u₂ = ∑ i : Fin 4, x₂ i • g1Basis i := hx₂.symm
  rw [hu₁_eq, hu₂_eq] at hRT1 hRT2 hT12 hli
  have h1' : (∑ i : Fin 4, (adRGrade1Mat a b c d *ᵥ x₁) i • g1Basis i) +
      (c₁ * (2 * a)) • g2E02 = (∑ i : Fin 4, x₂ i • g1Basis i) + c₂ • g2E02 := by
    rw [lie_add, ad_r_on_g1_basis, lie_smul, ad_r_on_g2, smul_smul] at hRT1
    exact hRT1
  have h2' : (∑ i : Fin 4, (adRGrade1Mat a b c d *ᵥ x₂) i • g1Basis i) +
      (c₂ * (2 * a)) • g2E02 = -(∑ i : Fin 4, x₁ i • g1Basis i) + -(c₁ • g2E02) := by
    rw [lie_add, ad_r_on_g1_basis, lie_smul, ad_r_on_g2, smul_smul, neg_add] at hRT2
    exact hRT2
  have hdiff1 : (∑ i : Fin 4, ((adRGrade1Mat a b c d *ᵥ x₁) i - x₂ i) • g1Basis i) +
      (c₁ * (2 * a) - c₂) • g2E02 = 0 := by
    calc
      (∑ i : Fin 4, ((adRGrade1Mat a b c d *ᵥ x₁) i - x₂ i) • g1Basis i) +
          (c₁ * (2 * a) - c₂) • g2E02 =
        ((∑ i : Fin 4, (adRGrade1Mat a b c d *ᵥ x₁) i • g1Basis i) + (c₁ * (2 * a)) • g2E02) -
          ((∑ i : Fin 4, x₂ i • g1Basis i) + c₂ • g2E02) := by
        simp only [_root_.sub_smul, Finset.sum_sub_distrib]
        abel
      _ = 0 := sub_eq_zero.mpr h1'
  have hdiff2 : (∑ i : Fin 4, ((adRGrade1Mat a b c d *ᵥ x₂) i + x₁ i) • g1Basis i) +
      (c₂ * (2 * a) + c₁) • g2E02 = 0 := by
    calc
      (∑ i : Fin 4, ((adRGrade1Mat a b c d *ᵥ x₂) i + x₁ i) • g1Basis i) +
          (c₂ * (2 * a) + c₁) • g2E02 =
        ((∑ i : Fin 4, (adRGrade1Mat a b c d *ᵥ x₂) i • g1Basis i) + (c₂ * (2 * a)) • g2E02) -
          (-(∑ i : Fin 4, x₁ i • g1Basis i) + -(c₁ • g2E02)) := by
        simp only [_root_.add_smul, Finset.sum_add_distrib]
        abel
      _ = 0 := sub_eq_zero.mpr h2'
  rcases grade1_grade2_direct_sum _ _ hdiff1 with ⟨hx2_eq, hc2_eq⟩
  rcases grade1_grade2_direct_sum _ _ hdiff2 with ⟨hx1_eq, hc1_eq⟩
  have hc1_0 : c₁ = 0 := by
    have hc2v : c₂ = c₁ * (2 * a) := by linarith [hc2_eq]
    have hsqc : (4 * a ^ 2 + 1) * c₁ = 0 := by
      have : c₂ * (2 * a) + c₁ = 0 := hc1_eq
      rw [hc2v] at this
      linarith
    exact (mul_eq_zero.mp hsqc).resolve_left (by positivity)
  have hc2_0 : c₂ = 0 := by
    rw [hc1_0, _root_.MulZeroClass.zero_mul, _root_.zero_sub, neg_eq_zero] at hc2_eq
    exact hc2_eq
  have hx2v : x₂ = adRGrade1Mat a b c d *ᵥ x₁ := by
    ext i; exact (sub_eq_zero.mp (congrFun hx2_eq i)).symm
  have hx1_sq : (adRGrade1Mat a b c d * adRGrade1Mat a b c d + 1) *ᵥ x₁ = 0 := by
    ext i
    have hi := congrFun hx1_eq i
    rw [hx2v] at hi
    simpa [Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.one_mulVec] using hi
  have hx1_ne : x₁ ≠ 0 := by
    intro hx0
    have h0' : (∑ i : Fin 4, x₁ i • g1Basis i) + c₁ • g2E02 = 0 := by
      rw [hx0, hc1_0]; simp
    exact hli.ne_zero (0 : Fin 2) (by simpa using h0')
  have hT12' : ⁅∑ i : Fin 4, x₁ i • g1Basis i, ∑ j : Fin 4, x₂ j • g1Basis j⁆ = 0 := by
    rw [hc1_0, hc2_0] at hT12
    simpa using hT12
  have hbr12 : dotProduct x₁ (heisenbergOmega *ᵥ (adRGrade1Mat a b c d *ᵥ x₁)) = 0 := by
    rw [hx2v, g1_basis_bracket_bilin] at hT12'
    exact (smul_eq_zero.mp hT12').resolve_right g2_e02_ne_zero
  exact ⟨x₁, hx1_ne, hx1_sq, hbr12⟩

/-- Flag 3b (Heisenberg parabolic `e(2)` no-go): no `e(2)` embeds with `so(2) ≤ g_0`
and `ℝ² ≤ g_{+1} ⊕ g_{+2}` in the `1 + 4 + 4 + 4 + 1` grading. -/
theorem heisenberg_parabolic_e2_nogo :
    ¬ ∃ (R T₁ T₂ : Der),
      R ∈ gradeSpace 0 ∧
      T₁ ∈ gradeSpace 1 ⊔ gradeSpace 2 ∧
      T₂ ∈ gradeSpace 1 ⊔ gradeSpace 2 ∧
      LinearIndependent ℝ ![T₁, T₂] ∧
      ⁅R, T₁⁆ = T₂ ∧ ⁅R, T₂⁆ = -T₁ ∧ ⁅T₁, T₂⁆ = 0 := by
  rintro ⟨R, T₁, T₂, hR0, hT1, hT2, hli, hRT1, hRT2, hT12⟩
  obtain ⟨a, b, c, d, rfl⟩ := g0_basis_decomp hR0
  obtain ⟨x₁, hx1_ne, hx1_sq, hbr12⟩ :=
    heisenberg_e2_grade_reduction a b c d T₁ T₂ hT1 hT2 hli hRT1 hRT2 hT12
  have hdet0 :
      (adRGrade1Mat a b c d * adRGrade1Mat a b c d + (1 : Matrix (Fin 4) (Fin 4) ℝ)).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨x₁, hx1_ne, hx1_sq⟩
  obtain ⟨ha0, hr_cases⟩ := ad_r_det_zero_imp a b c d hdet0
  subst ha0
  rcases hr_cases with hr1 | hr9
  · exact hx1_ne (heisenberg_no_go_r1 b c d hr1 x₁ hx1_sq hbr12)
  · exact hx1_ne (heisenberg_no_go_r1_9 b c d hr9 x₁ hx1_sq hbr12)

/-- Summary bridge combining `CanonicalZornRootPairing` and `SplitOctonionG2FiveGrading`. -/
theorem root_system_and_five_grading_summary :
    (∀ i j : Fin 2, simpleWeight i (simpleCoroot j) = simpleCartanMatrix i j) ∧
    (Module.finrank ℝ (gradeSpace (-2)) = 1 ∧
      Module.finrank ℝ (gradeSpace (-1)) = 4 ∧
      Module.finrank ℝ (gradeSpace 0) = 4 ∧
      Module.finrank ℝ (gradeSpace 1) = 4 ∧
      Module.finrank ℝ (gradeSpace 2) = 1) ∧
    heisenbergOmega.det = 9 ∧
    Function.Injective so3ToDer ∧
    Function.Injective so21Grade0Hom ∧
    Function.Injective so21CrossGradeHom ∧
    Function.Injective e2ToDer :=
  ⟨simpleWeight_simpleCoroot_pairing, contact_dimensions, heisenberg_omega_det,
    so3_to_der_injective, so21_grade0_hom_injective, so21_cross_grade_hom_injective,
    e2_to_der_injective⟩

end Flag3RootFiveGradingAndWignerEmbeddings

section NoncommutativityWitnesses

/-- Closed Trap T16 non-commutativity witness for `Matrix (Fin 3) (Fin 3) ℝ`. -/
theorem mat3_real_noncomm_witness :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℝ, A * B ≠ B * A := by
  refine ⟨so3Gen1, so3Gen2, ?_⟩
  intro h
  have h01 := congrFun (congrFun h 0) 1
  norm_num [so3Gen1, so3Gen2, Matrix.mul_apply, Fin.sum_univ_three] at h01

/-- Closed Trap T16 non-commutativity witness for `Matrix (Fin 4) (Fin 4) ℝ`. -/
theorem mat4_real_noncomm_witness :
    ∃ A B : Matrix (Fin 4) (Fin 4) ℝ, A * B ≠ B * A := by
  refine ⟨heisenbergOmega, e2RotZ, ?_⟩
  intro h
  have h02 := congrFun (congrFun h 0) 2
  norm_num [heisenbergOmega, e2RotZ, Matrix.mul_apply, Fin.sum_univ_four] at h02

/-- Closed Trap T16 non-commutativity witness for `Matrix (Fin 8) (Fin 8) ℝ`. -/
theorem mat8_real_noncomm_witness :
    ∃ A B : Matrix (Fin 8) (Fin 8) ℝ, A * B ≠ B * A := by
  refine ⟨splitDerivationMat8 (so3BasisSl3 0) 0 0, splitDerivationMat8 (so3BasisSl3 1) 0 0, ?_⟩
  intro h
  have h23 := congrFun (congrFun h 2) 3
  norm_num [splitDerivationMat8, so3BasisSl3, so3Gen1, so3Gen2, Matrix.mul_apply,
    Fin.sum_univ_eight] at h23

/-- Closed Trap T16 non-commutativity witness for `Matrix (Fin 14) (Fin 14) ℝ`. -/
theorem mat14_real_noncomm_witness :
    ∃ A B : Matrix (Fin 14) (Fin 14) ℝ, A * B ≠ B * A := by
  let B : Matrix (Fin 14) (Fin 14) ℝ := Matrix.single 0 6 1
  refine ⟨killingMatrix14, B, ?_⟩
  intro h
  have h06 := congrFun (congrFun h 0) 6
  norm_num [killingMatrix14, B, Matrix.mul_apply, Fin.sum_univ_succ] at h06

end NoncommutativityWitnesses

end InfoGeometry.PureMath.G22CartanAndFiveGrading
