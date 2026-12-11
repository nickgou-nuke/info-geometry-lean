/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.CausalFermion.FiniteSpinSpectrum
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.CausalFermion

open Polynomial
open InfoGeometry.CausalFermion
open scoped InnerProductSpace

namespace PolynomialHelpers

/-- Cancel the common power of `X` after combining exact codimension
factorizations. -/
theorem cancel_X_powers {h s r : ℕ} (p q : Polynomial ℂ)
    (hrh : r ≤ h) (hrs : r ≤ s)
    (heq : (X : Polynomial ℂ) ^ s * ((X : Polynomial ℂ) ^ (h - r) * p) =
      (X : Polynomial ℂ) ^ h * q) :
    q = (X : Polynomial ℂ) ^ (s - r) * p := by
  have hexp : h + (s - r) = s + (h - r) := by
    calc
      h + (s - r) = h + s - r := (Nat.add_sub_assoc hrs h).symm
      _ = s + h - r := by omega
      _ = s + (h - r) := Nat.add_sub_assoc hrh s
  have hcommon : (X : Polynomial ℂ) ^ h *
      ((X : Polynomial ℂ) ^ (s - r) * p) =
      (X : Polynomial ℂ) ^ s * ((X : Polynomial ℂ) ^ (h - r) * p) := by
    calc
      (X : Polynomial ℂ) ^ h * ((X : Polynomial ℂ) ^ (s - r) * p) =
          ((X : Polynomial ℂ) ^ h * (X : Polynomial ℂ) ^ (s - r)) * p :=
        (mul_assoc _ _ _).symm
      _ = (X : Polynomial ℂ) ^ (h + (s - r)) * p := by rw [← pow_add]
      _ = (X : Polynomial ℂ) ^ (s + (h - r)) * p := by rw [hexp]
      _ = ((X : Polynomial ℂ) ^ s * (X : Polynomial ℂ) ^ (h - r)) * p := by
        rw [← pow_add]
      _ = (X : Polynomial ℂ) ^ s * ((X : Polynomial ℂ) ^ (h - r) * p) :=
        mul_assoc _ _ _
  have hcancel : (X : Polynomial ℂ) ^ h *
      ((X : Polynomial ℂ) ^ (s - r) * p) = (X : Polynomial ℂ) ^ h * q :=
    hcommon.trans heq
  have hpow : (X : Polynomial ℂ) ^ h ≠ 0 :=
    pow_ne_zero _ Polynomial.X_ne_zero
  exact mul_left_cancel₀ hpow hcancel.symm

/-- Multiplication by `X^k` adds exactly `k` zero roots, with multiplicity. -/
theorem roots_X_pow_mul {k : ℕ} (p : Polynomial ℂ) (hp : p ≠ 0) :
    ((X : Polynomial ℂ) ^ k * p).roots =
      Multiset.replicate k 0 + p.roots := by
  rw [Polynomial.roots_mul (mul_ne_zero
    (pow_ne_zero _ Polynomial.X_ne_zero) hp), Polynomial.roots_X_pow]
  simp [Multiset.nsmul_singleton]

end PolynomialHelpers

/-- Restriction of the ordered product `A * B` to `range A`. -/
def matrixRangeAction {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) : finiteMatrixSpinSpace A →ₗ[ℂ]
      finiteMatrixSpinSpace A :=
  LinearMap.codRestrict (finiteMatrixSpinSpace A)
    ((finiteMatrixOperator A).toLinearMap.comp
      (finiteMatrixSpinSpace A).subtype)
    (fun u => LinearMap.mem_range.mpr ⟨(u : EuclideanSpace ℂ ι), rfl⟩)

def matrixRangeProductAction {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) : finiteMatrixSpinSpace A →ₗ[ℂ] finiteMatrixSpinSpace A :=
  LinearMap.codRestrict (finiteMatrixSpinSpace A)
    ((finiteMatrixOperator A).toLinearMap.comp
      ((finiteMatrixOperator B).toLinearMap.comp
        (finiteMatrixSpinSpace A).subtype))
    (fun u => LinearMap.mem_range.mpr
      ⟨finiteMatrixOperator B (u : EuclideanSpace ℂ ι), rfl⟩)

/-- Linear-map form of the intrinsic finite-matrix closed chain. -/
def matrixRangeClosedChain {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) : Module.End ℂ (finiteMatrixSpinSpace A) :=
  (finiteSpinClosedChain (finiteMatrixOperator A)
    (finiteMatrixOperator B)).toLinearMap

/-- The restriction of a Hermitian finite matrix to its range is injective. -/
theorem finiteMatrixRangeAction_injective {ι : Type*} [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι ℂ) (hA : A.IsHermitian) :
    Function.Injective
      (matrixRangeAction A) := by
  intro u v huv
  have hEq := congrArg Subtype.val huv
  change finiteMatrixOperator A (u : EuclideanSpace ℂ ι) =
    finiteMatrixOperator A (v : EuclideanSpace ℂ ι) at hEq
  have hAu : finiteMatrixOperator A ((u - v : finiteMatrixSpinSpace A) :
      EuclideanSpace ℂ ι) = 0 := by
    change finiteMatrixOperator A ((u : EuclideanSpace ℂ ι) -
      (v : EuclideanSpace ℂ ι)) = 0
    rw [map_sub, hEq, sub_self]
  have hself : (finiteMatrixOperator A).adjoint = finiteMatrixOperator A := by
    simpa only [ContinuousLinearMap.star_eq_adjoint] using
      (finiteMatrixOperator_isSelfAdjoint A hA).star_eq
  have hzero : ∀ w : finiteMatrixSpinSpace A,
      finiteMatrixSpinPairing A (u - v) w = 0 := by
    intro w
    let d : finiteMatrixSpinSpace A := u - v
    change -⟪(d : EuclideanSpace ℂ ι),
      finiteMatrixOperator A (w : EuclideanSpace ℂ ι)⟫_ℂ = 0
    rw [← ContinuousLinearMap.adjoint_inner_left, hself, hAu]
    simp
  have huv' := finiteMatrixSpinPairing_nondegenerate A hA (u - v) hzero
  exact sub_eq_zero.mp huv'

/-- The range restriction of a Hermitian matrix is bijective in finite dimension. -/
theorem finiteMatrixRangeAction_bijective {ι : Type*} [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι ℂ) (hA : A.IsHermitian) :
    Function.Bijective
      (matrixRangeAction A) := by
  have hinj := finiteMatrixRangeAction_injective A hA
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- The range restriction of `A` conjugates the intrinsic closed chain to
the restricted ordered product `A * B`. -/
theorem finiteMatrixRangeProductAction_charpoly_eq_closedChain
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (matrixRangeProductAction A B).charpoly =
      (finiteSpinClosedChain (finiteMatrixOperator A)
        (finiteMatrixOperator B)).toLinearMap.charpoly := by
  let e := LinearEquiv.ofBijective (matrixRangeAction A)
    (finiteMatrixRangeAction_bijective A hA)
  have hinter :
      (matrixRangeAction A).comp (matrixRangeClosedChain A B) =
        (matrixRangeProductAction A B).comp (matrixRangeAction A) := by
    apply LinearMap.ext
    intro u
    apply Subtype.ext
    change finiteMatrixOperator A
        (finiteSpinClosedChain (finiteMatrixOperator A)
          (finiteMatrixOperator B) u : EuclideanSpace ℂ ι) =
      finiteMatrixOperator A (finiteMatrixOperator B
        (finiteMatrixOperator A (u : EuclideanSpace ℂ ι)))
    rw [finiteSpinClosedChain_apply_of_selfAdjoint
      (finiteMatrixOperator A) (finiteMatrixOperator B)
      (finiteMatrixOperator_isSelfAdjoint B hB)
      (u := (u : finiteSpinSpace (finiteMatrixOperator A)))]
    exact selfAdjoint_apply_starProjection_range (finiteMatrixOperator A)
      (finiteMatrixOperator_isSelfAdjoint A hA)
      (finiteMatrixOperator B (finiteMatrixOperator A (u : EuclideanSpace ℂ ι)))
  have hconj : matrixRangeProductAction A B = e.conj
      (matrixRangeClosedChain A B) := by
    apply LinearMap.ext
    intro u
    rw [LinearEquiv.conj_apply_apply]
    have heval := congrArg
      (fun f : finiteMatrixSpinSpace A →ₗ[ℂ] finiteMatrixSpinSpace A =>
        f (e.symm u)) hinter
    simpa [LinearMap.comp_apply, e] using heval.symm
  rw [hconj]
  exact LinearEquiv.charpoly_conj _ _

/-- Ambient product `A * B` maps into `range A`. -/
theorem matrix_product_range_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) :
    LinearMap.range
        ((finiteMatrixOperator A).toLinearMap.comp
          (finiteMatrixOperator B).toLinearMap) ≤ finiteMatrixSpinSpace A := by
  intro z hz
  rcases LinearMap.mem_range.mp hz with ⟨v, rfl⟩
  exact LinearMap.mem_range.mpr ⟨finiteMatrixOperator B v, rfl⟩

/-- Characteristic polynomial of the ambient product with the exact
codimension zero factor for `range A`. -/
theorem charpoly_matrix_product_range_factor {ι : Type*} [Fintype ι]
    [DecidableEq ι] (A B : Matrix ι ι ℂ) :
    ((finiteMatrixOperator A).toLinearMap.comp
      (finiteMatrixOperator B).toLinearMap).charpoly =
      (Polynomial.X : Polynomial ℂ) ^
        (Fintype.card ι - Module.finrank ℂ (finiteMatrixSpinSpace A)) *
      (matrixRangeProductAction A B).charpoly := by
  classical
  let U := finiteMatrixSpinSpace A
  let V := EuclideanSpace ℂ ι
  let inc : U →ₗ[ℂ] V := U.subtype
  let fact : V →ₗ[ℂ] U := LinearMap.codRestrict U
    ((finiteMatrixOperator A).toLinearMap.comp
      (finiteMatrixOperator B).toLinearMap)
    (fun v => LinearMap.mem_range.mpr ⟨finiteMatrixOperator B v, rfl⟩)
  have hT : (finiteMatrixOperator A).toLinearMap.comp
      (finiteMatrixOperator B).toLinearMap = inc.comp fact := by
    ext v
    rfl
  have hdim : Fintype.card (Module.Free.ChooseBasisIndex ℂ U) ≤
      Fintype.card (Module.Free.ChooseBasisIndex ℂ V) := by
    rw [← Module.finrank_eq_card_chooseBasisIndex,
      ← Module.finrank_eq_card_chooseBasisIndex]
    exact Submodule.finrank_le U
  let bV := Module.Free.chooseBasis ℂ V
  let bU := Module.Free.chooseBasis ℂ U
  have hmat := Matrix.charpoly_mul_comm_of_le
    (LinearMap.toMatrix bU bV inc) (LinearMap.toMatrix bV bU fact) hdim
  have hTmat : (LinearMap.toMatrix bV bV
      ((finiteMatrixOperator A).toLinearMap.comp
        (finiteMatrixOperator B).toLinearMap)).charpoly =
      ((finiteMatrixOperator A).toLinearMap.comp
        (finiteMatrixOperator B).toLinearMap).charpoly :=
    LinearMap.charpoly_toMatrix _ bV
  have hRmat : (LinearMap.toMatrix bU bU (fact.comp inc)).charpoly =
      (fact.comp inc).charpoly := LinearMap.charpoly_toMatrix _ bU
  have hmulV : LinearMap.toMatrix bV bV
      ((finiteMatrixOperator A).toLinearMap.comp
        (finiteMatrixOperator B).toLinearMap) =
      LinearMap.toMatrix bU bV inc * LinearMap.toMatrix bV bU fact := by
    rw [← LinearMap.toMatrix_comp bV bU bV inc fact, hT]
  have hmulU : LinearMap.toMatrix bU bU (fact.comp inc) =
      LinearMap.toMatrix bV bU fact * LinearMap.toMatrix bU bV inc :=
    LinearMap.toMatrix_comp bU bV bU fact inc
  have hrestr : fact.comp inc = matrixRangeProductAction A B := by
    apply LinearMap.ext
    intro u
    rfl
  calc
    _ = (LinearMap.toMatrix bU bV inc * LinearMap.toMatrix bV bU fact).charpoly := by
      rw [← hTmat, hmulV]
    _ = (Polynomial.X : Polynomial ℂ) ^
        (Fintype.card (Module.Free.ChooseBasisIndex ℂ V) -
          Fintype.card (Module.Free.ChooseBasisIndex ℂ U)) *
        (LinearMap.toMatrix bV bU fact * LinearMap.toMatrix bU bV inc).charpoly := hmat
    _ = _ := by
      rw [← hmulU, hRmat, hrestr]
      have hdimV : Fintype.card (Module.Free.ChooseBasisIndex ℂ V) = Fintype.card ι := by
        rw [← Module.finrank_eq_card_chooseBasisIndex, finrank_euclideanSpace]
      have hdimU : Fintype.card (Module.Free.ChooseBasisIndex ℂ U) =
          Module.finrank ℂ U := by
        rw [← Module.finrank_eq_card_chooseBasisIndex]
      rw [hdimV, hdimU]

/-- The continuous matrix representation preserves ordered composition. -/
theorem finiteMatrixOperator_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) :
    finiteMatrixOperator (A * B) =
      (finiteMatrixOperator A).comp (finiteMatrixOperator B) := by
  apply ContinuousLinearMap.ext
  intro v
  change Matrix.toEuclideanLin (A * B) v =
    Matrix.toEuclideanLin A (Matrix.toEuclideanLin B v)
  apply (WithLp.ofLp_injective (p := (2 : ENNReal)))
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

/-- The endomorphism of Euclidean space induced by a matrix has its matrix
characteristic polynomial. -/
theorem finiteMatrixOperator_charpoly {ι : Type*} [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι ℂ) :
    (finiteMatrixOperator A).toLinearMap.charpoly = A.charpoly := by
  rw [finiteMatrixOperator]
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  exact Matrix.charpoly_toLin A (EuclideanSpace.basisFun ι ℂ).toBasis

/-- The ambient correlation product's linear-map characteristic polynomial
is the existing matrix characteristic polynomial. -/
theorem correlationProductLinearMap_charpoly {H : Type*} [Fintype H]
    [DecidableEq H] (A B : Matrix H H ℂ) :
    ((finiteMatrixOperator A).toLinearMap.comp
      (finiteMatrixOperator B).toLinearMap).charpoly = (A * B).charpoly := by
  have hop := congrArg (fun f : EuclideanSpace ℂ H →L[ℂ]
      EuclideanSpace ℂ H => f.toLinearMap.charpoly) (finiteMatrixOperator_mul A B)
  calc
    _ = (finiteMatrixOperator (A * B)).toLinearMap.charpoly := by
      simpa using hop.symm
    _ = (A * B).charpoly := finiteMatrixOperator_charpoly (A * B)

/-- For Hermitian `η`, the padded roots of the intrinsic range closed chain
agree exactly, with algebraic multiplicity, with the full `S`-carrier
complex closed-chain roots. -/
theorem finiteEvaluationClosedChainPaddedSpectrum_eq_algebraicSpectrum
    {S H : Type*} [Fintype S] [DecidableEq S]
    [Fintype H] [DecidableEq H]
    (η : Matrix S S ℂ) (E F : Matrix S H ℂ) (hη : η.IsHermitian) :
    finiteEvaluationClosedChainPaddedSpectrum (Fintype.card S) η E F =
      (complexClosedChain η E F).charpoly.roots := by
  let A := complexLocalCorrelation η E
  let B := complexLocalCorrelation η F
  let T := (finiteMatrixOperator A).toLinearMap.comp
    (finiteMatrixOperator B).toLinearMap
  let R := matrixRangeProductAction A B
  let C := complexClosedChain η E F
  let r := Module.finrank ℂ (finiteMatrixSpinSpace A)
  have hA : A.IsHermitian := by exact complexLocalCorrelation_isHermitian η E hη
  have hB : B.IsHermitian := by exact complexLocalCorrelation_isHermitian η F hη
  have hrS : r ≤ Fintype.card S := by
    dsimp [r]
    exact finiteEvaluationSpinSpace_finrank_le_card η E
  have hrH : r ≤ Fintype.card H := by
    dsimp [r, A]
    calc
      Module.finrank ℂ (finiteMatrixSpinSpace (complexLocalCorrelation η E)) ≤
          Module.finrank ℂ (EuclideanSpace ℂ H) := Submodule.finrank_le _
      _ = Fintype.card H := finrank_euclideanSpace
  have hcharR : R.charpoly =
      (finiteEvaluationClosedChain η E F).toLinearMap.charpoly := by
    change (matrixRangeProductAction A B).charpoly =
      (finiteSpinClosedChain (finiteMatrixOperator A)
        (finiteMatrixOperator B)).toLinearMap.charpoly
    exact finiteMatrixRangeProductAction_charpoly_eq_closedChain A B hA hB
  have hcharAB : T.charpoly =
      (Polynomial.X : Polynomial ℂ) ^ (Fintype.card H - r) * R.charpoly := by
    simpa [T, R, A, B, r] using charpoly_matrix_product_range_factor A B
  have hrect : (Polynomial.X : Polynomial ℂ) ^ Fintype.card S *
      (A * B).charpoly =
        (Polynomial.X : Polynomial ℂ) ^ Fintype.card H * C.charpoly := by
    simpa [A, B, C] using
      complex_charpoly_correlation_product_closed_chain η E F
  have hlin : T.charpoly = (A * B).charpoly := by
    simpa [T] using correlationProductLinearMap_charpoly A B
  have hpoly : C.charpoly =
      (Polynomial.X : Polynomial ℂ) ^ (Fintype.card S - r) * R.charpoly := by
    have heq : (Polynomial.X : Polynomial ℂ) ^ Fintype.card S *
        ((Polynomial.X : Polynomial ℂ) ^ (Fintype.card H - r) * R.charpoly) =
      (Polynomial.X : Polynomial ℂ) ^ Fintype.card H * C.charpoly := by
      calc
        _ = (Polynomial.X : Polynomial ℂ) ^ Fintype.card S * (A * B).charpoly := by
          rw [← hlin, hcharAB]
        _ = _ := hrect
    have hcancel := PolynomialHelpers.cancel_X_powers
      R.charpoly C.charpoly hrH hrS heq
    exact hcancel
  have hRne : R.charpoly ≠ 0 := (R.charpoly_monic.ne_zero)
  have hspectrum : C.charpoly.roots =
      Multiset.replicate (Fintype.card S - r) 0 + R.charpoly.roots := by
    rw [hpoly]
    exact PolynomialHelpers.roots_X_pow_mul R.charpoly hRne
  have hchainRoots :
      (finiteEvaluationClosedChain η E F).toLinearMap.charpoly.roots =
        R.charpoly.roots := by
    rw [hcharR]
  unfold finiteEvaluationClosedChainPaddedSpectrum
    linearMapAlgebraicSpectrumPadded linearMapAlgebraicSpectrum
  change (finiteEvaluationClosedChain η E F).toLinearMap.charpoly.roots +
      Multiset.replicate (Fintype.card S - r) 0 = C.charpoly.roots
  rw [hchainRoots, hspectrum]
  simp [Multiset.add_comm]

/-- On the canonical `Fin d` spin carrier, the characteristic-root theorem is
exactly the existing `algebraicSpectrum` API. -/
theorem finiteEvaluationClosedChainPaddedSpectrum_eq_algebraicSpectrum_fin
    {d : ℕ} {H : Type*} [Fintype H] [DecidableEq H]
    (η : Matrix (Fin d) (Fin d) ℂ) (E F : Matrix (Fin d) H ℂ)
    (hη : η.IsHermitian) :
    finiteEvaluationClosedChainPaddedSpectrum d η E F =
      algebraicSpectrum (complexClosedChain η E F) := by
  simpa [algebraicSpectrum] using
    finiteEvaluationClosedChainPaddedSpectrum_eq_algebraicSpectrum η E F hη

/-- Taking complex absolute values transports the padded intrinsic roots,
with their multiplicities, to the existing real root-modulus list. -/
theorem finiteEvaluationClosedChainPaddedSpectrum_moduli_eq_algebraicSpectrumModuli_fin
    {d : ℕ} {H : Type*} [Fintype H] [DecidableEq H]
    (η : Matrix (Fin d) (Fin d) ℂ) (E F : Matrix (Fin d) H ℂ)
    (hη : η.IsHermitian) :
    (finiteEvaluationClosedChainPaddedSpectrum d η E F).map
        (fun z : ℂ => ‖z‖) =
      algebraicSpectrumModuli (complexClosedChain η E F) := by
  rw [finiteEvaluationClosedChainPaddedSpectrum_eq_algebraicSpectrum_fin
    η E F hη]
  rfl

end InfoGeometry.CausalFermion
