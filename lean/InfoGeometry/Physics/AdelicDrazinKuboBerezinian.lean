/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Arithmetic.SmithAdelicSynthesisHeight
import InfoGeometry.Canonical.FaithfulModularDrazin

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Physics.AdelicDrazinKuboBerezinian
open InfoGeometry.Arithmetic.IntegralDeterminantalIdeal
open InfoGeometry.Arithmetic.SmithAdelicSynthesisHeight
open InfoGeometry.Canonical.FaithfulModularDrazin
open InfoGeometry.Canonical.ModularLogarithmicMean
open InfoGeometry.Canonical.DrazinPeirceSpectralResolvent
open Matrix
open scoped BigOperators

variable {n : Type*} [Fintype n] [DecidableEq n]

def realMatrix {m n : Type*} (A : Matrix m n ℤ) : Matrix m n ℝ :=
  A.map (Int.castRingHom ℝ)

theorem realMatrix_det (A : Matrix n n ℤ) :
    (realMatrix A).det=(A.det : ℝ) :=
  ((Int.castRingHom ℝ).map_det A).symm

def detIndex (A : Matrix n n ℤ) : ℕ := A.det.natAbs
def detHeight (A : Matrix n n ℤ) : ℝ := height (detIndex A)

theorem detHeight_eq_log_det (A : Matrix n n ℤ) :
    detHeight A=Real.log (realMatrix A).det := by
  unfold detHeight height detIndex
  rw [realMatrix_det, ← Real.log_abs]
  simp

theorem detIndex_mul (A B : Matrix n n ℤ) :
    detIndex (A*B)=detIndex A*detIndex B := by
  simp [detIndex,Matrix.det_mul,Int.natAbs_mul]

theorem detHeight_add (A B : Matrix n n ℤ) (ha : detIndex A≠0) (hb : detIndex B≠0) :
    detHeight (A*B)=detHeight A+detHeight B := by
  unfold detHeight
  rw [detIndex_mul,height_mul _ _ ha hb]

def gram (K S : Matrix n n ℝ) : Matrix n n ℝ := S.transpose*K*S

theorem gram_det (K S : Matrix n n ℝ) : (gram K S).det=S.det^2*K.det := by
  simp only [gram,Matrix.det_mul,Matrix.det_transpose]
  ring

/-- Finite-dimensional determinant volume with the integral lattice loss.
Real.log is total in Lean, hence both nonzero assumptions are essential
for the intended geometric logarithm. -/
theorem gram_logdet_adelic (K : Matrix n n ℝ) (A : Matrix n n ℤ)
    (hK : K.det≠0) (hA : A.det≠0) :
    Real.log (gram K (realMatrix A)).det =
      2*primeBudget (detIndex A)+Real.log K.det := by
  have ha : (realMatrix A).det≠0 := by
    rw [realMatrix_det]
    exact_mod_cast hA
  rw [gram_det,Real.log_mul (pow_ne_zero _ ha) hK,Real.log_pow,
    ← detHeight_eq_log_det,detHeight,height_primeBudget]
  norm_num

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem kubo_det_positive (p : ι → ℝ) (hp : ∀ i,0<p i) :
    0<(kuboMatrix p).det := by
  rw [kuboMatrix,Matrix.det_diagonal]
  exact Finset.prod_pos (fun i _ => logMean_pos (a := p i.1) (hp i.2))

/-- The arithmetic determinant correction is added to the *regularized*
modular response, including the zero-frequency centralizer. -/
theorem drazin_kubo_adelic (p : ι → ℝ) (hp : ∀ i,0<p i)
    (A : Matrix (Mode ι) (Mode ι) ℤ) (hA : A.det≠0) :
    let K := rightWeight p *
      ((generatorDrazin p).inverse*(delta p-1)+(generatorDrazin p).radical)
    Real.log (gram K (realMatrix A)).det =
      2*primeBudget (detIndex A)+Real.log (kuboMatrix p).det := by
  dsimp only
  rw [← kubo_drazin_correspondence]
  exact gram_logdet_adelic _ A (ne_of_gt (kubo_det_positive p hp)) hA

/-- A nonzero integer determinant is a certificate of real injectivity,
even when some of its prime reductions lose rank. -/
theorem real_synthesis_injective (A : Matrix n n ℤ) (ha : A.det≠0) :
    Function.Injective (realMatrix A).mulVecLin := by
  have h : (realMatrix A).det≠0 := by
    rw [realMatrix_det]
    exact_mod_cast ha
  exact Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))

/-- Rectangular full-column rank is certified by one nonzero maximal minor. -/
theorem real_synthesis_injective_of_minor {m : Type*} [Fintype m] (k : ℕ)
    (A : Matrix m (Fin k) ℤ) (r : Fin k → m)
    (h : (A.submatrix r id).det≠0) :
    Function.Injective (realMatrix A).mulVecLin := by
  intro x y he
  apply real_synthesis_injective (A.submatrix r id) h
  funext i
  exact congrFun he (r i)

/-- Positive/negative graded determinant volumes. This is the even
block-diagonal Berezinian, not an ungraded determinant. -/
def logBer {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (Gp : Matrix α α ℝ) (Gm : Matrix β β ℝ) : ℝ :=
  Real.log Gp.det-Real.log Gm.det

private lemma real_log_ber_arith (a b c d : ℝ) :
    (2 * b + a) - (2 * d + c) = (a - c) + 2 * (b - d) := by
  ring

theorem logBer_adelic {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    (Kp : Matrix α α ℝ) (Km : Matrix β β ℝ)
    (Ap : Matrix α α ℤ) (Am : Matrix β β ℤ)
    (hp : Kp.det≠0) (hm : Km.det≠0) (hAp : Ap.det≠0) (hAm : Am.det≠0) :
    logBer (gram Kp (realMatrix Ap)) (gram Km (realMatrix Am)) =
      logBer Kp Km+2*(primeBudget (detIndex Ap)-primeBudget (detIndex Am)) := by
  unfold logBer
  rw [gram_logdet_adelic Kp Ap hp hAp, gram_logdet_adelic Km Am hm hAm]
  exact real_log_ber_arith (Real.log Kp.det) (primeBudget (detIndex Ap))
    (Real.log Km.det) (primeBudget (detIndex Am))

/-- A change of fixed integral lattice produces a constant additive
log-volume correction; differentiating a parameterized constant-index
family cannot produce a new smooth curvature term. -/
theorem logBer_relative (h : ℝ → ℝ) (c : ℝ) (t : ℝ) (dh : ℝ)
    (hh : HasDerivAt h dh t) :
    HasDerivAt (fun x => h x+c) dh t := by
  simpa using hh.add_const c

end InfoGeometry.Physics.AdelicDrazinKuboBerezinian
