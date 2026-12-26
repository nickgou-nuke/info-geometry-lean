/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Physics.PolarizedChiralCurvatureGram
import InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample
import InfoGeometry.Physics.GeneralizedWeilBilinear

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Physics.ChiralPeirceCurvatureGramRefinement
open InfoGeometry.Canonical
open InfoGeometry.Physics.ChiralHodgeDiracDrazinBerezinianBridge
open InfoGeometry.Physics.ChiralHodgeDrazinBerezinianLocalIndex
open InfoGeometry.Physics.PolarizedChiralCurvatureGram
open InfoGeometry.Physics.GeneralizedWeilBilinear
open ChiralHodgeDrazinTriple FiniteTomitaKuboMori ModularLogarithmicMean Matrix
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Positive susceptibility as an actual native real bilinear map. -/
def bkmBilinear (p : ι → ℝ) : Form (Matrix ι ι ℝ) where
  toFun X :=
    { toFun := kuboPair p X
      map_add' := pair_add_right p X
      map_smul' := fun a Y => by simpa [smul_eq_mul] using pair_smul_right p X Y a }
  map_add' X Y := by
    ext Z
    change kuboPair p (X+Y) Z=kuboPair p X Z+kuboPair p Y Z
    rw [kubo_pair_symm p (X+Y) Z,pair_add_right,kubo_pair_symm p Z X,kubo_pair_symm p Z Y]
  map_smul' a X := by
    ext Z
    change kuboPair p (a • X) Z=a*kuboPair p X Z
    exact pair_smul_left p X Z a

theorem bkm_bilinear_symmetric (p : ι → ℝ) (X Y : Matrix ι ι ℝ) :
    bkmBilinear p X Y=bkmBilinear p Y X := kubo_pair_symm p X Y

theorem bkm_bilinear_positive (p : ι → ℝ) (hp : ∀ i, 0 < p i)
    (X : Matrix ι ι ℝ) (hX : X≠0) : 0 < bkmBilinear p X X :=
  kubo_pair_positive p hp X hX

omit [Fintype ι] [DecidableEq ι] in
theorem kuboAction_constant (c : ℝ) (X : Matrix ι ι ℝ) :
    kuboAction (fun _ => c) X = c • X := by
  ext i j
  simp [kuboAction,logMean_same]

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Square-root factor of the BKM Gram, using only scalar positive
logarithmic means in the existing modular eigenbasis. -/
def bkmFactor (p : ι → ℝ) (F : I → Matrix ι ι ℝ) : Matrix (ι × ι) I ℝ :=
  Matrix.of fun ij a => Real.sqrt (logMean (p ij.1) (p ij.2))*F a ij.1 ij.2

omit [DecidableEq ι] [Fintype I] [DecidableEq I] in
theorem bkm_gram_factor (p : ι → ℝ) (hp : ∀ i, 0 < p i)
    (F : I → Matrix ι ι ℝ) :
    gram p F=(bkmFactor p F)ᵀ*bkmFactor p F := by
  ext a b
  change kuboPair p (F a) (F b)=( (bkmFactor p F)ᵀ*bkmFactor p F) a b
  unfold kuboPair hsPair
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro ij _
  simp only [bkmFactor,kuboAction,Matrix.of_apply,Matrix.transpose_apply]
  have h := Real.sq_sqrt (logMean_pos (a := p ij.1) (hp ij.2)).le
  calc
    _ = (Real.sqrt (logMean (p ij.1) (p ij.2)))^2 *
        (F a ij.1 ij.2 * F b ij.1 ij.2) := by rw [h]; ring
    _ = _ := by ring

omit [Fintype I] [DecidableEq I] in
/-- Actual Mathlib positive-semidefinite matrix predicate, not just
a separately supplied quadratic-form hypothesis. -/
theorem bkm_gram_posSemidef (p : ι → ℝ) (hp : ∀ i, 0 < p i)
    (F : I → Matrix ι ι ℝ) : (gram p F).PosSemidef := by
  rw [bkm_gram_factor p hp]
  have h := (Matrix.PosSemidef.one (n := ι × ι) (R := ℝ)).conjTranspose_mul_mul_same (bkmFactor p F)
  simpa only [conjTranspose_eq_transpose_of_trivial, Matrix.mul_one] using h

omit [DecidableEq ι] [DecidableEq I] in
/-- The factor is injective when the probes have injective synthesis
(in particular for a linearly independent probe family). -/
theorem bkm_gram_posDef_of_synthesis_injective (p : ι → ℝ) (hp : ∀ i, 0 < p i)
    (F : I → Matrix ι ι ℝ) (hinj : Function.Injective (synthesis F)) :
    (gram p F).PosDef := by
  rw [bkm_gram_factor p hp]
  have hfac : Function.Injective (fun v => bkmFactor p F *ᵥ v) := by
    intro v w h
    apply hinj
    ext i j
    have hh := congrFun h (i,j)
    have hpos : 0 < Real.sqrt (logMean (p i) (p j)) :=
      Real.sqrt_pos.2 (logMean_pos (a := p i) (hp j))
    have he (u : I → ℝ) : (bkmFactor p F *ᵥ u) (i,j) =
        Real.sqrt (logMean (p i) (p j)) * synthesis F u i j := by
      simp only [bkmFactor,Matrix.mulVec,dotProduct,Matrix.of_apply,synthesis,
        Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      ring
    dsimp only at hh
    rw [he v,he w] at hh
    exact mul_left_cancel₀ hpos.ne' hh
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    Matrix.PosDef.conjTranspose_mul_self (bkmFactor p F) hfac

/-- Chiral parity selection for the entire operator feature. -/
theorem feature_conjugation_parity (T : ChiralHodgeDrazinTriple ι)
    (A B : Matrix ι ι ℝ) (hA : Commute T.Γ A) (hB : Commute T.Γ B) (j : ℕ) :
    T.Γ*chiralFeature T A B j*T.Γ=
      (-1 : ℝ)^j • chiralFeature T A B j := by
  have hpow : ∀ n : ℕ, T.Γ*T.N^n=(-1 : ℝ)^n • (T.N^n*T.Γ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        T.Γ*T.N^(n+1) = (T.Γ*T.N^n)*T.N := by rw [pow_succ,mul_assoc]
        _ = (-1 : ℝ)^n • ((T.N^n*T.Γ)*T.N) := by rw [ih,Matrix.smul_mul]
        _ = (-1 : ℝ)^n • (T.N^n*(T.Γ*T.N)) := by rw [mul_assoc]
        _ = (-1 : ℝ)^n • (T.N^n * -(T.N*T.Γ)) := by rw [radical_odd T]
        _ = (-1 : ℝ)^(n+1) • (T.N^(n+1)*T.Γ) := by
          rw [Matrix.mul_neg,smul_neg,pow_succ (-1 : ℝ),mul_neg,mul_one,
            neg_smul,pow_succ T.N n,mul_assoc]
  have hΩ := curvature_even T A B hA hB
  have hQ := T.Γ_comm_Q
  unfold chiralFeature
  calc
    _ = T.Γ*T.Γ*T.peirceCurvature A B*(T.N^j*T.Q)*T.Γ := by noncomm_ring
    _ = T.peirceCurvature A B*T.N^j*T.Q*T.Γ := by
      rw [T.Γ_sq,one_mul]; noncomm_ring
    _ = T.peirceCurvature A B*T.N^j*(T.Γ*T.Q) := by rw [hQ.eq]; noncomm_ring
    _ = (-1 : ℝ)^j • (T.Γ*T.peirceCurvature A B*T.N^j*T.Q) := by
      have hc : T.N^j*T.Γ=(-1 : ℝ)^j • (T.Γ*T.N^j) := by
        rw [hpow j,smul_smul,← mul_pow]
        norm_num
      calc
        _ = T.peirceCurvature A B*(T.N^j*T.Γ)*T.Q := by noncomm_ring
        _ = T.peirceCurvature A B*((-1 : ℝ)^j • (T.Γ*T.N^j))*T.Q := by rw [hc]
        _ = _ := by
          rw [Matrix.mul_smul,Matrix.smul_mul]
          congr 1
          calc
            _ = (T.peirceCurvature A B*T.Γ)*T.N^j*T.Q := by noncomm_ring
            _ = _ := by rw [← hΩ.eq]

/-- Opposite parities are orthogonal whenever the positive pairing
is invariant under simultaneous chiral conjugation. -/
theorem parity_cross_zero (T : ChiralHodgeDrazinTriple ι)
    (A B : Matrix ι ι ℝ) (hA : Commute T.Γ A) (hB : Commute T.Γ B)
    (p : ι → ℝ)
    (hisom : ∀ X Y : Matrix ι ι ℝ,
      kuboPair p (T.Γ*X*T.Γ) (T.Γ*Y*T.Γ)=kuboPair p X Y)
    (i j : ℕ) (hpar : (-1 : ℝ)^i * (-1 : ℝ)^j= -1) :
    kuboPair p (chiralFeature T A B i) (chiralFeature T A B j)=0 := by
  have h := hisom (chiralFeature T A B i) (chiralFeature T A B j)
  rw [feature_conjugation_parity T A B hA hB i,
    feature_conjugation_parity T A B hA hB j,pair_smul_left,pair_smul_right,
    ← mul_assoc,hpar,neg_one_mul] at h
  exact eq_zero_of_neg_eq h

end InfoGeometry.Physics.ChiralPeirceCurvatureGramRefinement
