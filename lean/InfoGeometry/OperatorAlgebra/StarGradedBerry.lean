/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge
import Mathlib.Algebra.Star.Basic
import Mathlib.Tactic.NoncommRing

set_option autoImplicit false

/-!
# Candidate star-compatible differential layer for Berry curvature

This candidate extends the repository's existing `GradedDGA` owner with the
graded star differential law. It records the algebraic obstruction caused by
the naive ungraded law and derives the Krein-adjoint Berry identities under
explicit evenness and flatness hypotheses.
-/

namespace InfoGeometry.OperatorAlgebra.StarGradedBerry

open InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge

variable {R : Type*} [Ring R] [StarRing R]

/-! The `2 × 2` matrix carrier is noncommutative when its coefficient ring is
nontrivial. The witness is conditional and leaves the base ring hypothesis explicit. -/
theorem fin2_matrix_noncomm_exists {A : Type*} [Ring A] [Nontrivial A] :
    ∃ X Y : Matrix (Fin 2) (Fin 2) A, X * Y ≠ Y * X := by
  let X : Matrix (Fin 2) (Fin 2) A := !![(0 : A), 1; 0, 0]
  let Y : Matrix (Fin 2) (Fin 2) A := !![0, 0; 1, 0]
  refine ⟨X, Y, ?_⟩
  intro h
  have h00 := congrFun (congrFun h 0) 0
  have h0 : (0 : A) = 1 := by
    simpa [X, Y, Matrix.mul_apply, Fin.sum_univ_two] using h00.symm
  exact zero_ne_one h0

def realMat2E01 : Matrix (Fin 2) (Fin 2) ℝ := !![(0 : ℝ), 1; 0, 0]

def realMat2E10 : Matrix (Fin 2) (Fin 2) ℝ := !![(0 : ℝ), 0; 1, 0]

theorem real_matrix_noncomm_witness :
    realMat2E01 * realMat2E10 ≠ realMat2E10 * realMat2E01 := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  norm_num [realMat2E01, realMat2E10, Matrix.mul_apply, Fin.sum_univ_two] at h00

/-! Star compatibility is stated as laws on the explicit grading and
differential operations. The carrier itself is only a pair of existing Mathlib
operation types. -/
def starLaws {R : Type*} [Ring R] [StarRing R]
    (D : (R ≃+* R) × (R →+ R)) : Prop :=
  (∀ x, D.1 (star x) = star (D.1 x)) ∧
  (∀ x, D.2 (star x) = star (D.2 (D.1 x)))

def gradedLaws {R : Type*} [Ring R] (D : (R ≃+* R) × (R →+ R)) : Prop :=
  (∀ x, D.1 (D.1 x) = x) ∧
  (∀ x, D.2 (D.2 x) = 0) ∧
  (∀ x y, D.2 (x * y) = D.2 x * y + D.1 x * D.2 y) ∧
  (∀ x, D.1 (D.2 x) = -(D.2 (D.1 x)))

/-- Concrete star-compatible model on `M₂(ℝ)`, using the existing central-skew
curved DGA. The odd generator is skew-adjoint, and the grading is conjugation
by the self-adjoint involution `gammaCut2`. -/
noncomputable def centralSkewMat2StarGradedDGA :
    (Matrix (Fin 2) (Fin 2) ℝ ≃+* Matrix (Fin 2) (Fin 2) ℝ) ×
      (Matrix (Fin 2) (Fin 2) ℝ →+ Matrix (Fin 2) (Fin 2) ℝ) :=
  InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.centralSkewMat2GradedOps

theorem centralSkewMat2StarGradedDGA_starLaws :
    starLaws centralSkewMat2StarGradedDGA := by
  constructor
  · intro x
    change InfoGeometry.Canonical.CurvedZ2GradedDGA.centralSkewMat2DGA.parity
        (star x) = star
          (InfoGeometry.Canonical.CurvedZ2GradedDGA.centralSkewMat2DGA.parity x)
    have hΓstar : star InfoGeometry.Algebra.GradedNullconeAlgebra.gammaCut2 =
        InfoGeometry.Algebra.GradedNullconeAlgebra.gammaCut2 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [InfoGeometry.Algebra.GradedNullconeAlgebra.gammaCut2,
          Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
    simp only [InfoGeometry.Canonical.CurvedZ2GradedDGA.centralSkewMat2DGA,
      InfoGeometry.Canonical.CurvedZ2GradedDGA.CurvedZ2GradedDGA.ofParityConj_parity,
      InfoGeometry.Algebra.GradedNullconeAlgebra.parityConj_apply,
      star_mul, hΓstar, mul_assoc]
  · intro x
    change InfoGeometry.Canonical.CurvedZ2GradedDGA.centralSkewMat2DGA.diff (star x) =
      star (InfoGeometry.Canonical.CurvedZ2GradedDGA.centralSkewMat2DGA.diff
        (InfoGeometry.Canonical.CurvedZ2GradedDGA.centralSkewMat2DGA.parity x))
    have hΓstar : star InfoGeometry.Algebra.GradedNullconeAlgebra.gammaCut2 =
        InfoGeometry.Algebra.GradedNullconeAlgebra.gammaCut2 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [InfoGeometry.Algebra.GradedNullconeAlgebra.gammaCut2,
          Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
    have hFstar : star InfoGeometry.Algebra.GradedNullconeAlgebra.gammaSkew2 =
        -InfoGeometry.Algebra.GradedNullconeAlgebra.gammaSkew2 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [InfoGeometry.Algebra.GradedNullconeAlgebra.gammaSkew2,
          Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
    have hΓ2 : InfoGeometry.Algebra.GradedNullconeAlgebra.gammaCut2 *
        InfoGeometry.Algebra.GradedNullconeAlgebra.gammaCut2 = 1 :=
      InfoGeometry.Algebra.GradedNullconeAlgebra.cl11_atom_laws.1
    simp only [InfoGeometry.Canonical.CurvedZ2GradedDGA.centralSkewMat2DGA,
      InfoGeometry.Canonical.CurvedZ2GradedDGA.CurvedZ2GradedDGA.ofParityConj_parity,
      InfoGeometry.Canonical.CurvedZ2GradedDGA.CurvedZ2GradedDGA.ofParityConj_oddGen,
      InfoGeometry.Canonical.CurvedZ2GradedDGA.CurvedZ2GradedDGA.diff_apply,
      InfoGeometry.Algebra.GradedNullconeAlgebra.parityConj_apply]
    calc
      InfoGeometry.Algebra.GradedNullconeAlgebra.gammaSkew2 * star x -
          InfoGeometry.Algebra.GradedNullconeAlgebra.gammaCut2 * star x *
            InfoGeometry.Algebra.GradedNullconeAlgebra.gammaCut2 *
              InfoGeometry.Algebra.GradedNullconeAlgebra.gammaSkew2
        = InfoGeometry.Algebra.GradedNullconeAlgebra.gammaSkew2 * star x -
            InfoGeometry.Algebra.GradedNullconeAlgebra.gammaCut2 * star x *
              InfoGeometry.Algebra.GradedNullconeAlgebra.gammaCut2 *
                InfoGeometry.Algebra.GradedNullconeAlgebra.gammaSkew2 := rfl
      _ = star (InfoGeometry.Algebra.GradedNullconeAlgebra.gammaSkew2 *
            (InfoGeometry.Algebra.GradedNullconeAlgebra.gammaCut2 * x *
              InfoGeometry.Algebra.GradedNullconeAlgebra.gammaCut2) -
            (InfoGeometry.Algebra.GradedNullconeAlgebra.gammaCut2 *
              (InfoGeometry.Algebra.GradedNullconeAlgebra.gammaCut2 * x *
                InfoGeometry.Algebra.GradedNullconeAlgebra.gammaCut2) *
              InfoGeometry.Algebra.GradedNullconeAlgebra.gammaCut2) *
              InfoGeometry.Algebra.GradedNullconeAlgebra.gammaSkew2) := by
          have hinv : InfoGeometry.Algebra.GradedNullconeAlgebra.gammaCut2 *
              (InfoGeometry.Algebra.GradedNullconeAlgebra.gammaCut2 * x *
                InfoGeometry.Algebra.GradedNullconeAlgebra.gammaCut2) *
              InfoGeometry.Algebra.GradedNullconeAlgebra.gammaCut2 = x := by
            calc
              InfoGeometry.Algebra.GradedNullconeAlgebra.gammaCut2 *
                  (InfoGeometry.Algebra.GradedNullconeAlgebra.gammaCut2 * x *
                    InfoGeometry.Algebra.GradedNullconeAlgebra.gammaCut2) *
                  InfoGeometry.Algebra.GradedNullconeAlgebra.gammaCut2
                = (InfoGeometry.Algebra.GradedNullconeAlgebra.gammaCut2 *
                    InfoGeometry.Algebra.GradedNullconeAlgebra.gammaCut2) * x *
                  (InfoGeometry.Algebra.GradedNullconeAlgebra.gammaCut2 *
                    InfoGeometry.Algebra.GradedNullconeAlgebra.gammaCut2) := by noncomm_ring
              _ = 1 * x * 1 := by rw [hΓ2]
              _ = x := by noncomm_ring
          rw [hinv, star_sub, star_mul, star_mul, star_mul, star_mul, hΓstar, hFstar]
          noncomm_ring

/-- The naive ungraded differential-star law makes `(d P)²` two-torsion for every even `P`.
Only when `P` is also idempotent does the owner Berry-curvature identity identify this square
with the curvature of `grassmannConn P`. -/
theorem ungraded_d_star_forces_two_torsion
    (D : (R ≃+* R) × (R →+ R))
    (hD : InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.GradedDGA.GradedLaws D)
    (hε_star : ∀ x, D.1 (star x) = star (D.1 x))
    (hbad : ∀ x, D.2 (star x) = star (D.2 x))
    (P : R) (heven : D.1 P = P) :
    D.2 P * D.2 P + D.2 P * D.2 P = 0 := by
  have h1 : D.2 (star (P * D.2 P)) = star (D.2 P * D.2 P) := by
    rw [hbad, hD.2.2.1, heven, hD.2.1, mul_zero, add_zero]
  have h2 : D.2 (star (P * D.2 P)) = -(star (D.2 P * D.2 P)) := by
    rw [star_mul, hD.2.2.1, hbad (D.2 P), hD.2.1, star_zero, zero_mul, zero_add,
      hε_star, hD.2.2.2, heven, star_neg, hbad P, neg_mul, ← star_mul]
  have hstar : star (D.2 P * D.2 P) = -(star (D.2 P * D.2 P)) := h1.symm.trans h2
  have hneg : D.2 P * D.2 P = -(D.2 P * D.2 P) := by
    simpa [star_neg, star_star] using congr_arg star hstar
  have hzero := congr_arg (· + D.2 P * D.2 P) hneg
  rwa [neg_add_cancel] at hzero

/-- `kreinAdj J X = J⁻¹ X* J`. -/
def kreinAdj (J : Rˣ) (X : R) : R :=
  ((J⁻¹ : Rˣ) : R) * star X * (J : R)

theorem kreinAdj_mul (J : Rˣ) (X Y : R) :
    kreinAdj J (X * Y) = kreinAdj J Y * kreinAdj J X := by
  unfold kreinAdj
  calc
    ((J⁻¹ : Rˣ) : R) * star (X * Y) * (J : R) =
        ((J⁻¹ : Rˣ) : R) * star Y * ((J : R) * ((J⁻¹ : Rˣ) : R)) * star X * (J : R) := by
          rw [star_mul, Units.mul_inv]
          noncomm_ring
    _ = (((J⁻¹ : Rˣ) : R) * star Y * (J : R)) *
          (((J⁻¹ : Rˣ) : R) * star X * (J : R)) := by noncomm_ring

theorem kreinAdj_add (J : Rˣ) (X Y : R) :
    kreinAdj J (X + Y) = kreinAdj J X + kreinAdj J Y := by
  unfold kreinAdj
  rw [star_add]
  noncomm_ring

theorem kreinAdj_sub (J : Rˣ) (X Y : R) :
    kreinAdj J (X - Y) = kreinAdj J X - kreinAdj J Y := by
  unfold kreinAdj
  rw [star_sub]
  noncomm_ring

theorem kreinAdj_neg (J : Rˣ) (X : R) :
    kreinAdj J (-X) = -(kreinAdj J X) := by
  unfold kreinAdj
  rw [star_neg]
  noncomm_ring

namespace StarGradedDGA

theorem d_star_of_even (D : (R ≃+* R) × (R →+ R)) (hStar : starLaws D)
    {x : R} (hx : D.1 x = x) :
    D.2 (star x) = star (D.2 x) := by
  rw [hStar.2, hx]

theorem d_star_of_odd (D : (R ≃+* R) × (R →+ R)) (hStar : starLaws D)
    {x : R} (hx : D.1 x = -x) :
    D.2 (star x) = -(star (D.2 x)) := by
  rw [hStar.2, hx, map_neg, star_neg]

/-- Euclidean star transformation of the Grassmann connection and curvature
for an even element. -/
theorem star_grassmannConn_and_curvature
    (D : (R ≃+* R) × (R →+ R))
    (hD : InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.GradedDGA.GradedLaws D)
    (hStar : starLaws D) (P : R) (hP : D.1 P = P) :
    D.2 (star P) = star (D.2 P) ∧
    InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.GradedDGA.grassmannConn D (star P) =
      -(star (InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.GradedDGA.grassmannConn D P)) ∧
    InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.GradedDGA.curvature D
        (InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.GradedDGA.grassmannConn D (star P)) =
      star (InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.GradedDGA.curvature D
        (InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.GradedDGA.grassmannConn D P)) := by
  have hd : D.2 (star P) = star (D.2 P) := d_star_of_even D hStar hP
  have hω : InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.GradedDGA.grassmannConn D (star P) =
      -(star (InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.GradedDGA.grassmannConn D P)) := by
    unfold InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.GradedDGA.grassmannConn
    rw [hd, star_sub, star_mul, star_mul]
    noncomm_ring
  have hωodd : D.1 (InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.GradedDGA.grassmannConn D P) =
      -(InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.GradedDGA.grassmannConn D P) := by
    unfold InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.GradedDGA.grassmannConn
    have hdodd : D.1 (D.2 P) = -(D.2 P) := by rw [hD.2.2.2, hP]
    rw [map_sub, map_mul, map_mul, hP, hdodd]
    noncomm_ring
  have hF : InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.GradedDGA.curvature D
      (InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.GradedDGA.grassmannConn D (star P)) =
      star (InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.GradedDGA.curvature D
        (InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.GradedDGA.grassmannConn D P)) := by
    unfold InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.GradedDGA.curvature
    rw [hω, map_neg, d_star_of_odd D hStar hωodd, neg_neg, neg_mul_neg, star_add, star_mul]
  exact ⟨hd, hω, hF⟩

/-- The Krein adjoint differential law requires an even, flat metric unit. -/
theorem d_kreinAdj
    (D : (R ≃+* R) × (R →+ R))
    (hD : InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.GradedDGA.GradedLaws D)
    (hStar : starLaws D) (J : Rˣ)
    (hJ_even : D.1 (J : R) = (J : R))
    (hJ_flat : D.2 (J : R) = 0) (X : R) :
    D.2 (kreinAdj J X) = kreinAdj J (D.2 (D.1 X)) := by
  have hJinv_even :=
    InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.GradedDGA.ε_inv_of_even D J hJ_even
  have hJinv_flat : D.2 ((J⁻¹ : Rˣ) : R) = 0 := by
    rw [InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.GradedDGA.d_inv_of_even D hD J hJ_even,
      hJ_flat, mul_zero, zero_mul, neg_zero]
  unfold kreinAdj
  rw [hD.2.2.1, hJ_flat, mul_zero, add_zero, hD.2.2.1,
    hJinv_flat, zero_mul, zero_add, hJinv_even, hStar.2]

/-- Krein-adjoint transformation of the Berry connection and curvature of an
even element, when the metric is flat and even. -/
theorem kreinAdj_grassmannConn_and_curvature
    (D : (R ≃+* R) × (R →+ R))
    (hD : InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.GradedDGA.GradedLaws D)
    (hStar : starLaws D) (J : Rˣ)
    (hJ_even : D.1 (J : R) = (J : R))
    (hJ_flat : D.2 (J : R) = 0)
    (P : R) (hP : D.1 P = P) :
    D.2 (kreinAdj J P) = kreinAdj J (D.2 P) ∧
    InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.GradedDGA.grassmannConn D (kreinAdj J P) =
      -(kreinAdj J (InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.GradedDGA.grassmannConn D P)) ∧
    InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.GradedDGA.curvature D
        (InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.GradedDGA.grassmannConn D (kreinAdj J P)) =
      kreinAdj J (InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.GradedDGA.curvature D
        (InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.GradedDGA.grassmannConn D P)) := by
  have hdp : D.2 (kreinAdj J P) = kreinAdj J (D.2 P) := by
    rw [d_kreinAdj D hD hStar J hJ_even hJ_flat, hP]
  have hω : InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.GradedDGA.grassmannConn D (kreinAdj J P) =
      -(kreinAdj J (InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.GradedDGA.grassmannConn D P)) := by
    unfold InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.GradedDGA.grassmannConn
    rw [hdp]
    calc
      kreinAdj J P * kreinAdj J (D.2 P) - kreinAdj J (D.2 P) * kreinAdj J P =
        kreinAdj J (D.2 P * P) - kreinAdj J (P * D.2 P) := by
            rw [← kreinAdj_mul, ← kreinAdj_mul]
      _ = -(kreinAdj J (P * D.2 P - D.2 P * P)) := by
        unfold kreinAdj
        rw [star_sub]
        noncomm_ring
  have hωodd : D.1 (InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.GradedDGA.grassmannConn D P) =
        -(InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.GradedDGA.grassmannConn D P) := by
    unfold InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.GradedDGA.grassmannConn
    have hdodd : D.1 (D.2 P) = -(D.2 P) := by rw [hD.2.2.2, hP]
    rw [map_sub, map_mul, map_mul, hP, hdodd]
    noncomm_ring
  have hF : InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.GradedDGA.curvature D
      (InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.GradedDGA.grassmannConn D (kreinAdj J P)) =
        kreinAdj J (InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.GradedDGA.curvature D
          (InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.GradedDGA.grassmannConn D P)) := by
    unfold InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.GradedDGA.curvature
    rw [hω, map_neg, d_kreinAdj D hD hStar J hJ_even hJ_flat, hωodd, map_neg,
      kreinAdj_neg, neg_neg, neg_mul_neg, ← kreinAdj_mul, ← kreinAdj_add]
  exact ⟨hdp, hω, hF⟩

/-- Entrywise lift of the explicit grading and differential operations to finite
square matrices. The algebraic and star laws are supplied separately. -/
def liftBlock2 (D : (R ≃+* R) × (R →+ R)) :
    (Matrix (Fin 2) (Fin 2) R ≃+* Matrix (Fin 2) (Fin 2) R) ×
      (Matrix (Fin 2) (Fin 2) R →+ Matrix (Fin 2) (Fin 2) R) :=
  InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.GradedDGA.liftBlock2 D

theorem liftBlock2_gradedLaws (D : (R ≃+* R) × (R →+ R))
    (hD : InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.GradedDGA.GradedLaws D) :
    InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.GradedDGA.GradedLaws (liftBlock2 D) :=
  InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.GradedDGA.liftBlock2_laws D hD

theorem liftBlock2_starLaws (D : (R ≃+* R) × (R →+ R))
    (hStar : starLaws D) :
    starLaws (liftBlock2 D) := by
  constructor
  · intro M
    ext i j
    simp [liftBlock2, GradedDGA.liftBlock2, Matrix.star_eq_conjTranspose, hStar.1]
  · intro M
    ext i j
    simp [liftBlock2, GradedDGA.liftBlock2, Matrix.star_eq_conjTranspose, hStar.2]

end StarGradedDGA

namespace PinBerryTransport

open InfoGeometry.OperatorAlgebra.TomitaMobiusKreinR3Bridge

variable {A : Type*} [Ring A] [StarRing A]

private def berryEps : Matrix (Fin 2) (Fin 2) A := !![(1 : A), 0; 0, -1]
private def berryK : Matrix (Fin 2) (Fin 2) A := !![(0 : A), 1; -1, 0]
private def berryS : Matrix (Fin 2) (Fin 2) A := !![(0 : A), 1; 1, 0]

private def pinPlusUnit (A : Type*) [Ring A] : (Matrix (Fin 2) (Fin 2) A)ˣ where
  val := berryEps
  inv := berryEps
  val_inv := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [berryEps, Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [berryEps, Matrix.mul_apply, Fin.sum_univ_two]

private def pinMinusUnit (A : Type*) [Ring A] : (Matrix (Fin 2) (Fin 2) A)ˣ where
  val := berryK
  inv := -berryK
  val_inv := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [berryK, Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [berryK, Matrix.mul_apply, Fin.sum_univ_two]

private def sheetSwapUnit (A : Type*) [Ring A] : (Matrix (Fin 2) (Fin 2) A)ˣ where
  val := berryS
  inv := berryS
  val_inv := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [berryS, Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [berryS, Matrix.mul_apply, Fin.sum_univ_two]

/-- For an arbitrary matrix, the differential, Grassmann connection expression, and curvature
expression are covariant under conjugation by the constant Pin⁺ matrix. This theorem does not
assert that the input is a projector. -/
theorem pinPlus_conjugation_covariant (D : (A ≃+* A) × (A →+ A))
    (hD : InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.GradedDGA.GradedLaws D)
    (P : Matrix (Fin 2) (Fin 2) A) :
    let D₂ := StarGradedDGA.liftBlock2 D
    let ω := InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.GradedDGA.grassmannConn D₂
    let F := InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.GradedDGA.curvature D₂
    let P' := berryEps * P * berryEps
    D₂.2 P' = berryEps * D₂.2 P * berryEps ∧
    ω P' = berryEps * ω P * berryEps ∧
    F (ω P') = berryEps * F (ω P) * berryEps := by
  let D₂ := StarGradedDGA.liftBlock2 D
  have heven : D₂.1 (↑(pinPlusUnit A) : Matrix (Fin 2) (Fin 2) A) =
      (↑(pinPlusUnit A) : Matrix (Fin 2) (Fin 2) A) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [D₂, StarGradedDGA.liftBlock2, GradedDGA.liftBlock2, pinPlusUnit, berryEps]
  have hD₂ : InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.GradedDGA.GradedLaws D₂ :=
    GradedDGA.liftBlock2_laws D hD
  have hflat : D₂.2 (↑(pinPlusUnit A) : Matrix (Fin 2) (Fin 2) A) = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [D₂, StarGradedDGA.liftBlock2, GradedDGA.liftBlock2, pinPlusUnit, berryEps,
        GradedDGA.d_one D hD]
  have h := InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.GradedDGA.grassmannConn_conj_of_flat_even
    D₂ hD₂ (pinPlusUnit A) heven hflat P
  change D₂.2 (berryEps * P * berryEps) = berryEps * D₂.2 P * berryEps ∧
    GradedDGA.grassmannConn D₂ (berryEps * P * berryEps) =
      berryEps * GradedDGA.grassmannConn D₂ P * berryEps ∧
    GradedDGA.curvature D₂ (GradedDGA.grassmannConn D₂ (berryEps * P * berryEps)) =
      berryEps * GradedDGA.curvature D₂ (GradedDGA.grassmannConn D₂ P) * berryEps at h
  exact h

/-- For an arbitrary matrix, the differential, Grassmann connection expression, and curvature
expression are covariant under conjugation by the constant Pin⁻ matrix. -/
theorem pinMinus_conjugation_covariant (D : (A ≃+* A) × (A →+ A))
    (hD : InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.GradedDGA.GradedLaws D)
    (P : Matrix (Fin 2) (Fin 2) A) :
    let D₂ := StarGradedDGA.liftBlock2 D
    let ω := InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.GradedDGA.grassmannConn D₂
    let F := InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.GradedDGA.curvature D₂
    let P' := berryK * P * (-berryK)
    D₂.2 P' = berryK * D₂.2 P * (-berryK) ∧
    ω P' = berryK * ω P * (-berryK) ∧
    F (ω P') = berryK * F (ω P) * (-berryK) := by
  let D₂ := StarGradedDGA.liftBlock2 D
  have heven : D₂.1 (↑(pinMinusUnit A) : Matrix (Fin 2) (Fin 2) A) =
      (↑(pinMinusUnit A) : Matrix (Fin 2) (Fin 2) A) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [D₂, StarGradedDGA.liftBlock2, GradedDGA.liftBlock2, pinMinusUnit, berryK]
  have hD₂ : InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.GradedDGA.GradedLaws D₂ :=
    GradedDGA.liftBlock2_laws D hD
  have hflat : D₂.2 (↑(pinMinusUnit A) : Matrix (Fin 2) (Fin 2) A) = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [D₂, StarGradedDGA.liftBlock2, GradedDGA.liftBlock2, pinMinusUnit, berryK,
        GradedDGA.d_one D hD]
  have h := InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.GradedDGA.grassmannConn_conj_of_flat_even
    D₂ hD₂ (pinMinusUnit A) heven hflat P
  change D₂.2 (berryK * P * (-berryK)) = berryK * D₂.2 P * (-berryK) ∧
    GradedDGA.grassmannConn D₂ (berryK * P * (-berryK)) =
      berryK * GradedDGA.grassmannConn D₂ P * (-berryK) ∧
    GradedDGA.curvature D₂ (GradedDGA.grassmannConn D₂ (berryK * P * (-berryK))) =
      berryK * GradedDGA.curvature D₂ (GradedDGA.grassmannConn D₂ P) * (-berryK) at h
  exact h

/-- For an arbitrary matrix, the differential, Grassmann connection expression, and curvature
expression are covariant under conjugation by the constant sheet-swap matrix. -/
theorem sheetSwap_conjugation_covariant (D : (A ≃+* A) × (A →+ A))
    (hD : InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.GradedDGA.GradedLaws D)
    (P : Matrix (Fin 2) (Fin 2) A) :
    let D₂ := StarGradedDGA.liftBlock2 D
    let ω := InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.GradedDGA.grassmannConn D₂
    let F := InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.GradedDGA.curvature D₂
    let P' := berryS * P * berryS
    D₂.2 P' = berryS * D₂.2 P * berryS ∧
    ω P' = berryS * ω P * berryS ∧
    F (ω P') = berryS * F (ω P) * berryS := by
  let D₂ := StarGradedDGA.liftBlock2 D
  have heven : D₂.1 (↑(sheetSwapUnit A) : Matrix (Fin 2) (Fin 2) A) =
      (↑(sheetSwapUnit A) : Matrix (Fin 2) (Fin 2) A) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [D₂, StarGradedDGA.liftBlock2, GradedDGA.liftBlock2, sheetSwapUnit, berryS]
  have hD₂ : InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.GradedDGA.GradedLaws D₂ :=
    GradedDGA.liftBlock2_laws D hD
  have hflat : D₂.2 (↑(sheetSwapUnit A) : Matrix (Fin 2) (Fin 2) A) = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [D₂, StarGradedDGA.liftBlock2, GradedDGA.liftBlock2, sheetSwapUnit, berryS,
        GradedDGA.d_one D hD]
  have h := InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.GradedDGA.grassmannConn_conj_of_flat_even
    D₂ hD₂ (sheetSwapUnit A) heven hflat P
  change D₂.2 (berryS * P * berryS) = berryS * D₂.2 P * berryS ∧
    GradedDGA.grassmannConn D₂ (berryS * P * berryS) =
      berryS * GradedDGA.grassmannConn D₂ P * berryS ∧
    GradedDGA.curvature D₂ (GradedDGA.grassmannConn D₂ (berryS * P * berryS)) =
      berryS * GradedDGA.curvature D₂ (GradedDGA.grassmannConn D₂ P) * berryS at h
  exact h

/-- If a matrix is fixed by the Pin⁺ adjoint action, its Berry connection and
curvature are fixed by the same action. -/
theorem pinPlus_fixed_matrix_berry (D : (A ≃+* A) × (A →+ A))
    (hD : InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.GradedDGA.GradedLaws D)
    (P : Matrix (Fin 2) (Fin 2) A)
    (hfix : berryEps * P * berryEps = P) :
    let D₂ := StarGradedDGA.liftBlock2 D
    let ω := InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.GradedDGA.grassmannConn D₂ P
    let F := InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.GradedDGA.curvature D₂ ω
    ω = berryEps * ω * berryEps ∧ F = berryEps * F * berryEps := by
  have h := pinPlus_conjugation_covariant D hD P
  rw [hfix] at h
  exact ⟨h.2.1, h.2.2⟩

/-- If a matrix is fixed by the Pin⁻ adjoint action, its Berry connection and
curvature are fixed by the same action. -/
theorem pinMinus_fixed_matrix_berry (D : (A ≃+* A) × (A →+ A))
    (hD : InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.GradedDGA.GradedLaws D)
    (P : Matrix (Fin 2) (Fin 2) A)
    (hfix : berryK * P * (-berryK) = P) :
    let D₂ := StarGradedDGA.liftBlock2 D
    let ω := InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.GradedDGA.grassmannConn D₂ P
    let F := InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.GradedDGA.curvature D₂ ω
    ω = berryK * ω * (-berryK) ∧ F = berryK * F * (-berryK) := by
  have h := pinMinus_conjugation_covariant D hD P
  rw [hfix] at h
  exact ⟨h.2.1, h.2.2⟩

/-- If a matrix is fixed by the sheet-swap adjoint action, its Berry connection
and curvature are fixed by the same action. -/
theorem sheetSwap_fixed_matrix_berry (D : (A ≃+* A) × (A →+ A))
    (hD : InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.GradedDGA.GradedLaws D)
    (P : Matrix (Fin 2) (Fin 2) A)
    (hfix : berryS * P * berryS = P) :
    let D₂ := StarGradedDGA.liftBlock2 D
    let ω := InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.GradedDGA.grassmannConn D₂ P
    let F := InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.GradedDGA.curvature D₂ ω
    ω = berryS * ω * berryS ∧ F = berryS * F * berryS := by
  have h := sheetSwap_conjugation_covariant D hD P
  rw [hfix] at h
  exact ⟨h.2.1, h.2.2⟩

/-- On the affine `Pin⁺` fixed locus `-z = z`, the canonical Krein
Grassmann projector is fixed by `Ad_ε`; its Berry connection and curvature
therefore lie in the `Ad_ε`-fixed subalgebra. -/
theorem grassmannProjector_pinPlus_fixed_locus (D : (A ≃+* A) × (A →+ A))
    (hD : InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.GradedDGA.GradedLaws D)
    (z : A) (nU : Aˣ)
    (hnU : (nU : A) =
      InfoGeometry.OperatorAlgebra.TomitaMobiusKreinR3Bridge.hermKernel
        (berryEps : Matrix (Fin 2) (Fin 2) A) z z)
    (hfix : -z = z) :
    let D₂ := StarGradedDGA.liftBlock2 D
    let P : Matrix (Fin 2) (Fin 2) A :=
      InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.grassmannProjector
        berryEps z nU
    let ω := InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.GradedDGA.grassmannConn D₂ P
    let F := InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.GradedDGA.curvature D₂ ω
    ω = berryEps * ω * berryEps ∧ F = berryEps * F * berryEps := by
  let P : Matrix (Fin 2) (Fin 2) A :=
    InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.grassmannProjector
      berryEps z nU
  have hJ : Matrix.conjTranspose (berryEps : Matrix (Fin 2) (Fin 2) A) = berryEps := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [berryEps]
  have hGisom : Matrix.conjTranspose
      ((pinPlusUnit A : (Matrix (Fin 2) (Fin 2) A)ˣ) : Matrix (Fin 2) (Fin 2) A) * berryEps *
      (pinPlusUnit A : Matrix (Fin 2) (Fin 2) A) = berryEps := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [pinPlusUnit, berryEps, Matrix.mul_apply, Fin.sum_univ_two]
  have hauto : InfoGeometry.OperatorAlgebra.TomitaMobiusKreinR3Bridge.automorphyJ
      (pinPlusUnit A : Matrix (Fin 2) (Fin 2) A) z = (-1 : A) := by
    simp [InfoGeometry.OperatorAlgebra.TomitaMobiusKreinR3Bridge.automorphyJ,
      pinPlusUnit, berryEps]
  have hmob : InfoGeometry.OperatorAlgebra.TomitaMobiusKreinR3Bridge.ringMobiusBlock
      (pinPlusUnit A : Matrix (Fin 2) (Fin 2) A) z (-1 : Aˣ) = -z := by
    simp [InfoGeometry.OperatorAlgebra.TomitaMobiusKreinR3Bridge.ringMobiusBlock,
      pinPlusUnit, berryEps]
  have hnU' : (nU : A) =
      InfoGeometry.OperatorAlgebra.TomitaMobiusKreinR3Bridge.hermKernel berryEps (-z) (-z) := by
    calc
      (nU : A) =
          InfoGeometry.OperatorAlgebra.TomitaMobiusKreinR3Bridge.hermKernel berryEps z z := hnU
      _ = InfoGeometry.OperatorAlgebra.TomitaMobiusKreinR3Bridge.hermKernel berryEps (-z) (-z) := by
          simp [hfix]
  have hcov :=
    (InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.grassmannProjector_idem_krein_equivariant
      hJ z nU hnU).2.2 (pinPlusUnit A) (-1 : Aˣ) nU hGisom hauto.symm
      (by simpa [hmob] using hnU')
  rw [hmob, hfix] at hcov
  have hfixed : berryEps * P * berryEps = P := by
    dsimp only [P] at hcov ⊢
    simpa [pinPlusUnit, berryEps] using hcov.symm
  exact pinPlus_fixed_matrix_berry D hD P hfixed

end PinBerryTransport

section ProjectorBerry

open Matrix

variable {A : Type*} [Ring A] [StarRing A]

open InfoGeometry.Clifford.SplitAtomDoubling

private theorem grassmannProjector_even_of_data (D : (A ≃+* A) × (A →+ A)) (hStar : starLaws D)
    {J : Block2 A} (hJ_even : (StarGradedDGA.liftBlock2 D).1 J = J)
    (z : A) (hz : D.1 z = z) (nU : Aˣ)
    (hnU : (nU : A) =
      InfoGeometry.OperatorAlgebra.TomitaMobiusKreinR3Bridge.hermKernel J z z) :
    (StarGradedDGA.liftBlock2 D).1
      (InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.grassmannProjector
        J z nU) =
      InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.grassmannProjector
        J z nU := by
  have hJ_even' : (GradedDGA.liftBlock2 D).1 J = J := by
    simpa [StarGradedDGA.liftBlock2] using hJ_even
  have hJ00 : D.1 (J 0 0) = J 0 0 := by
    simpa [GradedDGA.liftBlock2] using congrFun (congrFun hJ_even' 0) 0
  have hJ01 : D.1 (J 0 1) = J 0 1 := by
    simpa [GradedDGA.liftBlock2] using congrFun (congrFun hJ_even' 0) 1
  have hJ10 : D.1 (J 1 0) = J 1 0 := by
    simpa [GradedDGA.liftBlock2] using congrFun (congrFun hJ_even' 1) 0
  have hJ11 : D.1 (J 1 1) = J 1 1 := by
    simpa [GradedDGA.liftBlock2] using congrFun (congrFun hJ_even' 1) 1
  have hz_star : D.1 (star z) = star z := by
    rw [hStar.1, hz]
  have hnU_even : D.1 (nU : A) = (nU : A) := by
    rw [hnU]
    simp [InfoGeometry.OperatorAlgebra.TomitaMobiusKreinR3Bridge.hermKernel,
      map_add, map_mul, hz, hz_star, hJ00, hJ01, hJ10, hJ11]
  have hnU_inv_even : D.1 (↑(nU⁻¹) : A) = ↑(nU⁻¹) :=
    GradedDGA.ε_inv_of_even D nU hnU_even
  change (GradedDGA.liftBlock2 D).1
    (InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.grassmannProjector
      J z nU) = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [GradedDGA.liftBlock2,
      InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.grassmannProjector,
      RingEquiv.coe_mk, Equiv.coe_fn_mk, Matrix.map_apply, Matrix.mul_apply];
     simp [InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.homCol,
       Fin.sum_univ_two, hz, hz_star, hnU_inv_even, hJ00, hJ01, hJ10, hJ11])

/-- Krein-adjoint symmetry of the existing Grassmann projector's Berry data.
Projector evenness is derived from evenness of the metric and coordinate together
with the norm identity. Parallelism, curvature, and Bianchi for this same projector
are provided by the existing owner theorem
`grassmannProjector_berry_parallel_curvature_bianchi`. -/
theorem grassmannProjector_berry_kreinAdj
    (D : (A ≃+* A) × (A →+ A))
    (hD : InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.GradedDGA.GradedLaws D)
    (hStar : starLaws D) (J : (Block2 A)ˣ)
    (hJ : (J : Block2 A)ᴴ = (J : Block2 A))
    (hJ_even : (StarGradedDGA.liftBlock2 D).1 (J : Block2 A) = (J : Block2 A))
    (hJ_flat : (StarGradedDGA.liftBlock2 D).2 (J : Block2 A) = 0)
    (z : A) (hz : D.1 z = z) (nU : Aˣ)
    (hnU : (nU : A) =
      InfoGeometry.OperatorAlgebra.TomitaMobiusKreinR3Bridge.hermKernel
        (J : Block2 A) z z) :
    let D₂ := StarGradedDGA.liftBlock2 D
    let P := InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.grassmannProjector
      (J : Block2 A) z nU
    let ω := GradedDGA.grassmannConn D₂ P
    let F := GradedDGA.curvature D₂ ω
    kreinAdj J (D₂.2 P) = D₂.2 P ∧
      kreinAdj J ω = -ω ∧ kreinAdj J F = F := by
  let D₂ := StarGradedDGA.liftBlock2 D
  let P := InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.grassmannProjector
    (J : Block2 A) z nU
  let ω := GradedDGA.grassmannConn D₂ P
  let F := GradedDGA.curvature D₂ ω
  have hP_even := grassmannProjector_even_of_data D hStar hJ_even z hz nU hnU
  have hsa :=
    (InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.grassmannProjector_idem_krein_equivariant
      hJ z nU hnU).2.1
  have hP_krein : kreinAdj J P = P := by
    unfold kreinAdj
    change ((J⁻¹ : (Block2 A)ˣ) : Block2 A) * Pᴴ * (J : Block2 A) = P
    have h := congrArg (((J⁻¹ : (Block2 A)ˣ) : Block2 A) * ·) hsa
    have h' : ((J⁻¹ : (Block2 A)ˣ) : Block2 A) * Pᴴ * (J : Block2 A) =
        ((J⁻¹ : (Block2 A)ˣ) : Block2 A) * ((J : Block2 A) * P) := by
      simpa only [Matrix.mul_assoc] using h
    calc
      ((J⁻¹ : (Block2 A)ˣ) : Block2 A) * Pᴴ * (J : Block2 A)
          = ((J⁻¹ : (Block2 A)ˣ) : Block2 A) * ((J : Block2 A) * P) := h'
      _ = P := by simp
  have hkr := StarGradedDGA.kreinAdj_grassmannConn_and_curvature D₂
    (StarGradedDGA.liftBlock2_gradedLaws D hD) (StarGradedDGA.liftBlock2_starLaws D hStar)
    J hJ_even hJ_flat P hP_even
  rw [hP_krein] at hkr
  have hω : kreinAdj J ω = -ω := by
    have h := congrArg Neg.neg hkr.2.1
    simpa [ω] using h.symm
  exact ⟨hkr.1.symm, hω, hkr.2.2.symm⟩

/-- Full Berry package for the concrete Grassmann–Krein projector. The
projector's grading evenness is derived from the even metric, even coordinate,
and norm identity; it is not supplied as an independent premise. -/
theorem grassmannProjector_berry_kreinAdj_and_bianchi
    (D : (A ≃+* A) × (A →+ A))
    (hD : InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.GradedDGA.GradedLaws D)
    (hStar : starLaws D) (J : (Block2 A)ˣ)
    (hJ : (J : Block2 A)ᴴ = (J : Block2 A))
    (hJ_even : (StarGradedDGA.liftBlock2 D).1 (J : Block2 A) = (J : Block2 A))
    (hJ_flat : (StarGradedDGA.liftBlock2 D).2 (J : Block2 A) = 0)
    (z : A) (hz : D.1 z = z) (nU : Aˣ)
    (hnU : (nU : A) =
      InfoGeometry.OperatorAlgebra.TomitaMobiusKreinR3Bridge.hermKernel
        (J : Block2 A) z z) :
    let D₂ := StarGradedDGA.liftBlock2 D
    let P := InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.grassmannProjector
      (J : Block2 A) z nU
    let ω := GradedDGA.grassmannConn D₂ P
    let F := GradedDGA.curvature D₂ ω
    (D₂.2 P + (ω * P - P * ω) = 0 ∧
      F = D₂.2 P * D₂.2 P ∧
      D₂.2 F + ω * F - F * ω = 0) ∧
    (kreinAdj J (D₂.2 P) = D₂.2 P ∧
      kreinAdj J ω = -ω ∧ kreinAdj J F = F) := by
  let D₂ := StarGradedDGA.liftBlock2 D
  let P := InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.grassmannProjector
    (J : Block2 A) z nU
  let ω := GradedDGA.grassmannConn D₂ P
  let F := GradedDGA.curvature D₂ ω
  have hz_star : D.1 (star z) = star z := by
    rw [hStar.1, hz]
  have hberry :=
    InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.grassmannProjector_berry_parallel_curvature_bianchi
      D hD hJ_even z hz hz_star nU hnU
  have hberry' := by simpa [D₂, StarGradedDGA.liftBlock2, P] using hberry
  have hkrein := grassmannProjector_berry_kreinAdj D hD hStar J hJ hJ_even hJ_flat z hz nU hnU
  have hbianchi : D₂.2 F + ω * F - F * ω = 0 := by
    change (StarGradedDGA.liftBlock2 D).2
        (GradedDGA.curvature (StarGradedDGA.liftBlock2 D)
          (GradedDGA.grassmannConn (StarGradedDGA.liftBlock2 D)
            (InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.grassmannProjector
              (J : Block2 A) z nU))) +
        GradedDGA.grassmannConn (StarGradedDGA.liftBlock2 D)
          (InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.grassmannProjector
            (J : Block2 A) z nU) *
          GradedDGA.curvature (StarGradedDGA.liftBlock2 D)
            (GradedDGA.grassmannConn (StarGradedDGA.liftBlock2 D)
              (InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.grassmannProjector
                (J : Block2 A) z nU)) -
        GradedDGA.curvature (StarGradedDGA.liftBlock2 D)
          (GradedDGA.grassmannConn (StarGradedDGA.liftBlock2 D)
            (InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.grassmannProjector
              (J : Block2 A) z nU)) *
          GradedDGA.grassmannConn (StarGradedDGA.liftBlock2 D)
            (InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.grassmannProjector
              (J : Block2 A) z nU) = 0
    have htransport := congrArg
      (fun Q : Block2 A => (StarGradedDGA.liftBlock2 D).2 Q +
        GradedDGA.grassmannConn (StarGradedDGA.liftBlock2 D)
          (InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.grassmannProjector
            (J : Block2 A) z nU) * Q -
        Q * GradedDGA.grassmannConn (StarGradedDGA.liftBlock2 D)
          (InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.grassmannProjector
            (J : Block2 A) z nU)) hberry'.2.1
    exact htransport.trans hberry'.2.2
  refine ⟨?_, ?_⟩
  · exact ⟨hberry'.1, ⟨hberry'.2.1, hbianchi⟩⟩
  · exact hkrein

/-- A fully instantiated Berry package on the repository's nonzero central-skew
`M₂(ℝ)` differential model. The identity metric, zero affine coordinate, and
unit norm witness are fixed here; their grading, flatness, and norm conditions
are proved below rather than passed as data. -/
theorem centralSkewMat2_grassmannProjector_berry :
    let A := Matrix (Fin 2) (Fin 2) ℝ
    let D := centralSkewMat2StarGradedDGA
    let J : (Block2 A)ˣ := 1
    let P : Block2 A := grassmannProjector (1 : Block2 A) 0 (1 : Aˣ)
    let D₂ := StarGradedDGA.liftBlock2 D
    let ω := GradedDGA.grassmannConn D₂ P
    let F := GradedDGA.curvature D₂ ω
    (D₂.2 P + (ω * P - P * ω) = 0 ∧
      F = D₂.2 P * D₂.2 P ∧
      D₂.2 F + ω * F - F * ω = 0) ∧
    (kreinAdj J (D₂.2 P) = D₂.2 P ∧
      kreinAdj J ω = -ω ∧ kreinAdj J F = F) := by
  intro A D J P D₂ ω F
  have hD : InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.GradedDGA.GradedLaws D :=
    InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.centralSkewMat2GradedOps_laws
  have hStar : starLaws D := centralSkewMat2StarGradedDGA_starLaws
  have hJ : (J : Block2 A)ᴴ = (J : Block2 A) := by simp [J]
  have hJ_even : D₂.1 (J : Block2 A) = (J : Block2 A) := by
    simp [J, D₂, StarGradedDGA.liftBlock2, GradedDGA.liftBlock2]
  have hJ_flat : D₂.2 (J : Block2 A) = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [J, D₂, StarGradedDGA.liftBlock2, GradedDGA.liftBlock2,
        GradedDGA.d_one D hD]
  have hz : D.1 (0 : A) = 0 := map_zero _
  have hnU : (1 : A) =
      InfoGeometry.OperatorAlgebra.TomitaMobiusKreinR3Bridge.hermKernel
        (1 : Block2 A) 0 0 := by
    simp [InfoGeometry.OperatorAlgebra.TomitaMobiusKreinR3Bridge.hermKernel]
  have h := grassmannProjector_berry_kreinAdj_and_bianchi
    D hD hStar J hJ hJ_even hJ_flat 0 hz 1 hnU
  simpa [D, J, P, D₂, ω, F] using h

/-- A non-scalar affine point in the same constructed `M₂(ℝ)` model.  Its
Krein norm is the explicitly invertible diagonal matrix `diag(1, 2)`, so the
Berry identities are established away from the zero-coordinate chart point. -/
theorem centralSkewMat2_nonScalar_grassmannProjector_berry :
    let A := Matrix (Fin 2) (Fin 2) ℝ
    let D := centralSkewMat2StarGradedDGA
    let pointValues : Fin 2 → ℝ := fun i => if i.val = 0 then 0 else 1
    let normValues : Fin 2 → ℝ := fun i => if i.val = 0 then 1 else 2
    let z : A := Matrix.diagonal pointValues
    let nU : Aˣ :=
      { val := Matrix.diagonal normValues
        inv := Matrix.diagonal (fun i : Fin 2 => if i.val = 0 then (1 : ℝ) else (1 / 2 : ℝ))
        val_inv := by
          rw [Matrix.diagonal_mul_diagonal]
          calc
            Matrix.diagonal (fun i : Fin 2 =>
                (if i.val = 0 then (1 : ℝ) else 2) *
                  (if i.val = 0 then (1 : ℝ) else (1 / 2 : ℝ)))
                = Matrix.diagonal (fun _ : Fin 2 => (1 : ℝ)) := by
                    congr 1
                    funext i
                    fin_cases i <;> norm_num
            _ = 1 := Matrix.diagonal_one
        inv_val := by
          rw [Matrix.diagonal_mul_diagonal]
          calc
            Matrix.diagonal (fun i : Fin 2 =>
                (if i.val = 0 then (1 : ℝ) else (1 / 2 : ℝ)) *
                  (if i.val = 0 then (1 : ℝ) else 2))
                = Matrix.diagonal (fun _ : Fin 2 => (1 : ℝ)) := by
                    congr 1
                    funext i
                    fin_cases i <;> norm_num
            _ = 1 := Matrix.diagonal_one }
    let J : (Block2 A)ˣ := 1
    let P : Block2 A := grassmannProjector (1 : Block2 A) z nU
    let D₂ := StarGradedDGA.liftBlock2 D
    let ω := GradedDGA.grassmannConn D₂ P
    let F := GradedDGA.curvature D₂ ω
    (D₂.2 P + (ω * P - P * ω) = 0 ∧
      F = D₂.2 P * D₂.2 P ∧
      D₂.2 F + ω * F - F * ω = 0) ∧
    (kreinAdj J (D₂.2 P) = D₂.2 P ∧
      kreinAdj J ω = -ω ∧ kreinAdj J F = F) := by
  intro A D pointValues normValues z nU J P D₂ ω F
  have hD : InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.GradedDGA.GradedLaws D :=
    InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.centralSkewMat2GradedOps_laws
  have hStar : starLaws D := centralSkewMat2StarGradedDGA_starLaws
  have hJ : (J : Block2 A)ᴴ = (J : Block2 A) := by simp [J]
  have hJ_even : D₂.1 (J : Block2 A) = (J : Block2 A) := by
    simp [J, D₂, StarGradedDGA.liftBlock2, GradedDGA.liftBlock2]
  have hJ_flat : D₂.2 (J : Block2 A) = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [J, D₂, StarGradedDGA.liftBlock2, GradedDGA.liftBlock2,
        GradedDGA.d_one D hD]
  have hz : D.1 z = z := by
    change InfoGeometry.Canonical.CurvedZ2GradedDGA.centralSkewMat2DGA.parity z = z
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [z, InfoGeometry.Canonical.CurvedZ2GradedDGA.centralSkewMat2DGA,
        InfoGeometry.Canonical.CurvedZ2GradedDGA.CurvedZ2GradedDGA.ofParityConj_parity,
        InfoGeometry.Algebra.GradedNullconeAlgebra.parityConj_apply,
        InfoGeometry.Algebra.GradedNullconeAlgebra.gammaCut2,
        Matrix.mul_apply, Matrix.vecMul_apply_eq_sum, Fin.sum_univ_two]
  have hz_star : star z = z := by
    change Matrix.conjTranspose z = z
    ext i j
    fin_cases i <;> fin_cases j <;> simp [z, pointValues, Matrix.conjTranspose_apply,
      Matrix.diagonal_apply]
  have hnorm :
      InfoGeometry.OperatorAlgebra.TomitaMobiusKreinR3Bridge.hermKernel
          (1 : Block2 A) z z = z * z + 1 := by
    simp [InfoGeometry.OperatorAlgebra.TomitaMobiusKreinR3Bridge.hermKernel,
      Matrix.one_apply, hz_star]
  have hnU : (nU : A) =
      InfoGeometry.OperatorAlgebra.TomitaMobiusKreinR3Bridge.hermKernel
        (1 : Block2 A) z z := by
    rw [hnorm]
    change Matrix.diagonal normValues =
      Matrix.diagonal pointValues * Matrix.diagonal pointValues + 1
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one, Matrix.diagonal_add]
    congr 1
    funext i
    fin_cases i <;> norm_num [normValues, pointValues]
  have h := grassmannProjector_berry_kreinAdj_and_bianchi
    D hD hStar J hJ hJ_even hJ_flat z hz nU hnU
  simpa [D, z, nU, J, P, D₂, ω, F] using h

end ProjectorBerry

end InfoGeometry.OperatorAlgebra.StarGradedBerry
