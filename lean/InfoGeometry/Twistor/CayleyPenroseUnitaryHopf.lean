/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Twistor.TwoTwistorSpinCayley
import InfoGeometry.Superalgebra.DiracMonopoleStringEliminationHopfQuantization
import InfoGeometry.Twistor.RealPuncturedCelestialCone

/-!
# Noncommutative U(2) Cayley-Penrose transform and Hopf sphere projection

This module proves:
1. For every Hermitian `2 × 2` complex matrix `X` (`Xᴴ = X`), `X + i I` has
   nonzero determinant and is therefore a unit in `Matrix (Fin 2) (Fin 2) ℂ`.
2. The Cayley-Penrose transform `cayleyPenrose X = (X - i I) * (X + i I)⁻¹`
   is unitary (`Uᴴ * U = 1` and `U * Uᴴ = 1`), satisfies `normSq (det U) = 1`,
   and is genuinely noncommutative (`cayleyPenrose X * cayleyPenrose Y ≠
   cayleyPenrose Y * cayleyPenrose X` for explicit Hermitian `X, Y`).
3. The Hopf map `DiracMonopoleHopf.ColorVec3.hopfMap` restricts on the unit
   3-sphere `z₀² + z₁² + z₂² + z₃² = 1` to `RealPuncturedCelestialCone`'s
   `CelestialSphere`, landing on `infinityPuncture` if and only if
   `z₂ = 0 ∧ z₃ = 0`.
-/

noncomputable section

namespace InfoGeometry.Twistor.CayleyPenroseUnitaryHopf

open InfoGeometry.Twistor.PenroseIncidence
open InfoGeometry.Twistor.TwoTwistorSpinCayley
open InfoGeometry.Superalgebra.DiracMonopoleHopf
open InfoGeometry.Twistor.Cl55MinkowskiCelestialSlice
open InfoGeometry.Twistor.RealPuncturedCelestialCone
open Matrix
open scoped BigOperators Matrix

private lemma hermitianCoordinates_add_I_det (s₁ s₂ : ℝ) (τ : ℂ) :
    (hermitianCoordinates s₁ s₂ τ + Complex.I • (1 : ComplexSpacetime)).det =
      ((4 * s₁ * s₂ - Complex.normSq τ - 1 : ℝ) : ℂ) +
        ((2 * (s₁ + s₂) : ℝ) : ℂ) * Complex.I := by
  simp only [hermitianCoordinates, Matrix.det_fin_two, Matrix.add_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  norm_num [Complex.normSq_eq_conj_mul_self]
  ring_nf
  simp [Complex.I_sq]
  ring

/-- For every Hermitian `2 × 2` complex matrix `X`, `X + i I` has nonzero determinant. -/
theorem hermitian_add_I_det_ne_zero (X : ComplexSpacetime) (hX : Xᴴ = X) :
    (X + Complex.I • (1 : ComplexSpacetime)).det ≠ 0 := by
  rw [eq_hermitianCoordinates X hX, hermitianCoordinates_add_I_det]
  set s₁ := (X 0 0).re / 2
  set s₂ := (X 1 1).re / 2
  set τ := X 0 1
  intro hdet
  have hre : 4 * s₁ * s₂ - Complex.normSq τ - 1 = 0 := by
    have h := congrArg Complex.re hdet
    simpa using h
  have him : 2 * (s₁ + s₂) = 0 := by
    have h := congrArg Complex.im hdet
    simpa using h
  have hs : s₂ = -s₁ := by linarith
  have hnorm : 0 ≤ Complex.normSq τ := Complex.normSq_nonneg τ
  have hsq : 0 ≤ s₁ ^ 2 := sq_nonneg s₁
  have hzero : 4 * s₁ ^ 2 + Complex.normSq τ + 1 = 0 := by
    rw [hs] at hre
    linarith
  linarith

/-- For every Hermitian `2 × 2` complex matrix `X`, `X + i I` is invertible in `M₂(ℂ)`. -/
theorem hermitian_add_I_isUnit (X : ComplexSpacetime) (hX : Xᴴ = X) :
    IsUnit (X + Complex.I • (1 : ComplexSpacetime)) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (hermitian_add_I_det_ne_zero X hX))

/-- The noncommutative Cayley-Penrose transform `X ↦ (X - i I)(X + i I)⁻¹`. -/
def cayleyPenrose (X : ComplexSpacetime) : ComplexSpacetime :=
  (X - Complex.I • 1) * (X + Complex.I • 1)⁻¹

private lemma hermitian_sub_I_eq_conjTranspose_add_I (X : ComplexSpacetime) (hX : Xᴴ = X) :
    X - Complex.I • (1 : ComplexSpacetime) =
      (X + Complex.I • (1 : ComplexSpacetime))ᴴ := by
  rw [Matrix.conjTranspose_add, hX, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one]
  simp [sub_eq_add_neg, neg_smul]

private lemma hermitian_add_I_mul_conjTranspose (X : ComplexSpacetime) (hX : Xᴴ = X) :
    (X + Complex.I • (1 : ComplexSpacetime)) *
        (X + Complex.I • (1 : ComplexSpacetime))ᴴ =
      (X + Complex.I • (1 : ComplexSpacetime))ᴴ *
        (X + Complex.I • (1 : ComplexSpacetime)) := by
  rw [← hermitian_sub_I_eq_conjTranspose_add_I X hX]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
    smul_add, smul_sub, smul_smul]
  abel

/-- Every Hermitian matrix maps under `cayleyPenrose` to a unitary matrix in `U(2)`. -/
theorem cayleyPenrose_unitary (X : ComplexSpacetime) (hX : Xᴴ = X) :
    (cayleyPenrose X)ᴴ * cayleyPenrose X = 1 ∧
      cayleyPenrose X * (cayleyPenrose X)ᴴ = 1 := by
  set A : ComplexSpacetime := X + Complex.I • (1 : ComplexSpacetime)
  have hdet : IsUnit A.det := isUnit_iff_ne_zero.mpr (hermitian_add_I_det_ne_zero X hX)
  have hAAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hdet
  have hAinvH : A⁻¹ᴴ * Aᴴ = 1 := by
    have h := congrArg Matrix.conjTranspose hAAinv
    simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_one] using h
  have hU : cayleyPenrose X = Aᴴ * A⁻¹ := by
    simp only [cayleyPenrose, hermitian_sub_I_eq_conjTranspose_add_I X hX, A]
  have hcomm : A * Aᴴ = Aᴴ * A := hermitian_add_I_mul_conjTranspose X hX
  have hleft : (cayleyPenrose X)ᴴ * cayleyPenrose X = 1 := by
    rw [hU, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc A Aᴴ A⁻¹, hcomm]
    rw [Matrix.mul_assoc Aᴴ A A⁻¹, hAAinv, Matrix.mul_one]
    exact hAinvH
  exact ⟨hleft, mul_eq_one_comm.mp hleft⟩

/-- The determinant of `cayleyPenrose X` lies on the unit circle `|det U|² = 1`. -/
theorem cayleyPenrose_det_normSq (X : ComplexSpacetime) (hX : Xᴴ = X) :
    Complex.normSq (cayleyPenrose X).det = 1 := by
  have hunit := (cayleyPenrose_unitary X hX).1
  have hdet := congrArg Matrix.det hunit
  rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] at hdet
  rw [← starRingEnd_apply, ← Complex.normSq_eq_conj_mul_self] at hdet
  exact Complex.ofReal_inj.mp (by simpa using hdet)

private lemma cayleyPenrose_eq_of_mul (X U : ComplexSpacetime) (hX : Xᴴ = X)
    (hUX : U * (X + Complex.I • (1 : ComplexSpacetime)) =
      X - Complex.I • (1 : ComplexSpacetime)) :
    cayleyPenrose X = U := by
  have hdet : IsUnit (X + Complex.I • (1 : ComplexSpacetime)).det :=
    isUnit_iff_ne_zero.mpr (hermitian_add_I_det_ne_zero X hX)
  rw [cayleyPenrose, ← hUX, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]

/-- The Cayley-Penrose image of Hermitian matrices is genuinely noncommutative in `U(2)`. -/
theorem cayleyPenrose_mul_noncommutative :
    ∃ X Y : ComplexSpacetime, Xᴴ = X ∧ Yᴴ = Y ∧
      cayleyPenrose X * cayleyPenrose Y ≠ cayleyPenrose Y * cayleyPenrose X := by
  let X : ComplexSpacetime := !![(1 : ℂ), 0; 0, -1]
  let Y : ComplexSpacetime := !![(0 : ℂ), 1; 1, 0]
  have hX : Xᴴ = X := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [X]
  have hY : Yᴴ = Y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Y]
  let UX : ComplexSpacetime := !![-Complex.I, 0; 0, Complex.I]
  let UY : ComplexSpacetime := !![0, -Complex.I; -Complex.I, 0]
  have hUX_eq : cayleyPenrose X = UX := by
    apply cayleyPenrose_eq_of_mul X UX hX
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [X, UX, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;>
      simp [Complex.I_sq] <;> ring
  have hUY_eq : cayleyPenrose Y = UY := by
    apply cayleyPenrose_eq_of_mul Y UY hY
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Y, UY, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨X, Y, hX, hY, ?_⟩
  intro hcomm
  rw [hUX_eq, hUY_eq] at hcomm
  have h01 := congrFun (congrFun hcomm 0) 1
  simp [UX, UY, Matrix.mul_apply, Fin.sum_univ_two, Complex.I_mul_I] at h01
  norm_num at h01

/-- Project a unit spinor `(z₀, z₁, z₂, z₃) ∈ S³` to `CelestialSphere` via `ColorVec3.hopfMap`. -/
def hopfToCelestialSphere (z0 z1 z2 z3 : ℝ)
    (hz : z0 ^ 2 + z1 ^ 2 + z2 ^ 2 + z3 ^ 2 = 1) : CelestialSphere :=
  ⟨![(ColorVec3.hopfMap z0 z1 z2 z3).c1,
     (ColorVec3.hopfMap z0 z1 z2 z3).c2,
     (ColorVec3.hopfMap z0 z1 z2 z3).c3], by
    have hnorm := ColorVec3.hopf_map_norm_sq_identity z0 z1 z2 z3
    have hr : z0 * z0 + z1 * z1 + z2 * z2 + z3 * z3 = 1 := by
      simpa only [sq] using hz
    have hsum :
        ∑ i : Fin 3,
          (![(ColorVec3.hopfMap z0 z1 z2 z3).c1,
             (ColorVec3.hopfMap z0 z1 z2 z3).c2,
             (ColorVec3.hopfMap z0 z1 z2 z3).c3] i) ^ 2 =
          ColorVec3.normSq (ColorVec3.hopfMap z0 z1 z2 z3) := by
      simp [Fin.sum_univ_three, ColorVec3.normSq, ColorVec3.dot, sq]
    rw [hsum, hnorm, hr, one_mul]⟩

/-- `hopfToCelestialSphere` lands on the infinity puncture iff `z₂ = 0 ∧ z₃ = 0`. -/
theorem hopfToCelestialSphere_eq_infinity_iff (z0 z1 z2 z3 : ℝ)
    (hz : z0 ^ 2 + z1 ^ 2 + z2 ^ 2 + z3 ^ 2 = 1) :
    hopfToCelestialSphere z0 z1 z2 z3 hz = infinityPuncture ↔ z2 = 0 ∧ z3 = 0 := by
  have hreg := (ColorVec3.hopf_regularizes_dirac_string_denominators z0 z1 z2 z3).2
  have hr : z0 * z0 + z1 * z1 + z2 * z2 + z3 * z3 = 1 := by
    simpa only [sq] using hz
  rw [hr] at hreg
  constructor
  · intro hinf
    have h3 : (hopfToCelestialSphere z0 z1 z2 z3 hz).1 2 = infinityPuncture.1 2 :=
      congrArg (fun n : CelestialSphere => n.1 2) hinf
    have hc3 : (ColorVec3.hopfMap z0 z1 z2 z3).c3 = 1 := by
      simpa [hopfToCelestialSphere, infinityPuncture] using h3
    have hsq : z2 ^ 2 + z3 ^ 2 = 0 := by
      rw [hc3] at hreg
      linarith [show z2 * z2 = z2 ^ 2 from (sq z2).symm,
                show z3 * z3 = z3 ^ 2 from (sq z3).symm]
    exact ⟨sq_eq_zero_iff.mp (by linarith [sq_nonneg z2, sq_nonneg z3]),
           sq_eq_zero_iff.mp (by linarith [sq_nonneg z2, sq_nonneg z3])⟩
  · rintro ⟨hz2, hz3⟩
    apply eq_infinity_of_third_eq_one
    change (ColorVec3.hopfMap z0 z1 z2 z3).c3 = 1
    rw [hz2, hz3] at hreg ⊢
    linarith

end InfoGeometry.Twistor.CayleyPenroseUnitaryHopf
