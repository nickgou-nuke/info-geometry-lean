/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Instances.Matrix
public import InfoGeometry.OperatorAlgebra.FeshbachSchurRiccatiBridge
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite-dimensional absorptive part of a Feshbach resolvent

For a finite-dimensional self-adjoint `Q`-corner `D`, its real eigenvalues
show that `(E + i ε) I - D` is invertible whenever `ε ≠ 0`. Its adjoint
difference is `-2 i ε I`; an exact noncommutative resolvent identity then gives
`R - Rᴴ = -2 i ε Rᴴ R`. Sandwiching this identity by a coupling gives the
corresponding anti-Hermitian part of the finite-dimensional self-energy, and
the factor `Cᴴ Rᴴ R C` is a positive Gram matrix. At real energy, assuming
the finite `Q` corner is a unit, the resolvent and coupled self-energy are
Hermitian, and the shifted finite-matrix resolvent converges to its real-energy
value when the real corner is invertible.

These are finite-matrix results. They do not assert boundary values at
continuous spectrum or at a singular real-energy corner, a limiting absorption
principle, analytic continuation, or resonance poles.
-/

namespace InfoGeometry.OperatorAlgebra.FeshbachFiniteAbsorption

open Matrix
open scoped ComplexOrder

variable {n m : Type*} [Fintype n] [DecidableEq n]
  [Fintype m] [DecidableEq m]

/-- The finite-dimensional `Q`-corner at energy `E + i ε`. -/
def shiftedQCorner (E ε : ℝ) (D : Matrix n n ℂ) : Matrix n n ℂ :=
  ((E : ℂ) + Complex.I * ε) • (1 : Matrix n n ℂ) - D

/-- A nonzero imaginary energy shift avoids every real eigenvalue of a finite
self-adjoint `Q` corner, so its shifted matrix has nonzero determinant. -/
theorem shiftedQCorner_det_ne_zero
    (E ε : ℝ) (D : Matrix n n ℂ) (hD : Dᴴ = D) (hε : ε ≠ 0) :
    (shiftedQCorner E ε D).det ≠ 0 := by
  let z : ℂ := (E : ℂ) + Complex.I * ε
  have hHerm : Matrix.IsHermitian D := hD
  have hfactor (i : n) : z - (hHerm.eigenvalues i : ℂ) ≠ 0 := by
    intro hi
    have him : ε = 0 := by
      simpa [z] using congrArg Complex.im hi
    exact hε him
  have hprod : (∏ i : n, (z - (hHerm.eigenvalues i : ℂ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => hfactor i
  have hchar : D.charpoly.eval z = ∏ i : n, (z - (hHerm.eigenvalues i : ℂ)) := by
    rw [hHerm.charpoly_eq]
    rw [Polynomial.eval_prod]
    simp
  have hshift : shiftedQCorner E ε D = Matrix.scalar n z - D := by
    ext i j
    simp [shiftedQCorner, z, Matrix.scalar_apply, Matrix.one_apply,
      Matrix.diagonal_apply]
  have hdet : (shiftedQCorner E ε D).det =
      ∏ i : n, (z - (hHerm.eigenvalues i : ℂ)) := by
    calc
      (shiftedQCorner E ε D).det = (Matrix.scalar n z - D).det := by rw [hshift]
      _ = D.charpoly.eval z := (Matrix.eval_charpoly D z).symm
      _ = ∏ i : n, (z - (hHerm.eigenvalues i : ℂ)) := hchar
  rw [hdet]
  exact hprod

/-- Every finite-dimensional self-adjoint `Q` corner has an inverse at
`E + i ε` whenever `ε` is nonzero. -/
theorem shiftedQCorner_isUnit
    (E ε : ℝ) (D : Matrix n n ℂ) (hD : Dᴴ = D) (hε : ε ≠ 0) :
    IsUnit (shiftedQCorner E ε D) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  exact isUnit_iff_ne_zero.mpr (shiftedQCorner_det_ne_zero E ε D hD hε)

/-- The finite-dimensional resolvent of a self-adjoint `Q` corner at
`E + i ε`. The right-inverse theorem below applies when `ε` is nonzero. -/
noncomputable def shiftedQResolvent (E ε : ℝ) (D : Matrix n n ℂ) :
    Matrix n n ℂ := (shiftedQCorner E ε D)⁻¹

/-- At a real energy where the finite `Q` corner is invertible, the shifted
finite-dimensional resolvent is continuous in the imaginary energy parameter.
This gives an ordinary matrix limit at zero shift, under the stated inverse
hypothesis. -/
theorem shiftedQResolvent_continuousAt_real
    (E : ℝ) (D : Matrix n n ℂ)
    (hunit : IsUnit (shiftedQCorner E 0 D)) :
    ContinuousAt (fun ε : ℝ => shiftedQResolvent E ε D) 0 := by
  let A₀ := shiftedQCorner E 0 D
  have hdetUnit : IsUnit A₀.det :=
    (Matrix.isUnit_iff_isUnit_det A₀).mp hunit
  have hdet : A₀.det ≠ 0 := hdetUnit.ne_zero
  have hInvDet : ContinuousAt Ring.inverse A₀.det := by
    simpa only [Ring.inverse_eq_inv'] using (continuousAt_inv₀ hdet)
  have hA : ContinuousAt (fun ε : ℝ => shiftedQCorner E ε D) 0 := by
    have hEnergy :
        ContinuousAt (fun ε : ℝ => (E : ℂ) + Complex.I * ε) 0 :=
      continuousAt_const.add
        (continuousAt_const.mul Complex.continuous_ofReal.continuousAt)
    have hScalar :
        ContinuousAt
          (fun ε : ℝ => ((E : ℂ) + Complex.I * ε) • (1 : Matrix n n ℂ)) 0 :=
      hEnergy.smul continuousAt_const
    exact hScalar.sub continuousAt_const
  have hInv :
      ContinuousAt (fun ε : ℝ => (shiftedQCorner E ε D)⁻¹) 0 := by
    have hMatrixInv := continuousAt_matrix_inv A₀ hInvDet
    exact hMatrixInv.comp_of_eq hA (by simp [A₀, shiftedQCorner])
  change ContinuousAt (fun ε : ℝ => (shiftedQCorner E ε D)⁻¹) 0
  exact hInv

/-- For a square finite-matrix coupling, the ordered self-energy `Cᴴ R C`
converges to its real-energy value whenever the real `Q` corner is invertible.
The statement uses the full square matrix algebra, so multiplication keeps its
noncommutative operator order. -/
theorem selfEnergy_tendsto_real_energy
    (E : ℝ) (D C : Matrix n n ℂ)
    (hunit : IsUnit (shiftedQCorner E 0 D)) :
    Filter.Tendsto
      (fun ε : ℝ => Cᴴ * shiftedQResolvent E ε D * C)
      (nhds 0) (nhds (Cᴴ * shiftedQResolvent E 0 D * C)) := by
  have hR := shiftedQResolvent_continuousAt_real E D hunit
  have hSelfEnergy :
      ContinuousAt (fun ε : ℝ => Cᴴ * shiftedQResolvent E ε D * C) 0 :=
    (continuousAt_const.mul hR).mul continuousAt_const
  exact hSelfEnergy.tendsto

omit [Fintype m] [DecidableEq m] in
/-- The same real-energy continuity statement for a rectangular coupling
`C : Matrix n m ℂ`.  The two matrix products are handled by Mathlib's
dimension-polymorphic continuity theorem, rather than asking the rectangular
matrix space to synthesize a ring structure. -/
theorem selfEnergy_tendsto_real_energy_rectangular
    (E : ℝ) (D : Matrix n n ℂ) (C : Matrix n m ℂ)
    (hunit : IsUnit (shiftedQCorner E 0 D)) :
    Filter.Tendsto
      (fun ε : ℝ => Cᴴ * shiftedQResolvent E ε D * C)
      (nhds 0) (nhds (Cᴴ * shiftedQResolvent E 0 D * C)) := by
  have hR := shiftedQResolvent_continuousAt_real E D hunit
  have hLeft : Continuous (fun R : Matrix n n ℂ => Cᴴ * R) :=
    continuous_const.matrix_mul continuous_id
  have hEnergy : Continuous (fun R : Matrix n n ℂ => (Cᴴ * R) * C) :=
    hLeft.matrix_mul continuous_const
  have hSelfEnergy :
      ContinuousAt (fun ε : ℝ => Cᴴ * shiftedQResolvent E ε D * C) 0 := by
    have hcomp := hEnergy.continuousAt.comp hR
    simpa [Function.comp_def, Matrix.mul_assoc] using hcomp
  exact hSelfEnergy.tendsto

/-- At nonzero imaginary shift, the canonical nonsingular inverse is a right
inverse of the shifted finite corner. -/
theorem shiftedQResolvent_rightInverse
    (E ε : ℝ) (D : Matrix n n ℂ) (hD : Dᴴ = D) (hε : ε ≠ 0) :
    shiftedQCorner E ε D * shiftedQResolvent E ε D = 1 := by
  dsimp [shiftedQResolvent]
  exact Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (shiftedQCorner_isUnit E ε D hD hε))

omit [Fintype n] in
/-- Taking the adjoint reverses the sign of the imaginary energy shift. -/
theorem shiftedQCorner_conjTranspose (E ε : ℝ) (D : Matrix n n ℂ)
    (hD : Dᴴ = D) :
    (shiftedQCorner E ε D)ᴴ =
      ((E : ℂ) - Complex.I * ε) • (1 : Matrix n n ℂ) - D := by
  simp [shiftedQCorner, hD]
  congr 1

/-- Resolvent identity in a finite matrix algebra. A right-inverse equation
alone supplies the adjoint inverse equation needed for the ordered identity. -/
theorem resolvent_sub_conjTranspose {A R : Matrix n n ℂ} (hAR : A * R = 1) :
    R - Rᴴ = Rᴴ * (Aᴴ - A) * R := by
  have hstar : Rᴴ * Aᴴ = 1 := by
    simpa using congrArg (fun X : Matrix n n ℂ => Xᴴ) hAR
  calc
    R - Rᴴ = (Rᴴ * Aᴴ) * R - Rᴴ * (A * R) := by rw [hstar, hAR]; simp
    _ = Rᴴ * (Aᴴ - A) * R := by
      calc
        (Rᴴ * Aᴴ) * R - Rᴴ * (A * R) =
            (Rᴴ * Aᴴ) * R - (Rᴴ * A) * R := by rw [← Matrix.mul_assoc]
        _ = (Rᴴ * Aᴴ - Rᴴ * A) * R := by rw [Matrix.sub_mul]
        _ = Rᴴ * (Aᴴ - A) * R := by rw [Matrix.mul_sub]

/-- The absorptive resolvent identity for a finite self-adjoint `Q` corner.
The order `Rᴴ * R` is retained exactly. -/
theorem shiftedQResolvent_absorptive_identity
    (E ε : ℝ) (D R : Matrix n n ℂ)
    (hD : Dᴴ = D)
    (hR : shiftedQCorner E ε D * R = 1) :
    R - Rᴴ = (-2 * Complex.I * ε) • (Rᴴ * R) := by
  have hgap : (shiftedQCorner E ε D)ᴴ - shiftedQCorner E ε D =
      (-2 * Complex.I * ε) • (1 : Matrix n n ℂ) := by
    rw [shiftedQCorner_conjTranspose E ε D hD]
    simp only [shiftedQCorner, sub_smul]
    calc
      (E : ℂ) • (1 : Matrix n n ℂ) - (Complex.I * ε) • 1 - D -
          (((E : ℂ) + Complex.I * ε) • 1 - D) =
          ((E : ℂ) • 1 - (Complex.I * ε) • 1) -
            ((E : ℂ) + Complex.I * ε) • 1 := by abel
      _ = ((E : ℂ) - Complex.I * ε - ((E : ℂ) + Complex.I * ε)) • 1 := by
        rw [← sub_smul, ← sub_smul]
      _ = (-(Complex.I * ε + Complex.I * ε)) • 1 := by
        congr 1
        abel
      _ = (-2 * Complex.I * ε) • 1 := by
        congr 1
        rw [← two_mul, neg_mul, neg_mul, mul_assoc]
  rw [resolvent_sub_conjTranspose hR, hgap]
  simp

omit [DecidableEq n] [Fintype m] [DecidableEq m] in
/-- The operator-order factor in the absorptive part is a positive Gram
matrix, independently of the inverse and self-adjointness assumptions. -/
theorem absorptive_gram_posSemidef (R : Matrix n n ℂ) (C : Matrix n m ℂ) :
    (Cᴴ * Rᴴ * R * C).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self (R * C)
  have heq : Cᴴ * Rᴴ * R * C = (R * C)ᴴ * (R * C) := by
    simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [heq]
  exact h

omit [Fintype m] [DecidableEq m] in
/-- The finite-dimensional self-energy has an anti-Hermitian part with the
same sign as the shifted resolvent. The coupling order is `Cᴴ Rᴴ R C`. -/
theorem selfEnergy_absorptive_identity
    (E ε : ℝ) (D : Matrix n n ℂ) (R : Matrix n n ℂ)
    (C : Matrix n m ℂ)
    (hD : Dᴴ = D)
    (hR : shiftedQCorner E ε D * R = 1) :
    Cᴴ * R * C - (Cᴴ * R * C)ᴴ =
      (-2 * Complex.I * ε) • (Cᴴ * Rᴴ * R * C) := by
  have hstar : (Cᴴ * R * C)ᴴ = Cᴴ * Rᴴ * C := by
    simp [Matrix.conjTranspose_mul, ← Matrix.mul_assoc]
  rw [hstar]
  have hres := shiftedQResolvent_absorptive_identity E ε D R hD hR
  calc
    Cᴴ * R * C - Cᴴ * Rᴴ * C = Cᴴ * (R - Rᴴ) * C := by
      calc
        Cᴴ * R * C - Cᴴ * Rᴴ * C =
            (Cᴴ * R) * C - (Cᴴ * Rᴴ) * C := rfl
        _ = (Cᴴ * R - Cᴴ * Rᴴ) * C := by rw [Matrix.sub_mul]
        _ = Cᴴ * (R - Rᴴ) * C := by rw [Matrix.mul_sub]
    _ = Cᴴ * ((-2 * Complex.I * ε) • (Rᴴ * R)) * C := by rw [hres]
    _ = (-2 * Complex.I * ε) • (Cᴴ * Rᴴ * R * C) := by
      rw [Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      rw [← Matrix.mul_assoc]

/-- Hermitian part of the finite self-energy `Cᴴ R C`, using the real scalar
half so self-adjointness of the coefficient is explicit. -/
noncomputable def selfEnergyHermitianPart (R : Matrix n n ℂ) (C : Matrix n m ℂ) :
    Matrix m m ℂ :=
  (1 / 2 : ℝ) • ((Cᴴ * R * C) + (Cᴴ * R * C)ᴴ)

/-- Positive Gram factor in the absorptive part of `Cᴴ R C`. -/
def selfEnergyAbsorptiveGram (R : Matrix n n ℂ) (C : Matrix n m ℂ) :
    Matrix m m ℂ :=
  Cᴴ * Rᴴ * R * C

omit [Fintype m] [DecidableEq m] in
/-- Finite-dimensional optical-potential split. Under the resolvent and
self-adjointness hypotheses, the self-energy is its Hermitian part minus
`i ε` times a positive Gram matrix, with the original noncommutative order
`Cᴴ Rᴴ R C` preserved. This is a finite matrix identity; it asserts no
continuous-spectrum boundary value or analytic continuation. -/
theorem selfEnergy_opticalPotential_split
    (E ε : ℝ) (D R : Matrix n n ℂ) (C : Matrix n m ℂ)
    (hD : Dᴴ = D)
    (hR : shiftedQCorner E ε D * R = 1)
    (hε : 0 ≤ ε) :
    (selfEnergyHermitianPart R C).IsHermitian ∧
      (ε • selfEnergyAbsorptiveGram R C).PosSemidef ∧
      Cᴴ * R * C =
        selfEnergyHermitianPart R C -
          (Complex.I * (ε : ℂ)) • selfEnergyAbsorptiveGram R C := by
  let S : Matrix m m ℂ := Cᴴ * R * C
  let G : Matrix m m ℂ := Cᴴ * Rᴴ * R * C
  have hAbs := selfEnergy_absorptive_identity E ε D R C hD hR
  have hSstar : Sᴴ = Cᴴ * Rᴴ * C := by
    dsimp [S]
    simp [Matrix.conjTranspose_mul, ← Matrix.mul_assoc]
  have hsum : (S + Sᴴ).IsHermitian := by
    change (S + Sᴴ)ᴴ = S + Sᴴ
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose]
    exact add_comm _ _
  have hhalfSelf : IsSelfAdjoint (1 / 2 : ℝ) := by
    simp [isSelfAdjoint_iff]
  have hHerm : (selfEnergyHermitianPart R C).IsHermitian := by
    simpa [selfEnergyHermitianPart, S] using hsum.smul hhalfSelf
  have hGram : G.PosSemidef := by
    simpa [G, selfEnergyAbsorptiveGram] using absorptive_gram_posSemidef R C
  have hScaledGram : (ε • selfEnergyAbsorptiveGram R C).PosSemidef := by
    simpa [G, selfEnergyAbsorptiveGram] using hGram.smul hε
  have hhalf : (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 := by norm_num
  have hdecomp :
      S = (1 / 2 : ℝ) • (S + Sᴴ) + (1 / 2 : ℝ) • (S - Sᴴ) := by
    calc
      S = ((1 / 2 : ℝ) + (1 / 2 : ℝ)) • S := by rw [hhalf, one_smul]
      _ = (1 / 2 : ℝ) • S + (1 / 2 : ℝ) • S := add_smul _ _ _
      _ = ((1 / 2 : ℝ) • S + (1 / 2 : ℝ) • Sᴴ) +
          ((1 / 2 : ℝ) • S - (1 / 2 : ℝ) • Sᴴ) := by abel
      _ = (1 / 2 : ℝ) • (S + Sᴴ) + (1 / 2 : ℝ) • (S - Sᴴ) := by
        rw [smul_add, smul_sub]
  have hcoef :
      (1 / 2 : ℝ) • (-2 * Complex.I * (ε : ℂ)) =
        -(Complex.I * (ε : ℂ)) := by
    rw [Algebra.smul_def]
    push_cast
    rw [← mul_assoc _ (-2 * Complex.I), ← mul_assoc (1 / 2 : ℂ) (-2),
      show ((1 : ℂ) / 2) * (-2 : ℂ) = -1 by norm_num, neg_one_mul, neg_mul]
  have hscale :
      ((1 / 2 : ℝ) • (-2 * Complex.I * (ε : ℂ))) • G =
        -(Complex.I * (ε : ℂ)) • G := by
    exact congrArg (fun z : ℂ => z • G) hcoef
  have hscaleNested :
      (1 / 2 : ℝ) • ((-2 * Complex.I * (ε : ℂ)) • G) =
        -(Complex.I * (ε : ℂ)) • G := by
    calc
      (1 / 2 : ℝ) • ((-2 * Complex.I * (ε : ℂ)) • G) =
          ((1 / 2 : ℝ) • (-2 * Complex.I * (ε : ℂ))) • G := (smul_assoc _ _ _).symm
      _ = -(Complex.I * (ε : ℂ)) • G := hscale
  have hSplit :
      S = (1 / 2 : ℝ) • (S + Sᴴ) -
        (Complex.I * (ε : ℂ)) • G := by
    calc
      S = (1 / 2 : ℝ) • (S + Sᴴ) +
          (1 / 2 : ℝ) • (S - Sᴴ) := hdecomp
      _ = (1 / 2 : ℝ) • (S + Sᴴ) +
          (1 / 2 : ℝ) • ((-2 * Complex.I * (ε : ℂ)) • G) := by
        rw [hAbs]
      _ = (1 / 2 : ℝ) • (S + Sᴴ) -
          (Complex.I * (ε : ℂ)) • G := by
        simpa [sub_eq_add_neg, neg_smul] using
          congrArg ((1 / 2 : ℝ) • (S + Sᴴ) + ·) hscaleNested
  refine ⟨hHerm, hScaledGram, ?_⟩
  simpa [selfEnergyHermitianPart, selfEnergyAbsorptiveGram, S] using hSplit

/-- Positive imaginary energy supplies the resolvent and its absorptive
identity without an inverse witness as an input. -/
theorem shiftedQResolvent_absorptive_identity_of_pos
    (E ε : ℝ) (D : Matrix n n ℂ) (hD : Dᴴ = D) (hε : 0 < ε) :
    shiftedQResolvent E ε D - (shiftedQResolvent E ε D)ᴴ =
      (-2 * Complex.I * ε) •
        ((shiftedQResolvent E ε D)ᴴ * shiftedQResolvent E ε D) := by
  exact shiftedQResolvent_absorptive_identity E ε D (shiftedQResolvent E ε D) hD
    (shiftedQResolvent_rightInverse E ε D hD (ne_of_gt hε))

omit [Fintype m] [DecidableEq m] in
/-- The finite self-energy at positive imaginary energy has a negative
anti-Hermitian part given by a positive Gram matrix, with no inverse witness
as an input. -/
theorem selfEnergy_absorptive_identity_of_pos
    (E ε : ℝ) (D : Matrix n n ℂ) (C : Matrix n m ℂ)
    (hD : Dᴴ = D) (hε : 0 < ε) :
    Cᴴ * shiftedQResolvent E ε D * C -
        (Cᴴ * shiftedQResolvent E ε D * C)ᴴ =
      (-2 * Complex.I * ε) •
        (Cᴴ * (shiftedQResolvent E ε D)ᴴ * shiftedQResolvent E ε D * C) := by
  exact selfEnergy_absorptive_identity E ε D (shiftedQResolvent E ε D) C hD
    (shiftedQResolvent_rightInverse E ε D hD (ne_of_gt hε))

omit [Fintype m] [DecidableEq m] in
/-- At a real energy where the finite `Q` corner is a unit, its resolvent and
the corresponding coupled self-energy are Hermitian. The theorem records the
corner inverse equation alongside self-adjointness. -/
theorem realEnergy_selfEnergy_isHermitian_and_corner_inverse
    (E : ℝ) (D : Matrix n n ℂ) (C : Matrix n m ℂ)
    (hD : Dᴴ = D)
    (hunit : IsUnit (shiftedQCorner E 0 D)) :
    (Cᴴ * shiftedQResolvent E 0 D * C).IsHermitian ∧
      shiftedQCorner E 0 D * shiftedQResolvent E 0 D = 1 := by
  have hQ : (shiftedQCorner E 0 D).IsHermitian := by
    change (shiftedQCorner E 0 D)ᴴ = shiftedQCorner E 0 D
    rw [shiftedQCorner_conjTranspose E 0 D hD]
    simp [shiftedQCorner]
  have hR : (shiftedQResolvent E 0 D).IsHermitian := by
    exact hQ.inv
  have hdet : IsUnit (shiftedQCorner E 0 D).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hunit
  exact ⟨Matrix.isHermitian_conjTranspose_mul_mul C hR,
    Matrix.mul_nonsing_inv _ hdet⟩

/-- Finite-matrix Feshbach compression with the self-energy coupling order made
explicit. The off-diagonal blocks are `Cᴴ` and `C`, so the effective operator
is `e - a - Cᴴ * R * C`. The two-sided inverse hypotheses for the `Q` corner
and effective operator are retained; the conclusion gives both orders of the
full block inverse and its `P`-sector compression. -/
theorem finiteFeshbach_selfEnergy_resolvent_compression
    (e a D C R fInv : Matrix n n ℂ)
    (hQR : (e - D) * R = 1)
    (hQL : R * (e - D) = 1)
    (hFR : (e - a - Cᴴ * R * C) * fInv = 1)
    (hFL : fInv * (e - a - Cᴴ * R * C) = 1) :
    InfoGeometry.OperatorAlgebra.FeshbachSchurRiccatiBridge.energyResolvent
        e a Cᴴ C D *
      InfoGeometry.OperatorAlgebra.FeshbachSchurRiccatiBridge.blockSchurInv
        (-Cᴴ) (-C) R fInv = 1 ∧
    InfoGeometry.OperatorAlgebra.FeshbachSchurRiccatiBridge.blockSchurInv
        (-Cᴴ) (-C) R fInv *
      InfoGeometry.OperatorAlgebra.FeshbachSchurRiccatiBridge.energyResolvent
        e a Cᴴ C D = 1 ∧
    (InfoGeometry.OperatorAlgebra.FeshbachSchurRiccatiBridge.sectorProj0 :
        Matrix (Fin 2) (Fin 2) (Matrix n n ℂ)) *
      InfoGeometry.OperatorAlgebra.FeshbachSchurRiccatiBridge.blockSchurInv
        (-Cᴴ) (-C) R fInv *
      InfoGeometry.OperatorAlgebra.FeshbachSchurRiccatiBridge.sectorProj0 =
        ![![fInv, 0], ![0, 0]] := by
  exact InfoGeometry.OperatorAlgebra.FeshbachSchurRiccatiBridge.energy_feshbach_resolvent_compression
    (e := e) (a := a) (b := Cᴴ) (c := C) (d := D) (dInv := R) (fInv := fInv)
    hQR hQL hFR hFL

end InfoGeometry.OperatorAlgebra.FeshbachFiniteAbsorption
