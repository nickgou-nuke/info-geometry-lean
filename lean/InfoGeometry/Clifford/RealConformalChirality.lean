/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Clifford.RealConformalGeometry
import InfoGeometry.Clifford.RealSpacetimeMassSigns
import InfoGeometry.Algebra.LinearInvolutionProjectors
import InfoGeometry.Algebra.AntilinearSquare

/-!
# Real chirality from two internal square-minus-one actions

The ordered six-generator pseudoscalar of the native `(2,4)` Clifford algebra
has square `-1`. Consequently its affine half-elements are not idempotents.
Combining its left action with right multiplication by the spatial bivector
`γ₁γ₂` gives an actual real linear involution. Its complementary projectors
reuse the existing linear-involution owner.

The carrier here is the full real Clifford algebra. No minimal-ideal dimension,
twistor norm, mass-shell, or helicity classification is inferred from this
operator decomposition.
-/

noncomputable section

namespace InfoGeometry.Clifford.RealConformalChirality

open RealConformalGeometry
open scoped Matrix

/-- Positive conformal generator in the native quotient. -/
def ePlus : Cl24 := CliffordAlgebra.ι Q24 ((1, 0), 0)

/-- Negative conformal generator in the native quotient. -/
def eMinus : Cl24 := CliffordAlgebra.ι Q24 ((0, 1), 0)

/-- The four spacetime generators embedded into the orthogonal sum. -/
def gamma (i : Fin 4) : Cl24 :=
  CliffordAlgebra.ι Q24 (0, HestenesCl14.basisVec i)

@[simp] theorem matrixEquiv_ePlus :
    matrixEquiv ePlus = !![0, 1; 1, 0] := by
  simp [ePlus, matrixEquiv_iota]

@[simp] theorem matrixEquiv_eMinus :
    matrixEquiv eMinus = !![0, -1; 1, 0] := by
  simp [eMinus, matrixEquiv_iota]

@[simp] theorem matrixEquiv_gamma (i : Fin 4) :
    matrixEquiv (gamma i) = SplitAtomDoubling.twisted (HestenesCl14.gamma i) := by
  simp [gamma, matrixEquiv_iota, HestenesCl14.gamma, SplitAtomDoubling.twisted]

/-- The orientation is `e₊ e₋ γ₀ γ₁ γ₂ γ₃`. -/
def I6 : Cl24 := ePlus * eMinus * gamma 0 * gamma 1 * gamma 2 * gamma 3

/-- The existing native spacetime volume appears on opposite diagonal blocks. -/
theorem matrixEquiv_I6 :
    matrixEquiv I6 =
      SplitAtomDoubling.twisted (RealSpacetimeSpinor.volume : HestenesCl14.Cl14) := by
  simp only [I6, map_mul, matrixEquiv_ePlus, matrixEquiv_eMinus, matrixEquiv_gamma]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [SplitAtomDoubling.twisted, Matrix.mul_apply, Fin.sum_univ_two,
      RealSpacetimeSpinor.volume, RealSpacetimeSpinor.evenPair_val, mul_assoc]

/-- In signature `(2,4)` the real pseudoscalar is a square-minus-one element. -/
theorem I6_sq : I6 * I6 = -1 := by
  apply matrixEquiv.injective
  simp only [map_mul, map_neg, map_one, matrixEquiv_I6]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [SplitAtomDoubling.twisted, Matrix.mul_apply, Fin.sum_univ_two,
      RealSpacetimeMassSigns.volume_sq]

theorem I6_anticommutes_gamma (i : Fin 4) :
    I6 * gamma i = -(gamma i * I6) := by
  apply matrixEquiv.injective
  simp only [map_mul, map_neg, matrixEquiv_I6, matrixEquiv_gamma]
  apply Matrix.ext
  intro j k
  fin_cases j <;> fin_cases k <;>
    simp [SplitAtomDoubling.twisted, Matrix.mul_apply, Fin.sum_univ_two,
      RealSpacetimeMassSigns.volume_anticommutes_gamma]

/-- The requested oriented internal rotation plane. -/
def J : Cl24 := gamma 1 * gamma 2

theorem J_sq : J * J = -1 := by
  have hswap : HestenesCl14.gamma 2 * HestenesCl14.gamma 1 =
      -(HestenesCl14.gamma 1 * HestenesCl14.gamma 2) :=
    eq_neg_of_add_eq_zero_left (HestenesCl14.gamma_anticomm (by decide))
  have hsq : (HestenesCl14.gamma 1 * HestenesCl14.gamma 2) *
      (HestenesCl14.gamma 1 * HestenesCl14.gamma 2) = -1 := by
    calc
      _ = HestenesCl14.gamma 1 *
          (HestenesCl14.gamma 2 * HestenesCl14.gamma 1) * HestenesCl14.gamma 2 := by
        simp only [mul_assoc]
      _ = -(HestenesCl14.gamma 1 * HestenesCl14.gamma 1) *
          (HestenesCl14.gamma 2 * HestenesCl14.gamma 2) := by
        rw [hswap]
        noncomm_ring
      _ = -1 := by
        rw [HestenesCl14.gamma_one_sq, HestenesCl14.gamma_two_sq]
        norm_num
  apply matrixEquiv.injective
  simp only [J, map_mul, map_neg, map_one, matrixEquiv_gamma,
    SplitAtomDoubling.twisted_mul]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [SplitAtomDoubling.repeated, Matrix.mul_apply, Fin.sum_univ_two, hsq]

def pseudoscalarHalfPlus : Cl24 := (1 / 2 : ℝ) • (1 + I6)

def pseudoscalarHalfMinus : Cl24 := (1 / 2 : ℝ) • (1 - I6)

/-- Exact obstruction to treating `(1+I₆)/2` as a real algebra projector. -/
theorem pseudoscalarHalfPlus_defect :
    pseudoscalarHalfPlus * pseudoscalarHalfPlus - pseudoscalarHalfPlus =
      (-1 / 2 : ℝ) • (1 : Cl24) := by
  simpa [pseudoscalarHalfPlus, neg_div, one_div, neg_smul] using
    Algebra.AntilinearSquare.half_average_defect_of_negative_square I6 I6_sq

/-- The other sign has the same nonzero idempotence defect. -/
theorem pseudoscalarHalfMinus_defect :
    pseudoscalarHalfMinus * pseudoscalarHalfMinus - pseudoscalarHalfMinus =
      (-1 / 2 : ℝ) • (1 : Cl24) := by
  simpa [pseudoscalarHalfMinus, sub_eq_add_neg, neg_div, one_div, neg_smul] using
    Algebra.AntilinearSquare.half_average_defect_of_negative_square (-I6)
      (by simpa using I6_sq)

theorem pseudoscalarHalfPlus_not_idempotent :
    pseudoscalarHalfPlus * pseudoscalarHalfPlus ≠ pseudoscalarHalfPlus := by
  exact Algebra.AntilinearSquare.half_average_not_idempotent I6 I6_sq

theorem pseudoscalarHalfMinus_not_idempotent :
    pseudoscalarHalfMinus * pseudoscalarHalfMinus ≠ pseudoscalarHalfMinus := by
  simpa [pseudoscalarHalfMinus, sub_eq_add_neg] using
    Algebra.AntilinearSquare.half_average_not_idempotent (-I6) (by simpa using I6_sq)

/-- Left pseudoscalar action combined with a commuting right action;
no commutation of the two algebra elements is assumed. -/
def chirality : Cl24 →ₗ[ℝ] Cl24 where
  toFun ψ := I6 * ψ * J
  map_add' ψ φ := by simp [mul_add, add_mul]
  map_smul' r ψ := by simp [smul_mul_assoc]

@[simp] theorem chirality_apply (ψ : Cl24) : chirality ψ = I6 * ψ * J := rfl

theorem chirality_sq (ψ : Cl24) : chirality (chirality ψ) = ψ := by
  change I6 * (I6 * ψ * J) * J = ψ
  calc
    _ = (I6 * I6) * ψ * (J * J) := by simp only [mul_assoc]
    _ = ψ := by rw [I6_sq, J_sq]; simp

theorem chirality_comp_self : chirality.comp chirality = LinearMap.id := by
  ext ψ
  exact chirality_sq ψ

/-- The four spacetime generators exchange the eigenspaces of the real involution. -/
theorem chirality_gamma_mul (i : Fin 4) (ψ : Cl24) :
    chirality (gamma i * ψ) = -(gamma i * chirality ψ) := by
  simp only [chirality_apply]
  rw [← mul_assoc I6 (gamma i) ψ, I6_anticommutes_gamma]
  simp only [neg_mul, mul_assoc]

def chiralityPlus : Cl24 →ₗ[ℝ] Cl24 :=
  Algebra.LinearInvolutionProjectors.plus chirality (1 / 2 : ℝ)

def chiralityMinus : Cl24 →ₗ[ℝ] Cl24 :=
  Algebra.LinearInvolutionProjectors.minus chirality (1 / 2 : ℝ)

theorem chiralityPlus_idempotent :
    chiralityPlus.comp chiralityPlus = chiralityPlus :=
  Algebra.LinearInvolutionProjectors.plus_comp_plus
    (u := chirality) (half := (1 / 2 : ℝ)) (by norm_num) chirality_comp_self

theorem chiralityMinus_idempotent :
    chiralityMinus.comp chiralityMinus = chiralityMinus :=
  Algebra.LinearInvolutionProjectors.minus_comp_minus
    (u := chirality) (half := (1 / 2 : ℝ)) (by norm_num) chirality_comp_self

theorem chiralityPlus_comp_chiralityMinus :
    chiralityPlus.comp chiralityMinus = 0 :=
  Algebra.LinearInvolutionProjectors.plus_comp_minus
    (u := chirality) (half := (1 / 2 : ℝ)) chirality_comp_self

theorem chiralityMinus_comp_chiralityPlus :
    chiralityMinus.comp chiralityPlus = 0 :=
  Algebra.LinearInvolutionProjectors.minus_comp_plus
    (u := chirality) (half := (1 / 2 : ℝ)) chirality_comp_self

theorem chiralityPlus_add_chiralityMinus :
    chiralityPlus + chiralityMinus = LinearMap.id :=
  Algebra.LinearInvolutionProjectors.plus_add_minus
    (u := chirality) (half := (1 / 2 : ℝ)) (by norm_num)

end InfoGeometry.Clifford.RealConformalChirality
