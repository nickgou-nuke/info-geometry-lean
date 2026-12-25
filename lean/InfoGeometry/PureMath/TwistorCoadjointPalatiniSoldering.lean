/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.PureMath.TwistorCoadjointPalatiniSolderingBridge
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.Lie.Subalgebra
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Twistor Coadjoint, Palatini–Cartan Soldering, and `SU(2,2)` Quotient Formalization

Implements the `J22 = [[0, I₂], [I₂, 0]]` convention of `SU(2,2)` twistor geometry
on top of `InfoGeometry.PureMath.TwistorCoadjointPalatiniSolderingBridge` and
`InfoGeometry.Quantum.PauliSoldering` without duplicating existing owners:
1. Pauli soldering `pauliEquiv : (Fin 4 → ℝ) ≃ₗ[ℝ] Hermitian2` and Minkowski determinant.
2. `SU22` group, Lie algebra `su22`, origin parabolic `parabolicP`, and quotient
   soldering equivalences `(su22 ⧸ parabolicP) ≃ₗ[ℝ] Hermitian2 ≃ₗ[ℝ] (Fin 4 → ℝ)`.
3. `J22`-isotropic frames `IsJIsotropic`, Klein chart `kleinChart`, Hermiticity
   `kleinChart_isHermitian`, `normalizedPlucker`, `pluckerSpacetimePoint`, `pluckerLift`,
   and `parabolicUpper`.
4. Differentiable curve derivatives, Cartan tangent soldering
   `pluckerLift_cartanTangent_eq_deriv`, adjoint action `Ad_SU22`, and gauge-curve
   Maurer–Cartan quotient invariance `pluckerGaugeCurve_cartanTangent_eq_deriv`.
5. Positive-sign coadjoint functionals `twistorFunctional` and `bitwistorFunctional`,
   `SU(2,2)` coadjoint covariance, Hermitian translation pairings, and Pauli
   momentum 4-vector expansion.
-/

set_option autoImplicit false

noncomputable section

namespace TwistorCoadjointPalatiniSoldering

open Matrix
open InfoGeometry.Quantum.PauliSoldering
open InfoGeometry.PureMath.TwistorPluckerSolderingChartBridge
open InfoGeometry.PureMath.TwistorCoadjointPalatiniSolderingBridge
open scoped Matrix ComplexConjugate

abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℂ
abbrev Mat4 := Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ
abbrev Vec4 := (Fin 2 ⊕ Fin 2) → ℂ
abbrev Frame42 := Matrix (Fin 2 ⊕ Fin 2) (Fin 2) ℂ
abbrev Hermitian2 := HermitianPauliMatrix

/-! ## Part 1: Pauli Soldering -/

/-- Indexed Pauli basis `(σ₀, σ₁, σ₂, σ₃)` reusing `PauliSoldering`. -/
def pauliBasis (μ : Fin 4) : Mat2 :=
  match μ with
  | ⟨0, _⟩ => σ0
  | ⟨1, _⟩ => σ1
  | ⟨2, _⟩ => σ2
  | ⟨3, _⟩ => σ3

@[simp] theorem pauliBasis_zero : pauliBasis 0 = σ0 := rfl
@[simp] theorem pauliBasis_one : pauliBasis 1 = σ1 := rfl
@[simp] theorem pauliBasis_two : pauliBasis 2 = σ2 := rfl
@[simp] theorem pauliBasis_three : pauliBasis 3 = σ3 := rfl

@[simp] theorem pauliBasis_hermitian (μ : Fin 4) : (pauliBasis μ)ᴴ = pauliBasis μ := by
  fin_cases μ <;> simp

/-- Pauli soldering of a real four-vector `Fin 4 → ℝ`, delegating to `PauliSoldering.solder`. -/
def pauliMatrix (v : Fin 4 → ℝ) : Mat2 :=
  solder ((v 0 : ℂ), (v 1 : ℂ), (v 2 : ℂ), (v 3 : ℂ))

theorem pauliMatrix_eq_sum (v : Fin 4 → ℝ) :
    pauliMatrix v = ∑ μ : Fin 4, (v μ : ℂ) • pauliBasis μ := by
  rw [Fin.sum_univ_four]
  simp [pauliMatrix, solder, add_assoc]

@[simp] theorem pauliMatrix_hermitian (v : Fin 4 → ℝ) :
    (pauliMatrix v)ᴴ = pauliMatrix v :=
  solder_hermitian (v 0) (v 1) (v 2) (v 3)

/-- Real Pauli-trace coordinate readout `Fin 4 → ℝ`, reusing `hermitianPauliReadout`. -/
def pauliReadout (X : Mat2) : Fin 4 → ℝ :=
  let r := hermitianPauliReadout X
  ![r.1, r.2.1, r.2.2.1, r.2.2.2]

theorem pauliReadout_apply (X : Mat2) (μ : Fin 4) :
    pauliReadout X μ = (Matrix.trace (pauliBasis μ * X) / 2).re := by
  fin_cases μ <;> rfl

@[simp] theorem pauliReadout_pauliMatrix (v : Fin 4 → ℝ) :
    pauliReadout (pauliMatrix v) = v := by
  have h : hermitianPauliReadout (pauliMatrix v) = (v 0, v 1, v 2, v 3) :=
    hermitian_pauli_readout_solder (v 0, v 1, v 2, v 3)
  funext μ
  fin_cases μ <;> simp [pauliReadout, h]

theorem pauliMatrix_pauliReadout {X : Mat2} (hX : Xᴴ = X) :
    pauliMatrix (pauliReadout X) = X := by
  change solder (realFourVectorToComplex (hermitianPauliReadout X)) = X
  exact hermitian_pauli_readout_reconstructs X hX

/-- Linear equivalence between `Fin 4 → ℝ` and `ℝ × ℝ × ℝ × ℝ`. -/
private def fin4ToProd4Equiv : (Fin 4 → ℝ) ≃ₗ[ℝ] (ℝ × ℝ × ℝ × ℝ) where
  toFun v := (v 0, v 1, v 2, v 3)
  invFun x := ![x.1, x.2.1, x.2.2.1, x.2.2.2]
  left_inv v := by
    funext μ
    fin_cases μ <;> rfl
  right_inv x := by
    rcases x with ⟨x0, x1, x2, x3⟩
    rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Real-linear equivalence `(Fin 4 → ℝ) ≃ₗ[ℝ] Hermitian2` via Pauli soldering. -/
def pauliEquiv : (Fin 4 → ℝ) ≃ₗ[ℝ] Hermitian2 :=
  fin4ToProd4Equiv.trans realPauliSolderingLinearEquiv

@[simp] theorem pauliEquiv_apply_val (v : Fin 4 → ℝ) :
    (pauliEquiv v).1 = pauliMatrix v := rfl

@[simp] theorem pauliEquiv_symm_apply (X : Hermitian2) :
    pauliEquiv.symm X = pauliReadout X.1 := by
  funext μ
  fin_cases μ <;> rfl

/-- Determinant of a Pauli-soldered real four-vector equals its Minkowski norm (`+---`). -/
theorem pauliMatrix_det (v : Fin 4 → ℝ) :
    (pauliMatrix v).det = ((v 0 ^ 2 - (v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) : ℝ) : ℂ) := by
  simpa [pauliMatrix, realFourVectorToComplex, realMinkowskiSq] using
    real_pauli_solder_det (v 0, v 1, v 2, v 3)

/-! ## Part 2: `SU(2,2)` Group, Lie Algebra `su22`, and Parabolic Quotient Soldering -/

/-- Real off-diagonal twistor metric `J22 = [[0, I₂], [I₂, 0]]`. -/
def J22 : Mat4 := Matrix.fromBlocks 0 1 1 0

@[simp] theorem J22_hermitian : J22ᴴ = J22 := by
  rw [J22, Matrix.fromBlocks_conjTranspose]
  simp

@[simp] theorem J22_sq : J22 * J22 = 1 := by
  rw [J22, Matrix.fromBlocks_multiply]
  ext (i | i) (j | j) <;>
    simp [Matrix.fromBlocks_one, Matrix.one_apply, Matrix.zero_apply]

/-- Self-contained convention adapter between `J22` and `twistorMetric4` in `Bridge`. -/
def j22ConventionAdapter : Mat4 :=
  Matrix.fromBlocks 0 ((-Complex.I) • (1 : Mat2)) 1 0

/-- Inverse of `j22ConventionAdapter`. -/
def j22ConventionAdapterInv : Mat4 :=
  Matrix.fromBlocks 0 1 (Complex.I • (1 : Mat2)) 0

theorem j22ConventionAdapter_conjTranspose :
    j22ConventionAdapterᴴ = j22ConventionAdapterInv := by
  rw [j22ConventionAdapter, j22ConventionAdapterInv, Matrix.fromBlocks_conjTranspose]
  ext (i | i) (j | j) <;> simp [Complex.conj_I]

theorem j22ConventionAdapter_mul_inv :
    j22ConventionAdapter * j22ConventionAdapterInv = 1 := by
  rw [j22ConventionAdapter, j22ConventionAdapterInv, Matrix.fromBlocks_multiply]
  ext (i | i) (j | j) <;>
    simp [smul_smul, Complex.I_mul_I, Matrix.one_apply, Matrix.zero_apply]

theorem j22ConventionAdapter_metric_pullback :
    j22ConventionAdapterᴴ * J22 * j22ConventionAdapter = -twistorMetric4 := by
  rw [j22ConventionAdapter, J22, twistorMetric4, Matrix.fromBlocks_conjTranspose,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  ext (i | i) (j | j) <;> simp [smul_smul, Complex.I_mul_I] <;> ring

theorem j22ConventionAdapter_twistorMetric_pullback :
    j22ConventionAdapterᴴ * twistorMetric4 * j22ConventionAdapter = -J22 := by
  rw [j22ConventionAdapter, J22, twistorMetric4, Matrix.fromBlocks_conjTranspose,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  ext (i | i) (j | j) <;> simp [smul_smul, Complex.I_mul_I] <;> ring

private theorem reassoc_seven {A : Type*} [Semigroup A] (a b c d e f g : A) :
    a * b * c * d * e * f * g = a * (b * (c * d * e) * f) * g := by
  simp only [mul_assoc]

private theorem conjugation_preserves_isometry {A : Type*} [Ring A] [StarRing A]
    (u ui j k g : A) (hu : star u = ui) (hui : star ui = u)
    (hLeft : u * j * ui = -k) (hRight : ui * k * u = -j)
    (hg : star g * j * g = j) :
    star (u * g * ui) * k * (u * g * ui) = k := by
  rw [star_mul, star_mul, hui, hu]
  calc
    u * (star g * ui) * k * (u * g * ui) = u * (star g * (ui * k * u) * g) * ui := by
      simp only [mul_assoc]
    _ = u * (star g * (-j) * g) * ui := by rw [hRight]
    _ = u * (-(star g * j * g)) * ui := by
      simp only [mul_neg, neg_mul, mul_assoc]
    _ = -(u * j * ui) := by rw [hg]; simp only [mul_neg, neg_mul, mul_assoc]
    _ = -(-k) := by rw [hLeft]
    _ = k := neg_neg _

set_option maxHeartbeats 400000 in
theorem j22ConventionAdapter_conjugate_isometry (g : Mat4)
    (hg : gᴴ * J22 * g = J22) :
    (j22ConventionAdapter * g * j22ConventionAdapterInv)ᴴ * twistorMetric4 *
      (j22ConventionAdapter * g * j22ConventionAdapterInv) = twistorMetric4 := by
  have hcopull : j22ConventionAdapter * J22 * j22ConventionAdapterᴴ = -twistorMetric4 := by
    rw [j22ConventionAdapter, J22, twistorMetric4, Matrix.fromBlocks_conjTranspose,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    ext (i | i) (j | j) <;> simp [smul_smul, Complex.I_mul_I] <;> ring
  have hInvStar : j22ConventionAdapterInvᴴ = j22ConventionAdapter := by
    calc
      j22ConventionAdapterInvᴴ = j22ConventionAdapterᴴᴴ := by
        rw [← j22ConventionAdapter_conjTranspose]
      _ = j22ConventionAdapter := Matrix.conjTranspose_conjTranspose _
  have hcopull' : j22ConventionAdapter * J22 * j22ConventionAdapterInv = -twistorMetric4 := by
    simpa only [j22ConventionAdapter_conjTranspose] using hcopull
  have hmetric' : j22ConventionAdapterInv * twistorMetric4 * j22ConventionAdapter = -J22 := by
    simpa only [j22ConventionAdapter_conjTranspose] using
      j22ConventionAdapter_twistorMetric_pullback
  exact conjugation_preserves_isometry j22ConventionAdapter j22ConventionAdapterInv J22
    twistorMetric4 g j22ConventionAdapter_conjTranspose hInvStar hcopull' hmetric' hg

/-- Special unitary group `SU(2,2)` preserving the metric `J22`. -/
@[ext]
structure SU22 where
  val : Mat4
  conjTranspose_mul_J22_mul : valᴴ * J22 * val = J22
  det_eq_one : val.det = 1

namespace SU22

private theorem inv_left_mul (g : SU22) : (J22 * g.valᴴ * J22) * g.val = 1 := by
  calc
    (J22 * g.valᴴ * J22) * g.val = J22 * (g.valᴴ * J22 * g.val) := by
      simp only [Matrix.mul_assoc]
    _ = J22 * J22 := by rw [g.conjTranspose_mul_J22_mul]
    _ = 1 := J22_sq

private theorem inv_right_mul (g : SU22) : g.val * (J22 * g.valᴴ * J22) = 1 :=
  mul_eq_one_comm.mp (inv_left_mul g)

instance : Group SU22 where
  one := ⟨1, by simp, by simp⟩
  mul g h :=
    ⟨g.val * h.val,
      by
        rw [Matrix.conjTranspose_mul]
        calc
          h.valᴴ * g.valᴴ * J22 * (g.val * h.val)
              = h.valᴴ * (g.valᴴ * J22 * g.val) * h.val := by
                simp only [Matrix.mul_assoc]
          _ = h.valᴴ * J22 * h.val := by rw [g.conjTranspose_mul_J22_mul]
          _ = J22 := h.conjTranspose_mul_J22_mul,
      by rw [Matrix.det_mul, g.det_eq_one, h.det_eq_one, one_mul]⟩
  inv g :=
    ⟨J22 * g.valᴴ * J22,
      by
        have hconj : (J22 * g.valᴴ * J22)ᴴ = J22 * g.val * J22 := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, J22_hermitian,
            Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        rw [hconj]
        calc
          (J22 * g.val * J22) * J22 * (J22 * g.valᴴ * J22)
              = J22 * g.val * (J22 * J22) * (J22 * g.valᴴ * J22) := by
                simp only [Matrix.mul_assoc]
          _ = J22 * (g.val * (J22 * g.valᴴ * J22)) := by
                rw [J22_sq, Matrix.mul_one, Matrix.mul_assoc]
          _ = J22 * 1 := by rw [inv_right_mul g]
          _ = J22 := Matrix.mul_one _,
      by
        calc
          (J22 * g.valᴴ * J22).det
              = J22.det * g.valᴴ.det * J22.det := by rw [Matrix.det_mul, Matrix.det_mul]
          _ = J22.det * star g.val.det * J22.det := by rw [Matrix.det_conjTranspose]
          _ = J22.det * 1 * J22.det := by rw [g.det_eq_one, star_one]
          _ = (J22 * J22).det := by rw [mul_one, Matrix.det_mul]
          _ = 1 := by rw [J22_sq, Matrix.det_one]⟩
  mul_assoc a b c := by
    ext1
    exact Matrix.mul_assoc a.val b.val c.val
  one_mul a := by
    ext1
    exact Matrix.one_mul a.val
  mul_one a := by
    ext1
    exact Matrix.mul_one a.val
  inv_mul_cancel a := by
    ext1
    exact inv_left_mul a

@[simp] theorem one_val : (1 : SU22).val = 1 := rfl
@[simp] theorem mul_val (g h : SU22) : (g * h).val = g.val * h.val := rfl
@[simp] theorem inv_val (g : SU22) : g⁻¹.val = J22 * g.valᴴ * J22 := rfl

@[simp] theorem inv_mul_val (g : SU22) : g⁻¹.val * g.val = 1 :=
  inv_left_mul g

@[simp] theorem val_mul_inv (g : SU22) : g.val * g⁻¹.val = 1 :=
  inv_right_mul g

theorem conjTranspose_mul_J22 (g : SU22) : g.valᴴ * J22 = J22 * g⁻¹.val := by
  simp [inv_val, ← Matrix.mul_assoc, J22_sq]

theorem J22_mul_conjTranspose (g : SU22) : J22 * g.valᴴ = g⁻¹.val * J22 := by
  simp [inv_val, Matrix.mul_assoc, J22_sq]

end SU22

section LieQuotientSoldering

local instance : LieRing Mat4 := LieRing.ofAssociativeRing
local instance : LieAlgebra ℝ Mat4 := LieAlgebra.ofAssociativeAlgebra

/-- Real Lie algebra `su(2,2)` in the `J22` convention. -/
def su22 : LieSubalgebra ℝ Mat4 where
  carrier := { M : Mat4 | Mᴴ * J22 + J22 * M = 0 ∧ M.trace = 0 }
  zero_mem' := by simp
  add_mem' {X Y} hX hY := by
    refine ⟨?_, by simp [Matrix.trace_add, hX.2, hY.2]⟩
    rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add]
    calc
      Xᴴ * J22 + Yᴴ * J22 + (J22 * X + J22 * Y)
          = (Xᴴ * J22 + J22 * X) + (Yᴴ * J22 + J22 * Y) := by abel
      _ = 0 := by rw [hX.1, hY.1, add_zero]
  smul_mem' c {X} hX := by
    refine ⟨?_, by simp [Matrix.trace_smul, hX.2]⟩
    have hconj : ((c : ℝ) • X)ᴴ = (c : ℂ) • Xᴴ := by
      ext i j
      simp [Matrix.conjTranspose_apply]
    rw [hconj, show (c : ℝ) • X = (c : ℂ) • X from rfl]
    simp only [Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hX.1, smul_zero]
  lie_mem' {X Y} hX hY := by
    refine ⟨?_, by
      change (X * Y - Y * X).trace = 0
      rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]⟩
    change (X * Y - Y * X)ᴴ * J22 + J22 * (X * Y - Y * X) = 0
    have hXa : Xᴴ * J22 = -(J22 * X) := eq_neg_of_add_eq_zero_left hX.1
    have hYa : Yᴴ * J22 = -(J22 * Y) := eq_neg_of_add_eq_zero_left hY.1
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc Yᴴ Xᴴ J22, hXa,
      Matrix.mul_neg, ← Matrix.mul_assoc Yᴴ J22 X, hYa,
      Matrix.mul_assoc Xᴴ Yᴴ J22, hYa, Matrix.mul_neg,
      ← Matrix.mul_assoc Xᴴ J22 Y, hXa]
    noncomm_ring

/-- Origin parabolic Lie subalgebra `𝔭 ⊂ su22` (lower-left `2 × 2` block `= 0`). -/
def parabolicPLie : LieSubalgebra ℝ su22 where
  carrier := { M : su22 | M.1.submatrix Sum.inr Sum.inl = 0 }
  zero_mem' := by ext i j; rfl
  add_mem' {X Y} hX hY := by
    ext i j
    change X.1 (Sum.inr i) (Sum.inl j) + Y.1 (Sum.inr i) (Sum.inl j) = 0
    have hXij := congrArg (fun M : Mat2 => M i j) hX
    have hYij := congrArg (fun M : Mat2 => M i j) hY
    simp only [Matrix.submatrix_apply, Matrix.zero_apply] at hXij hYij
    rw [hXij, hYij, add_zero]
  smul_mem' c {X} hX := by
    ext i j
    change c • X.1 (Sum.inr i) (Sum.inl j) = 0
    have hXij := congrArg (fun M : Mat2 => M i j) hX
    simp only [Matrix.submatrix_apply, Matrix.zero_apply] at hXij
    rw [hXij, smul_zero]
  lie_mem' {X Y} hX hY := by
    ext i j
    change (X.1 * Y.1 - Y.1 * X.1) (Sum.inr i) (Sum.inl j) = 0
    have hX' : ∀ a b, X.1 (Sum.inr a) (Sum.inl b) = 0 := fun a b =>
      congrArg (fun M : Mat2 => M a b) hX
    have hY' : ∀ a b, Y.1 (Sum.inr a) (Sum.inl b) = 0 := fun a b =>
      congrArg (fun M : Mat2 => M a b) hY
    simp [Matrix.mul_apply, Fintype.sum_sum_type, hX', hY']

/-- Origin parabolic submodule `parabolicP ⊆ su22` for the quotient `su22 ⧸ parabolicP`. -/
def parabolicP : Submodule ℝ su22 := parabolicPLie.toSubmodule

theorem mem_parabolicP_iff (M : su22) :
    M ∈ parabolicP ↔ M.1.submatrix Sum.inr Sum.inl = 0 := Iff.rfl

/-- Lower-left `J22`-Hermitian translation block `[[0, 0], [i X, 0]]`. -/
def hermitianTranslation (X : Mat2) : Mat4 :=
  Matrix.fromBlocks 0 0 (Complex.I • X) 0

theorem hermitianTranslation_mem (X : Hermitian2) :
    hermitianTranslation X.1 ∈ su22 := by
  refine ⟨?_, ?_⟩
  · rw [hermitianTranslation, J22, Matrix.fromBlocks_conjTranspose,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]
    have hX : (Complex.I • X.1)ᴴ = (-Complex.I) • X.1 := by
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I, X.2]
    rw [hX]
    simp [Matrix.fromBlocks_zero]
  · simp [hermitianTranslation, Matrix.trace, Matrix.diag]

theorem su22_lowerLeft_skew (M : su22) :
    (M.1.submatrix Sum.inr Sum.inl)ᴴ + M.1.submatrix Sum.inr Sum.inl = 0 := by
  have h11 := M.2.1
  ext i j
  have hij := congrArg (fun A : Mat4 => A (Sum.inl i) (Sum.inl j)) h11
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_sum_type, J22, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.one_apply,
    Matrix.zero_apply, zero_mul, mul_zero, add_zero, zero_add, ite_mul, mul_ite,
    one_mul, mul_one, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    if_true] at hij
  simpa [Matrix.submatrix_apply, Matrix.conjTranspose_apply] using hij

/-- Soldering projection `su22 →ₗ[ℝ] Hermitian2`, mapping `M ↦ (-i) M[2:4, 0:2]`. -/
def solderingMap : su22 →ₗ[ℝ] Hermitian2 where
  toFun M :=
    ⟨(-Complex.I) • M.1.submatrix Sum.inr Sum.inl, by
      have hskew : (M.1.submatrix Sum.inr Sum.inl)ᴴ = -(M.1.submatrix Sum.inr Sum.inl) :=
        eq_neg_of_add_eq_zero_left (su22_lowerLeft_skew M)
      change ((-Complex.I) • M.1.submatrix Sum.inr Sum.inl)ᴴ =
        (-Complex.I) • M.1.submatrix Sum.inr Sum.inl
      rw [Matrix.conjTranspose_smul, hskew]
      simp [Complex.star_def]⟩
  map_add' M N := by
    apply Subtype.ext
    ext i j
    change (-Complex.I) * (M.1 (Sum.inr i) (Sum.inl j) + N.1 (Sum.inr i) (Sum.inl j)) =
      (-Complex.I) * M.1 (Sum.inr i) (Sum.inl j) +
      (-Complex.I) * N.1 (Sum.inr i) (Sum.inl j)
    ring
  map_smul' r M := by
    apply Subtype.ext
    ext i j
    change (-Complex.I) * ((r : ℂ) * M.1 (Sum.inr i) (Sum.inl j)) =
      (r : ℂ) * ((-Complex.I) * M.1 (Sum.inr i) (Sum.inl j))
    ring

theorem parabolicP_eq_ker : parabolicP = solderingMap.ker := by
  ext M
  rw [mem_parabolicP_iff, LinearMap.mem_ker]
  constructor
  · intro h
    apply Subtype.ext
    change (-Complex.I) • M.1.submatrix Sum.inr Sum.inl = 0
    rw [h, smul_zero]
  · intro h
    have hv : (-Complex.I) • M.1.submatrix Sum.inr Sum.inl = 0 := congrArg Subtype.val h
    have hv' := congrArg (fun A : Mat2 => Complex.I • A) hv
    simpa [smul_smul, Complex.I_mul_I] using hv'

theorem solderingMap_surjective : Function.Surjective solderingMap := by
  intro X
  refine ⟨⟨hermitianTranslation X.1, hermitianTranslation_mem X⟩, ?_⟩
  apply Subtype.ext
  ext i j
  change (-Complex.I) * (Complex.I * X.1 i j) = X.1 i j
  rw [← mul_assoc]
  have hI : -Complex.I * Complex.I = 1 := by norm_num
  rw [hI, one_mul]

/-- Tangent quotient soldering equivalence `(su22 ⧸ parabolicP) ≃ₗ[ℝ] Hermitian2`. -/
def solderingEquiv : (su22 ⧸ parabolicP) ≃ₗ[ℝ] Hermitian2 :=
  (Submodule.quotEquivOfEq parabolicP solderingMap.ker parabolicP_eq_ker).trans
    (solderingMap.quotKerEquivOfSurjective solderingMap_surjective)

@[simp] theorem solderingEquiv_mk (M : su22) :
    solderingEquiv (Submodule.Quotient.mk M) = solderingMap M := by
  simp [solderingEquiv]

/-- Tangent quotient soldering equivalence `(su22 ⧸ parabolicP) ≃ₗ[ℝ] (Fin 4 → ℝ)`. -/
def solderingFourVecEquiv : (su22 ⧸ parabolicP) ≃ₗ[ℝ] (Fin 4 → ℝ) :=
  solderingEquiv.trans pauliEquiv.symm

@[simp] theorem solderingFourVecEquiv_mk (M : su22) :
    solderingFourVecEquiv (Submodule.Quotient.mk M) = pauliReadout (solderingMap M).1 := rfl

end LieQuotientSoldering

/-! ## Part 3: Klein Chart and Plücker Lift -/

/-- A `4 × 2` frame `u = [A; B]` is `J22`-isotropic iff `uᴴ * J22 * u = 0`. -/
def IsJIsotropic (u : Frame42) : Prop :=
  uᴴ * J22 * u = 0

/-- Klein chart extraction `(-i) B A⁻¹` on `4 × 2` frames `u = [A; B]`. -/
def kleinChart (u : Frame42) : Mat2 :=
  (-Complex.I) • (u.submatrix Sum.inr id * (u.submatrix Sum.inl id)⁻¹)

private theorem isJIsotropic_blocks (u : Frame42) :
    uᴴ * J22 * u =
      (u.submatrix Sum.inl id)ᴴ * u.submatrix Sum.inr id +
        (u.submatrix Sum.inr id)ᴴ * u.submatrix Sum.inl id := by
  ext i j
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
    Fintype.sum_sum_type, J22, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
  ring

set_option maxHeartbeats 400000 in
/-- A `J22`-isotropic frame with invertible upper `2 × 2` block yields a Hermitian Klein chart. -/
theorem kleinChart_isHermitian (u : Frame42) (hiso : IsJIsotropic u)
    (hA : IsUnit (u.submatrix Sum.inl id).det) :
    (kleinChart u)ᴴ = kleinChart u := by
  let A : Mat2 := u.submatrix Sum.inl id
  let B : Mat2 := u.submatrix Sum.inr id
  have hAB : Aᴴ * B + Bᴴ * A = 0 := by
    rw [← isJIsotropic_blocks u]
    exact hiso
  have hinvR : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA
  have hinvR_star : (A⁻¹)ᴴ * Aᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, hinvR, Matrix.conjTranspose_one]
  have hmult : (A⁻¹)ᴴ * (Aᴴ * B + Bᴴ * A) * A⁻¹ = 0 := by
    rw [hAB, Matrix.mul_zero, Matrix.zero_mul]
  have hskew : B * A⁻¹ + (B * A⁻¹)ᴴ = 0 := by
    calc
      B * A⁻¹ + (B * A⁻¹)ᴴ
          = ((A⁻¹)ᴴ * Aᴴ) * (B * A⁻¹) + ((A⁻¹)ᴴ * Bᴴ) * (A * A⁻¹) := by
            rw [Matrix.conjTranspose_mul, hinvR_star, hinvR, Matrix.one_mul, Matrix.mul_one]
      _ = (A⁻¹)ᴴ * (Aᴴ * B + Bᴴ * A) * A⁻¹ := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = 0 := hmult
  have hBA : (B * A⁻¹)ᴴ = -(B * A⁻¹) := by
    ext i j
    have hij := congrArg (fun M : Mat2 => M i j) hskew
    simpa only [Matrix.add_apply, Matrix.conjTranspose_apply, Matrix.neg_apply] using
      (eq_neg_of_add_eq_zero_right hij)
  change ((-Complex.I) • (B * A⁻¹))ᴴ = (-Complex.I) • (B * A⁻¹)
  rw [Matrix.conjTranspose_smul, hBA]
  simp

/-- Normalized Plücker frame `[I₂; i X]` in `Frame42`. -/
def normalizedPlucker (X : Mat2) : Frame42 :=
  Matrix.of fun i j =>
    match i with
    | Sum.inl i => (1 : Mat2) i j
    | Sum.inr i => (Complex.I • X) i j

@[simp] theorem normalizedPlucker_upper (X : Mat2) :
    (normalizedPlucker X).submatrix Sum.inl id = 1 := by
  ext i j; rfl

@[simp] theorem normalizedPlucker_lower (X : Mat2) :
    (normalizedPlucker X).submatrix Sum.inr id = Complex.I • X := by
  ext i j; rfl

@[simp] theorem kleinChart_normalizedPlucker (X : Mat2) :
    kleinChart (normalizedPlucker X) = X := by
  simp [kleinChart, smul_smul, Complex.I_mul_I]

theorem normalizedPlucker_isJIsotropic (X : Mat2) (hX : Xᴴ = X) :
    IsJIsotropic (normalizedPlucker X) := by
  rw [IsJIsotropic, isJIsotropic_blocks]
  simp [Matrix.conjTranspose_smul, Complex.conj_I, hX]

/-- Spacetime four-vector readout of a `4 × 2` frame via its Klein chart. -/
def pluckerSpacetimePoint (u : Frame42) : Fin 4 → ℝ :=
  pauliReadout (kleinChart u)

@[simp] theorem pluckerSpacetimePoint_normalizedPlucker (v : Fin 4 → ℝ) :
    pluckerSpacetimePoint (normalizedPlucker (pauliMatrix v)) = v := by
  simp [pluckerSpacetimePoint]

/-- Lower-triangular `SU(2,2)` Plücker lift `[[I₂, 0], [i X, I₂]]`. -/
def pluckerLift (X : Hermitian2) : SU22 where
  val := Matrix.fromBlocks 1 0 (Complex.I • X.1) 1
  conjTranspose_mul_J22_mul := by
    have hX : (Complex.I • X.1)ᴴ = (-Complex.I) • X.1 := by
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I, X.2]
    rw [J22, Matrix.fromBlocks_conjTranspose, hX, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply]
    simp
  det_eq_one := by
    rw [Matrix.det_fromBlocks_zero₁₂]
    simp

@[simp] theorem pluckerLift_val (X : Hermitian2) :
    (pluckerLift X).val = Matrix.fromBlocks 1 0 (Complex.I • X.1) 1 := rfl

@[simp] theorem pluckerLift_inv_val (X : Hermitian2) :
    (pluckerLift X)⁻¹.val = Matrix.fromBlocks 1 0 ((-Complex.I) • X.1) 1 := by
  have hX : (Complex.I • X.1)ᴴ = (-Complex.I) • X.1 := by
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I, X.2]
  rw [SU22.inv_val, pluckerLift_val, J22, Matrix.fromBlocks_conjTranspose, hX,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp

theorem pluckerLift_maps_origin (X : Hermitian2) :
    (pluckerLift X).val * normalizedPlucker 0 = normalizedPlucker X.1 := by
  ext i j
  rcases i with i | i <;>
    simp [pluckerLift_val, normalizedPlucker, Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.one_apply]

/-- Upper-triangular parabolic element `[[R, i R B], [0, (Rᴴ)⁻¹]] ∈ SU22` for `det R = 1`, `Bᴴ = B`. -/
def parabolicUpper (R : Mat2) (hR : R.det = 1) (B : Hermitian2) : SU22 where
  val := Matrix.fromBlocks R (Complex.I • (R * B.1)) 0 (Matrix.adjugate Rᴴ)
  conjTranspose_mul_J22_mul := by
    have hRD : Rᴴ * Matrix.adjugate Rᴴ = 1 := by
      rw [Matrix.mul_adjugate, Matrix.det_conjTranspose, hR, star_one, one_smul]
    have hDR : (Matrix.adjugate Rᴴ)ᴴ * R = 1 := by
      have h := congrArg Matrix.conjTranspose hRD
      simpa [Matrix.conjTranspose_mul] using h
    have hRB : (Complex.I • (R * B.1))ᴴ = (-Complex.I) • (B.1 * Rᴴ) := by
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Complex.star_def,
        Complex.conj_I, B.2]
    rw [J22, Matrix.fromBlocks_conjTranspose, hRB, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply]
    simp only [Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero, zero_add,
      add_zero, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, hRD, hDR,
      Matrix.mul_one]
    simp [Matrix.mul_assoc, hRD, neg_smul]
  det_eq_one := by
    have hRD : Rᴴ * Matrix.adjugate Rᴴ = 1 := by
      rw [Matrix.mul_adjugate, Matrix.det_conjTranspose, hR, star_one, one_smul]
    have hDdet : (Matrix.adjugate Rᴴ).det = 1 := by
      have h := congrArg Matrix.det hRD
      rw [Matrix.det_mul, Matrix.det_conjTranspose, hR, star_one, one_mul, Matrix.det_one] at h
      exact h
    rw [Matrix.det_fromBlocks_zero₂₁, hR, hDdet, one_mul]

@[simp] theorem parabolicUpper_val (R : Mat2) (hR : R.det = 1) (B : Hermitian2) :
    (parabolicUpper R hR B).val =
      Matrix.fromBlocks R (Complex.I • (R * B.1)) 0 (Matrix.adjugate Rᴴ) := rfl

@[simp] theorem parabolicUpper_lowerLeft (R : Mat2) (hR : R.det = 1) (B : Hermitian2) :
    (parabolicUpper R hR B).val.submatrix Sum.inr Sum.inl = 0 := by
  ext i j
  simp [parabolicUpper_val, Matrix.fromBlocks_apply₂₁]

/-! ## Part 4: Curve Derivatives, Adjoint Action, and Cartan Tangent Soldering -/

/-- Entrywise product derivative on `Mat4` using `HasDerivAt.fun_sum` and `HasDerivAt.mul` on `ℂ`
(avoids `[NormedAlgebra ℝ Mat4]`). -/
private theorem mat4_hasDerivAt_mul {f g : ℝ → Mat4} {df dg : Mat4} {t : ℝ}
    (hf : HasDerivAt f df t) (hg : HasDerivAt g dg t) :
    HasDerivAt (fun s => f s * g s) (df * g t + f t * dg) t := by
  have hF : ∀ i j : Fin 2 ⊕ Fin 2, HasDerivAt (fun s => f s i j) (df i j) t := by
    intro i j
    exact (hasDerivAt_pi.mp (hasDerivAt_pi.mp hf i) j)
  have hG : ∀ i j : Fin 2 ⊕ Fin 2, HasDerivAt (fun s => g s i j) (dg i j) t := by
    intro i j
    exact (hasDerivAt_pi.mp (hasDerivAt_pi.mp hg i) j)
  apply hasDerivAt_pi.2
  intro i
  apply hasDerivAt_pi.2
  intro j
  have hsum : HasDerivAt (fun s => ∑ l : Fin 2 ⊕ Fin 2, f s i l * g s l j)
      (∑ l : Fin 2 ⊕ Fin 2, (df i l * g t l j + f t i l * dg l j)) t :=
    HasDerivAt.fun_sum fun l _ => (hF i l).mul (hG l j)
  simpa only [Matrix.mul_apply, Matrix.add_apply, Finset.sum_add_distrib] using hsum

/-- Along a differentiable Hermitian curve `X(s)`, the spacetime coordinate curve
`pluckerSpacetimePoint (normalizedPlucker (X s))` has derivative `pauliEquiv.symm dX`. -/
theorem pluckerCurve_pauliReadout_hasDerivAt
    (X : ℝ → Hermitian2) (dX : Hermitian2) (t : ℝ)
    (hX : HasDerivAt (fun s => (X s).1) dX.1 t) :
    HasDerivAt (fun s => pluckerSpacetimePoint (normalizedPlucker (X s).1))
      (pauliEquiv.symm dX) t := by
  have hfun : (fun s => pluckerSpacetimePoint (normalizedPlucker (X s).1)) =
      fun s => pauliReadout (X s).1 := by
    funext s
    simp [pluckerSpacetimePoint]
  rw [hfun, pauliEquiv_symm_apply]
  rw [hasDerivAt_pi]
  intro μ
  simp only [pauliReadout_apply]
  have htr : HasDerivAt (fun s => Matrix.trace (pauliBasis μ * (X s).1) / 2)
      (Matrix.trace (pauliBasis μ * dX.1) / 2) t := by
    apply HasDerivAt.div_const
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    apply HasDerivAt.fun_sum
    intro i _
    apply HasDerivAt.fun_sum
    intro k _
    exact (hasDerivAt_pi.mp (hasDerivAt_pi.mp hX k) i).const_mul (pauliBasis μ i k)
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t htr

/-- Derivative of the Plücker lift curve `s ↦ (pluckerLift (X s)).val`. -/
theorem pluckerLift_hasDerivAt
    (X : ℝ → Hermitian2) (dX : Hermitian2) (t : ℝ)
    (hX : HasDerivAt (fun s => (X s).1) dX.1 t) :
    HasDerivAt (fun s => (pluckerLift (X s)).val) (hermitianTranslation dX.1) t := by
  apply hasDerivAt_pi.2
  intro i
  apply hasDerivAt_pi.2
  intro j
  rcases i with i | i <;> rcases j with j | j
  · have hc : HasDerivAt (fun _ : ℝ => (1 : Mat2) i j) 0 t := hasDerivAt_const t _
    simpa [pluckerLift_val, hermitianTranslation, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂] using hc
  · have hc : HasDerivAt (fun _ : ℝ => (0 : ℂ)) 0 t := hasDerivAt_const t _
    simpa [pluckerLift_val, hermitianTranslation, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂] using hc
  · have hXij : HasDerivAt (fun s => (X s).1 i j) (dX.1 i j) t :=
      hasDerivAt_pi.mp (hasDerivAt_pi.mp hX i) j
    simpa [pluckerLift_val, hermitianTranslation, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      smul_eq_mul] using hXij.const_mul Complex.I
  · have hc : HasDerivAt (fun _ : ℝ => (1 : Mat2) i j) 0 t := hasDerivAt_const t _
    simpa [pluckerLift_val, hermitianTranslation, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂] using hc

private theorem pluckerLift_inv_mul_hermitianTranslation_eq (X dX : Hermitian2) :
    (pluckerLift X)⁻¹.val * hermitianTranslation dX.1 = hermitianTranslation dX.1 := by
  rw [pluckerLift_inv_val, hermitianTranslation, Matrix.fromBlocks_multiply]
  simp

private theorem pluckerLift_inv_mul_hermitianTranslation_mem (X dX : Hermitian2) :
    (pluckerLift X)⁻¹.val * hermitianTranslation dX.1 ∈ su22 := by
  rw [pluckerLift_inv_mul_hermitianTranslation_eq]
  exact hermitianTranslation_mem dX

/-- The left-invariant Cartan tangent `(pluckerLift (X t))⁻¹ * (pluckerLift (X ·))'(t)`
lies in `su22` and maps under `solderingEquiv` to `dX`. -/
theorem pluckerLift_cartanTangent_eq_deriv
    (X : ℝ → Hermitian2) (dX : Hermitian2) (t : ℝ)
    (hX : HasDerivAt (fun s => (X s).1) dX.1 t) :
    let Ω : su22 :=
      ⟨(pluckerLift (X t))⁻¹.val * hermitianTranslation dX.1,
        pluckerLift_inv_mul_hermitianTranslation_mem (X t) dX⟩
    HasDerivAt (fun s => (pluckerLift (X s)).val) (hermitianTranslation dX.1) t ∧
      Ω.1 = hermitianTranslation dX.1 ∧
      solderingEquiv (Submodule.Quotient.mk Ω) = dX := by
  intro Ω
  have hΩ_eq : (pluckerLift (X t))⁻¹.val * hermitianTranslation dX.1 =
      hermitianTranslation dX.1 :=
    pluckerLift_inv_mul_hermitianTranslation_eq (X t) dX
  refine ⟨pluckerLift_hasDerivAt X dX t hX, ?_, ?_⟩
  · exact hΩ_eq
  · have hsub : Ω = ⟨hermitianTranslation dX.1, hermitianTranslation_mem dX⟩ :=
      Subtype.ext (by dsimp [Ω]; exact hΩ_eq)
    rw [hsub, solderingEquiv_mk]
    apply Subtype.ext
    ext i j
    change -Complex.I * (Complex.I * dX.1 i j) = dX.1 i j
    rw [← mul_assoc]
    have hI : -Complex.I * Complex.I = 1 := by norm_num
    rw [hI, one_mul]

section AdjointAndGauge

local instance : LieRing Mat4 := LieRing.ofAssociativeRing
local instance : LieAlgebra ℝ Mat4 := LieAlgebra.ofAssociativeAlgebra

set_option maxHeartbeats 400000 in
private theorem conjugate_su22_skew_closed (g gi X : Mat4)
    (hgiJ : giᴴ * J22 = J22 * g) (hJgi : J22 * gi = gᴴ * J22)
    (hX : Xᴴ * J22 + J22 * X = 0) :
    (g * X * gi)ᴴ * J22 + J22 * (g * X * gi) = 0 := by
  exact twistor_conjugate_skew_closed (s := fun x : Mat4 => xᴴ)
    (hs := fun x y => Matrix.conjTranspose_mul x y) J22 gi g X hJgi.symm hgiJ.symm hX

set_option maxHeartbeats 400000 in
/-- Adjoint action `Ad_g(M) = g * M * g⁻¹` as a real-linear automorphism of `su22`. -/
def Ad_SU22 (g : SU22) : su22 ≃ₗ[ℝ] su22 where
  toFun M :=
    ⟨g.val * M.1 * g⁻¹.val, by
      refine ⟨?_, ?_⟩
      · have hg_star : g.valᴴ * J22 = J22 * g⁻¹.val := g.conjTranspose_mul_J22
        have hginv_star : (g⁻¹.val)ᴴ * J22 = J22 * g.val := by
          simpa only [inv_inv] using (g⁻¹).conjTranspose_mul_J22
        exact conjugate_su22_skew_closed g.val g⁻¹.val M.1
          hginv_star hg_star.symm M.2.1
      · calc
          (g.val * M.1 * g⁻¹.val).trace = (g⁻¹.val * (g.val * M.1)).trace :=
            Matrix.trace_mul_comm _ _
          _ = ((g⁻¹.val * g.val) * M.1).trace := by simp only [Matrix.mul_assoc]
          _ = M.1.trace := by rw [g.inv_mul_val, Matrix.one_mul]
          _ = 0 := M.2.2⟩
  invFun M :=
    ⟨g⁻¹.val * M.1 * g.val, by
      refine ⟨?_, ?_⟩
      · have hginv_star : (g⁻¹.val)ᴴ * J22 = J22 * g.val := by
          simpa only [inv_inv] using (g⁻¹).conjTranspose_mul_J22
        have hg_star : g.valᴴ * J22 = J22 * g⁻¹.val := g.conjTranspose_mul_J22
        exact conjugate_su22_skew_closed g⁻¹.val g.val M.1
          hg_star hginv_star.symm M.2.1
      · calc
          (g⁻¹.val * M.1 * g.val).trace = (g.val * (g⁻¹.val * M.1)).trace :=
            Matrix.trace_mul_comm _ _
          _ = ((g.val * g⁻¹.val) * M.1).trace := by simp only [Matrix.mul_assoc]
          _ = M.1.trace := by rw [g.val_mul_inv, Matrix.one_mul]
          _ = 0 := M.2.2⟩
  left_inv M := by
    apply Subtype.ext
    calc
      g⁻¹.val * (g.val * M.1 * g⁻¹.val) * g.val
          = (g⁻¹.val * g.val) * M.1 * (g⁻¹.val * g.val) := by
            simp only [Matrix.mul_assoc]
      _ = M.1 := by rw [g.inv_mul_val, Matrix.one_mul, Matrix.mul_one]
  right_inv M := by
    apply Subtype.ext
    calc
      g.val * (g⁻¹.val * M.1 * g.val) * g⁻¹.val
          = (g.val * g⁻¹.val) * M.1 * (g.val * g⁻¹.val) := by
            simp only [Matrix.mul_assoc]
      _ = M.1 := by rw [g.val_mul_inv, Matrix.one_mul, Matrix.mul_one]
  map_add' M N := by
    apply Subtype.ext
    change g.val * (M.1 + N.1) * g⁻¹.val =
      g.val * M.1 * g⁻¹.val + g.val * N.1 * g⁻¹.val
    noncomm_ring
  map_smul' r M := by
    apply Subtype.ext
    simp only [SetLike.val_smul, RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul]

@[simp] theorem Ad_SU22_apply_val (g : SU22) (M : su22) :
    (Ad_SU22 g M).1 = g.val * M.1 * g⁻¹.val := rfl

@[simp] theorem Ad_SU22_symm_apply_val (g : SU22) (M : su22) :
    ((Ad_SU22 g).symm M).1 = g⁻¹.val * M.1 * g.val := rfl

set_option maxHeartbeats 400000 in
private theorem gauge_product_identity {A : Type*} [Ring A]
    (u li T L U du : A) (hliT : li * T = T) (hliL : li * L = 1) :
    u * T * U + u * du = u * li * (T * U + L * du) := by
  calc
    u * T * U + u * du = u * (li * T) * U + u * du := by rw [hliT]
    _ = u * li * (T * U) + u * du := by noncomm_ring
    _ = u * li * (T * U) + u * ((li * L) * du) := by rw [hliL]; simp
    _ = u * li * (T * U) + u * (li * (L * du)) := by congr 2; exact mul_assoc _ _ _
    _ = u * li * (T * U + L * du) := by noncomm_ring

set_option maxHeartbeats 400000 in
/-- Gauge-transformed Plücker curve `g(s) = pluckerLift(X(s)) * parabolicUpper(R(s), B(s))`:
its Cartan Maurer–Cartan form `g(t)⁻¹ g'(t)` lies in `su22`, projects modulo `parabolicP`
to `Ad_{u(t)⁻¹}(Ω_L)`, and its soldering readout equals `R(t)ᴴ * dX * R(t)`. -/
theorem pluckerGaugeCurve_cartanTangent_eq_deriv
    (X : ℝ → Hermitian2) (dX : Hermitian2)
    (R : ℝ → Mat2) (hR : ∀ s, (R s).det = 1) (B : ℝ → Hermitian2)
    (du : Mat4) (t : ℝ)
    (hX : HasDerivAt (fun s => (X s).1) dX.1 t)
    (hu : HasDerivAt (fun s => (parabolicUpper (R s) (hR s) (B s)).val) du t)
    (hdu_mem : (parabolicUpper (R t) (hR t) (B t))⁻¹.val * du ∈ su22)
    (hdu_para : ((parabolicUpper (R t) (hR t) (B t))⁻¹.val * du).submatrix Sum.inr Sum.inl = 0) :
    let u := fun s => parabolicUpper (R s) (hR s) (B s)
    let g := fun s => pluckerLift (X s) * u s
    let dg := hermitianTranslation dX.1 * (u t).val + (pluckerLift (X t)).val * du
    let ΩL : su22 :=
      ⟨(pluckerLift (X t))⁻¹.val * hermitianTranslation dX.1,
        pluckerLift_inv_mul_hermitianTranslation_mem (X t) dX⟩
    let Ωu : su22 := ⟨(u t)⁻¹.val * du, hdu_mem⟩
    let Ωg : su22 := Ad_SU22 (u t)⁻¹ ΩL + Ωu
    HasDerivAt (fun s => (g s).val) dg t ∧
      Ωg.1 = (g t)⁻¹.val * dg ∧
      (Submodule.Quotient.mk Ωg : su22 ⧸ parabolicP) =
        Submodule.Quotient.mk (Ad_SU22 (u t)⁻¹ ΩL) ∧
      (solderingEquiv (Submodule.Quotient.mk Ωg)).1 = (R t)ᴴ * dX.1 * R t := by
  intro u g dg ΩL Ωu Ωg
  have hderiv : HasDerivAt (fun s => (g s).val) dg t := by
    simpa [g, dg, u, SU22.mul_val] using
      mat4_hasDerivAt_mul (pluckerLift_hasDerivAt X dX t hX) hu
  have hΩg_eq : Ωg.1 = (g t)⁻¹.val * dg := by
    have hginv : (g t)⁻¹ = (u t)⁻¹ * (pluckerLift (X t))⁻¹ := mul_inv_rev (pluckerLift (X t)) (u t)
    rw [hginv, SU22.mul_val]
    change (Ad_SU22 (u t)⁻¹ ΩL).1 + Ωu.1 =
      (u t)⁻¹.val * (pluckerLift (X t))⁻¹.val * dg
    rw [Ad_SU22_apply_val, inv_inv]
    have hΩL_val : ΩL.1 = hermitianTranslation dX.1 :=
      pluckerLift_inv_mul_hermitianTranslation_eq (X t) dX
    have hT : (pluckerLift (X t))⁻¹.val * hermitianTranslation dX.1 =
        hermitianTranslation dX.1 := pluckerLift_inv_mul_hermitianTranslation_eq (X t) dX
    change (u t)⁻¹.val * ΩL.1 * (u t).val + (u t)⁻¹.val * du =
      (u t)⁻¹.val * (pluckerLift (X t))⁻¹.val *
        (hermitianTranslation dX.1 * (u t).val + (pluckerLift (X t)).val * du)
    rw [hΩL_val]
    exact gauge_product_identity (u t)⁻¹.val (pluckerLift (X t))⁻¹.val
      (hermitianTranslation dX.1) (pluckerLift (X t)).val (u t).val du hT
      (SU22.inv_mul_val (pluckerLift (X t)))
  have hΩu_mem : Ωu ∈ parabolicP := by
    apply (mem_parabolicP_iff Ωu).2
    change ((u t)⁻¹.val * du).submatrix Sum.inr Sum.inl = 0 at hdu_para
    exact hdu_para
  have hquot :
      (Submodule.Quotient.mk Ωg : su22 ⧸ parabolicP) =
        Submodule.Quotient.mk (Ad_SU22 (u t)⁻¹ ΩL) := by
    have hzero : (Submodule.Quotient.mk Ωu : su22 ⧸ parabolicP) = 0 :=
      (Submodule.Quotient.mk_eq_zero parabolicP).mpr hΩu_mem
    change Submodule.Quotient.mk (Ad_SU22 (u t)⁻¹ ΩL + Ωu) = _
    rw [Submodule.Quotient.mk_add, hzero, add_zero]
  have hsold : (solderingEquiv (Submodule.Quotient.mk Ωg)).1 = (R t)ᴴ * dX.1 * R t := by
    rw [hquot, solderingEquiv_mk]
    have hΩL_eq : ΩL.1 = hermitianTranslation dX.1 :=
      pluckerLift_inv_mul_hermitianTranslation_eq (X t) dX
    have hu_inv : (u t)⁻¹.val =
        Matrix.fromBlocks (Matrix.adjugate (R t)ᴴ)ᴴ
          ((-Complex.I) • ((B t).1 * (R t)ᴴ)) 0 (R t)ᴴ := by
      have hRB : (Complex.I • (R t * (B t).1))ᴴ = (-Complex.I) • ((B t).1 * (R t)ᴴ) := by
        rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Complex.star_def,
          Complex.conj_I, (B t).2]
      rw [SU22.inv_val]
      rw [parabolicUpper_val, J22, Matrix.fromBlocks_conjTranspose, hRB,
        Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp
    have hAd_lower :
        ((Ad_SU22 (u t)⁻¹ ΩL).1).submatrix Sum.inr Sum.inl =
          Complex.I • ((R t)ᴴ * dX.1 * R t) := by
      rw [Ad_SU22_apply_val, inv_inv, hΩL_eq, hu_inv]
      rw [hermitianTranslation, parabolicUpper_val, Matrix.fromBlocks_multiply,
        Matrix.fromBlocks_multiply]
      ext i j
      simp [Matrix.fromBlocks_apply₂₁, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    change ((-Complex.I) • ((Ad_SU22 (u t)⁻¹ ΩL).1).submatrix Sum.inr Sum.inl) =
      (R t)ᴴ * dX.1 * R t
    rw [hAd_lower, smul_smul]
    simp [Complex.I_mul_I]
  exact ⟨hderiv, hΩg_eq, hquot, hsold⟩

end AdjointAndGauge

/-! ## Part 5: Coadjoint Functionals and Covariance (`+` sign convention) -/

section CoadjointFunctionals

local instance : LieRing Mat4 := LieRing.ofAssociativeRing
local instance : LieAlgebra ℝ Mat4 := LieAlgebra.ofAssociativeAlgebra

/-- 1-twistor coadjoint functional `M ↦ Im(Zᴴ J22 M Z)` on `su22` (`+` sign convention). -/
def twistorFunctional (Z : Vec4) : su22 →ₗ[ℝ] ℝ where
  toFun M := (Matrix.trace (M.1 * Matrix.vecMulVec Z (star Z ᵥ* J22))).im
  map_add' M N := by
    simp [Matrix.add_mul, Matrix.trace_add]
  map_smul' r M := by
    have hsmul : ((r : ℝ) • M).1 = (r : ℂ) • M.1 := rfl
    simp [hsmul, Matrix.smul_mul, Matrix.trace_smul]

/-- Bitwistor / matrix coadjoint functional `M ↦ Im(tr(M B))` on `su22` (`+` sign convention). -/
def bitwistorFunctional (B : Mat4) : su22 →ₗ[ℝ] ℝ where
  toFun M := (Matrix.trace (M.1 * B)).im
  map_add' M N := by
    simp [Matrix.add_mul, Matrix.trace_add]
  map_smul' r M := by
    have hsmul : ((r : ℝ) • M).1 = (r : ℂ) • M.1 := rfl
    simp [hsmul, Matrix.smul_mul, Matrix.trace_smul]

@[simp] theorem bitwistorFunctional_apply (B : Mat4) (M : su22) :
    bitwistorFunctional B M = (Matrix.trace (M.1 * B)).im := rfl

private theorem star_mulVec_eq (g : Mat4) (Z : Vec4) :
    star (g *ᵥ Z) = star Z ᵥ* gᴴ := by
  ext j
  simp [Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply, mul_comm]

/-- Equality of the 1-twistor functional and the rank-1 matrix coadjoint functional. -/
theorem twistorFunctional_spinorFormula (Z : Vec4) (M : su22) :
    twistorFunctional Z M = (star Z ⬝ᵥ (J22 *ᵥ (M.1 *ᵥ Z))).im := by
  have h : (star Z ⬝ᵥ (J22 *ᵥ (M.1 *ᵥ Z))).im =
      (Matrix.trace (M.1 * Matrix.vecMulVec Z (star Z ᵥ* J22))).im := by
    have hmul : M.1 * Matrix.vecMulVec Z (star Z ᵥ* J22) =
        Matrix.vecMulVec (M.1 *ᵥ Z) (star Z ᵥ* J22) := by
      ext i j
      simp [Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct]
      ring
    have hdot : star Z ⬝ᵥ (J22 *ᵥ (M.1 *ᵥ Z)) =
        (M.1 *ᵥ Z) ⬝ᵥ (star Z ᵥ* J22) := by
      calc
        star Z ⬝ᵥ (J22 *ᵥ (M.1 *ᵥ Z)) = (star Z ᵥ* J22) ⬝ᵥ (M.1 *ᵥ Z) :=
          Matrix.dotProduct_mulVec _ _ _
        _ = (M.1 *ᵥ Z) ⬝ᵥ (star Z ᵥ* J22) := dotProduct_comm _ _
    rw [hmul, Matrix.trace_vecMulVec, hdot]
  change (Matrix.trace (M.1 * Matrix.vecMulVec Z (star Z ᵥ* J22))).im = _
  exact h.symm

theorem twistor_eq_bitwistor_apply (Z : Vec4) (M : su22) :
    twistorFunctional Z M = bitwistorFunctional (Matrix.vecMulVec Z (star Z ᵥ* J22)) M := rfl

theorem twistor_eq_bitwistor (Z : Vec4) :
    twistorFunctional Z = bitwistorFunctional (Matrix.vecMulVec Z (star Z ᵥ* J22)) := by
  ext M
  exact twistor_eq_bitwistor_apply Z M

/-- Coadjoint action `B ↦ g * B * g⁻¹` on `Mat4`. -/
def coadjointAction (g : SU22) (B : Mat4) : Mat4 :=
  g.val * B * g⁻¹.val

set_option maxHeartbeats 400000 in
/-- Coadjoint covariance of `bitwistorFunctional` under `SU22`. -/
theorem bitwistorFunctional_coadjoint_covariant (g : SU22) (B : Mat4) (M : su22) :
    bitwistorFunctional (coadjointAction g B) M = bitwistorFunctional B (Ad_SU22 g⁻¹ M) := by
  have htr : Matrix.trace (M.1 * (g.val * B * g⁻¹.val)) =
      Matrix.trace ((g⁻¹.val * M.1 * g.val) * B) := by
    have hassoc1 : M.1 * (g.val * B * g⁻¹.val) = (M.1 * g.val * B) * g⁻¹.val := by
      calc
        M.1 * (g.val * B * g⁻¹.val) = (M.1 * (g.val * B)) * g⁻¹.val :=
          (Matrix.mul_assoc M.1 (g.val * B) g⁻¹.val).symm
        _ = (M.1 * g.val * B) * g⁻¹.val :=
          congrArg (fun W : Mat4 => W * g⁻¹.val) (Matrix.mul_assoc M.1 g.val B).symm
    have hassoc2 : g⁻¹.val * (M.1 * g.val * B) = (g⁻¹.val * M.1 * g.val) * B := by
      calc
        g⁻¹.val * (M.1 * g.val * B) = (g⁻¹.val * (M.1 * g.val)) * B :=
          (Matrix.mul_assoc g⁻¹.val (M.1 * g.val) B).symm
        _ = (g⁻¹.val * M.1 * g.val) * B :=
          congrArg (fun W : Mat4 => W * B) (Matrix.mul_assoc g⁻¹.val M.1 g.val).symm
    calc
      Matrix.trace (M.1 * (g.val * B * g⁻¹.val)) =
          Matrix.trace ((M.1 * g.val * B) * g⁻¹.val) := congrArg Matrix.trace hassoc1
      _ = Matrix.trace (g⁻¹.val * (M.1 * g.val * B)) :=
        Matrix.trace_mul_comm (M.1 * g.val * B) g⁻¹.val
      _ = Matrix.trace ((g⁻¹.val * M.1 * g.val) * B) := congrArg Matrix.trace hassoc2
  have hAd : (Ad_SU22 g⁻¹ M).1 = g⁻¹.val * M.1 * g.val := by
    have hinv_val : (g⁻¹)⁻¹.val = g.val := congrArg SU22.val (inv_inv g)
    calc
      (Ad_SU22 g⁻¹ M).1 = g⁻¹.val * M.1 * (g⁻¹)⁻¹.val := rfl
      _ = g⁻¹.val * M.1 * g.val := by rw [hinv_val]
  calc
    bitwistorFunctional (coadjointAction g B) M =
        (Matrix.trace (M.1 * (g.val * B * g⁻¹.val))).im := rfl
    _ = (Matrix.trace ((g⁻¹.val * M.1 * g.val) * B)).im := congrArg Complex.im htr
    _ = bitwistorFunctional B (Ad_SU22 g⁻¹ M) := by
      rw [bitwistorFunctional_apply, hAd]

set_option maxHeartbeats 400000 in
/-- Coadjoint covariance of `twistorFunctional` under `SU22`. -/
theorem twistorFunctional_coadjoint_covariant (g : SU22) (Z : Vec4) (M : su22) :
    twistorFunctional (g.val *ᵥ Z) M = twistorFunctional Z (Ad_SU22 g⁻¹ M) := by
  have vec_mul_mul (v : Vec4) (A B : Mat4) :
      v ᵥ* (A * B) = (v ᵥ* A) ᵥ* B := by
    ext j
    simp [Matrix.vecMul, Matrix.mul_apply, dotProduct, Finset.mul_sum, Finset.sum_mul]
    ring
  have hrow : star (g.val *ᵥ Z) ᵥ* J22 = star Z ᵥ* (J22 * g⁻¹.val) := by
    calc
      star (g.val *ᵥ Z) ᵥ* J22 = (star Z ᵥ* g.valᴴ) ᵥ* J22 := by
        rw [star_mulVec_eq]
      _ = star Z ᵥ* (g.valᴴ * J22) := (vec_mul_mul (star Z) g.valᴴ J22).symm
      _ = star Z ᵥ* (J22 * g⁻¹.val) := by rw [g.conjTranspose_mul_J22]
  have hrow_assoc : star Z ᵥ* (J22 * g⁻¹.val) = (star Z ᵥ* J22) ᵥ* g⁻¹.val := by
    exact vec_mul_mul (star Z) J22 g⁻¹.val
  have hmatrix :
      Matrix.vecMulVec (g.val *ᵥ Z) (star (g.val *ᵥ Z) ᵥ* J22) =
        g.val * Matrix.vecMulVec Z (star Z ᵥ* J22) * g⁻¹.val := by
    rw [hrow, hrow_assoc, ← Matrix.vecMulVec_mul, ← Matrix.mul_vecMulVec]
  have hEqL : twistorFunctional (g.val *ᵥ Z) M =
      bitwistorFunctional (Matrix.vecMulVec (g.val *ᵥ Z)
        (star (g.val *ᵥ Z) ᵥ* J22)) M := twistor_eq_bitwistor_apply _ _
  calc
    twistorFunctional (g.val *ᵥ Z) M =
        bitwistorFunctional (Matrix.vecMulVec (g.val *ᵥ Z)
          (star (g.val *ᵥ Z) ᵥ* J22)) M := hEqL
    _ = bitwistorFunctional (coadjointAction g
          (Matrix.vecMulVec Z (star Z ᵥ* J22))) M := by
      unfold coadjointAction
      rw [← hmatrix]
    _ = bitwistorFunctional (Matrix.vecMulVec Z (star Z ᵥ* J22)) (Ad_SU22 g⁻¹ M) :=
          bitwistorFunctional_coadjoint_covariant g _ M
    _ = twistorFunctional Z (Ad_SU22 g⁻¹ M) := rfl

/-- Evaluation of `twistorFunctional Z` on a Hermitian translation `hermitianTranslation X.1`. -/
theorem twistorFunctional_hermitianTranslation (Z : Vec4) (X : Hermitian2) :
    twistorFunctional Z ⟨hermitianTranslation X.1, hermitianTranslation_mem X⟩ =
      (star (Z ∘ Sum.inl) ⬝ᵥ (X.1 *ᵥ (Z ∘ Sum.inl))).re := by
  rw [twistorFunctional_spinorFormula]
  have hmv : J22 *ᵥ (hermitianTranslation X.1 *ᵥ Z) =
      Sum.elim ((Complex.I • X.1) *ᵥ (Z ∘ Sum.inl)) 0 := by
    ext (i | i)
    · simp [J22, hermitianTranslation, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
    · simp [J22, hermitianTranslation, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
  have hdot :
      star Z ⬝ᵥ (J22 *ᵥ (hermitianTranslation X.1 *ᵥ Z)) =
        Complex.I * (star (Z ∘ Sum.inl) ⬝ᵥ (X.1 *ᵥ (Z ∘ Sum.inl))) := by
    rw [hmv]
    simp [dotProduct, Fintype.sum_sum_type, Matrix.smul_mulVec, dotProduct_smul]
    ring
  change (star Z ⬝ᵥ (J22 *ᵥ (hermitianTranslation X.1 *ᵥ Z))).im = _
  rw [hdot, Complex.mul_im]
  simp

/-- Evaluation of `bitwistorFunctional B` on a Hermitian translation `hermitianTranslation X.1`. -/
theorem bitwistorFunctional_hermitianTranslation (B : Mat4) (X : Hermitian2) :
    bitwistorFunctional B ⟨hermitianTranslation X.1, hermitianTranslation_mem X⟩ =
      (Matrix.trace (X.1 * B.submatrix Sum.inl Sum.inr)).re := by
  have htr : Matrix.trace (hermitianTranslation X.1 * B) =
      Complex.I * Matrix.trace (X.1 * B.submatrix Sum.inl Sum.inr) := by
    simp only [hermitianTranslation, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
      zero_mul, Finset.sum_const_zero, add_zero, zero_add, Matrix.smul_apply,
      smul_eq_mul, Matrix.submatrix_apply, id_eq]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  change (Matrix.trace (hermitianTranslation X.1 * B)).im = _
  rw [htr, Complex.mul_im]
  simp

private theorem bitwistorFunctional_add_matrix (B₁ B₂ : Mat4) (M : su22) :
    bitwistorFunctional (B₁ + B₂) M =
      bitwistorFunctional B₁ M + bitwistorFunctional B₂ M := by
  simp [bitwistorFunctional, Matrix.mul_add, Matrix.trace_add]

/-- Pairing of a two-twistor coadjoint matrix with a Hermitian translation `hermitianTranslation X.1`. -/
theorem bitwistorOfPair_hermitianTranslation (Z₁ Z₂ : Vec4) (X : Hermitian2) :
    bitwistorFunctional
        (Matrix.vecMulVec Z₁ (star Z₁ ᵥ* J22) + Matrix.vecMulVec Z₂ (star Z₂ ᵥ* J22))
        ⟨hermitianTranslation X.1, hermitianTranslation_mem X⟩ =
      (star (Z₁ ∘ Sum.inl) ⬝ᵥ (X.1 *ᵥ (Z₁ ∘ Sum.inl))).re +
        (star (Z₂ ∘ Sum.inl) ⬝ᵥ (X.1 *ᵥ (Z₂ ∘ Sum.inl))).re := by
  rw [bitwistorFunctional_add_matrix,
    ← congrFun (congrArg (fun f : su22 →ₗ[ℝ] ℝ => (f : su22 → ℝ)) (twistor_eq_bitwistor Z₁)),
    ← congrFun (congrArg (fun f : su22 →ₗ[ℝ] ℝ => (f : su22 → ℝ)) (twistor_eq_bitwistor Z₂)),
    twistorFunctional_hermitianTranslation, twistorFunctional_hermitianTranslation]

/-- Momentum 4-vector extracted from a 2-component spinor `ω : Fin 2 → ℂ` via the Pauli basis. -/
def momentumFourVector (ω : Fin 2 → ℂ) : Fin 4 → ℝ :=
  fun μ => (star ω ⬝ᵥ (pauliBasis μ *ᵥ ω)).re

private theorem spinor_expectation_pauliMatrix (ω : Fin 2 → ℂ) (v : Fin 4 → ℝ) :
    (star ω ⬝ᵥ (pauliMatrix v *ᵥ ω)).re =
      ∑ μ : Fin 4, v μ * momentumFourVector ω μ := by
  rw [pauliMatrix_eq_sum]
  have hmv : (∑ μ : Fin 4, (v μ : ℂ) • pauliBasis μ) *ᵥ ω =
      ∑ μ : Fin 4, (v μ : ℂ) • (pauliBasis μ *ᵥ ω) := by
    ext i
    simp [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    ring
  rw [hmv, dotProduct_sum]
  simp only [dotProduct_smul, smul_eq_mul, Complex.re_sum, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rfl

/-- Expansion of the bitwistor pairing on a Pauli-soldered translation into the sum
of 4-momenta `∑ μ, v μ * (p₁ μ + p₂ μ)`. -/
theorem bitwistorFunctional_pauliTranslation (Z₁ Z₂ : Vec4) (v : Fin 4 → ℝ) :
    bitwistorFunctional
        (Matrix.vecMulVec Z₁ (star Z₁ ᵥ* J22) + Matrix.vecMulVec Z₂ (star Z₂ ᵥ* J22))
        ⟨hermitianTranslation (pauliMatrix v), hermitianTranslation_mem (pauliEquiv v)⟩ =
      ∑ μ : Fin 4, v μ *
        (momentumFourVector (Z₁ ∘ Sum.inl) μ + momentumFourVector (Z₂ ∘ Sum.inl) μ) := by
  have hX : (pauliEquiv v).1 = pauliMatrix v := rfl
  have hpair := bitwistorOfPair_hermitianTranslation Z₁ Z₂ (pauliEquiv v)
  simp only [hX] at hpair
  rw [hpair, spinor_expectation_pauliMatrix, spinor_expectation_pauliMatrix,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [mul_add]

end CoadjointFunctionals

/-- Non-commutativity witness in `Mat2` and `Mat4` (reused from `Bridge`). -/
theorem noncomm_witnesses :
    mat2CE01 * mat2CE10 ≠ mat2CE10 * mat2CE01 ∧
      cartanE1 * cartanF1 ≠ cartanF1 * cartanE1 :=
  ⟨mat2c_e01_e10_noncomm, cartan_e1_f1_noncomm⟩

end TwistorCoadjointPalatiniSoldering

#print axioms TwistorCoadjointPalatiniSoldering.twistorFunctional_spinorFormula
#print axioms TwistorCoadjointPalatiniSoldering.bitwistorFunctional_coadjoint_covariant
#print axioms TwistorCoadjointPalatiniSoldering.twistorFunctional_coadjoint_covariant
