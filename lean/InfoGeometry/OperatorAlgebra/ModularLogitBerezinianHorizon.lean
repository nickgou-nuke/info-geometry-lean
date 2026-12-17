module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Modular Logit Squashing, Super-Berezinian Schur Duality, and BCS Bogoliubov Circle

Authors: InfoGeometry Engine Contributors

Pure mathematical Lean 4 formalization connecting:
1. **Modular Logit & Kato–Fermi Horizon (`ModularLogitSquashing`)**:
   - `fermiSigmoid K = (1 + exp K)⁻¹`, polarization `fermiPol K = 2 * fermiSigmoid K - 1 = -tanh(K/2)`,
     scalar Kato overlap `katoHorizonScalar K = tanh(K/2)^2`, exact logit inverse `log ((1 - ρ) / ρ) = K`,
     and slope-temperature duality `T * (v_F / T) = v_F`.
2. **Commutative vs. Super-Grassmann Schur–Berezinian Duality (`SchurComplementBerezinian`)**:
   - Contrasts the commutative block Schur product identity `(A - B D⁻¹ C) D = A (D - C A⁻¹ B)`
     against the odd-anticommuting supermatrix identity `(A - B D⁻¹ C)(D - C A⁻¹ B) = A D`
     when `{B, C} = 0` and `C^2 = 0`, explaining why superdeterminants invert the second Schur factor.
3. **Orthogonal BCS Bogoliubov Circle (`BCSBogoliubovHorizon`)**:
   - `bcsMat u v * (bcsMat u v)ᵀ = 1`, `det = 1`, and `(2 v^2 - 1)^2 + 4 (u v)^2 = 1` on `u^2 + v^2 = 1`.
-/

namespace InfoGeometry.OperatorAlgebra.ModularLogitBerezinianHorizon

noncomputable section

/-! ## Section 1: Modular Logit & Kato Horizon Identities -/

section ModularLogitSquashing

/-- Fermi–Dirac / modular sigmoid squashing `ρ(K) = (1 + exp K)⁻¹`. -/
def fermiSigmoid (K : ℝ) : ℝ := (1 + Real.exp K)⁻¹

/-- Fermi-edge polarization `B(K) = 2 ρ(K) - 1`. -/
def fermiPol (K : ℝ) : ℝ := 2 * fermiSigmoid K - 1

/-- Scalar Kato overlap invariant `Υ(K) = (2 ρ(K) - 1)^2`. -/
def katoHorizonScalar (K : ℝ) : ℝ := (fermiPol K) ^ 2

theorem fermiSigmoid_zero : fermiSigmoid 0 = 1 / 2 := by
  dsimp [fermiSigmoid]
  norm_num [Real.exp_zero]

theorem fermiPol_zero : fermiPol 0 = 0 := by
  dsimp [fermiPol]
  rw [fermiSigmoid_zero]
  norm_num

theorem katoHorizonScalar_zero : katoHorizonScalar 0 = 0 := by
  dsimp [katoHorizonScalar]
  rw [fermiPol_zero]
  norm_num

theorem fermiSigmoid_pos (K : ℝ) : 0 < fermiSigmoid K := by
  dsimp [fermiSigmoid]
  have h : 0 < 1 + Real.exp K := by linarith [Real.exp_pos K]
  exact inv_pos.mpr h

theorem fermiSigmoid_lt_one (K : ℝ) : fermiSigmoid K < 1 := by
  dsimp [fermiSigmoid]
  have hexp : 0 < Real.exp K := Real.exp_pos K
  have h1 : 1 < 1 + Real.exp K := by linarith
  exact inv_lt_one_of_one_lt₀ h1

theorem fermiPol_eq_neg_tanh_half (K : ℝ) : fermiPol K = -Real.tanh (K / 2) := by
  dsimp [fermiPol, fermiSigmoid]
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have he : Real.exp (K / 2) ≠ 0 := Real.exp_ne_zero _
  have hK : Real.exp K = Real.exp (K / 2) * Real.exp (K / 2) := by
    rw [← Real.exp_add, add_halves]
  have hneg : Real.exp (-(K / 2)) = (Real.exp (K / 2))⁻¹ := Real.exp_neg _
  have hd1 : 1 + Real.exp K ≠ 0 := by linarith [Real.exp_pos K]
  have hd2 : (Real.exp (K / 2) + Real.exp (-(K / 2))) / 2 ≠ 0 := by
    linarith [Real.exp_pos (K / 2), Real.exp_pos (-(K / 2))]
  rw [hK, hneg]
  field_simp
  ring

theorem katoHorizonScalar_eq_tanh_sq (K : ℝ) :
    katoHorizonScalar K = (Real.tanh (K / 2)) ^ 2 := by
  dsimp [katoHorizonScalar]
  rw [fermiPol_eq_neg_tanh_half, neg_sq]

/-- Exact logit inverse of Fermi–Dirac / modular squashing: `log ((1 - ρ) / ρ) = K`. -/
theorem logit_fermiSigmoid (K : ℝ) :
    Real.log ((1 - fermiSigmoid K) / fermiSigmoid K) = K := by
  dsimp [fermiSigmoid]
  have hd : 1 + Real.exp K ≠ 0 := by linarith [Real.exp_pos K]
  have hfrac : (1 - (1 + Real.exp K)⁻¹) / (1 + Real.exp K)⁻¹ = Real.exp K := by
    field_simp
    ring
  rw [hfrac, Real.log_exp]

/-- Fermi-edge occupation variance equals `(1 - Υ(K)) / 4`: maximal `1/4` at `K = 0`. -/
theorem fermiSigmoid_variance_eq (K : ℝ) :
    fermiSigmoid K * (1 - fermiSigmoid K) = (1 - katoHorizonScalar K) / 4 := by
  dsimp [katoHorizonScalar, fermiPol]
  ring

theorem fermi_edge_temp_inverse_slope {T vF slope : ℝ} (hT : T ≠ 0) (h : slope = vF / T) :
    T * slope = vF := by
  rw [h]
  exact mul_div_cancel₀ vF hT

end ModularLogitSquashing

/-! ## Section 2: Commutative vs. Super-Grassmann Schur–Berezinian Duality -/

section SchurComplementBerezinian

/-- Ordinary commutative Schur product symmetry `(A - B D⁻¹ C) D = A (D - C A⁻¹ B)`. -/
theorem comm_schur_product_eq {R : Type*} [CommRing R]
    {A Ainv B C D Dinv : R} (hA : A * Ainv = 1) (hD : D * Dinv = 1) :
    (A - B * Dinv * C) * D = A * (D - C * Ainv * B) := by
  calc
    (A - B * Dinv * C) * D = A * D - B * C * (D * Dinv) := by ring
    _ = A * D - B * C := by rw [hD, mul_one]
    _ = A * D - (A * Ainv) * (B * C) := by rw [hA, one_mul]
    _ = A * (D - C * Ainv * B) := by ring

/-- **Super-Berezinian Product Cancellation**:
For even central diagonal blocks `A, D` (`Dinv * D = 1`, `A * Ainv = 1`) and Grassmann-odd
anticommuting off-diagonal blocks (`B C + C B = 0`, `C^2 = 0`), the two dual Schur complements
multiply directly to the diagonal product: `(A - B D⁻¹ C)(D - C A⁻¹ B) = A D`. -/
theorem super_schur_product_eq_diag {R : Type*} [Ring R]
    {A Ainv B C D Dinv : R}
    (hA : A * Ainv = 1) (hDl : Dinv * D = 1)
    (hCAinv : C * Ainv = Ainv * C) (hCD : C * D = D * C)
    (hBC : B * C + C * B = 0) (hC2 : C * C = 0) :
    (A - B * Dinv * C) * (D - C * Ainv * B) = A * D := by
  have h1 : A * (C * Ainv * B) = C * B := by
    calc
      A * (C * Ainv * B) = A * (Ainv * C * B) := by rw [hCAinv]
      _ = (A * Ainv) * (C * B) := by simp only [mul_assoc]
      _ = C * B := by rw [hA, one_mul]
  have h2 : B * Dinv * C * D = B * C := by
    calc
      B * Dinv * C * D = B * Dinv * (D * C) := by simp only [mul_assoc, hCD]
      _ = B * (Dinv * D) * C := by simp only [mul_assoc]
      _ = B * C := by rw [hDl, mul_one]
  have h3 : (B * Dinv * C) * (C * Ainv * B) = 0 := by
    calc
      (B * Dinv * C) * (C * Ainv * B)
          = B * Dinv * (C * C) * Ainv * B := by simp only [mul_assoc]
      _ = 0 := by rw [hC2, mul_zero, zero_mul, zero_mul]
  calc
    (A - B * Dinv * C) * (D - C * Ainv * B)
        = A * D - A * (C * Ainv * B) - B * Dinv * C * D +
            (B * Dinv * C) * (C * Ainv * B) := by noncomm_ring
    _ = A * D - C * B - B * C + 0 := by rw [h1, h2, h3]
    _ = A * D - (B * C + C * B) := by abel
    _ = A * D := by rw [hBC, sub_zero]

/-- Consequent dual Berezinian equality `(A - B D⁻¹ C) D⁻¹ = A (D - C A⁻¹ B)⁻¹` over any
odd-anticommuting super-ring when the second Schur complement has right inverse `sDinv`. -/
theorem super_berezinian_dual_eq {R : Type*} [Ring R]
    {A Ainv B C D Dinv sDinv : R}
    (hA : A * Ainv = 1) (hDl : Dinv * D = 1) (hDr : D * Dinv = 1)
    (hsD : (D - C * Ainv * B) * sDinv = 1)
    (hCAinv : C * Ainv = Ainv * C) (hCD : C * D = D * C)
    (hsDinv_comm : D * sDinv = sDinv * D)
    (hBC : B * C + C * B = 0) (hC2 : C * C = 0) :
    (A - B * Dinv * C) * Dinv = A * sDinv := by
  have hprod := super_schur_product_eq_diag hA hDl hCAinv hCD hBC hC2
  calc
    (A - B * Dinv * C) * Dinv
        = (A - B * Dinv * C) * 1 * Dinv := by rw [mul_one]
    _ = (A - B * Dinv * C) * ((D - C * Ainv * B) * sDinv) * Dinv := by rw [hsD]
    _ = ((A - B * Dinv * C) * (D - C * Ainv * B)) * (sDinv * Dinv) := by simp only [mul_assoc]
    _ = (A * D) * (sDinv * Dinv) := by rw [hprod]
    _ = A * ((D * sDinv) * Dinv) := by simp only [mul_assoc]
    _ = A * ((sDinv * D) * Dinv) := by rw [hsDinv_comm]
    _ = A * sDinv * (D * Dinv) := by simp only [mul_assoc]
    _ = A * sDinv := by rw [hDr, mul_one]

end SchurComplementBerezinian

/-! ## Section 3: Orthogonal BCS Bogoliubov Circle & Pairing Horizon -/

section BCSBogoliubovHorizon

open scoped Matrix

/-- Single-Kramers-pair BCS Bogoliubov `2×2` orthogonal matrix `!![u, v; -v, u]`. -/
def bcsMat (u v : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![u, v; -v, u]

theorem bcsMat_orthogonal {u v : ℝ} (huv : u ^ 2 + v ^ 2 = 1) :
    bcsMat u v * (bcsMat u v)ᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [bcsMat, Matrix.mul_apply, Fin.sum_univ_two] <;>
    nlinarith

theorem bcsMat_det_one {u v : ℝ} (huv : u ^ 2 + v ^ 2 = 1) :
    (bcsMat u v).det = 1 := by
  rw [bcsMat, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  nlinarith

/-- Pairing amplitude `κ = u v` satisfies `κ^2 = v^2 (1 - v^2)` and `(2 v^2 - 1)^2 + 4 κ^2 = 1`,
peaking at the half-filled Fermi horizon `v^2 = 1/2`. -/
theorem bcs_pairing_occupation_circle {u v : ℝ} (huv : u ^ 2 + v ^ 2 = 1) :
    (u * v) ^ 2 = v ^ 2 * (1 - v ^ 2) ∧ (2 * v ^ 2 - 1) ^ 2 + 4 * (u * v) ^ 2 = 1 := by
  have hu2 : u ^ 2 = 1 - v ^ 2 := by linarith
  constructor
  · rw [mul_pow, hu2, mul_comm]
  · nlinarith

end BCSBogoliubovHorizon

end

end InfoGeometry.OperatorAlgebra.ModularLogitBerezinianHorizon
