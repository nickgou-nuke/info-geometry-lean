/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Data.Int.Interval
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic

/-!
# Wigner–Souriau Contraction Bridge

Formalizes the Wigner Little Group (1939) translation of Souriau
Massieu–Planck thermodynamics and the Inönü–Wigner `so(3) → e(2)` contraction:

1. **Wigner Character Sum (`wignerCharacterSum`):**
   Computes the `SO(3)` spin-`J` character `∑ M ∈ [-J, J], exp (i M θ)`,
   proves `wigner_character_zero` (`χ_J(0) = 2J + 1`), parity
   `wignerCharacterSum_neg`, and the spin-1 trigonometric identity
   `wignerCharacterSum_one_eq`.
2. **Inönü–Wigner Contraction (`inonuWignerCommutator` & `3 × 3` `so(3) → e(2)`):**
   Proves exact norm scaling `‖inonuWignerCommutator Δ J_z‖ = Δ^2 * |J_z|` and
   contraction limit `inonu_wigner_contraction_limit` as `Δ → 0`, together with
   a concrete noncommutative `3 × 3` matrix Lie-algebra realization `so3Lx, so3Ly, so3Lz`
   and rescaled generators `e2Px Δ, e2Py Δ`.
3. **Poincaré Casimir Ratio (`pauli_lubanski_casimir_ratio`):**
   For massive rest-frame momentum `P = (M c, 0, 0, 0)` and Pauli–Lubanski
   spin `W = (0, M c J)`, proves `C₂ / C₁ = J_x^2 + J_y^2 + J_z^2`.
4. **Souriau Massieu–Planck Character Bridge:**
   Defines `souriauWignerPartition` and `souriauWignerMassieu`, proving strict
   positivity and exact zero-frequency specialization `2J + 1`.
-/

noncomputable section

namespace InfoGeometry.Nuclear.WignerSouriauContractionBridge

open Matrix
open scoped BigOperators
open scoped Matrix.Norms.Frobenius

/-! ## 1. Wigner Character Sum on SO(3) -/

/-- Wigner `SO(3)` spin-`J` character sum `χ_J(θ) = ∑_{M=-J}^{J} exp(i M θ)`. -/
def wignerCharacterSum (J : ℕ) (θ : ℝ) : ℂ :=
  ∑ M ∈ Finset.Icc (-(J : ℤ)) (J : ℤ),
    Complex.exp (Complex.I * ((M : ℂ) * (θ : ℂ)))

/-- Helper: cardinality of the integer spin multiplet `[-J, J]`. -/
lemma card_Icc_neg_nat (J : ℕ) :
    (Finset.Icc (-(J : ℤ)) (J : ℤ)).card = 2 * J + 1 := by
  rw [Int.card_Icc]
  omega

/-- **Theorem 1 (`wigner_character_zero`):**
At identity angle `θ = 0`, the Wigner character equals the representation dimension `2J + 1`. -/
theorem wigner_character_zero (J : ℕ) :
    wignerCharacterSum J 0 = (2 * J + 1 : ℂ) := by
  unfold wignerCharacterSum
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_Icc_neg_nat]
  push_cast
  ring

/-- Parity symmetry of the Wigner character: `χ_J(-θ) = χ_J(θ)`. -/
theorem wignerCharacterSum_neg (J : ℕ) (θ : ℝ) :
    wignerCharacterSum J (-θ) = wignerCharacterSum J θ := by
  unfold wignerCharacterSum
  refine Finset.sum_bij (fun M _ => -M) ?_ ?_ ?_ ?_
  · intro M hM
    rw [Finset.mem_Icc] at hM ⊢
    omega
  · intro M₁ _ M₂ _ h
    exact neg_inj.mp h
  · intro M hM
    refine ⟨-M, ?_, neg_neg M⟩
    rw [Finset.mem_Icc] at hM ⊢
    omega
  · intro M _
    congr 1
    push_cast
    ring

/-- Explicit trigonometric evaluation of the spin-1 character:
`χ_1(θ) = 1 + 2 cos θ`. -/
theorem wignerCharacterSum_one_eq (θ : ℝ) :
    wignerCharacterSum 1 θ = 1 + 2 * Complex.cos θ := by
  unfold wignerCharacterSum
  have hset : Finset.Icc (-(1 : ℕ) : ℤ) (1 : ℕ) = ({-1, 0, 1} : Finset ℤ) := by
    decide
  rw [hset]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [Int.cast_neg, Int.cast_one, Int.cast_zero, zero_mul, mul_zero, Complex.exp_zero,
    neg_mul, one_mul]
  rw [Complex.cos]
  rw [show Complex.I * (-(θ : ℂ)) = -(θ : ℂ) * Complex.I by ring]
  rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring]
  ring

/-! ## 2. Inönü–Wigner `so(3) → e(2)` Contraction -/

/-- Rescaled Inönü–Wigner commutator `[Δ L_x, Δ L_y] = i Δ² J_z`. -/
def inonuWignerCommutator (Δ J_z : ℝ) : ℂ :=
  Complex.I * ((Δ ^ 2 * J_z : ℝ) : ℂ)

/-- Exact Euclidean norm of the contracted commutator. -/
theorem norm_inonuWignerCommutator (Δ J_z : ℝ) :
    ‖inonuWignerCommutator Δ J_z‖ = Δ ^ 2 * |J_z| := by
  unfold inonuWignerCommutator
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (sq_nonneg Δ)]

/-- **Theorem 2 (`inonu_wigner_contraction_limit`):**
As the contraction parameter `Δ → 0`, the rescaled commutator norm vanishes. -/
theorem inonu_wigner_contraction_limit (J_z : ℝ) :
    Filter.Tendsto (fun Δ : ℝ => ‖inonuWignerCommutator Δ J_z‖)
      (nhds (0 : ℝ)) (nhds (0 : ℝ)) := by
  have hfun : (fun Δ : ℝ => ‖inonuWignerCommutator Δ J_z‖) = fun Δ : ℝ => Δ ^ 2 * |J_z| := by
    ext Δ
    exact norm_inonuWignerCommutator Δ J_z
  rw [hfun]
  have hcont : Continuous (fun Δ : ℝ => Δ ^ 2 * |J_z|) := by fun_prop
  simpa using hcont.tendsto (0 : ℝ)

/-! ### Concrete `3 × 3` Noncommutative `so(3) → e(2)` Matrix Realization -/

/-- `3 × 3` Hermitian `so(3)` generator `L_x`. -/
def so3Lx : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 0, 0;
     0, 0, -Complex.I;
     0, Complex.I, 0]

/-- `3 × 3` Hermitian `so(3)` generator `L_y`. -/
def so3Ly : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 0, Complex.I;
     0, 0, 0;
     -Complex.I, 0, 0]

/-- `3 × 3` Hermitian `so(3)` generator `L_z`. -/
def so3Lz : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, -Complex.I, 0;
     Complex.I, 0, 0;
     0, 0, 0]

/-- Fundamental `so(3)` commutator `[L_x, L_y] = i L_z`. -/
theorem so3_comm_xy :
    so3Lx * so3Ly - so3Ly * so3Lx = Complex.I • so3Lz := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [so3Lx, so3Ly, so3Lz]

/-- Cyclic `so(3)` commutator `[L_y, L_z] = i L_x`. -/
theorem so3_comm_yz :
    so3Ly * so3Lz - so3Lz * so3Ly = Complex.I • so3Lx := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [so3Lx, so3Ly, so3Lz]

/-- Cyclic `so(3)` commutator `[L_z, L_x] = i L_y`. -/
theorem so3_comm_zx :
    so3Lz * so3Lx - so3Lx * so3Lz = Complex.I • so3Ly := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [so3Lx, so3Ly, so3Lz]

/-- Explicit noncommutativity witness `L_x L_y ≠ L_y L_x`. -/
theorem so3_noncomm_xy : so3Lx * so3Ly ≠ so3Ly * so3Lx := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [so3Lx, so3Ly, Matrix.mul_apply, Fin.sum_univ_three] at h01

/-- Inönü–Wigner rescaled translation generator `P_x(Δ) = Δ L_x`. -/
def e2Px (Δ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (Δ : ℂ) • so3Lx

/-- Inönü–Wigner rescaled translation generator `P_y(Δ) = Δ L_y`. -/
def e2Py (Δ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (Δ : ℂ) • so3Ly

/-- Quadratic scaling of the rescaled commutator `[P_x(Δ), P_y(Δ)] = Δ² [L_x, L_y]`. -/
theorem e2_comm_px_py (Δ : ℝ) :
    e2Px Δ * e2Py Δ - e2Py Δ * e2Px Δ =
      ((Δ ^ 2 : ℝ) : ℂ) • (so3Lx * so3Ly - so3Ly * so3Lx) := by
  unfold e2Px e2Py
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← smul_sub]
  congr 1
  push_cast
  ring

/-- Rescaled commutator evaluated in terms of `L_z`: `[P_x(Δ), P_y(Δ)] = i Δ² L_z`. -/
theorem e2_comm_px_py_eq_lz (Δ : ℝ) :
    e2Px Δ * e2Py Δ - e2Py Δ * e2Px Δ =
      (Complex.I * ((Δ ^ 2 : ℝ) : ℂ)) • so3Lz := by
  rw [e2_comm_px_py, so3_comm_xy, smul_smul]
  congr 1
  ring

/-- Euclidean `e(2)` rotation-translation commutator `[L_z, P_x(Δ)] = i P_y(Δ)`. -/
theorem e2_comm_lz_px (Δ : ℝ) :
    so3Lz * e2Px Δ - e2Px Δ * so3Lz = Complex.I • e2Py Δ := by
  unfold e2Px e2Py
  rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, so3_comm_zx, smul_comm]

/-- Euclidean `e(2)` rotation-translation commutator `[L_z, P_y(Δ)] = -i P_x(Δ)`. -/
theorem e2_comm_lz_py (Δ : ℝ) :
    so3Lz * e2Py Δ - e2Py Δ * so3Lz = (-Complex.I) • e2Px Δ := by
  unfold e2Px e2Py
  have h : so3Lz * so3Ly - so3Ly * so3Lz = (-Complex.I) • so3Lx := by
    rw [← neg_sub (so3Ly * so3Lz) (so3Lz * so3Ly), so3_comm_yz, neg_smul]
  rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, h, smul_comm]

/-- Frobenius norm of the `3 × 3` rescaled commutator vanishes as `Δ → 0`. -/
theorem e2_comm_px_py_tendsto_zero :
    Filter.Tendsto (fun Δ : ℝ => ‖e2Px Δ * e2Py Δ - e2Py Δ * e2Px Δ‖)
      (nhds (0 : ℝ)) (nhds (0 : ℝ)) := by
  have hnorm : (fun Δ : ℝ => ‖e2Px Δ * e2Py Δ - e2Py Δ * e2Px Δ‖) =
      fun Δ : ℝ => Δ ^ 2 * ‖so3Lx * so3Ly - so3Ly * so3Lx‖ := by
    ext Δ
    rw [e2_comm_px_py, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg Δ)]
  rw [hnorm]
  have hcont : Continuous (fun Δ : ℝ => Δ ^ 2 * ‖so3Lx * so3Ly - so3Ly * so3Lx‖) := by
    fun_prop
  simpa using hcont.tendsto (0 : ℝ)

/-! ## 3. Poincaré Casimirs and Pauli–Lubanski Ratio -/

/-- Massive rest-frame four-momentum `P = (M c, 0, 0, 0)`. -/
structure RestFrameMomentum where
  M : ℝ
  c : ℝ

instance : Inhabited RestFrameMomentum := ⟨⟨1, 1⟩⟩

/-- Rest-frame Pauli–Lubanski spatial spin components `W = (0, M c J_x, M c J_y, M c J_z)`. -/
structure PauliLubanskiRest where
  J_x : ℝ
  J_y : ℝ
  J_z : ℝ

instance : Inhabited PauliLubanskiRest := ⟨⟨0, 0, 1⟩⟩

/-- First Poincaré Casimir `C₁ = P_μ P^μ = (M c)²`. -/
def poincareCasimir1 (P : RestFrameMomentum) (_W : PauliLubanskiRest) : ℝ :=
  (P.M * P.c) ^ 2

/-- Second Poincaré Casimir `-W_μ W^μ = (M c J_x)² + (M c J_y)² + (M c J_z)²`. -/
def poincareCasimir2 (P : RestFrameMomentum) (W : PauliLubanskiRest) : ℝ :=
  ((P.M * P.c) * W.J_x) ^ 2 +
    ((P.M * P.c) * W.J_y) ^ 2 +
    ((P.M * P.c) * W.J_z) ^ 2

/-- **Theorem 3 (`pauli_lubanski_casimir_ratio`):**
In the massive rest frame, `C₂ / C₁` recovers total squared spin `J²`. -/
theorem pauli_lubanski_casimir_ratio
    (P : RestFrameMomentum) (W : PauliLubanskiRest) (J_sq : ℝ)
    (hMc : P.M * P.c ≠ 0)
    (hJ : W.J_x ^ 2 + W.J_y ^ 2 + W.J_z ^ 2 = J_sq) :
    poincareCasimir2 P W / poincareCasimir1 P W = J_sq := by
  unfold poincareCasimir1 poincareCasimir2
  have hden : (P.M * P.c) ^ 2 ≠ 0 := pow_ne_zero 2 hMc
  calc
    (((P.M * P.c) * W.J_x) ^ 2 + ((P.M * P.c) * W.J_y) ^ 2 +
        ((P.M * P.c) * W.J_z) ^ 2) / (P.M * P.c) ^ 2
      = ((P.M * P.c) ^ 2 * (W.J_x ^ 2 + W.J_y ^ 2 + W.J_z ^ 2)) / (P.M * P.c) ^ 2 := by
        ring
    _ = W.J_x ^ 2 + W.J_y ^ 2 + W.J_z ^ 2 := by
        rw [mul_div_cancel_left₀ _ hden]
    _ = J_sq := hJ

/-! ## 4. Souriau Massieu–Planck Character Partition Bridge -/

/-- Souriau–Wigner rotational partition function `Z(β, J, ω) = ∑_{M=-J}^{J} exp(β ω M)`. -/
def souriauWignerPartition (β : ℝ) (J : ℕ) (ω : ℝ) : ℝ :=
  ∑ M ∈ Finset.Icc (-(J : ℤ)) (J : ℤ), Real.exp (β * ω * (M : ℝ))

/-- Souriau Massieu–Planck potential `Ψ(β, J, ω) = ln Z(β, J, ω)`. -/
def souriauWignerMassieu (β : ℝ) (J : ℕ) (ω : ℝ) : ℝ :=
  Real.log (souriauWignerPartition β J ω)

/-- At zero cranking frequency `ω = 0`, the partition function reduces to the multiplet dimension `2J + 1`. -/
theorem souriauWignerPartition_zero_omega (β : ℝ) (J : ℕ) :
    souriauWignerPartition β J 0 = (2 * J + 1 : ℝ) := by
  unfold souriauWignerPartition
  simp only [mul_zero, zero_mul, Real.exp_zero]
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_Icc_neg_nat]
  push_cast
  ring

/-- The Souriau–Wigner partition function is strictly positive for all `(β, J, ω)`. -/
theorem souriauWignerPartition_pos (β : ℝ) (J : ℕ) (ω : ℝ) :
    0 < souriauWignerPartition β J ω := by
  unfold souriauWignerPartition
  apply Finset.sum_pos
  · intro M _
    exact Real.exp_pos _
  · refine ⟨0, Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩ <;> omega

/-- Parity invariance of the partition function under cranking reversal `ω ↦ -ω`. -/
theorem souriauWignerPartition_neg_omega (β : ℝ) (J : ℕ) (ω : ℝ) :
    souriauWignerPartition β J (-ω) = souriauWignerPartition β J ω := by
  unfold souriauWignerPartition
  refine Finset.sum_bij (fun M _ => -M) ?_ ?_ ?_ ?_
  · intro M hM
    rw [Finset.mem_Icc] at hM ⊢
    omega
  · intro M₁ _ M₂ _ h
    exact neg_inj.mp h
  · intro M hM
    refine ⟨-M, ?_, neg_neg M⟩
    rw [Finset.mem_Icc] at hM ⊢
    omega
  · intro M _
    congr 1
    push_cast
    ring

/-- Zero-frequency Massieu potential equals `ln(2J + 1)`. -/
theorem souriauWignerMassieu_zero_omega (β : ℝ) (J : ℕ) :
    souriauWignerMassieu β J 0 = Real.log (2 * J + 1 : ℝ) := by
  unfold souriauWignerMassieu
  rw [souriauWignerPartition_zero_omega]

end InfoGeometry.Nuclear.WignerSouriauContractionBridge
