/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Nuclear.ChiralDrazinBridge
import InfoGeometry.Nuclear.ChiralDrazin

/-!
# Triaxial SCF Convergence, Rank-1 Thouless–Valatin Stability, and Chiral Drazin Splitting

Formalizes the exact algebraic and structural theorems explaining:
1. **Contract A (SCF Contraction, Switching 2-Cycle Obstruction, and IB-vs-TV Linear Response)**:
   - `damped_fixed_point_error_recurrence` & `damped_contraction_real_iff`: exact linear
     mixing contraction factor `1 - α + α * μ` and stability interval `α * (1 - μ) < 2`.
   - `discrete_switching_two_cycle_existence`: exact 2-cycle fixed points `(xEven, xOdd)`
     produced by unstabilized discrete branch switching (e.g. `block_h11`), with non-zero
     unmixed residual.
   - `sherman_morrison_rank_one_inverse` & `thouless_valatin_minus_inglis_belyaev_rank_one`:
     exact rank-1 Schur / Sherman–Morrison inertia difference
     `J_TV - J_IB = 2 * γ * (j ⬝ᵥ (E_inv *ᵥ u)) ^ 2 / (1 - γ * (u ⬝ᵥ (E_inv *ᵥ u)))`,
     plus positivity (`thouless_valatin_ge_inglis_belyaev_of_stable`) and collapse regimes
     (`thouless_valatin_collapse_of_instability`, `thouless_valatin_collapse_of_wrong_sign`).
   - `static_offset_cranking_collapse_and_central_diff`: `O(ω⁻¹)` collapse under an
     ω-independent static offset `δ₀` and exact cancellation via central differencing.
   - `self_consistent_response_contraction_factor`: exact k-step geometric contraction
     `(1 - η * (1 - lamTO)) ^ k` in the self-consistent time-odd response loop.
2. **Contract B (Chiral Projectors, Symplectic Conjugation Invariance, and MP Obstruction)**:
   - `chiral_projectors_idempotent_orthogonal`: ring-level chiral involution splitting
     `P_L = (1/2) • (1 - χ)`, `P_R = (1/2) • (1 + χ)`.
   - `two_sector_chiral_doublet_tunneling_sq`: two-sector chiral doublet splitting
     `H_tun² = Δ² • (P_L + P_R)` and elliptic core `M_core² = -Δ² • 1`.
   - `drazin_conj_symplectic_invariant`: transport of `IsDrazinInverse M M_D 2` under
     similarity `S * M * S_inv` and invariance of the radical inertia pairing under
     symplectic conjugation `Sᵀ * J * S = J`.
   - `moore_penrose_jordan2_noncomm`: failure of `[B, B * B⁺] = 0` on a `2 × 2` rotational
     Jordan block, paired with the closed `Matrix (Fin 2) (Fin 2) ℝ` non-commutativity
     witness `mat2r_e01_e10_noncomm`.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Nuclear.TriaxialSCFResponseStability

open scoped Matrix
open InfoGeometry.Canonical.Drazin

/-! ## Contract A: SCF Contraction, 2-Cycle Obstruction, and IB-vs-TV Linear Response -/

section ContractA

/-- **Theorem A1a (Damped Fixed-Point Error Recurrence)**:
For `xNext = (1 - α) * x + α * (c + μ * x)` and fixed point `xStar = c / (1 - μ)` (`μ ≠ 1`),
the error contracts by `1 - α + α * μ` and the post-mix state mismatch equals
`(1 - α) * ((c + μ * x) - x)`. -/
theorem damped_fixed_point_error_recurrence {R : Type*} [Field R]
    (α c μ x : R) (hμ : μ ≠ 1) :
    let xNext := (1 - α) * x + α * (c + μ * x)
    let xStar := c / (1 - μ)
    xNext - xStar = (1 - α + α * μ) * (x - xStar) ∧
      (c + μ * x) - xNext = (1 - α) * ((c + μ * x) - x) := by
  have h1m : (1 : R) - μ ≠ 0 := sub_ne_zero.mpr hμ.symm
  constructor
  · field_simp [h1m]
    ring
  · ring

/-- **Theorem A1b (Real Damped Contraction Criterion)**:
For `α > 0` and `μ < 1`, `|1 - α + α * μ| < 1 ↔ α * (1 - μ) < 2`. -/
theorem damped_contraction_real_iff (α μ : ℝ) (hα : 0 < α) (hμ : μ < 1) :
    |1 - α + α * μ| < 1 ↔ α * (1 - μ) < 2 := by
  have hpos : 0 < α * (1 - μ) := mul_pos hα (sub_pos.mpr hμ)
  rw [abs_lt]
  constructor
  · intro h
    linarith [h.1]
  · intro h
    constructor <;> linarith

/-- **Theorem A2 (Discrete-Switching 2-Cycle Limit Obstruction)**:
Alternating between two distinct affine branches `G₁(x) = c₁ + μ * x` and `G₂(x) = c₂ + μ * x`
(`c₁ ≠ c₂`, `μ ≠ 1`, `α ≠ 0`, `2 - α * (1 - μ) ≠ 0`) produces a genuine 2-cycle `(xEven, xOdd)`
with `xEven ≠ xOdd` and nonzero unmixed residual `(c₁ + μ * xEven) - xEven ≠ 0`. -/
theorem discrete_switching_two_cycle_existence {R : Type*} [Field R]
    (α c₁ c₂ μ : R)
    (hc : c₁ ≠ c₂) (hα : α ≠ 0) (hμ : μ ≠ 1) (hdenom : 2 - α * (1 - μ) ≠ 0) :
    ∃ xEven xOdd : R,
      xOdd = (1 - α) * xEven + α * (c₁ + μ * xEven) ∧
      xEven = (1 - α) * xOdd + α * (c₂ + μ * xOdd) ∧
      xEven - xOdd = -(α * (c₁ - c₂)) / (2 - α * (1 - μ)) ∧
      xEven ≠ xOdd ∧
      (c₁ + μ * xEven) - xEven ≠ 0 := by
  have h1m : (1 : R) - μ ≠ 0 := sub_ne_zero.mpr hμ.symm
  let r : R := 1 - α + α * μ
  have h1mr : 1 - r = α * (1 - μ) := by dsimp [r]; ring
  have h1pr : 1 + r = 2 - α * (1 - μ) := by dsimp [r]; ring
  have h1mr2_eq : 1 - r ^ 2 = α * (1 - μ) * (2 - α * (1 - μ)) := by
    calc
      1 - r ^ 2 = (1 - r) * (1 + r) := by ring
      _ = α * (1 - μ) * (2 - α * (1 - μ)) := by rw [h1mr, h1pr]
  have h1mr2 : 1 - r ^ 2 ≠ 0 := by
    rw [h1mr2_eq]
    exact mul_ne_zero (mul_ne_zero hα h1m) hdenom
  let xEven : R := (r * α * c₁ + α * c₂) / (1 - r ^ 2)
  let xOdd : R := (r * α * c₂ + α * c₁) / (1 - r ^ 2)
  have hstep1 : (1 - α) * xEven + α * (c₁ + μ * xEven) = r * xEven + α * c₁ := by
    dsimp only [r]; ring
  have hstep2 : (1 - α) * xOdd + α * (c₂ + μ * xOdd) = r * xOdd + α * c₂ := by
    dsimp only [r]; ring
  have hdiff : xEven - xOdd = -(α * (c₁ - c₂)) / (2 - α * (1 - μ)) := by
    dsimp only [xEven, xOdd]
    rw [← sub_div]
    have hnum : (r * α * c₁ + α * c₂) - (r * α * c₂ + α * c₁) =
        -(α * (c₁ - c₂)) * (1 - r) := by ring
    have hden : 1 - r ^ 2 = (1 - r) * (2 - α * (1 - μ)) := by
      rw [← h1pr]; ring
    have h1mr_ne : 1 - r ≠ 0 := by rw [h1mr]; exact mul_ne_zero hα h1m
    rw [hnum, hden]
    field_simp [h1mr_ne, hdenom]
  have hodd_eq : xOdd = (1 - α) * xEven + α * (c₁ + μ * xEven) := by
    rw [hstep1]
    dsimp only [xEven, xOdd]
    field_simp [h1mr2]
    ring
  refine ⟨xEven, xOdd, hodd_eq, ?_, hdiff, ?_, ?_⟩
  · rw [hstep2]
    dsimp only [xEven, xOdd]
    field_simp [h1mr2]
    ring
  · intro heq
    have hdiff_zero : xEven - xOdd = 0 := sub_eq_zero.mpr heq
    rw [hdiff] at hdiff_zero
    have hnum_zero : -(α * (c₁ - c₂)) = 0 := (div_eq_zero_iff.mp hdiff_zero).resolve_right hdenom
    have hprod_zero : α * (c₁ - c₂) = 0 := neg_eq_zero.mp hnum_zero
    rcases mul_eq_zero.mp hprod_zero with hα0 | hc0
    · exact hα hα0
    · exact hc (sub_eq_zero.mp hc0)
  · intro hres
    have hstep : xOdd - xEven = α * ((c₁ + μ * xEven) - xEven) := by
      rw [hodd_eq]; ring
    rw [hres, mul_zero] at hstep
    have heq : xEven = xOdd := (sub_eq_zero.mp hstep).symm
    have hdiff_zero : xEven - xOdd = 0 := sub_eq_zero.mpr heq
    rw [hdiff] at hdiff_zero
    have hnum_zero : -(α * (c₁ - c₂)) = 0 := (div_eq_zero_iff.mp hdiff_zero).resolve_right hdenom
    rcases mul_eq_zero.mp (neg_eq_zero.mp hnum_zero) with hα0 | hc0
    · exact hα hα0
    · exact hc (sub_eq_zero.mp hc0)

private lemma mat_mul_vecMulVec {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (a b : Fin n → R) :
    A * Matrix.vecMulVec a b = Matrix.vecMulVec (A *ᵥ a) b := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private lemma vecMulVec_mul_mat {n : ℕ} {R : Type*} [CommRing R]
    (a b : Fin n → R) (B : Matrix (Fin n) (Fin n) R) :
    Matrix.vecMulVec a b * B = Matrix.vecMulVec a (b ᵥ* B) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.vecMul, dotProduct]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private lemma vecMulVec_mul_vecMulVec {n : ℕ} {R : Type*} [CommRing R]
    (a b c d : Fin n → R) :
    Matrix.vecMulVec a b * Matrix.vecMulVec c d = (b ⬝ᵥ c) • Matrix.vecMulVec a d := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, dotProduct]
  calc
    ∑ k : Fin n, a i * b k * (c k * d j)
        = ∑ k : Fin n, (b k * c k) * (a i * d j) := by
            refine Finset.sum_congr rfl fun k _ => by ring
    _ = (∑ k : Fin n, b k * c k) * (a i * d j) := by rw [← Finset.sum_mul]

private lemma vecMulVec_mulVec {n : ℕ} {R : Type*} [CommRing R]
    (a b x : Fin n → R) :
    Matrix.vecMulVec a b *ᵥ x = (b ⬝ᵥ x) • a := by
  ext i
  simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul]
  calc
    ∑ k : Fin n, a i * b k * x k
        = ∑ k : Fin n, (b k * x k) * a i := by
            refine Finset.sum_congr rfl fun k _ => by ring
    _ = (∑ k : Fin n, b k * x k) * a i := by rw [← Finset.sum_mul]

/-- Explicit Sherman–Morrison inverse matrix for `E - γ • vecMulVec u u`. -/
def shermanMorrisonInv {n : ℕ} {R : Type*} [Field R]
    (E_inv : Matrix (Fin n) (Fin n) R) (γ : R) (u : Fin n → R) :
    Matrix (Fin n) (Fin n) R :=
  let d := 1 - γ * (u ⬝ᵥ (E_inv *ᵥ u))
  E_inv + (γ / d) • Matrix.vecMulVec (E_inv *ᵥ u) (u ᵥ* E_inv)

/-- **Theorem A3a (Exact Sherman–Morrison Rank-1 Matrix Inverse)**:
For invertible `E` (`E * E_inv = 1`, `E_inv * E = 1`) and nonzero Schur denominator
`d = 1 - γ * (u ⬝ᵥ (E_inv *ᵥ u))`, `shermanMorrisonInv E_inv γ u` is the exact two-sided
matrix inverse of `E - γ • Matrix.vecMulVec u u`. -/
theorem sherman_morrison_rank_one_inverse {n : ℕ} {R : Type*} [Field R]
    (E E_inv : Matrix (Fin n) (Fin n) R) (hE : E * E_inv = 1) (hE' : E_inv * E = 1)
    (γ : R) (u : Fin n → R)
    (hd : 1 - γ * (u ⬝ᵥ (E_inv *ᵥ u)) ≠ 0) :
    (E - γ • Matrix.vecMulVec u u) * shermanMorrisonInv E_inv γ u = 1 ∧
      shermanMorrisonInv E_inv γ u * (E - γ • Matrix.vecMulVec u u) = 1 := by
  let s : R := u ⬝ᵥ (E_inv *ᵥ u)
  let d : R := 1 - γ * s
  have hd' : d ≠ 0 := hd
  have hEEu : E *ᵥ (E_inv *ᵥ u) = u := by
    rw [Matrix.mulVec_mulVec, hE, Matrix.one_mulVec]
  have huEinvE : (u ᵥ* E_inv) ᵥ* E = u := by
    rw [Matrix.vecMul_vecMul, hE', Matrix.vecMul_one]
  have hdot_symm : (u ᵥ* E_inv) ⬝ᵥ u = s := by
    simpa [s] using (Matrix.dotProduct_mulVec u E_inv u).symm
  have hcoeff1 : γ / d - γ - γ * (γ / d) * s = 0 := by
    dsimp [d] at hd' ⊢
    field_simp [hd']
    ring
  have hcoeff2 : -γ + (γ / d - (γ / d) * γ * s) = 0 := by
    dsimp [d] at hd' ⊢
    field_simp [hd']
    ring
  constructor
  · dsimp only [shermanMorrisonInv]
    change (E - γ • Matrix.vecMulVec u u) *
        (E_inv + (γ / d) • Matrix.vecMulVec (E_inv *ᵥ u) (u ᵥ* E_inv)) = 1
    rw [sub_mul, mul_add, mul_add]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [hE, vecMulVec_mul_vecMulVec, mat_mul_vecMulVec, hEEu, vecMulVec_mul_mat,
      mul_comm (γ / d) γ, ← mul_smul]
    have hcomb : (γ / d) • Matrix.vecMulVec u (u ᵥ* E_inv) -
        (γ • Matrix.vecMulVec u (u ᵥ* E_inv) +
          (γ * (γ / d) * s) • Matrix.vecMulVec u (u ᵥ* E_inv)) = 0 := by
      rw [← add_smul, ← sub_smul, ← sub_sub, hcoeff1, zero_smul]
    change 1 + (γ / d) • Matrix.vecMulVec u (u ᵥ* E_inv) -
        (γ • Matrix.vecMulVec u (u ᵥ* E_inv) +
          (γ * (γ / d) * s) • Matrix.vecMulVec u (u ᵥ* E_inv)) = 1
    calc
      1 + (γ / d) • Matrix.vecMulVec u (u ᵥ* E_inv) -
          (γ • Matrix.vecMulVec u (u ᵥ* E_inv) +
            (γ * (γ / d) * s) • Matrix.vecMulVec u (u ᵥ* E_inv))
          = 1 + ((γ / d) • Matrix.vecMulVec u (u ᵥ* E_inv) -
              (γ • Matrix.vecMulVec u (u ᵥ* E_inv) +
                (γ * (γ / d) * s) • Matrix.vecMulVec u (u ᵥ* E_inv))) := by
                  simp only [add_sub_assoc]
      _ = 1 := by rw [hcomb, add_zero]
  · dsimp only [shermanMorrisonInv]
    change (E_inv + (γ / d) • Matrix.vecMulVec (E_inv *ᵥ u) (u ᵥ* E_inv)) *
        (E - γ • Matrix.vecMulVec u u) = 1
    rw [add_mul, mul_sub, mul_sub]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [hE', vecMulVec_mul_vecMulVec, mat_mul_vecMulVec, vecMulVec_mul_mat, huEinvE,
      hdot_symm, mul_comm γ (γ / d), ← mul_smul]
    have hcomb : -(γ • Matrix.vecMulVec (E_inv *ᵥ u) u) +
        ((γ / d) • Matrix.vecMulVec (E_inv *ᵥ u) u -
          ((γ / d) * γ * s) • Matrix.vecMulVec (E_inv *ᵥ u) u) = 0 := by
      rw [← sub_smul, ← neg_smul, ← add_smul, hcoeff2, zero_smul]
    calc
      1 - γ • Matrix.vecMulVec (E_inv *ᵥ u) u +
          ((γ / d) • Matrix.vecMulVec (E_inv *ᵥ u) u -
            ((γ / d) * γ * s) • Matrix.vecMulVec (E_inv *ᵥ u) u)
          = 1 + (-(γ • Matrix.vecMulVec (E_inv *ᵥ u) u) +
              ((γ / d) • Matrix.vecMulVec (E_inv *ᵥ u) u -
                ((γ / d) * γ * s) • Matrix.vecMulVec (E_inv *ᵥ u) u)) := by
                  simp only [sub_eq_add_neg, add_assoc]
      _ = 1 := by rw [hcomb, add_zero]

private lemma inv_eq_of_left_right_inv {n : ℕ} {R : Type*} [Field R]
    {A B C : Matrix (Fin n) (Fin n) R} (hBA : B * A = 1) (hAC : A * C = 1) :
    C = B := by
  calc
    C = 1 * C := by rw [Matrix.one_mul]
    _ = (B * A) * C := by rw [hBA]
    _ = B * (A * C) := by rw [Matrix.mul_assoc]
    _ = B * 1 := by rw [hAC]
    _ = B := by rw [Matrix.mul_one]

private lemma symm_inv_eq_transpose {n : ℕ} {R : Type*} [Field R]
    {E E_inv : Matrix (Fin n) (Fin n) R}
    (hEsymm : Eᵀ = E) (hE' : E_inv * E = 1) :
    E_invᵀ = E_inv := by
  have h1 : E * E_invᵀ = 1 := by
    have ht : (E_inv * E)ᵀ = (1 : Matrix (Fin n) (Fin n) R)ᵀ := congrArg Matrix.transpose hE'
    rw [Matrix.transpose_mul, Matrix.transpose_one, hEsymm] at ht
    exact ht
  calc
    E_invᵀ = 1 * E_invᵀ := by rw [Matrix.one_mul]
    _ = (E_inv * E) * E_invᵀ := by rw [hE']
    _ = E_inv * (E * E_invᵀ) := by rw [Matrix.mul_assoc]
    _ = E_inv * 1 := by rw [h1]
    _ = E_inv := by rw [Matrix.mul_one]

/-- **Theorem A3b (Exact Rank-1 Thouless–Valatin minus Inglis–Belyaev Identity)**:
For symmetric invertible `E` (`Eᵀ = E`, `E * E_inv = 1`, `E_inv * E = 1`) and any right inverse
`M_inv` of the rank-1 perturbed response matrix `E - γ • vecMulVec u u`,
`J_TV - J_IB = 2 * γ * (j ⬝ᵥ (E_inv *ᵥ u)) ^ 2 / (1 - γ * (u ⬝ᵥ (E_inv *ᵥ u)))`. -/
theorem thouless_valatin_minus_inglis_belyaev_rank_one {n : ℕ} {R : Type*} [Field R]
    (E E_inv M_inv : Matrix (Fin n) (Fin n) R)
    (hEsymm : Eᵀ = E) (hE : E * E_inv = 1) (hE' : E_inv * E = 1)
    (γ : R) (u j : Fin n → R)
    (hd : 1 - γ * (u ⬝ᵥ (E_inv *ᵥ u)) ≠ 0)
    (hM : (E - γ • Matrix.vecMulVec u u) * M_inv = 1) :
    2 * (j ⬝ᵥ (M_inv *ᵥ j)) - 2 * (j ⬝ᵥ (E_inv *ᵥ j)) =
      2 * γ * (j ⬝ᵥ (E_inv *ᵥ u)) ^ 2 / (1 - γ * (u ⬝ᵥ (E_inv *ᵥ u))) := by
  have hSM := (sherman_morrison_rank_one_inverse E E_inv hE hE' γ u hd).2
  have hMeq : M_inv = shermanMorrisonInv E_inv γ u := inv_eq_of_left_right_inv hSM hM
  have hEinvT : E_invᵀ = E_inv := symm_inv_eq_transpose hEsymm hE'
  have hcross : (u ᵥ* E_inv) ⬝ᵥ j = j ⬝ᵥ (E_inv *ᵥ u) := by
    calc
      (u ᵥ* E_inv) ⬝ᵥ j = j ⬝ᵥ (u ᵥ* E_inv) := dotProduct_comm _ _
      _ = j ⬝ᵥ (E_invᵀ *ᵥ u) := by rw [Matrix.mulVec_transpose]
      _ = j ⬝ᵥ (E_inv *ᵥ u) := by rw [hEinvT]
  rw [hMeq]
  dsimp only [shermanMorrisonInv]
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, vecMulVec_mulVec, hcross,
    dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    mul_add, add_sub_cancel_left, ← pow_two, div_mul_eq_mul_div, ← mul_div_assoc, mul_assoc]

/-- **Theorem A3c (Positivity & Enhancement Regime: `J_TV ≥ J_IB`)**:
Under attractive time-odd coupling (`γ > 0`) below the instability pole
(`1 - γ * (u ⬝ᵥ (E_inv *ᵥ u)) > 0`), `J_TV ≥ J_IB`. -/
theorem thouless_valatin_ge_inglis_belyaev_of_stable {n : ℕ}
    (E E_inv M_inv : Matrix (Fin n) (Fin n) ℝ)
    (hEsymm : Eᵀ = E) (hE : E * E_inv = 1) (hE' : E_inv * E = 1)
    (γ : ℝ) (u j : Fin n → ℝ)
    (hγ : 0 < γ) (hd_pos : 0 < 1 - γ * (u ⬝ᵥ (E_inv *ᵥ u)))
    (hM : (E - γ • Matrix.vecMulVec u u) * M_inv = 1) :
    2 * (j ⬝ᵥ (E_inv *ᵥ j)) ≤ 2 * (j ⬝ᵥ (M_inv *ᵥ j)) := by
  have hd : 1 - γ * (u ⬝ᵥ (E_inv *ᵥ u)) ≠ 0 := ne_of_gt hd_pos
  have hdiff := thouless_valatin_minus_inglis_belyaev_rank_one
    E E_inv M_inv hEsymm hE hE' γ u j hd hM
  have hnum_nonneg : 0 ≤ 2 * γ * (j ⬝ᵥ (E_inv *ᵥ u)) ^ 2 :=
    mul_nonneg (mul_nonneg zero_le_two (le_of_lt hγ)) (sq_nonneg _)
  have hnonneg :
      0 ≤ 2 * γ * (j ⬝ᵥ (E_inv *ᵥ u)) ^ 2 / (1 - γ * (u ⬝ᵥ (E_inv *ᵥ u))) :=
    div_nonneg hnum_nonneg (le_of_lt hd_pos)
  rw [← hdiff] at hnonneg
  exact sub_nonneg.mp hnonneg

/-- **Theorem A3d (Supercritical Pole Collapse: `J_TV < J_IB`)**:
When attractive coupling crosses the pole (`γ > 0` and `1 - γ * (u ⬝ᵥ (E_inv *ᵥ u)) < 0`)
with nonzero overlap `j ⬝ᵥ (E_inv *ᵥ u) ≠ 0`, `J_TV < J_IB` strictly. -/
theorem thouless_valatin_collapse_of_instability {n : ℕ}
    (E E_inv M_inv : Matrix (Fin n) (Fin n) ℝ)
    (hEsymm : Eᵀ = E) (hE : E * E_inv = 1) (hE' : E_inv * E = 1)
    (γ : ℝ) (u j : Fin n → ℝ)
    (hγ : 0 < γ) (hd_neg : 1 - γ * (u ⬝ᵥ (E_inv *ᵥ u)) < 0)
    (hju : j ⬝ᵥ (E_inv *ᵥ u) ≠ 0)
    (hM : (E - γ • Matrix.vecMulVec u u) * M_inv = 1) :
    2 * (j ⬝ᵥ (M_inv *ᵥ j)) < 2 * (j ⬝ᵥ (E_inv *ᵥ j)) := by
  have hd : 1 - γ * (u ⬝ᵥ (E_inv *ᵥ u)) ≠ 0 := ne_of_lt hd_neg
  have hdiff := thouless_valatin_minus_inglis_belyaev_rank_one
    E E_inv M_inv hEsymm hE hE' γ u j hd hM
  have hnum_pos : 0 < 2 * γ * (j ⬝ᵥ (E_inv *ᵥ u)) ^ 2 :=
    mul_pos (mul_pos two_pos hγ) (sq_pos_of_ne_zero hju)
  have hquot_neg :
      2 * γ * (j ⬝ᵥ (E_inv *ᵥ u)) ^ 2 / (1 - γ * (u ⬝ᵥ (E_inv *ᵥ u))) < 0 :=
    div_neg_of_pos_of_neg hnum_pos hd_neg
  rw [← hdiff] at hquot_neg
  exact sub_neg.mp hquot_neg

/-- **Theorem A3e (Wrong-Sign Repulsive Coupling Collapse: `J_TV < J_IB`)**:
When the time-odd residual coupling has the wrong sign (`γ < 0` with positive Schur
denominator `1 - γ * (u ⬝ᵥ (E_inv *ᵥ u)) > 0`) and `j ⬝ᵥ (E_inv *ᵥ u) ≠ 0`, `J_TV < J_IB`
strictly. -/
theorem thouless_valatin_collapse_of_wrong_sign {n : ℕ}
    (E E_inv M_inv : Matrix (Fin n) (Fin n) ℝ)
    (hEsymm : Eᵀ = E) (hE : E * E_inv = 1) (hE' : E_inv * E = 1)
    (γ : ℝ) (u j : Fin n → ℝ)
    (hγ : γ < 0) (hd_pos : 0 < 1 - γ * (u ⬝ᵥ (E_inv *ᵥ u)))
    (hju : j ⬝ᵥ (E_inv *ᵥ u) ≠ 0)
    (hM : (E - γ • Matrix.vecMulVec u u) * M_inv = 1) :
    2 * (j ⬝ᵥ (M_inv *ᵥ j)) < 2 * (j ⬝ᵥ (E_inv *ᵥ j)) := by
  have hd : 1 - γ * (u ⬝ᵥ (E_inv *ᵥ u)) ≠ 0 := ne_of_gt hd_pos
  have hdiff := thouless_valatin_minus_inglis_belyaev_rank_one
    E E_inv M_inv hEsymm hE hE' γ u j hd hM
  have hsq_pos : 0 < (j ⬝ᵥ (E_inv *ᵥ u)) ^ 2 := sq_pos_of_ne_zero hju
  have hnum_neg : 2 * γ * (j ⬝ᵥ (E_inv *ᵥ u)) ^ 2 < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg two_pos hγ) hsq_pos
  have hquot_neg :
      2 * γ * (j ⬝ᵥ (E_inv *ᵥ u)) ^ 2 / (1 - γ * (u ⬝ᵥ (E_inv *ᵥ u))) < 0 :=
    div_neg_of_neg_of_pos hnum_neg hd_pos
  rw [← hdiff] at hquot_neg
  exact sub_neg.mp hquot_neg

/-- **Theorem A4 (`O(ω⁻¹)` Static-Offset Collapse and Central-Difference Cancellation)**:
If `<J>(ω) = δ₀ + J_TV_true * ω`, the naive forward quotient `<J>(ω) / ω` acquires
the `δ₀ / ω` bias (collapsing below `J_IB` when `δ₀ < (J_IB - J_TV_true) * ω` for `ω > 0`),
while central differencing `(<J>(ω) - <J>(-ω)) / (2 * ω)` recovers `J_TV_true` identically. -/
theorem static_offset_cranking_collapse_and_central_diff
    (δ₀ jTVTrue jIB ω : ℝ) (hω : ω ≠ 0) :
    let expJ : ℝ → ℝ := fun w => δ₀ + jTVTrue * w
    expJ ω / ω = jTVTrue + δ₀ / ω ∧
      (expJ ω - expJ (-ω)) / (2 * ω) = jTVTrue ∧
      (0 < ω → δ₀ < (jIB - jTVTrue) * ω → expJ ω / ω < jIB) := by
  intro expJ
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [expJ]
    field_simp [hω]
    ring
  · dsimp only [expJ]
    field_simp [hω]
    ring
  · intro hω_pos hbias
    have hdiv : expJ ω / ω = jTVTrue + δ₀ / ω := by
      dsimp only [expJ]
      field_simp [hω]
      ring
    rw [hdiv]
    have hlt : δ₀ / ω < jIB - jTVTrue := (div_lt_iff₀ hω_pos).mpr hbias
    linarith

/-- **Theorem A5 (Damped Self-Consistent Response Contraction Factor)**:
In the damped self-consistent TV response loop `x (k + 1) = (1 - η) * x k + η * (c + lamTO * x k)`,
with `xStar = c / (1 - lamTO)` (`lamTO ≠ 1`), every step contracts the error by
`ρ = 1 - η * (1 - lamTO)`, giving `x k - xStar = ρ ^ k * (x 0 - xStar)`, and for
`0 < lamTO < 1`, `0 < η ≤ 1`, `0 < ρ ∧ ρ < 1`. -/
theorem self_consistent_response_contraction_factor
    (x : ℕ → ℝ) (η c lamTO : ℝ) (hlam : lamTO ≠ 1)
    (hstep : ∀ k : ℕ, x (k + 1) = (1 - η) * x k + η * (c + lamTO * x k)) :
    let xStar : ℝ := c / (1 - lamTO)
    let ρ : ℝ := 1 - η * (1 - lamTO)
    (∀ k : ℕ, x k - xStar = ρ ^ k * (x 0 - xStar)) ∧
      (0 < lamTO → lamTO < 1 → 0 < η → η ≤ 1 → 0 < ρ ∧ ρ < 1) := by
  intro xStar ρ
  refine ⟨?_, ?_⟩
  · intro k
    induction k with
    | zero => simp
    | succ k ih =>
        have hrec := (damped_fixed_point_error_recurrence η c lamTO (x k) hlam).1
        have hρ : 1 - η + η * lamTO = ρ := by dsimp [ρ]; ring
        rw [← hstep k] at hrec
        calc
          x (k + 1) - xStar = (1 - η + η * lamTO) * (x k - xStar) := hrec
          _ = ρ * (ρ ^ k * (x 0 - xStar)) := by rw [hρ, ih]
          _ = ρ ^ (k + 1) * (x 0 - xStar) := by rw [pow_succ']; ring
  · intro hlam0 hlam1 hη0 hη1
    have h1mlam_pos : 0 < 1 - lamTO := sub_pos.mpr hlam1
    have hprod_pos : 0 < η * (1 - lamTO) := mul_pos hη0 h1mlam_pos
    have hprod_le : η * (1 - lamTO) ≤ 1 - lamTO := by nlinarith
    constructor <;> dsimp [ρ] <;> linarith

end ContractA

/-! ## Contract B: Chiral Projectors, Symplectic Conjugation Invariance & MP Obstruction -/

section ContractB

/-- Left chiral projector `P_L = (1 / 2) • (1 - χ)` associated to an involution `χ`. -/
def chiralLeftProj {A : Type*} [Ring A] [Algebra ℝ A] (χ : A) : A :=
  (1 / 2 : ℝ) • (1 - χ)

/-- Right chiral projector `P_R = (1 / 2) • (1 + χ)` associated to an involution `χ`. -/
def chiralRightProj {A : Type*} [Ring A] [Algebra ℝ A] (χ : A) : A :=
  (1 / 2 : ℝ) • (1 + χ)

/-- **Theorem B3a (Chiral Projectors Idempotence & Orthogonality)**:
For any involution `χ` (`χ * χ = 1`) in an `ℝ`-algebra, `P_L` and `P_R` form an
orthogonal resolution of the identity splitting `χ = P_R - P_L`. -/
theorem chiral_projectors_idempotent_orthogonal {A : Type*} [Ring A] [Algebra ℝ A]
    (χ : A) (hχ : χ * χ = 1) :
    let pL := chiralLeftProj χ
    let pR := chiralRightProj χ
    pL * pL = pL ∧
      pR * pR = pR ∧
      pL * pR = 0 ∧
      pR * pL = 0 ∧
      pL + pR = 1 ∧
      pR - pL = χ := by
  dsimp only [chiralLeftProj, chiralRightProj]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
    have hsq : (1 - χ) * (1 - χ) = (2 : ℝ) • (1 - χ) := by
      calc
        (1 - χ) * (1 - χ) = 1 - χ - χ + χ * χ := by noncomm_ring
        _ = 1 - χ - χ + 1 := by rw [hχ]
        _ = (1 - χ) + (1 - χ) := by noncomm_ring
        _ = (2 : ℝ) • (1 - χ) := by rw [two_smul]
    rw [hsq, smul_smul]
    norm_num
  · rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
    have hsq : (1 + χ) * (1 + χ) = (2 : ℝ) • (1 + χ) := by
      calc
        (1 + χ) * (1 + χ) = 1 + χ + χ + χ * χ := by noncomm_ring
        _ = 1 + χ + χ + 1 := by rw [hχ]
        _ = (1 + χ) + (1 + χ) := by abel
        _ = (2 : ℝ) • (1 + χ) := by rw [two_smul]
    rw [hsq, smul_smul]
    norm_num
  · rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
    have hprod : (1 - χ) * (1 + χ) = 0 := by
      calc
        (1 - χ) * (1 + χ) = 1 - χ * χ := by noncomm_ring
        _ = 0 := by rw [hχ, sub_self]
    rw [hprod, smul_zero]
  · rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
    have hprod : (1 + χ) * (1 - χ) = 0 := by
      calc
        (1 + χ) * (1 - χ) = 1 - χ * χ := by noncomm_ring
        _ = 0 := by rw [hχ, sub_self]
    rw [hprod, smul_zero]
  · rw [← smul_add]
    have hsum : (1 - χ) + (1 + χ) = (2 : ℝ) • (1 : A) := by
      calc
        (1 - χ) + (1 + χ) = (1 : A) + 1 := by noncomm_ring
        _ = (2 : ℝ) • (1 : A) := by rw [two_smul]
    rw [hsum, smul_smul]
    norm_num
  · rw [← smul_sub]
    have hdiff : (1 + χ) - (1 - χ) = (2 : ℝ) • χ := by
      calc
        (1 + χ) - (1 - χ) = χ + χ := by noncomm_ring
        _ = (2 : ℝ) • χ := by rw [two_smul]
    rw [hdiff, smul_smul]
    norm_num

/-- Two-sector chiral Pauli involution `σ_z = diag(1, -1)`. -/
def chiralSigmaZ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]

/-- Two-sector chiral doublet Hamiltonian `H = E₀ I₂ + Δ σ_x`. -/
def chiralDoubletHam (E₀ Δ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![E₀, Δ; Δ, E₀]

/-- Skew-symmetric `2 × 2` elliptic core block `[[0, Δ], [-Δ, 0]]`. -/
def ellipticCoreMat2R (Δ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![0, Δ; -Δ, 0]

/-- Elementary `2 × 2` real raising matrix `E₀₁` (T16 non-commutativity witness). -/
def mat2RE01 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]

/-- Elementary `2 × 2` real lowering matrix `E₁₀` (T16 non-commutativity witness). -/
def mat2RE10 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0]

/-- Closed `Matrix (Fin 2) (Fin 2) ℝ` non-commutativity witness (`E₀₁ * E₁₀ ≠ E₁₀ * E₀₁`). -/
theorem mat2r_e01_e10_noncomm : mat2RE01 * mat2RE10 ≠ mat2RE10 * mat2RE01 := by
  intro h
  have h00 := congrArg (fun M => M 0 0) h
  simp [mat2RE01, mat2RE10, Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- **Theorem B3b (Two-Sector Chiral Doublet Tunneling & Elliptic Core Identity)**:
On `chiralDoubletHam E₀ Δ` split by `chiralSigmaZ`, the diagonal sectors equal `E₀ • P_L` and
`E₀ • P_R`, the tunneling operator `H_tun = P_L * H * P_R + P_R * H * P_L` satisfies
`H_tun² = Δ² • (P_L + P_R)`, and `ellipticCoreMat2R Δ` satisfies `M_core² = (-Δ²) • 1`. -/
theorem two_sector_chiral_doublet_tunneling_sq (E₀ Δ : ℝ) :
    let pL := chiralLeftProj chiralSigmaZ
    let pR := chiralRightProj chiralSigmaZ
    let hMat := chiralDoubletHam E₀ Δ
    let hTun := pL * hMat * pR + pR * hMat * pL
    pL * hMat * pL = E₀ • pL ∧
      pR * hMat * pR = E₀ • pR ∧
      hTun * hTun = (Δ ^ 2) • (pL + pR) ∧
      ellipticCoreMat2R Δ * ellipticCoreMat2R Δ = (-(Δ ^ 2)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [chiralLeftProj, chiralSigmaZ, chiralDoubletHam, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [chiralRightProj, chiralSigmaZ, chiralDoubletHam, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [chiralLeftProj, chiralRightProj, chiralSigmaZ, chiralDoubletHam,
        Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ellipticCoreMat2R, Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring

/-- **Theorem B4a (Symplectic Conjugation Invariance of Index-2 Drazin & Radical Inertia)**:
Similarity `M' = S * M * S_inv`, `M'_D = S * M_D * S_inv` (`S * S_inv = 1`, `S_inv * S = 1`)
preserves `IsDrazinInverse _ _ 2`, transports `P_core` and `N_rad` covariantly, and leaves
the radical inertia pairing `(N_rad *ᵥ u) ⬝ᵥ (J *ᵥ u)` invariant whenever `Sᵀ * J * S = J`. -/
theorem drazin_conj_symplectic_invariant {n : ℕ}
    (M M_D S S_inv J : Matrix (Fin n) (Fin n) ℝ)
    (hD : IsDrazinInverse M M_D 2)
    (hS : S_inv * S = 1)
    (hSymp : Sᵀ * J * S = J) (u : Fin n → ℝ) :
    let M' := S * M * S_inv
    let M_D' := S * M_D * S_inv
    let nRad := M * (1 - M * M_D)
    let nRad' := M' * (1 - M' * M_D')
    IsDrazinInverse M' M_D' 2 ∧
      M' * M_D' = S * (M * M_D) * S_inv ∧
      nRad' = S * nRad * S_inv ∧
      (nRad' *ᵥ (S *ᵥ u)) ⬝ᵥ (J *ᵥ (S *ᵥ u)) = (nRad *ᵥ u) ⬝ᵥ (J *ᵥ u) := by
  intro M' M_D' nRad nRad'
  have hconj_mul : ∀ X Y : Matrix (Fin n) (Fin n) ℝ,
      (S * X * S_inv) * (S * Y * S_inv) = S * (X * Y) * S_inv := by
    intro X Y
    calc
      (S * X * S_inv) * (S * Y * S_inv)
          = ((S * X) * (S_inv * S)) * (Y * S_inv) := by simp only [Matrix.mul_assoc]
      _ = (S * X) * (Y * S_inv) := by rw [hS, Matrix.mul_one]
      _ = S * (X * Y) * S_inv := by simp only [Matrix.mul_assoc]
  have hP : M' * M_D' = S * (M * M_D) * S_inv := hconj_mul M M_D
  have hN : nRad' = S * nRad * S_inv := by
    have hsub : M - M * (M * M_D) = M * (1 - M * M_D) := by rw [mul_sub, mul_one]
    dsimp only [nRad, nRad']
    rw [hP, mul_sub, mul_one]
    dsimp only [M']
    rw [hconj_mul, ← sub_mul, ← mul_sub, hsub]
  refine ⟨?_, hP, hN, ?_⟩
  · refine IsDrazinInverse.mk ?_ ?_ ?_
    · rw [hP]
      dsimp only [M', M_D']
      rw [hD.comm, ← hconj_mul]
    · dsimp only [M', M_D']
      rw [hconj_mul, hconj_mul, hD.idempotent]
    · have hpow3 : M * M * M * M_D = M * M := by
        simpa [pow_succ, pow_two, mul_assoc] using hD.power
      dsimp only [M', M_D']
      rw [pow_succ, pow_two, hconj_mul, hconj_mul, hconj_mul, hpow3]
  · rw [hN]
    have hvec : (S * nRad * S_inv) *ᵥ (S *ᵥ u) = S *ᵥ (nRad *ᵥ u) := by
      calc
        (S * nRad * S_inv) *ᵥ (S *ᵥ u)
            = ((S * nRad * S_inv) * S) *ᵥ u := Matrix.mulVec_mulVec _ _ _
        _ = (S * nRad * (S_inv * S)) *ᵥ u := by rw [Matrix.mul_assoc]
        _ = (S * nRad) *ᵥ u := by rw [hS, Matrix.mul_one]
        _ = S *ᵥ (nRad *ᵥ u) := (Matrix.mulVec_mulVec _ _ _).symm
    have hsymp_vec : Sᵀ *ᵥ (J *ᵥ (S *ᵥ u)) = (Sᵀ * J * S) *ᵥ u := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    rw [hvec]
    calc
      (S *ᵥ (nRad *ᵥ u)) ⬝ᵥ (J *ᵥ (S *ᵥ u))
          = (J *ᵥ (S *ᵥ u)) ⬝ᵥ (S *ᵥ (nRad *ᵥ u)) := dotProduct_comm _ _
      _ = ((J *ᵥ (S *ᵥ u)) ᵥ* S) ⬝ᵥ (nRad *ᵥ u) := Matrix.dotProduct_mulVec _ S _
      _ = (Sᵀ *ᵥ (J *ᵥ (S *ᵥ u))) ⬝ᵥ (nRad *ᵥ u) := by rw [← Matrix.mulVec_transpose]
      _ = (nRad *ᵥ u) ⬝ᵥ (Sᵀ *ᵥ (J *ᵥ (S *ᵥ u))) := dotProduct_comm _ _
      _ = (nRad *ᵥ u) ⬝ᵥ ((Sᵀ * J * S) *ᵥ u) := by rw [hsymp_vec]
      _ = (nRad *ᵥ u) ⬝ᵥ (J *ᵥ u) := by rw [hSymp]

/-- `2 × 2` Jordan block `[[0, μ], [0, 0]]` over `ℝ`. -/
def jordan2MatR (μ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![0, μ; 0, 0]

/-- Moore–Penrose pseudoinverse `[[0, 0], [μ⁻¹, 0]]` of `jordan2MatR μ`. -/
def jordan2MPInvR (μ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; μ⁻¹, 0]

/-- **Theorem B4b (Moore–Penrose Obstruction on Index-2 Jordan Block)**:
For `B = [[0, μ], [0, 0]]` (`μ ≠ 0`) and `B⁺ = [[0, 0], [μ⁻¹, 0]]`, all Moore–Penrose
identities hold (`B * B⁺ * B = B`, `B⁺ * B * B⁺ = B⁺`, `(B * B⁺)ᵀ = B * B⁺`,
`(B⁺ * B)ᵀ = B⁺ * B`), yet `B * (B * B⁺) ≠ (B * B⁺) * B`. -/
theorem moore_penrose_jordan2_noncomm (μ : ℝ) (hμ : μ ≠ 0) :
    let B := jordan2MatR μ
    let Bp := jordan2MPInvR μ
    B * Bp * B = B ∧
      Bp * B * Bp = Bp ∧
      (B * Bp)ᵀ = B * Bp ∧
      (Bp * B)ᵀ = Bp * B ∧
      B * (B * Bp) ≠ (B * Bp) * B := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [jordan2MatR, jordan2MPInvR, Matrix.mul_apply, Fin.sum_univ_two, hμ]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [jordan2MatR, jordan2MPInvR, Matrix.mul_apply, Fin.sum_univ_two, hμ]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [jordan2MatR, jordan2MPInvR, Matrix.mul_apply, Fin.sum_univ_two, hμ]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [jordan2MatR, jordan2MPInvR, Matrix.mul_apply, Fin.sum_univ_two, hμ]
  · intro hcomm
    have h01 := congrArg (fun M => M 0 1) hcomm
    simp [jordan2MatR, jordan2MPInvR, Matrix.mul_apply, Fin.sum_univ_two, hμ] at h01
    exact hμ h01.symm

end ContractB

end InfoGeometry.Nuclear.TriaxialSCFResponseStability
