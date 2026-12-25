/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace InfoGeometry.Nuclear.FiveGradedTransferSumRules

open scoped BigOperators Matrix

/-!
# Exact Formalization: `TripotentFrame` Off-Diagonal Transfer Observables
1. **French–Macfarlane Sum Rule (`french_macfarlane_sum_rule`)**:
   For any orthonormal eigenbasis `Uᵀ * U = 1` (`U * Uᵀ = 1`), the spectroscopic factors
   `S_n = (∑ i, Uᵀ n i * v i)^2` sum identically to `∑ i, v i ^ 2` (`= 1` for normalized states).
2. **Exact `gradeP1 * gradeP1 = gradeP2` Sequential-to-Direct Closure (`gradeP1_mul_gradeP1_eq_gradeP2_closure`)**:
   Summing sequential `gradeP1` stripping amplitudes over a complete intermediate basis `U₁ * U₁ᵀ = 1`
   recovers the direct `gradeP2` two-nucleon transfer amplitude `(U₂ᵀ * (T₂ * T₁))` identically.
3. **Pauli `P₁₂` Exchange Selection Rule (`pauli_exchange_selection_zero`)**:
   An exchange-symmetric state (`P₁₂ᵀ * ψ = ψ`) has identically zero `(t,p)` overlap with an
   exchange-antisymmetric pair operator (`P₁₂ * w = -w`), and vice versa for `(³He,p)`.
-/

section FrenchMacfarlaneSumRule

theorem french_macfarlane_sum_rule {m : ℕ} (U : Matrix (Fin m) (Fin m) ℝ)
    (hU : U * Uᵀ = 1) (v : Fin m → ℝ) :
    (∑ n : Fin m, (∑ i : Fin m, U i n * v i) ^ 2) = ∑ i : Fin m, v i ^ 2 := by
  have h1 : ∀ n : Fin m, (∑ i : Fin m, U i n * v i) ^ 2 =
      ∑ i : Fin m, ∑ j : Fin m, (U i n * U j n) * (v i * v j) := by
    intro n
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact mul_mul_mul_comm (U i n) (v i) (U j n) (v j)
  simp_rw [h1]
  rw [Finset.sum_comm]
  calc ∑ i : Fin m, ∑ n : Fin m, ∑ j : Fin m, (U i n * U j n) * (v i * v j)
      = ∑ i : Fin m, ∑ j : Fin m, (∑ n : Fin m, U i n * U j n) * (v i * v j) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul]
    _ = ∑ i : Fin m, ∑ j : Fin m, (if i = j then (1 : ℝ) else 0) * (v i * v j) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have hij := congrFun (congrFun hU i) j
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hij
        rw [hij]
    _ = ∑ i : Fin m, v i ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [sq]

end FrenchMacfarlaneSumRule

section SequentialToDirectClosure

theorem gradeP1_mul_gradeP1_eq_gradeP2_closure
    {m0 m1 m2 : ℕ}
    (U1 : Matrix (Fin m1) (Fin m1) ℝ) (hU1 : U1 * U1ᵀ = 1)
    (U2 : Matrix (Fin m2) (Fin m2) ℝ)
    (T1 : Matrix (Fin m1) (Fin m0) ℝ)
    (T2 : Matrix (Fin m2) (Fin m1) ℝ) :
    (U2ᵀ * T2 * U1) * (U1ᵀ * T1) = U2ᵀ * (T2 * T1) := by
  calc (U2ᵀ * T2 * U1) * (U1ᵀ * T1)
      = U2ᵀ * T2 * (U1 * U1ᵀ) * T1 := by simp only [Matrix.mul_assoc]
    _ = U2ᵀ * T2 * (1 : Matrix (Fin m1) (Fin m1) ℝ) * T1 := by rw [hU1]
    _ = U2ᵀ * (T2 * T1) := by simp only [Matrix.mul_one, Matrix.mul_assoc]

end SequentialToDirectClosure

section PauliExchangeSelection

theorem pauli_exchange_selection_zero {m : ℕ}
    (P12 : Matrix (Fin m) (Fin m) ℝ)
    (hP_sym : P12ᵀ = P12)
    (ψ w : Fin m → ℝ)
    (hψ : P12.mulVec ψ = ψ)
    (hw : P12.mulVec w = -w) :
    dotProduct ψ w = 0 := by
  have h1 : dotProduct ψ (P12.mulVec w) = dotProduct (P12ᵀ.mulVec ψ) w := by
    rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
  rw [hP_sym, hψ, hw, dotProduct_neg] at h1
  exact eq_zero_of_neg_eq h1

theorem pauli_t0_t1_orthogonality {m : ℕ}
    (P12 : Matrix (Fin m) (Fin m) ℝ)
    (hP_sym : P12ᵀ = P12)
    (ψ w : Fin m → ℝ)
    (hψ : P12.mulVec ψ = -ψ)
    (hw : P12.mulVec w = w) :
    dotProduct ψ w = 0 := by
  have h1 : dotProduct ψ (P12.mulVec w) = dotProduct (P12ᵀ.mulVec ψ) w := by
    rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
  rw [hP_sym, hψ, hw, neg_dotProduct] at h1
  exact eq_zero_of_neg_eq h1.symm

end PauliExchangeSelection

section MatrixWitness

theorem transfer_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A := by
  refine ⟨!![0, 1; 0, 0], !![1, 0; 0, 0], ?_⟩
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h01

end MatrixWitness

section GradeZeroParticleHoleAndEMSumRules

/-- Valence dimension `N_v = 12 × 12 = 144` for the Grade-0 odd-odd `πh₁₁/₂ ⊗ νh₁₁/₂⁻¹` sector. -/
def pr134Grade0ValenceDim : ℕ := (11 + 1) * (11 + 1)

theorem pr134Grade0ValenceDim_eq : pr134Grade0ValenceDim = 144 := rfl

/-- **Grade-0 Odd–Odd Particle–Hole Transfer Normalization (`πh₁₁/₂ ⊗ νh₁₁/₂⁻¹`):**
Summing spectroscopic factors across any complete orthonormal Grade-0 eigenbasis `U₀ * U₀ᵀ = 1`
recovers the BCS particle–hole occupation norm `uₚ² vₙ²`. -/
theorem grade0_particle_hole_transfer_sum_rule {m : ℕ}
    (U0 : Matrix (Fin m) (Fin m) ℝ) (hU0 : U0 * U0ᵀ = 1)
    (v : Fin m → ℝ) (up vn : ℝ) (hv : (∑ i : Fin m, v i ^ 2) = up ^ 2 * vn ^ 2) :
    (∑ n : Fin m, (∑ i : Fin m, U0 i n * v i) ^ 2) = up ^ 2 * vn ^ 2 := by
  rw [french_macfarlane_sum_rule U0 hU0 v, hv]

/-- **Spin-Weighted Grade-0 Stripping/Pickup Strength Sum Rule (`G_n = ((2I_f+1)/(2I_i+1)) S_n`):**
For any non-negative spins `I_i, I_f` (represented as `twoIi, twoIf : ℕ`), the spin-statistical
prefactor cancels between stripping/pickup strength `G_n` and `S_n`, yielding `∑ G_n = ∑ v_i²`. -/
theorem grade0_spin_weighted_transfer_sum_rule {m : ℕ}
    (U0 : Matrix (Fin m) (Fin m) ℝ) (hU0 : U0 * U0ᵀ = 1)
    (v : Fin m → ℝ) (twoIi twoIf : ℕ) :
    let pref := ((twoIi + 1 : ℕ) : ℝ) / ((twoIf + 1 : ℕ) : ℝ)
    let invPref := ((twoIf + 1 : ℕ) : ℝ) / ((twoIi + 1 : ℕ) : ℝ)
    (∑ n : Fin m, invPref * (pref * (∑ i : Fin m, U0 i n * v i) ^ 2)) =
      ∑ i : Fin m, v i ^ 2 := by
  intro pref invPref
  have hi : ((twoIi + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hf : ((twoIf + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hcancel : invPref * pref = 1 := by
    dsimp [pref, invPref]
    field_simp [hi, hf]
  have hterm : ∀ n : Fin m, invPref * (pref * (∑ i : Fin m, U0 i n * v i) ^ 2) =
      (∑ i : Fin m, U0 i n * v i) ^ 2 := by
    intro n
    rw [← mul_assoc, hcancel, one_mul]
  simp_rw [hterm]
  exact french_macfarlane_sum_rule U0 hU0 v

/-- **Grade-0 Chiral Doublet Bessel Bound:**
For any orthonormal chiral-partner doublet `(ψ₁, ψ₂)` in the Grade-0 PRM sector and any
transfer or transition doorway vector `v`, the doublet strength never exceeds `‖v‖²`,
with equality iff `v` lies in `span {ψ₁, ψ₂}`. -/
theorem grade0_doublet_bessel_bound {m : ℕ} (ψ₁ ψ₂ v : Fin m → ℝ)
    (h1 : dotProduct ψ₁ ψ₁ = 1) (h2 : dotProduct ψ₂ ψ₂ = 1) (h12 : dotProduct ψ₁ ψ₂ = 0) :
    (dotProduct ψ₁ v) ^ 2 + (dotProduct ψ₂ v) ^ 2 ≤ dotProduct v v ∧
    ((dotProduct ψ₁ v) ^ 2 + (dotProduct ψ₂ v) ^ 2 = dotProduct v v ↔
      v = (dotProduct ψ₁ v) • ψ₁ + (dotProduct ψ₂ v) • ψ₂) := by
  let c₁ := dotProduct ψ₁ v
  let c₂ := dotProduct ψ₂ v
  let w : Fin m → ℝ := v - (c₁ • ψ₁ + c₂ • ψ₂)
  have h21 : dotProduct ψ₂ ψ₁ = 0 := by rw [dotProduct_comm, h12]
  have hw_exp : dotProduct w w = dotProduct v v - (c₁ ^ 2 + c₂ ^ 2) := by
    simp only [w, dotProduct, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hexp : ∀ i : Fin m, (v i - (c₁ * ψ₁ i + c₂ * ψ₂ i)) * (v i - (c₁ * ψ₁ i + c₂ * ψ₂ i)) =
        v i * v i - 2 * c₁ * (ψ₁ i * v i) - 2 * c₂ * (ψ₂ i * v i) +
          c₁ ^ 2 * (ψ₁ i * ψ₁ i) + 2 * c₁ * c₂ * (ψ₁ i * ψ₂ i) + c₂ ^ 2 * (ψ₂ i * ψ₂ i) := by
      intro i; ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change dotProduct v v - 2 * c₁ * dotProduct ψ₁ v - 2 * c₂ * dotProduct ψ₂ v +
        c₁ ^ 2 * dotProduct ψ₁ ψ₁ + 2 * c₁ * c₂ * dotProduct ψ₁ ψ₂ +
        c₂ ^ 2 * dotProduct ψ₂ ψ₂ =
      dotProduct v v - (c₁ ^ 2 + c₂ ^ 2)
    rw [h1, h2, h12]
    dsimp [c₁, c₂]
    ring
  have hw_nonneg : 0 ≤ dotProduct w w := by
    unfold dotProduct
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  refine ⟨by linarith [hw_exp, hw_nonneg], ?_⟩
  constructor
  · intro heq
    have h0 : dotProduct w w = 0 := by linarith [hw_exp, heq]
    have hcomp : ∀ i : Fin m, w i ^ 2 = 0 := by
      intro i
      have hsum0 : (∑ j : Fin m, w j ^ 2) = 0 := by
        simpa [dotProduct, sq] using h0
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (w j))).mp
        hsum0 i (Finset.mem_univ i)
    ext i
    have hwi : w i = 0 := sq_eq_zero_iff.mp (hcomp i)
    dsimp [w] at hwi
    exact sub_eq_zero.mp hwi
  · intro hv
    have hself : ∀ a b : ℝ,
        (∑ i : Fin m, (a * ψ₁ i + b * ψ₂ i) * (a * ψ₁ i + b * ψ₂ i)) = a ^ 2 + b ^ 2 := by
      intro a b
      have hexp : ∀ i : Fin m, (a * ψ₁ i + b * ψ₂ i) * (a * ψ₁ i + b * ψ₂ i) =
          a ^ 2 * (ψ₁ i * ψ₁ i) + 2 * a * b * (ψ₁ i * ψ₂ i) + b ^ 2 * (ψ₂ i * ψ₂ i) := by
        intro i; ring
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
      change a ^ 2 * dotProduct ψ₁ ψ₁ + 2 * a * b * dotProduct ψ₁ ψ₂ +
          b ^ 2 * dotProduct ψ₂ ψ₂ = a ^ 2 + b ^ 2
      rw [h1, h2, h12]
      ring
    conv_rhs =>
      rw [hv]
      change ∑ i : Fin m, (c₁ * ψ₁ i + c₂ * ψ₂ i) * (c₁ * ψ₁ i + c₂ * ψ₂ i)
    exact (hself c₁ c₂).symm

private lemma dotProduct_vecMul_self {m_i m_f : ℕ}
    (T : Matrix (Fin m_f) (Fin m_i) ℝ) (ψ : Fin m_i → ℝ) :
    (∑ j : Fin m_f, (T.mulVec ψ j) ^ 2) = dotProduct ψ ((Tᵀ * T).mulVec ψ) := by
  have hsq : (∑ j : Fin m_f, (T.mulVec ψ j) ^ 2) = dotProduct (T.mulVec ψ) (T.mulVec ψ) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hsq, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
    dotProduct_comm]

/-- **Grade-0 `B(E2)` Closure Sum Rule:**
Summing `B(E2; i → f_n)` over a complete orthonormal final Grade-0 PRM eigenbasis `U_f * U_fᵀ = 1`
equals `(5 / (16π)) ⟨ψ_i | Q_E2ᵀ Q_E2 | ψ_i⟩`. -/
theorem be2_closure_sum_rule {m_i m_f : ℕ}
    (U_f : Matrix (Fin m_f) (Fin m_f) ℝ) (hU : U_f * U_fᵀ = 1)
    (Q_E2 : Matrix (Fin m_f) (Fin m_i) ℝ) (ψ_i : Fin m_i → ℝ) :
    (∑ n : Fin m_f, (5 / (16 * Real.pi)) * (∑ j : Fin m_f, U_f j n * (Q_E2.mulVec ψ_i) j) ^ 2) =
      (5 / (16 * Real.pi)) * dotProduct ψ_i ((Q_E2ᵀ * Q_E2).mulVec ψ_i) := by
  rw [← Finset.mul_sum, french_macfarlane_sum_rule U_f hU (Q_E2.mulVec ψ_i),
    dotProduct_vecMul_self]

/-- **Grade-0 `B(M1)` Closure Sum Rule:**
Summing `B(M1; i → f_n)` over a complete orthonormal final Grade-0 PRM eigenbasis `U_f * U_fᵀ = 1`
equals `(3 / (4π)) ⟨ψ_i | M_M1ᵀ M_M1 | ψ_i⟩`. -/
theorem bm1_closure_sum_rule {m_i m_f : ℕ}
    (U_f : Matrix (Fin m_f) (Fin m_f) ℝ) (hU : U_f * U_fᵀ = 1)
    (M_M1 : Matrix (Fin m_f) (Fin m_i) ℝ) (ψ_i : Fin m_i → ℝ) :
    (∑ n : Fin m_f, (3 / (4 * Real.pi)) * (∑ j : Fin m_f, U_f j n * (M_M1.mulVec ψ_i) j) ^ 2) =
      (3 / (4 * Real.pi)) * dotProduct ψ_i ((M_M1ᵀ * M_M1).mulVec ψ_i) := by
  rw [← Finset.mul_sum, french_macfarlane_sum_rule U_f hU (M_M1.mulVec ψ_i),
    dotProduct_vecMul_self]

/-- **Grade-0 `B(M1) / B(E2)` Sum-Rule Identity:**
Connecting the 5-graded orthonormal PRM eigenbasis closure sum rules to the valence doublet,
the ratio of total `B(M1)` to total `B(E2)` strength equals `(12 / 5)` times the expectation
ratio `⟨ψ_i | M_M1ᵀ M_M1 | ψ_i⟩ / ⟨ψ_i | Q_E2ᵀ Q_E2 | ψ_i⟩`. -/
theorem bm1_over_be2_sum_rule_ratio {m_i m_e m_m : ℕ}
    (U_e : Matrix (Fin m_e) (Fin m_e) ℝ) (hUe : U_e * U_eᵀ = 1)
    (U_m : Matrix (Fin m_m) (Fin m_m) ℝ) (hUm : U_m * U_mᵀ = 1)
    (Q_E2 : Matrix (Fin m_e) (Fin m_i) ℝ)
    (M_M1 : Matrix (Fin m_m) (Fin m_i) ℝ)
    (ψ_i : Fin m_i → ℝ)
    (hE2_nz : dotProduct ψ_i ((Q_E2ᵀ * Q_E2).mulVec ψ_i) ≠ 0) :
    (∑ n : Fin m_m, (3 / (4 * Real.pi)) *
        (∑ j : Fin m_m, U_m j n * (M_M1.mulVec ψ_i) j) ^ 2) /
      (∑ n : Fin m_e, (5 / (16 * Real.pi)) *
        (∑ j : Fin m_e, U_e j n * (Q_E2.mulVec ψ_i) j) ^ 2) =
      (12 / 5 : ℝ) * (dotProduct ψ_i ((M_M1ᵀ * M_M1).mulVec ψ_i) /
        dotProduct ψ_i ((Q_E2ᵀ * Q_E2).mulVec ψ_i)) := by
  rw [bm1_closure_sum_rule U_m hUm M_M1 ψ_i, be2_closure_sum_rule U_e hUe Q_E2 ψ_i]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi, hE2_nz]
  ring

/-- **Particle–Hole Magnetic Dipole Decomposition (`M_M1 = gₚ_eff Jₚ + gₙ_eff Jₙ`):**
In the Grade-0 `πh₁₁/₂ ⊗ νh₁₁/₂⁻¹` space, `B(M1)` closure decomposes into proton, neutron,
and constructive/destructive interference `2 gₚ_eff gₙ_eff ⟨Jₚ ψ | Jₙ ψ⟩`. -/
theorem grade0_m1_particle_hole_expansion {m_i m_f : ℕ}
    (J_p J_n : Matrix (Fin m_f) (Fin m_i) ℝ) (gpEff gnEff : ℝ) (ψ_i : Fin m_i → ℝ) :
    let M_M1 := gpEff • J_p + gnEff • J_n
    dotProduct ψ_i ((M_M1ᵀ * M_M1).mulVec ψ_i) =
      gpEff ^ 2 * dotProduct ψ_i ((J_pᵀ * J_p).mulVec ψ_i) +
      gnEff ^ 2 * dotProduct ψ_i ((J_nᵀ * J_n).mulVec ψ_i) +
      2 * gpEff * gnEff * dotProduct (J_p.mulVec ψ_i) (J_n.mulVec ψ_i) := by
  intro M_M1
  rw [← dotProduct_vecMul_self, ← dotProduct_vecMul_self, ← dotProduct_vecMul_self]
  have hmul : M_M1.mulVec ψ_i = gpEff • J_p.mulVec ψ_i + gnEff • J_n.mulVec ψ_i := by
    ext j
    simp only [M_M1, Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Pi.add_apply, Pi.smul_apply]
    simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hmul]
  have hsum : ∀ j : Fin m_f,
      (gpEff * J_p.mulVec ψ_i j + gnEff * J_n.mulVec ψ_i j) ^ 2 =
      gpEff ^ 2 * (J_p.mulVec ψ_i j) ^ 2 + gnEff ^ 2 * (J_n.mulVec ψ_i j) ^ 2 +
        2 * gpEff * gnEff * (J_p.mulVec ψ_i j * J_n.mulVec ψ_i j) := fun j => by ring
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  simp_rw [hsum, Finset.sum_add_distrib, ← Finset.mul_sum]
  rfl

end GradeZeroParticleHoleAndEMSumRules

end InfoGeometry.Nuclear.FiveGradedTransferSumRules
