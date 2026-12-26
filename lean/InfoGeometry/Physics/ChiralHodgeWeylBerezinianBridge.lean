/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.SouriauWeylEntropodynamics
import InfoGeometry.Physics.ChiralBernoulliToddSuperconnectionBridge
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Chiral Hodge Weyl Berezinian Bridge

Localizes the graded Gibbs Berezinian conformal anomaly and Massieu-Berezinian
variation to the Drazin zero-mode cavity index `Tr(Γ * Q)`.
-/

set_option autoImplicit false

namespace InfoGeometry.Physics

open Matrix InfoGeometry.Canonical
open InfoGeometry.Physics.ChiralHodgeDiracDrazinBridge
open InfoGeometry.Physics.ChiralBernoulliToddSuperconnectionBridge

noncomputable section

section ChiralHodgeWeylBerezinian

variable {p q : Type*} [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]

/-- **Drazin Cavity Index Identity for Block-Graded Chiral Hodge–Dirac Triples:**
For any `T : ChiralHodgeDrazinTriple (p ⊕ q) ℝ` whose chirality trace matches
`Tr(gradedChiralOp) = |p| - |q|`, the topological supertrace equals the Drazin
zero-mode cavity index `Tr(T.Γ * T.Q)` because `Tr(T.Γ * T.P) = 0`. -/
theorem trace_gradedChiralOp_eq_drazin_cavity_index_of_trace_eq
    (T : ChiralHodgeDrazinTriple (p ⊕ q) ℝ)
    (htr : Matrix.trace (gradedChiralOp (p := p) (q := q)) = Matrix.trace T.Γ) :
    Matrix.trace (gradedChiralOp (p := p) (q := q)) =
      Matrix.trace (T.Γ * T.Q) := by
  conv_lhs =>
    rw [htr, ← mul_one T.Γ, ← T.P_add_Q, mul_add, Matrix.trace_add,
      T.supertrace_active_P_zero, zero_add]

theorem trace_gradedChiralOp_eq_drazin_cavity_index
    (T : ChiralHodgeDrazinTriple (p ⊕ q) ℝ)
    (hΓ : T.Γ = gradedChiralOp (p := p) (q := q)) :
    Matrix.trace (gradedChiralOp (p := p) (q := q)) =
      Matrix.trace (T.Γ * T.Q) :=
  trace_gradedChiralOp_eq_drazin_cavity_index_of_trace_eq T (by rw [hΓ])

/-- **Theorem 1 (Drazin-Localized Weyl–Berezinian Conformal Anomaly Law):**
For any `ChiralHodgeDrazinTriple (p ⊕ q) ℝ` with `Tr(gradedChiralOp) = Tr(T.Γ)`, a central
Weyl gauge shift `H ↦ H + c • 1` rescales the graded Gibbs Berezinian `Ber(exp(-β H))` by
`exp(-β * c * Tr(T.Γ * T.Q))`. -/
theorem chiralHodge_weyl_berezinian_conformal_anomaly
    (T : ChiralHodgeDrazinTriple (p ⊕ q) ℝ)
    (htr : Matrix.trace (gradedChiralOp (p := p) (q := q)) = Matrix.trace T.Γ)
    (β c : ℝ) (H_plus : Matrix p p ℝ) (H_minus : Matrix q q ℝ) :
    gradedGibbsBerezinian β
        (H_plus + c • (1 : Matrix p p ℝ))
        (H_minus + c • (1 : Matrix q q ℝ)) =
      Real.exp (-β * c * Matrix.trace (T.Γ * T.Q)) *
        gradedGibbsBerezinian β H_plus H_minus := by
  rw [weyl_berezinian_conformal_anomaly,
    trace_gradedChiralOp_eq_drazin_cavity_index_of_trace_eq T htr]

/-- **Theorem 2 (Drazin-Localized Logarithmic Massieu–Berezinian Variation):**
Under `H ↦ H + c • 1`, the logarithmic Massieu–Berezinian free energy variation
`ΔΨ_Ber = -ln Z_Ber(β, H + c I) + ln Z_Ber(β, H)` equals `β * c * Tr(T.Γ * T.Q)`. -/
theorem chiralHodge_massieu_berezinian_weyl_variation
    (T : ChiralHodgeDrazinTriple (p ⊕ q) ℝ)
    (htr : Matrix.trace (gradedChiralOp (p := p) (q := q)) = Matrix.trace T.Γ)
    (β c : ℝ) (H_plus : Matrix p p ℝ) (H_minus : Matrix q q ℝ) :
    -massieuBerezinianPotential β
        (H_plus + c • (1 : Matrix p p ℝ))
        (H_minus + c • (1 : Matrix q q ℝ)) +
      massieuBerezinianPotential β H_plus H_minus =
      β * c * Matrix.trace (T.Γ * T.Q) :=
  massieu_berezinian_weyl_variation_of_drazin_index β c H_plus H_minus T.Γ T.Q
    (trace_gradedChiralOp_eq_drazin_cavity_index_of_trace_eq T htr)

/-- **Corollary (Vanishing of Weyl–Berezinian Anomaly When Cavity Index `Tr(Γ Q) = 0`):**
Whenever the Drazin zero-mode cavity index vanishes (`Tr(T.Γ * T.Q) = 0`), the graded Gibbs
Berezinian and Massieu–Berezinian potential are strictly invariant under Weyl shifts
`H ↦ H + c • 1`. -/
theorem chiralHodge_weyl_anomaly_free_of_cavity_index_zero
    (T : ChiralHodgeDrazinTriple (p ⊕ q) ℝ)
    (htr : Matrix.trace (gradedChiralOp (p := p) (q := q)) = Matrix.trace T.Γ)
    (hcav : Matrix.trace (T.Γ * T.Q) = 0)
    (β c : ℝ) (H_plus : Matrix p p ℝ) (H_minus : Matrix q q ℝ) :
    gradedGibbsBerezinian β
        (H_plus + c • (1 : Matrix p p ℝ))
        (H_minus + c • (1 : Matrix q q ℝ)) =
      gradedGibbsBerezinian β H_plus H_minus ∧
    -massieuBerezinianPotential β
        (H_plus + c • (1 : Matrix p p ℝ))
        (H_minus + c • (1 : Matrix q q ℝ)) +
      massieuBerezinianPotential β H_plus H_minus = 0 := by
  refine ⟨?_, ?_⟩
  · rw [chiralHodge_weyl_berezinian_conformal_anomaly T htr, hcav]
    simp
  · rw [chiralHodge_massieu_berezinian_weyl_variation T htr, hcav]
    simp

/-- **Concrete 5D Non-Semisimple `ChiralHodgeDrazinTriple (Fin 3 ⊕ Fin 2) ℝ` Witness:**
Active invertible `Fin 2` block (`P`) paired with a non-trivial nilpotent `Fin 3` radical
(`Q`, `N ≠ 0`, `N² = 0`) and `Tr(Γ * Q) = 1`. -/
def witnessTriple5R : ChiralHodgeDrazinTriple (Fin 3 ⊕ Fin 2) ℝ where
  d := Matrix.fromBlocks !![0, 1, 0; 0, 0, 0; 0, 0, 0] 0 0 !![0, 0; 1, 0]
  δ := Matrix.fromBlocks 0 0 0 !![0, 1; 0, 0]
  Γ := Matrix.fromBlocks (Matrix.diagonal ![1, -1, 1]) 0 0 (Matrix.diagonal ![1, -1])
  D_D := Matrix.fromBlocks 0 0 0 !![0, 1; 1, 0]
  k := 2
  d_sq := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three]
  delta_sq := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply]
  Γ_sq := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three]
  Γ_anti_d := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three]
  Γ_anti_delta := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply]
  Γ_anti_D_D := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply]
  comm_D_D := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply]
  reflexive_D_D := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply]
  nilpotent_radical := by
    have hN :
        (Matrix.fromBlocks (!![(0 : ℝ), 1, 0; 0, 0, 0; 0, 0, 0] + 0)
            (0 : Matrix (Fin 3) (Fin 2) ℝ) 0 (!![0, 0; 1, 0] + !![0, 1; 0, 0])) *
          (1 - Matrix.fromBlocks (!![(0 : ℝ), 1, 0; 0, 0, 0; 0, 0, 0] + 0) 0 0
              (!![0, 0; 1, 0] + !![0, 1; 0, 0]) *
            Matrix.fromBlocks 0 0 0 !![0, 1; 1, 0]) =
          Matrix.fromBlocks !![(0 : ℝ), 1, 0; 0, 0, 0; 0, 0, 0] 0 0 0 := by
      rw [← Matrix.fromBlocks_one, sub_eq_add_neg, Matrix.fromBlocks_multiply,
        Matrix.fromBlocks_neg, Matrix.fromBlocks_add, Matrix.fromBlocks_multiply]
      have h2 : (!![(0 : ℝ), 0; 1, 0] + !![0, 1; 0, 0]) *
          (1 + -((!![0, 0; 1, 0] + !![0, 1; 0, 0]) * !![0, 1; 1, 0])) = 0 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.one_apply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, neg_zero, h2, Matrix.mul_one]
    rw [Matrix.fromBlocks_add]
    simp only [add_zero]
    rw [show (Matrix.fromBlocks (!![(0 : ℝ), 1, 0; 0, 0, 0; 0, 0, 0])
          (0 : Matrix (Fin 3) (Fin 2) ℝ) 0 (!![0, 0; 1, 0] + !![0, 1; 0, 0])) =
        Matrix.fromBlocks (!![(0 : ℝ), 1, 0; 0, 0, 0; 0, 0, 0] + 0)
          (0 : Matrix (Fin 3) (Fin 2) ℝ) 0 (!![0, 0; 1, 0] + !![0, 1; 0, 0]) by simp]
    rw [hN, pow_two, Matrix.fromBlocks_multiply]
    have h3 : (!![(0 : ℝ), 1, 0; 0, 0, 0; 0, 0, 0]) *
        !![(0 : ℝ), 1, 0; 0, 0, 0; 0, 0, 0] = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, h3]
    exact Matrix.fromBlocks_zero

/-- **Concrete `witnessTriple5R` Non-Vacuity Witness (`Fin 3 ⊕ Fin 2`, Drazin index `k = 2`):**
Certifies `Tr(Γ * Q) = 1`, so `Ber(exp(-β (H + c I))) = exp(-β c) * Ber(exp(-β H))`
and `ΔΨ_Ber = β * c`. -/
theorem witnessTriple5_weyl_berezinian_anomaly
    (β c : ℝ) (H_plus : Matrix (Fin 3) (Fin 3) ℝ) (H_minus : Matrix (Fin 2) (Fin 2) ℝ) :
    gradedGibbsBerezinian β
        (H_plus + c • (1 : Matrix (Fin 3) (Fin 3) ℝ))
        (H_minus + c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      Real.exp (-β * c) * gradedGibbsBerezinian β H_plus H_minus ∧
    -massieuBerezinianPotential β
        (H_plus + c • (1 : Matrix (Fin 3) (Fin 3) ℝ))
        (H_minus + c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) +
      massieuBerezinianPotential β H_plus H_minus = β * c := by
  have htr : Matrix.trace (gradedChiralOp (p := Fin 3) (q := Fin 2)) =
      Matrix.trace witnessTriple5R.Γ := by
    rw [trace_gradedChiralOp]
    simp [witnessTriple5R, Matrix.trace, Fintype.sum_sum_type, Fin.sum_univ_three, Fin.sum_univ_two]
    norm_num
  have hcav : Matrix.trace (witnessTriple5R.Γ * witnessTriple5R.Q) = 1 := by
    rw [← trace_gradedChiralOp_eq_drazin_cavity_index_of_trace_eq witnessTriple5R htr,
      trace_gradedChiralOp]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [chiralHodge_weyl_berezinian_conformal_anomaly witnessTriple5R htr, hcav, mul_one]
  · rw [chiralHodge_massieu_berezinian_weyl_variation witnessTriple5R htr, hcav, mul_one]

private def d3K (𝕜 : Type*) [Ring 𝕜] : Matrix (Fin 3) (Fin 3) 𝕜 :=
  !![0, 0, 0;
     1, 0, 0;
     0, 0, 0]

private def delta3K (𝕜 : Type*) [Ring 𝕜] : Matrix (Fin 3) (Fin 3) 𝕜 :=
  !![0, 0, 0;
     0, 0, 0;
     0, 1, 0]

private def gamma3K (𝕜 : Type*) [Ring 𝕜] : Matrix (Fin 3) (Fin 3) 𝕜 :=
  !![1, 0, 0;
     0, -1, 0;
     0, 0, 1]

/-- **Concrete `5 × 5` Coupled Non-Semisimple `ChiralHodgeDrazinTriple (Fin 3 ⊕ Fin 2) 𝕜` Witness:**
Generalizes `witnessTriple5` from `ℚ` to any `[Field 𝕜] [CharZero 𝕜]`, pairing a `k = 3`
non-semisimple radical (`Q`) on `Fin 3` with an invertible chiral Dirac block (`P`) on `Fin 2`. -/
def witnessK5 (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] :
    ChiralHodgeDrazinTriple (Fin 3 ⊕ Fin 2) 𝕜 where
  d := Matrix.fromBlocks (d3K 𝕜) 0 0 !![0, 0; 1, 0]
  δ := Matrix.fromBlocks (delta3K 𝕜) 0 0 !![0, 1; 0, 0]
  Γ := Matrix.fromBlocks (gamma3K 𝕜) 0 0 !![1, 0; 0, -1]
  D_D := Matrix.fromBlocks 0 0 0 !![0, 1; 1, 0]
  k := 3
  d_sq := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [d3K, Matrix.mul_apply, Fin.sum_univ_three]
  delta_sq := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [delta3K, Matrix.mul_apply, Fin.sum_univ_three]
  Γ_sq := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [gamma3K, Matrix.mul_apply, Fin.sum_univ_three]
  Γ_anti_d := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [gamma3K, d3K, Matrix.mul_apply, Fin.sum_univ_three]
  Γ_anti_delta := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [gamma3K, delta3K, Matrix.mul_apply, Fin.sum_univ_three]
  Γ_anti_D_D := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [gamma3K, Matrix.mul_apply]
  comm_D_D := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [d3K, delta3K, Matrix.mul_apply]
  reflexive_D_D := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [d3K, delta3K, Matrix.mul_apply]
  nilpotent_radical := by
    have hN : (Matrix.fromBlocks (d3K 𝕜 + delta3K 𝕜) (0 : Matrix (Fin 3) (Fin 2) 𝕜) 0
          (!![0, 0; 1, 0] + !![0, 1; 0, 0])) *
        (1 - Matrix.fromBlocks (d3K 𝕜 + delta3K 𝕜) 0 0 (!![0, 0; 1, 0] + !![0, 1; 0, 0]) *
          Matrix.fromBlocks 0 0 0 !![0, 1; 1, 0]) =
        Matrix.fromBlocks ((d3K 𝕜 + delta3K 𝕜) * (1 - (d3K 𝕜 + delta3K 𝕜) * 0)) 0 0 0 := by
      rw [← Matrix.fromBlocks_one, sub_eq_add_neg, Matrix.fromBlocks_multiply,
        Matrix.fromBlocks_neg, Matrix.fromBlocks_add, Matrix.fromBlocks_multiply]
      have h2 : (!![(0 : 𝕜), 0; 1, 0] + !![0, 1; 0, 0]) *
          (1 + -((!![0, 0; 1, 0] + !![0, 1; 0, 0]) * !![0, 1; 1, 0])) = 0 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.one_apply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, neg_zero, h2, sub_zero]
    rw [Matrix.fromBlocks_add]
    simp only [add_zero]
    rw [hN, pow_three, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    have hK3 : ((d3K 𝕜 + delta3K 𝕜) * (1 - (d3K 𝕜 + delta3K 𝕜) * 0)) ^ 3 = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [d3K, delta3K, pow_three, Matrix.mul_apply, Fin.sum_univ_three]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero]
    have hK3' : ((d3K 𝕜 + delta3K 𝕜) * (1 - 0)) *
        (((d3K 𝕜 + delta3K 𝕜) * (1 - 0)) * ((d3K 𝕜 + delta3K 𝕜) * (1 - 0))) = 0 := by
      simpa [pow_three, Matrix.mul_assoc, Matrix.mul_zero] using hK3
    rw [hK3']
    exact Matrix.fromBlocks_zero

theorem witnessK5_trace_Γ (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] :
    Matrix.trace (witnessK5 𝕜).Γ = 1 := by
  simp [witnessK5, gamma3K, Matrix.trace, Fintype.sum_sum_type, Fin.sum_univ_three,
    Fin.sum_univ_two]

theorem witnessK5_trace_cavity (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] :
    Matrix.trace ((witnessK5 𝕜).Γ * (witnessK5 𝕜).Q) = 1 := by
  rw [← ((witnessK5 𝕜).chiral_hodge_dirac_drazin_peirce_bridge 0 0).2.2.2.2.1]
  exact witnessK5_trace_Γ 𝕜

/-- **Concrete `witnessK5 ℝ` Non-Vacuity Witness (`Fin 3 ⊕ Fin 2`, Drazin index `k = 3`):**
Certifies `Tr((witnessK5 ℝ).Γ * (witnessK5 ℝ).Q) = 1` via
`chiralHodge_weyl_berezinian_conformal_anomaly (witnessK5 ℝ)` and
`chiralHodge_massieu_berezinian_weyl_variation (witnessK5 ℝ)`. -/
theorem witnessK5_weyl_berezinian_anomaly
    (β c : ℝ) (H_plus : Matrix (Fin 3) (Fin 3) ℝ) (H_minus : Matrix (Fin 2) (Fin 2) ℝ) :
    gradedGibbsBerezinian β
        (H_plus + c • (1 : Matrix (Fin 3) (Fin 3) ℝ))
        (H_minus + c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      Real.exp (-β * c) * gradedGibbsBerezinian β H_plus H_minus ∧
    -massieuBerezinianPotential β
        (H_plus + c • (1 : Matrix (Fin 3) (Fin 3) ℝ))
        (H_minus + c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) +
      massieuBerezinianPotential β H_plus H_minus = β * c := by
  have htr : Matrix.trace (gradedChiralOp (p := Fin 3) (q := Fin 2)) =
      Matrix.trace (witnessK5 ℝ).Γ := by
    rw [trace_gradedChiralOp, witnessK5_trace_Γ ℝ]
    norm_num
  have hcav : Matrix.trace ((witnessK5 ℝ).Γ * (witnessK5 ℝ).Q) = 1 :=
    witnessK5_trace_cavity ℝ
  refine ⟨?_, ?_⟩
  · rw [chiralHodge_weyl_berezinian_conformal_anomaly (witnessK5 ℝ) htr, hcav, mul_one]
  · rw [chiralHodge_massieu_berezinian_weyl_variation (witnessK5 ℝ) htr, hcav, mul_one]

/-- **Non-Commutativity Witness (`Matrix (Fin 2) (Fin 2) ℝ`):**
Certifies genuine non-commutative matrix operator algebra in `ChiralHodgeWeylBerezinianBridge`. -/
theorem chiralHodgeWeyl_matrix2_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A :=
  souriauWeyl_matrix2_noncomm_witness

/-- **Non-Commutativity Witness (`Matrix (Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 2) ℝ`):**
Certifies non-commutativity directly on the `Fin 3 ⊕ Fin 2` graded operator carrier. -/
theorem chiralHodgeWeyl_matrix5_noncomm_witness :
    ∃ A B : Matrix (Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 2) ℝ, A * B ≠ B * A := by
  refine ⟨Matrix.fromBlocks 0 0 0 !![0, 1; 0, 0], Matrix.fromBlocks 0 0 0 !![0, 0; 1, 0], ?_⟩
  intro h
  have h00 := congr_fun (congr_fun h (Sum.inr 0)) (Sum.inr 0)
  simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two] at h00

end ChiralHodgeWeylBerezinian

end

end InfoGeometry.Physics
