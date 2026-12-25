/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Quantization.ParaKahlerSuperGrassmannianKilling
import InfoGeometry.SuperGrassmannian.GradedBracketComparison
import Mathlib.Data.Matrix.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace InfoGeometry.Nuclear.NeutronStabilizationPauliCartanBridge

noncomputable section

-- ============================================================================
-- Section 1: Q-Value Thresholds, Deuteron Tensor Gap, & Even-Even Pairing
-- ============================================================================

section EnergeticStabilization

/-- Free-neutron beta-decay Q-value: `Q_free = m_n - m_p - m_e`. -/
def qFree (mn mp me : ℝ) : ℝ :=
  mn - mp - me

/-- Nuclear beta-minus Q-value: `Q_{β⁻} = Q_free - (B(Z, N) - B(Z+1, N-1))`. -/
def qBetaMinus (mn mp me B_parent B_daughter : ℝ) : ℝ :=
  qFree mn mp me - (B_parent - B_daughter)

/-- **Beta-Decay Energetic Blocking Equivalence:**
Nuclear `β⁻` decay is energetically closed (`Q_{β⁻} ≤ 0`) if and only if
the binding-energy cost `B(Z,N) - B(Z+1,N-1)` meets or exceeds `Q_free`. -/
theorem beta_decay_blocked_iff (mn mp me B_parent B_daughter : ℝ) :
    qBetaMinus mn mp me B_parent B_daughter ≤ 0 ↔
      qFree mn mp me ≤ B_parent - B_daughter := by
  unfold qBetaMinus
  constructor <;> intro h <;> linarith

/-- **Deuteron Tensor Stabilization (`²H → p + p + e⁻ + ν̄_e`):**
With unbound diproton (`B_pp = 0`) and `Q_free < B_deuteron`, the deuteron is strictly
stable against beta decay (`Q_{β⁻} < 0`). -/
theorem deuteron_tensor_stabilization
    {mn mp me B_deuteron : ℝ}
    (h_gap : qFree mn mp me < B_deuteron) :
    qBetaMinus mn mp me B_deuteron 0 < 0 := by
  unfold qBetaMinus
  rw [sub_zero]
  exact sub_neg.mpr h_gap

/-- **Even–Even Cooper-Pairing Stabilization:**
When breaking a neutron pair into an odd–odd daughter costs at least `2 * Δ` in binding
(`2 * Δ ≤ B_parent - B_daughter`) and `Q_free < 2 * Δ`, single `β⁻` decay is forbidden. -/
theorem even_even_pairing_stabilization
    {mn mp me B_parent B_daughter Δ : ℝ}
    (h_pair_cost : 2 * Δ ≤ B_parent - B_daughter)
    (h_gap : qFree mn mp me < 2 * Δ) :
    qBetaMinus mn mp me B_parent B_daughter < 0 := by
  unfold qBetaMinus
  exact sub_neg.mpr (lt_of_lt_of_le h_gap h_pair_cost)

/-- **Neutron-Drip Instability Reversal:**
Once neutron excess drives `B_parent - B_daughter < Q_free`, `Q_{β⁻} > 0` reopens. -/
theorem neutron_excess_reopens_beta_decay
    {mn mp me B_parent B_daughter : ℝ}
    (h_excess : B_parent - B_daughter < qFree mn mp me) :
    0 < qBetaMinus mn mp me B_parent B_daughter := by
  unfold qBetaMinus
  exact sub_pos.mpr h_excess

end EnergeticStabilization

-- ============================================================================
-- Section 2: Pauli Blocking Projector & Cartan Commutant / Horizontal Split
-- ============================================================================

section PauliBlockingAndCartanSplit

variable {A : Type*} [Ring A]

/-- **Pauli Boundary Idempotence:**
For an occupied proton density projector `R_p` (`R_p² = R_p`), the occupied and
unoccupied subspaces are orthogonal: `R_p (1 - R_p) = 0` and `(1 - R_p) R_p = 0`. -/
theorem pauli_boundary_orthogonal {R_p : A} (hRp : R_p * R_p = R_p) :
    R_p * (1 - R_p) = 0 ∧ (1 - R_p) * R_p = 0 := by
  constructor
  · calc R_p * (1 - R_p) = R_p - R_p * R_p := by noncomm_ring
      _ = 0 := by rw [hRp, sub_self]
  · calc (1 - R_p) * R_p = R_p - R_p * R_p := by noncomm_ring
      _ = 0 := by rw [hRp, sub_self]

/-- **Pauli-Blocked Beta-Transition Annihilation:**
The allowed `β⁻` amplitude `(1 - R_p) * O_beta * R_n` vanishes identically whenever
the target proton orbital is already occupied (`R_p * O_beta = O_beta`). -/
theorem pauli_blocking_annihilates {R_p R_n O_beta : A}
    (hRp : R_p * R_p = R_p)
    (hocc : R_p * O_beta = O_beta) :
    (1 - R_p) * O_beta * R_n = 0 := by
  have h0 := (pauli_boundary_orthogonal hRp).2
  calc (1 - R_p) * O_beta * R_n
      = (1 - R_p) * (R_p * O_beta) * R_n := by rw [hocc]
    _ = ((1 - R_p) * R_p) * O_beta * R_n := by noncomm_ring
    _ = 0 := by rw [h0, zero_mul, zero_mul]

/-- **Commutant `k` vs. Horizontal Excitation `p` (`CartanInvolution`):**
An operator inside the Cartan stabilizer (`C.θ O = O`) has zero horizontal component
(`C.projP O = 0`), whereas a horizontal charge-changing excitation (`C.θ O = -O`)
has zero stabilizer component (`C.projK O = 0`). -/
theorem cartan_stabilizer_vs_horizontal [Algebra ℝ A]
    (C : InfoGeometry.Quantization.ParaKahlerSuperGrassmannianKilling.CartanInvolution A)
    (O : A) :
    (C.θ O = O → C.projP O = 0) ∧
    (C.θ O = -O → C.projK O = 0) := by
  constructor
  · intro hK
    unfold InfoGeometry.Quantization.ParaKahlerSuperGrassmannianKilling.CartanInvolution.projP
    rw [hK, sub_self, smul_zero]
  · intro hP
    unfold InfoGeometry.Quantization.ParaKahlerSuperGrassmannianKilling.CartanInvolution.projK
    rw [hP, add_neg_cancel, smul_zero]

end PauliBlockingAndCartanSplit

-- ============================================================================
-- Section 3: Majorana Antipodal Time-Reversal (`T² = -1`) & Non-Commutativity
-- ============================================================================

section MajoranaTimeReversal

/-- Spin-1/2 Majorana antipodal time-reversal operator `T_maj = [[0, -1], [1, 0]]`. -/
def majoranaT : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, -1;
     1, 0]

/-- Isospin / spin-z diagonal generator `diag(1, -1)`. -/
def spinDiagZ : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 0;
     0, -1]

/-- **Kramers / Majorana Time-Reversal Square (`T² = -1`):**
Squares to `-1` on the spin-1/2 doublet, pairing time-reversed partners `(k, T k)`
into `J = 0` Cooper pairs. -/
theorem majoranaT_sq_eq_neg_one : majoranaT * majoranaT = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [majoranaT, Matrix.mul_apply, Fin.sum_univ_two]

/-- **Non-Commutativity Witness (`T_maj * σ_z ≠ σ_z * T_maj`, Trap T16):**
Time reversal anticommutes with `σ_z` and therefore does not commute with it. -/
theorem majoranaT_noncommute_spinDiagZ :
    majoranaT * spinDiagZ ≠ spinDiagZ * majoranaT := by
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h
  simp [majoranaT, spinDiagZ, Matrix.mul_apply, Fin.sum_univ_two] at h01
  norm_num at h01

#print axioms beta_decay_blocked_iff
#print axioms pauli_blocking_annihilates
#print axioms cartan_stabilizer_vs_horizontal
#print axioms majoranaT_sq_eq_neg_one
#print axioms majoranaT_noncommute_spinDiagZ

end MajoranaTimeReversal

end

end InfoGeometry.Nuclear.NeutronStabilizationPauliCartanBridge
