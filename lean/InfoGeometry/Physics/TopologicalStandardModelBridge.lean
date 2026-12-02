import Mathlib.Tactic
import InfoGeometry.Algebra.FiniteSpinAlgebra
import InfoGeometryCore.Basic
import InfoGeometry.Physics.ElectronParafermionFlow
import InfoGeometry.Algebra.PeirceLadderOperators

/-!
# Tripotent index equivalence, triality action, and Z₃ defect holonomy bridge

This module establishes:

* the explicit bijection `tripotentStateIndex : TripotentState ≃ Fin 3` (`indexToTripotentState`
  left/right inverses) and `Fin 3`-equivariance of `TripotentState.trialityCycle`;
* order-three periodicity `trialityCycle^3 = id` and the integer tripotent cubic relation
  `(toInt s)³ = toInt s`;
* cubic root-of-unity closure `parafermionPhase^3 = 1`, trivial total triple defect
  holonomy across the three tripotent states, and linkage to Euler-balanced `(5,6,7)` lattices.
-/

namespace InfoGeometry.Physics

open InfoGeometryCore
open InfoGeometry.Algebra.PeirceLadder

/-- A finite index map from the three tripotent states to `Fin 3`. -/
def tripotentStateIndex : TripotentState → Fin 3
  | .neg  => 0 -- Red / down-curvature
  | .zero => 1 -- Green / flat-curvature
  | .pos  => 2 -- Blue / up-curvature

/-- Inverse map from `Fin 3` back to `TripotentState`. -/
def indexToTripotentState : Fin 3 → TripotentState
  | ⟨0, _⟩ => .neg
  | ⟨1, _⟩ => .zero
  | ⟨2, _⟩ => .pos

theorem indexToTripotentState_leftInverse (s : TripotentState) :
    indexToTripotentState (tripotentStateIndex s) = s := by
  cases s <;> rfl

theorem indexToTripotentState_rightInverse (i : Fin 3) :
    tripotentStateIndex (indexToTripotentState i) = i := by
  fin_cases i <;> rfl

/-- `tripotentStateIndex` is a bijection between `TripotentState` and `Fin 3`. -/
theorem tripotentStateIndex_bijective : Function.Bijective tripotentStateIndex :=
  ⟨fun s₁ s₂ h => by
    have := congrArg indexToTripotentState h
    rwa [indexToTripotentState_leftInverse, indexToTripotentState_leftInverse] at this,
   fun i => ⟨indexToTripotentState i, indexToTripotentState_rightInverse i⟩⟩

/-- The triality cycle increments the finite index modulo three. -/
theorem tripotent_state_index_cycle (s : TripotentState) :
    (tripotentStateIndex (TripotentState.trialityCycle s)).val =
    (tripotentStateIndex s + 1) % 3 := by
  cases s <;> rfl

/-- `Fin 3`-equivariance: triality cycle shifts `tripotentStateIndex` by `+1` in `Fin 3`. -/
theorem tripotentStateIndex_trialityCycle (s : TripotentState) :
    tripotentStateIndex (TripotentState.trialityCycle s) = tripotentStateIndex s + 1 := by
  cases s <;> rfl

/-- Applying the tripotent triality cycle three times returns every state to itself. -/
theorem tripotent_trialityCycle_cubed (s : TripotentState) :
    TripotentState.trialityCycle (TripotentState.trialityCycle (TripotentState.trialityCycle s)) = s := by
  cases s <;> rfl

/-- Every tripotent integer weight satisfies the cubic tripotent identity `x³ = x`. -/
theorem tripotent_toInt_cubic (s : TripotentState) :
    (TripotentState.toInt s) ^ 3 = TripotentState.toInt s := by
  cases s <;> decide

/-- The sum of all three tripotent integer weights vanishes. -/
theorem tripotent_toInt_sum_zero :
    TripotentState.toInt .neg + TripotentState.toInt .zero + TripotentState.toInt .pos = 0 := by
  decide

/-- The `ℤ₃` parafermion phase `exp(2πi/3)` is a cube root of unity. -/
theorem parafermionPhase_cubed_eq_one :
    parafermionPhase ^ 3 = 1 := by
  unfold parafermionPhase
  rw [← Complex.exp_nat_mul]
  have harg : (↑(3 : ℕ) : ℂ) * (Complex.I * (2 * Real.pi / 3)) = 2 * Real.pi * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_two_pi_mul_I]

/-- Opposite curvature states `.pos` and `.neg` carry reciprocal defect holonomies. -/
theorem defectHolonomy_pos_mul_neg :
    defectHolonomy TripotentState.pos * defectHolonomy TripotentState.neg = 1 := by
  unfold defectHolonomy
  dsimp [TripotentState.toInt]
  rw [zpow_one, zpow_neg_one]
  exact mul_inv_cancel₀ (Complex.exp_ne_zero _)

/-- Across one complete triad `(.neg, .zero, .pos)`, the total defect holonomy is `1`. -/
theorem defectHolonomy_triad_product_eq_one :
    defectHolonomy .neg * defectHolonomy .zero * defectHolonomy .pos = 1 := by
  rw [defectHolonomy_hexagon, mul_one, mul_comm, defectHolonomy_pos_mul_neg]

/-- Select a ladder-packet generator using the finite tripotent index. -/
def instantiateLadderFromTripotentState
    (packet : QuarkLadderPacket)
    (s : TripotentState) : CliffordAlgebra Cl11Fermions.q11 :=
  packet.alpha (tripotentStateIndex s)

/-- Exhaustive triad injectivity on `QuarkLadderPacket`: evaluating at all three tripotent
states recovers the full `Fin 3` triplet. -/
theorem instantiateLadder_triad_eq (packet : QuarkLadderPacket) (i : Fin 3) :
    instantiateLadderFromTripotentState packet (indexToTripotentState i) = packet.alpha i := by
  unfold instantiateLadderFromTripotentState
  rw [indexToTripotentState_rightInverse]

/-- Integer balance readout for the `+1` and `-1` tripotent values. -/
theorem balanced_tripotent_integer_sum_zero (F5 F7 : ℤ) (h_balance : F5 = F7) :
    (F5 * (TripotentState.toInt TripotentState.pos) +
     F7 * (TripotentState.toInt TripotentState.neg)) = 0 := by
  dsimp [TripotentState.toInt]
  omega

/-- Combined Euler-balanced topological neutrality and `+1` / `-1` integer defect cancellation. -/
theorem euler_balanced_tripotent_neutrality (V E F F5 F6 F7 : ℕ)
    (h_euler : V + F = E)
    (h_reg : 3 * V = 2 * E)
    (h_faces : F = F5 + F6 + F7)
    (h_edges : 2 * E = 5 * F5 + 6 * F6 + 7 * F7) :
    ((F5 : ℤ) * TripotentState.toInt .pos + (F7 : ℤ) * TripotentState.toInt .neg = 0) ∧
      macroscopicHolonomy (F5 : ℤ) (F7 : ℤ) = 1 := by
  have h_bal : F5 = F7 :=
    klein_bottle_defects_balance V E F F5 F6 F7 h_euler h_reg h_faces h_edges
  exact ⟨balanced_tripotent_integer_sum_zero F5 F7 (congrArg Nat.cast h_bal),
    global_electron_flow_neutrality V E F F5 F6 F7 h_euler h_reg h_faces h_edges⟩

end InfoGeometry.Physics
