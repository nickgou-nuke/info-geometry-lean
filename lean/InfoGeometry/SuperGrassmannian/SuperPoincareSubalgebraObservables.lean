/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Basic.Real.Basic
import InfoGeometry.Physics.PoincarePauliLubanskiAlgebraBridge
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Super-Poincaré generator inventory and nuclear readouts

This module provides explicit `so(1,3)` matrix generators, Pauli–Lubanski coordinate
identities, finite-matrix trace lemmas, and an inventory/readout API for the 14
labels of four-dimensional `N = 1` super-Poincaré generators.

The repository's 5-grading and its action on a Fierz base projector are owned
by `FiveGradedSplit55TripotentAndSuperPoincare` and
`FierzSuperPoincareQuillenBundle`. Those results concern a tripotent-frame
associative algebra and a specified base-projector stabilizer. They do not by
themselves construct the full 4D `N = 1` Lie-superalgebra representation on a
super-Grassmannian. The generator inventory below is not such a representation.

The readout API returns `none` when no operator for a generator is supplied.
The current nuclear RHB solver exposes cranked angular-momentum components; it
does not expose momentum, boost, or supercharge operators. Its energy field is
kept as a solver output and is not identified here with `P₀`.
-/

set_option autoImplicit false

namespace InfoGeometry.SuperGrassmannian.SuperPoincareSubalgebraObservables

open Matrix

-- ============================================================================
-- Section 1: Explicit Minkowski so(1,3) Generators
-- ============================================================================

section LorentzSO13

/-- Minkowski metric `η = diag(1, -1, -1, -1)`. -/
def minkowskiEtaMat : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0;
     0, -1, 0, 0;
     0, 0, -1, 0;
     0, 0, 0, -1]

/-- Spatial rotation generator `J₃` in the `(1,2)` plane. -/
def lorRot12 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 0, 0;
     0, 0, -1, 0;
     0, 1, 0, 0;
     0, 0, 0, 0]

/-- Spatial rotation generator `J₁` in the `(2,3)` plane. -/
def lorRot23 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 0, 0;
     0, 0, 0, 0;
     0, 0, 0, -1;
     0, 0, 1, 0]

/-- Spatial rotation generator `J₂ = M₃₁` in the `(3,1)` plane. -/
def lorRot31 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 0, 0;
     0, 0, 0, 1;
     0, 0, 0, 0;
     0, -1, 0, 0]

/-- Lorentz boost generator `K₁` in the `(0,1)` plane. -/
def lorBoost01 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 1, 0, 0;
     1, 0, 0, 0;
     0, 0, 0, 0;
     0, 0, 0, 0]

/-- Lorentz boost generator `K₂` in the `(0,2)` plane. -/
def lorBoost02 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 1, 0;
     0, 0, 0, 0;
     1, 0, 0, 0;
     0, 0, 0, 0]

/-- Lorentz boost generator `K₃` in the `(0,3)` plane. -/
def lorBoost03 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 0, 1;
     0, 0, 0, 0;
     0, 0, 0, 0;
     1, 0, 0, 0]

def IsInSO13 (X : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  X.transpose * minkowskiEtaMat + minkowskiEtaMat * X = 0

theorem lorRot12_mem_so13 : IsInSO13 lorRot12 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lorRot12, minkowskiEtaMat, Matrix.mul_apply, Fin.sum_univ_four]

theorem lorRot23_mem_so13 : IsInSO13 lorRot23 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lorRot23, minkowskiEtaMat, Matrix.mul_apply, Fin.sum_univ_four]

theorem lorBoost01_mem_so13 : IsInSO13 lorBoost01 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lorBoost01, minkowskiEtaMat, Matrix.mul_apply, Fin.sum_univ_four]

theorem lorRot31_mem_so13 : IsInSO13 lorRot31 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lorRot31, minkowskiEtaMat, Matrix.mul_apply, Fin.sum_univ_four]

theorem lorBoost02_mem_so13 : IsInSO13 lorBoost02 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lorBoost02, minkowskiEtaMat, Matrix.mul_apply, Fin.sum_univ_four]

theorem lorBoost03_mem_so13 : IsInSO13 lorBoost03 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lorBoost03, minkowskiEtaMat, Matrix.mul_apply, Fin.sum_univ_four]

/-- Six standard infinitesimal generators, listed as
`(J₁, J₂, J₃, K₁, K₂, K₃)`. -/
def lorentzBasis : Fin 6 → Matrix (Fin 4) (Fin 4) ℝ
  | 0 => lorRot23
  | 1 => lorRot31
  | 2 => lorRot12
  | 3 => lorBoost01
  | 4 => lorBoost02
  | 5 => lorBoost03

theorem lorentzBasis_mem_so13 (i : Fin 6) : IsInSO13 (lorentzBasis i) := by
  fin_cases i <;>
    simp [lorentzBasis, lorRot23_mem_so13, lorRot31_mem_so13,
      lorRot12_mem_so13, lorBoost01_mem_so13, lorBoost02_mem_so13,
      lorBoost03_mem_so13]

/-- The commutator of infinitesimal Minkowski isometries is an infinitesimal
Minkowski isometry. -/
theorem so13_commutator_closed {X Y : Matrix (Fin 4) (Fin 4) ℝ}
    (hX : IsInSO13 X) (hY : IsInSO13 Y) :
    IsInSO13 (X * Y - Y * X) := by
  unfold IsInSO13 at *
  have hXη : X.transpose * minkowskiEtaMat = -(minkowskiEtaMat * X) :=
    eq_neg_of_add_eq_zero_left hX
  have hYη : Y.transpose * minkowskiEtaMat = -(minkowskiEtaMat * Y) :=
    eq_neg_of_add_eq_zero_left hY
  rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
    sub_mul, mul_sub]
  calc Y.transpose * X.transpose * minkowskiEtaMat -
        X.transpose * Y.transpose * minkowskiEtaMat +
        (minkowskiEtaMat * (X * Y) - minkowskiEtaMat * (Y * X))
      = Y.transpose * (X.transpose * minkowskiEtaMat) -
        X.transpose * (Y.transpose * minkowskiEtaMat) +
        minkowskiEtaMat * X * Y - minkowskiEtaMat * Y * X := by noncomm_ring
    _ = Y.transpose * (-(minkowskiEtaMat * X)) -
        X.transpose * (-(minkowskiEtaMat * Y)) +
        minkowskiEtaMat * X * Y - minkowskiEtaMat * Y * X := by rw [hXη, hYη]
    _ = -(Y.transpose * minkowskiEtaMat) * X +
        (X.transpose * minkowskiEtaMat) * Y +
        minkowskiEtaMat * X * Y - minkowskiEtaMat * Y * X := by noncomm_ring
    _ = -(-(minkowskiEtaMat * Y)) * X +
        (-(minkowskiEtaMat * X)) * Y +
        minkowskiEtaMat * X * Y - minkowskiEtaMat * Y * X := by rw [hYη, hXη]
    _ = 0 := by noncomm_ring

/-- The rotation basis follows the right-handed cross-product convention. -/
theorem lorentz_rotation_brackets :
    (lorRot23 * lorRot31 - lorRot31 * lorRot23 = lorRot12) ∧
    (lorRot31 * lorRot12 - lorRot12 * lorRot31 = lorRot23) ∧
    (lorRot12 * lorRot23 - lorRot23 * lorRot12 = lorRot31) := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [lorRot12, lorRot23, lorRot31, Matrix.mul_apply, Fin.sum_univ_four]

/-- **Concrete Non-Commutativity Witness for `so(1,3)`:** `J₃ * J₁ ≠ J₁ * J₃`. -/
theorem lorRot12_lorRot23_noncomm :
    lorRot12 * lorRot23 ≠ lorRot23 * lorRot12 := by
  intro h
  have h13 := congrFun (congrFun h 1) 3
  simp [lorRot12, lorRot23, Matrix.mul_apply, Fin.sum_univ_four] at h13

end LorentzSO13

-- ============================================================================
-- Section 3: Pauli–Lubanski Vector W_μ & Rest-Frame Spin Casimir
-- ============================================================================

section PauliLubanski

def etaSign : Fin 4 → ℝ
  | 0 => 1
  | 1 => -1
  | 2 => -1
  | 3 => -1

def minkowskiSq (v : Fin 4 → ℝ) : ℝ :=
  ∑ μ : Fin 4, etaSign μ * (v μ) ^ 2

/-- Extract the covariant bivector components from a mixed-index Lorentz
generator matrix `Xᵘ_ν` by lowering its first index with `η = diag(1,-1,-1,-1)`.
Thus the rotation entries acquire a minus sign while the `0i` boost entries do
not. -/
def lorentzBivectorOfMatrix (M : Fin 4 → Fin 4 → ℝ) :
    InfoGeometry.Physics.PoincarePauliLubanskiAlgebraBridge.LorentzBivector where
  J1 := etaSign 2 * M 2 3
  J2 := etaSign 3 * M 3 1
  J3 := etaSign 1 * M 1 2
  K1 := M 0 1
  K2 := M 0 2
  K3 := M 0 3

/-- Pauli–Lubanski 4-vector in the repository's `(+---)` convention. This
delegates to the canonical type-safe Poincaré owner. -/
def pauliLubanski (M : Fin 4 → Fin 4 → ℝ) (P : Fin 4 → ℝ) : Fin 4 → ℝ :=
  InfoGeometry.Physics.PoincarePauliLubanskiAlgebraBridge.pauliLubanski P
    (lorentzBivectorOfMatrix M)

/-- **Orthogonality to Momentum:** `P_μ W^μ = 0` follows from the canonical
Poincaré Pauli–Lubanski owner for every four-momentum and bivector. -/
theorem pauliLubanski_orth_momentum (M : Fin 4 → Fin 4 → ℝ) (P : Fin 4 → ℝ) :
    InfoGeometry.Physics.PoincarePauliLubanskiAlgebraBridge.pairDot
      (InfoGeometry.Physics.PoincarePauliLubanskiAlgebraBridge.minkowskiLower P)
      (pauliLubanski M P) = 0 := by
  exact InfoGeometry.Physics.PoincarePauliLubanskiAlgebraBridge.pauliLubanski_orthogonal
    P (lorentzBivectorOfMatrix M)

/-- **Rest-Frame Spin Casimir:**
    In the rest frame `P = ![M0, 0, 0, 0]`, `W⁰ = 0` and
    `W² = -M0² * (J₁² + J₂² + J₃²)`. For this mixed-index matrix `Mᵘ_ν`,
    lowering the first index gives `J₁ = -M²₃`, `J₂ = -M³₁`, and
    `J₃ = -M¹₂`; the signs disappear in the displayed squares. -/
theorem restFrame_pauliLubanski_sq (M : Fin 4 → Fin 4 → ℝ) (M0 : ℝ) :
    let P : Fin 4 → ℝ := ![M0, 0, 0, 0]
    pauliLubanski M P 0 = 0 ∧
    minkowskiSq (pauliLubanski M P) =
      -(M0 ^ 2 * (M 2 3 ^ 2 + M 3 1 ^ 2 + M 1 2 ^ 2)) := by
  intro P
  constructor
  · simp [P, pauliLubanski, lorentzBivectorOfMatrix,
      InfoGeometry.Physics.PoincarePauliLubanskiAlgebraBridge.pauliLubanski]
  · simp [minkowskiSq, Fin.sum_univ_four, etaSign, pauliLubanski,
      lorentzBivectorOfMatrix,
      InfoGeometry.Physics.PoincarePauliLubanskiAlgebraBridge.pauliLubanski, P]
    ring

end PauliLubanski

-- ============================================================================
-- Section 4: SUSY Energy Positivity & Nuclear Observable Extraction Tr(R * O)
-- ============================================================================

section NuclearObservables

/-- Complex trace readout `Tr(ρ O)` for supplied finite-dimensional operators.
This definition alone imposes no positivity, normalization, or representation
relations on `ρ` and `O`. -/
def obsExpectation {n : ℕ} (ρ O : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  Matrix.trace (ρ * O)

/-- Real matrix trace used by the conditional sum-of-squares positivity lemma. -/
def realObsExpectation {n : ℕ} (ρ O : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Matrix.trace (ρ * O)

/-- **Basis / Gauge Invariance:** `Tr((U R U⁻¹)(U O U⁻¹)) = Tr(R O)`. -/
theorem obsExpectation_conj_invariant {n : ℕ}
    (U Uinv R O : Matrix (Fin n) (Fin n) ℂ)
    (hL : Uinv * U = 1) :
    obsExpectation (U * R * Uinv) (U * O * Uinv) = obsExpectation R O := by
  unfold obsExpectation
  have h1 : (U * R * Uinv) * (U * O * Uinv) = U * (R * O) * Uinv := by
    calc (U * R * Uinv) * (U * O * Uinv)
        = U * R * (Uinv * U) * O * Uinv := by noncomm_ring
      _ = U * R * 1 * O * Uinv := by rw [hL]
      _ = U * (R * O) * Uinv := by noncomm_ring
  rw [h1, Matrix.trace_mul_comm (U * (R * O)) Uinv]
  have h2 : Uinv * (U * (R * O)) = R * O := by
    calc Uinv * (U * (R * O)) = (Uinv * U) * (R * O) := by noncomm_ring
      _ = 1 * (R * O) := by rw [hL]
      _ = R * O := one_mul _
  rw [h2]

/-- **Symmetry Conservation under Conservative Lie Flow `Ṙ = [R, H]`:**
    If `[H, O] = 0`, then `Tr([R, H] * O) = 0`. -/
theorem obsExpectation_flow_conserved {n : ℕ}
    (R H O : Matrix (Fin n) (Fin n) ℂ)
    (hcomm : H * O = O * H) :
    obsExpectation (R * H - H * R) O = 0 := by
  unfold obsExpectation
  rw [Matrix.sub_mul, Matrix.trace_sub]
  have hcyc : Matrix.trace (R * H * O) = Matrix.trace (H * R * O) := by
    calc Matrix.trace (R * H * O)
        = Matrix.trace (R * (H * O)) := by rw [Matrix.mul_assoc]
      _ = Matrix.trace (R * (O * H)) := by rw [hcomm]
      _ = Matrix.trace ((R * O) * H) := by rw [← Matrix.mul_assoc]
      _ = Matrix.trace (H * (R * O)) := Matrix.trace_mul_comm (R * O) H
      _ = Matrix.trace (H * R * O) := by rw [← Matrix.mul_assoc]
  rw [hcyc, sub_self]

/-- **SUSY Energy Positivity in a Cholesky-Factored Nuclear State `R = Uᵀ U`:**
    If `4 • P0 = ∑ a, (Q a)ᵀ * (Q a)`, then `0 ≤ Tr(R * P0)`. -/
theorem susy_energy_positivity {n k : ℕ}
    (U : Matrix (Fin n) (Fin n) ℝ)
    (Q : Fin k → Matrix (Fin n) (Fin n) ℝ)
    (P0 : Matrix (Fin n) (Fin n) ℝ)
    (hsusy : (4 : ℝ) • P0 = ∑ a : Fin k, (Q a).transpose * Q a) :
    0 ≤ realObsExpectation (U.transpose * U) P0 := by
  unfold realObsExpectation
  have h4 : (4 : ℝ) * Matrix.trace (U.transpose * U * P0) =
      ∑ a : Fin k, ∑ i : Fin n, ∑ j : Fin n, (Q a * U.transpose) i j ^ 2 := by
    calc (4 : ℝ) * Matrix.trace (U.transpose * U * P0)
        = Matrix.trace ((4 : ℝ) • (U.transpose * U * P0)) := by
            rw [Matrix.trace_smul, smul_eq_mul]
      _ = Matrix.trace (U.transpose * U * ((4 : ℝ) • P0)) := by
            rw [Matrix.mul_smul]
      _ = Matrix.trace (U.transpose * U * ∑ a : Fin k, (Q a).transpose * Q a) := by
            rw [hsusy]
      _ = ∑ a : Fin k, Matrix.trace (U.transpose * U * ((Q a).transpose * Q a)) := by
            rw [Matrix.mul_sum, Matrix.trace_sum]
      _ = ∑ a : Fin k, Matrix.trace ((Q a * U.transpose).transpose * (Q a * U.transpose)) := by
            refine Finset.sum_congr rfl (fun a _ => ?_)
            have hstep : U.transpose * U * ((Q a).transpose * Q a) =
                U.transpose * ((Q a * U.transpose).transpose * Q a) := by
              rw [Matrix.transpose_mul, Matrix.transpose_transpose]
              noncomm_ring
            rw [hstep, Matrix.trace_mul_comm U.transpose ((Q a * U.transpose).transpose * Q a)]
            rw [← Matrix.mul_assoc]
      _ = ∑ a : Fin k, ∑ i : Fin n, ∑ j : Fin n, (Q a * U.transpose) i j ^ 2 := by
            refine Finset.sum_congr rfl (fun a _ => ?_)
            simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
            exact Finset.sum_comm
  have hnonneg : 0 ≤ (4 : ℝ) * Matrix.trace (U.transpose * U * P0) := by
    rw [h4]
    exact Finset.sum_nonneg (fun _ _ =>
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
  exact nonneg_of_mul_nonneg_right hnonneg (by norm_num)

end NuclearObservables

-- ============================================================================
-- Section 5: Complete generator inventory and non-vacuous readout semantics
-- ============================================================================

section GeneratorReadouts

/-- Labels for the 4D, `N = 1` super-Poincare generator list: four
translations, six independent Lorentz generators, and two Weyl supercharges
with their conjugates. This is an inventory, not a representation. -/
inductive SuperPoincareGenerator where
  | P0 | P1 | P2 | P3
  | M01 | M02 | M03 | M12 | M13 | M23
  | Q1 | Q2 | Qbar1 | Qbar2
  deriving DecidableEq

instance : Fintype SuperPoincareGenerator where
  elems := ⟨(([
    .P0, .P1, .P2, .P3,
    .M01, .M02, .M03, .M12, .M13, .M23,
    .Q1, .Q2, .Qbar1, .Qbar2
  ] : List SuperPoincareGenerator) : Multiset SuperPoincareGenerator), by decide⟩
  complete x := by cases x <;> decide

/-- The odd labels are the two Weyl components and their conjugates. -/
def generatorIsOdd : SuperPoincareGenerator → Bool
  | .Q1 | .Q2 | .Qbar1 | .Qbar2 => true
  | _ => false

theorem superPoincare_generator_inventory_counts :
    Fintype.card SuperPoincareGenerator = 14 ∧
    (Finset.univ.filter fun g => generatorIsOdd g = true).card = 4 := by
  decide

/-- A generator expectation is present only when its operator is supplied. -/
def operatorReadout {n : ℕ}
    (ρ : Matrix (Fin n) (Fin n) ℂ)
    (operators : SuperPoincareGenerator → Option (Matrix (Fin n) (Fin n) ℂ))
    (g : SuperPoincareGenerator) : Option ℂ :=
  (operators g).map fun O => Matrix.trace (ρ * O)

theorem operatorReadout_missing {n : ℕ}
    (ρ : Matrix (Fin n) (Fin n) ℂ)
    (operators : SuperPoincareGenerator → Option (Matrix (Fin n) (Fin n) ℂ))
    (g : SuperPoincareGenerator) (h : operators g = none) :
    operatorReadout ρ operators g = none := by
  simp [operatorReadout, h]

theorem operatorReadout_of_operator {n : ℕ}
    (ρ O : Matrix (Fin n) (Fin n) ℂ)
    (operators : SuperPoincareGenerator → Option (Matrix (Fin n) (Fin n) ℂ))
    (g : SuperPoincareGenerator) (h : operators g = some O) :
    operatorReadout ρ operators g = some (Matrix.trace (ρ * O)) := by
  simp [operatorReadout, h]

theorem superPoincareGenerator_card : Fintype.card SuperPoincareGenerator = 14 := by
  decide

/-- Values exposed by the current 3D RHB interface. `modelEnergy` is kept
separate because the solver does not provide a Poincare `P₀` operator.
`crankedJ` carries only the three spatial angular-momentum components. -/
structure CurrentRHBReadoutData where
  modelEnergy : ℝ
  crankedJ : Option (Fin 3 → ℝ)

/-- The `E_tot` field remains a model output, not an inferred `P₀` expectation. -/
def currentRHBModelEnergy (D : CurrentRHBReadoutData) : ℝ := D.modelEnergy

/-- Read out only the rotational generators present in the current RHB API.
The orientation is `J₁ = M₂₃`, `J₂ = M₃₁`, `J₃ = M₁₂`. -/
def currentRHBGeneratorReadout (D : CurrentRHBReadoutData) :
    SuperPoincareGenerator → Option ℝ
  | .M23 => D.crankedJ.map fun J => J 0
  | .M13 => D.crankedJ.map fun J => -(J 1)
  | .M12 => D.crankedJ.map fun J => J 2
  | _ => none

theorem currentRHB_translations_unavailable (D : CurrentRHBReadoutData) :
    currentRHBGeneratorReadout D .P0 = none ∧
    currentRHBGeneratorReadout D .P1 = none ∧
    currentRHBGeneratorReadout D .P2 = none ∧
    currentRHBGeneratorReadout D .P3 = none := by
  simp [currentRHBGeneratorReadout]

theorem currentRHB_boosts_unavailable (D : CurrentRHBReadoutData) :
    currentRHBGeneratorReadout D .M01 = none ∧
    currentRHBGeneratorReadout D .M02 = none ∧
    currentRHBGeneratorReadout D .M03 = none := by
  simp [currentRHBGeneratorReadout]

theorem currentRHB_supercharges_unavailable (D : CurrentRHBReadoutData) :
    currentRHBGeneratorReadout D .Q1 = none ∧
    currentRHBGeneratorReadout D .Q2 = none ∧
    currentRHBGeneratorReadout D .Qbar1 = none ∧
    currentRHBGeneratorReadout D .Qbar2 = none := by
  simp [currentRHBGeneratorReadout]

theorem currentRHB_modelEnergy_not_P0 (D : CurrentRHBReadoutData) :
    currentRHBModelEnergy D = D.modelEnergy ∧
    currentRHBGeneratorReadout D .P0 = none := by
  exact ⟨rfl, rfl⟩

theorem currentRHB_cranked_rotations (D : CurrentRHBReadoutData)
    (J : Fin 3 → ℝ) (hJ : D.crankedJ = some J) :
    currentRHBGeneratorReadout D .M23 = some (J 0) ∧
    currentRHBGeneratorReadout D .M13 = some (-(J 1)) ∧
    currentRHBGeneratorReadout D .M12 = some (J 2) := by
  simp [currentRHBGeneratorReadout, hJ]

end GeneratorReadouts

end InfoGeometry.SuperGrassmannian.SuperPoincareSubalgebraObservables
