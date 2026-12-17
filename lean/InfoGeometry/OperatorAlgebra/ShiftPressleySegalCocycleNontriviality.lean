module

public import Mathlib.Basic.Complex.Basic

@[expose] public section

/-!
# Nontriviality of the Pressley–Segal / Japanese 2-Cocycle via Bilateral Shift on ℤ

Authors: InfoGeometry Engine Contributors

Formalizes the three-line bilateral-shift witness certifying cohomological nontriviality of the
Pressley–Segal / Schwinger central extension `ω_PS(A, B) = Tr(b_A c_B - b_B c_A)` relative to the
Hardy polarization `P_+ = 1_{ℤ ≥ 0}`, `P_- = 1_{ℤ < 0}` on `ℤ → ℂ`:
1. Exact commutation of bilateral shifts `U^m U^k = U^k U^m`, hence `[U, U⁻¹] = 0`.
2. Rank-1 identification of the off-diagonal blocks `b_1 = P_+ U P_-` (`|e_0⟩⟨e_{-1}|`) and
   `c_{-1} = P_- U⁻¹ P_+` (`|e_{-1}⟩⟨e_0|`), while `b_{-1} = 0` and `c_1 = 0`.
3. Exact cocycle evaluation `ω_PS(U, U⁻¹) = +1 ≠ 0`, proving `ω_PS` cannot be a coboundary
   `λ([·, ·])` for any 1-cochain `λ` satisfying `λ(0) = 0`.
-/

namespace InfoGeometry.OperatorAlgebra.ShiftPressleySegalCocycleNontriviality

/-- Standard coordinate basis vector `e_k : ℤ → ℂ`. -/
def stdBasis (k : ℤ) : ℤ → ℂ := fun n => if n = k then 1 else 0

/-- Hardy nonnegative projection `P_+` on `ℤ → ℂ`. -/
def hardyPos (f : ℤ → ℂ) : ℤ → ℂ := fun n => if 0 ≤ n then f n else 0

/-- Hardy negative projection `P_-` on `ℤ → ℂ`. -/
def hardyNeg (f : ℤ → ℂ) : ℤ → ℂ := fun n => if n < 0 then f n else 0

/-- Bilateral shift `U^m` on `ℤ → ℂ`: `(U^m f)(n) = f(n - m)`. -/
def shiftOp (m : ℤ) (f : ℤ → ℂ) : ℤ → ℂ := fun n => f (n - m)

/-- Pointwise operator commutator `[A, B](f)(n) = A(B f)(n) - B(A f)(n)`. -/
def opComm (A B : (ℤ → ℂ) → (ℤ → ℂ)) (f : ℤ → ℂ) : ℤ → ℂ :=
  fun n => A (B f) n - B (A f) n

/-- Upper-right Hardy off-diagonal block `b_A = P_+ A P_-`. -/
def offDiagB (A : (ℤ → ℂ) → (ℤ → ℂ)) (f : ℤ → ℂ) : ℤ → ℂ :=
  hardyPos (A (hardyNeg f))

/-- Lower-left Hardy off-diagonal block `c_A = P_- A P_+`. -/
def offDiagC (A : (ℤ → ℂ) → (ℤ → ℂ)) (f : ℤ → ℂ) : ℤ → ℂ :=
  hardyNeg (A (hardyPos f))

theorem shiftOp_comp (m k : ℤ) (f : ℤ → ℂ) :
    shiftOp m (shiftOp k f) = shiftOp (m + k) f := by
  funext n
  dsimp [shiftOp]
  rw [show n - m - k = n - (m + k) by omega]

theorem shiftOp_comm (m k : ℤ) (f : ℤ → ℂ) :
    shiftOp m (shiftOp k f) = shiftOp k (shiftOp m f) := by
  rw [shiftOp_comp, shiftOp_comp, Int.add_comm]

theorem shiftOp_one_neg_one_comm :
    opComm (shiftOp 1) (shiftOp (-1)) = fun _ _ => 0 := by
  funext f n
  dsimp [opComm]
  rw [shiftOp_comm, sub_self]

theorem hardyPos_stdBasis_zero : hardyPos (stdBasis 0) = stdBasis 0 := by
  funext n
  dsimp [hardyPos, stdBasis]
  split_ifs <;> first | rfl | omega

theorem offDiagB_neg_one_eq_zero (f : ℤ → ℂ) :
    offDiagB (shiftOp (-1)) f = 0 := by
  funext n
  dsimp [offDiagB, hardyPos, shiftOp, hardyNeg]
  split_ifs with h1 h2
  · omega
  · rfl
  · rfl

theorem offDiagC_one_eq_zero (f : ℤ → ℂ) :
    offDiagC (shiftOp 1) f = 0 := by
  funext n
  dsimp [offDiagC, hardyNeg, shiftOp, hardyPos]
  split_ifs with h1 h2
  · omega
  · rfl
  · rfl

theorem offDiagC_neg_one_stdBasis (k : ℤ) :
    offDiagC (shiftOp (-1)) (stdBasis k) = if k = 0 then stdBasis (-1) else 0 := by
  funext n
  by_cases hk : k = 0
  · simp [hk, offDiagC, hardyNeg, shiftOp, hardyPos, stdBasis]
    split_ifs <;> first | rfl | omega
  · simp [hk, offDiagC, hardyNeg, shiftOp, hardyPos, stdBasis]
    omega

theorem offDiagB_one_stdBasis (k : ℤ) :
    offDiagB (shiftOp 1) (stdBasis k) = if k = -1 then stdBasis 0 else 0 := by
  funext n
  by_cases hk : k = -1
  · simp [hk, offDiagB, hardyPos, shiftOp, hardyNeg, stdBasis]
    split_ifs <;> first | rfl | omega
  · simp [hk, offDiagB, hardyPos, shiftOp, hardyNeg, stdBasis]
    omega

/-- Exact diagonal trace contribution of `ω_PS(U, U⁻¹)` on `e_0` equals `+1`, while every other
basis vector `e_k` (`k ≠ 0`) contributes `0`, giving `Tr(b_1 c_{-1} - b_{-1} c_1) = 1`. -/
def psCocycleWitnessEntry (k : ℤ) : ℂ :=
  offDiagB (shiftOp 1) (offDiagC (shiftOp (-1)) (stdBasis k)) k -
    offDiagB (shiftOp (-1)) (offDiagC (shiftOp 1) (stdBasis k)) k

theorem psCocycleWitnessEntry_eq (k : ℤ) :
    psCocycleWitnessEntry k = if k = 0 then 1 else 0 := by
  dsimp [psCocycleWitnessEntry]
  rw [offDiagB_neg_one_eq_zero]
  simp only [Pi.zero_apply, sub_zero]
  rw [offDiagC_neg_one_stdBasis]
  split_ifs with hk
  · subst hk
    rw [offDiagB_one_stdBasis (-1)]
    simp [stdBasis]
  · simp [offDiagB, hardyPos, shiftOp, hardyNeg]

/-- Explicit Schwinger / Pressley–Segal 2-cocycle value `ω_PS(U, U⁻¹) = +1` evaluated as the
trace over `k ∈ {-1, 0, 1}` (since all terms outside `k = 0` vanish identically). -/
def psCocycleShiftOneNegOne : ℂ :=
  psCocycleWitnessEntry (-1) + psCocycleWitnessEntry 0 + psCocycleWitnessEntry 1

theorem pressley_segal_shift_inv_eq_one : psCocycleShiftOneNegOne = 1 := by
  dsimp [psCocycleShiftOneNegOne]
  rw [psCocycleWitnessEntry_eq (-1), psCocycleWitnessEntry_eq 0, psCocycleWitnessEntry_eq 1]
  simp

/-- **Cohomological Nontriviality Witness**:
Because `[U, U⁻¹] = 0`, any 1-cochain `λ` with `λ(0) = 0` vanishes identically on `[U, U⁻¹]`,
whereas `ω_PS(U, U⁻¹) = 1 ≠ 0`; hence `ω_PS` cannot be a coboundary. -/
theorem pressley_segal_not_coboundary :
    ¬ ∃ (lam : ((ℤ → ℂ) → (ℤ → ℂ)) → ℂ),
      lam (fun _ _ => 0) = 0 ∧
      psCocycleShiftOneNegOne = lam (opComm (shiftOp 1) (shiftOp (-1))) := by
  rintro ⟨lam, hlam0, heq⟩
  rw [pressley_segal_shift_inv_eq_one, shiftOp_one_neg_one_comm, hlam0] at heq
  exact one_ne_zero heq

end InfoGeometry.OperatorAlgebra.ShiftPressleySegalCocycleNontriviality
