/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Algebra.CyclotomicOperatorProjectors
import InfoGeometry.Algebra.CyclotomicTripotentPeirceLiftingCapstone
import InfoGeometry.Algebra.BostConnesGalois
import InfoGeometry.PureMath.FourthAndFifthRootDrazin
import InfoGeometry.Physics.DRotorLeeYangAndBridges
import InfoGeometry.Physics.PrimeLeeYangLogCFTEdgeBridge

/-!
# Cyclotomic–Drazin–Bost–Connes–Lee–Yang Synthesis

Connects the verified algebraic, arithmetic, and statistical-mechanics layers:
1. `CyclotomicOperatorProjectors` ($n$-potent zero/nonzero-mode projectors),
2. `CyclotomicTripotentPeirceLiftingCapstone` (tripotent Peirce split $P_+ + P_0 + P_- = 1$,
   $\Phi_{12}(rT)$ Mexican-hat potential, and Bregman relative entropy),
3. `FourthAndFifthRootDrazin` (5th-power / Drazin 4th-root unification $T^{k+4} = T^k$),
4. `BostConnesGalois` (cyclotomic phases $e^{2\pi i r}$ and Galois/semigroup equivariance),
5. `DRotorLeeYangAndBridges` & `PrimeLeeYangLogCFTEdgeBridge` (Lee--Yang unit-circle
   roots, Cayley critical line, and rank-2 LogCFT Jordan nilpotent).
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Canonical.CyclotomicDrazinBostConnesLeeYangSynthesis

open InfoGeometry.Algebra.CyclotomicOperatorProjectors
open InfoGeometry.Algebra.CyclotomicTripotent
open InfoGeometry.Algebra.BostConnesGalois
open InfoGeometry.PureMath.FourthAndFifthRootDrazin
open InfoGeometry.Physics.PrimeLeeYangLogCFTEdgeBridge

section TripotentDrazinMatch

variable {A : Type*} [Ring A] [Algebra ℝ A]

omit [Algebra ℝ A] in
/-- A tripotent element $T^3 = T$ is an $n$-potent element for $n = 3$. -/
theorem tripotent_isNPotent_three (T : A) (hT : T ^ 3 = T) :
    IsNPotent T 3 :=
  hT

/-- The 3-potent nonzero-mode projector `T ^ 2` equals the active Peirce sum
`P_plus T + P_minus T`. -/
theorem tripotent_npotentNonzero_eq_peirce_active (T : A) :
    npotentNonzeroProjector T 3 = P_plus T + P_minus T := by
  simpa [npotentNonzeroProjector] using (peirce_spectral_T_sq T).symm

omit [Algebra ℝ A] in
/-- The 3-potent zero-mode projector `1 - T ^ 2` equals `P_zero T`. -/
theorem tripotent_npotentZero_eq_peirce_zero (T : A) :
    npotentZeroProjector T 3 = P_zero T := rfl

omit [Algebra ℝ A] in
/-- Every tripotent $T^3 = T$ is 5th-power idempotent ($T^5 = T$) and hence
satisfies the index-1 Drazin 4th-root law $T^{1+4} = T^1$. -/
theorem tripotent_isDrazinFourthRoot_one (T : A) (hT : T ^ 3 = T) :
    IsFifthPowerIdempotent T ∧ IsDrazinFourthRoot T 1 := by
  have h5 : T ^ 5 = T := by
    calc
      T ^ 5 = T ^ 3 * T ^ 2 := by rw [← pow_add]
      _ = T * T ^ 2 := by rw [hT]
      _ = T ^ 3 := by rw [← pow_succ']
      _ = T := hT
  exact ⟨h5, by simpa [IsDrazinFourthRoot] using h5⟩

/-- For a tripotent $T^3 = T$, the Drazin index-1 zero projector `1 - T^4`
equals `P_zero T = 1 - T^2`. -/
theorem tripotent_drazinProjZero_eq_peirce_zero (T : A) (hT : T ^ 3 = T) :
    drazinProjZero T 1 = P_zero T := by
  have h4 : T ^ 4 = T ^ 2 := tripotent_pow4 T hT
  simp [drazinProjZero, P_zero, h4]

end TripotentDrazinMatch

section BostConnesLeeYangCircle

/-- Every rational cyclotomic phase $e^{2\pi i r}$ from `BostConnesGalois` lies
on the Lee--Yang unit circle `Complex.normSq z = 1`. -/
theorem cyclotomicPhase_onLeeYangCircle (r : ℚ) :
    InfoGeometry.Canonical.CayleyCriticalLineCircleBridge.OnLeeYangCircle
      (cyclotomicPhase r) := by
  rw [InfoGeometry.Canonical.CayleyCriticalLineCircleBridge.OnLeeYangCircle,
    Complex.normSq_eq_norm_sq, cyclotomic_phase_unitary r]
  norm_num

/-- The rank-2 LogCFT Jordan nilpotent `N_log` matches `jordanNilpotent2`
and therefore squares to zero. -/
theorem nLog_sq_zero :
    (InfoGeometry.Physics.N_log : TransferMatrix2) ^ 2 = 0 := by
  have hJ :
      (InfoGeometry.Physics.N_log : TransferMatrix2) =
        InfoGeometry.Physics.jordanNilpotent2 (K := ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [InfoGeometry.Physics.N_log, InfoGeometry.Physics.jordanNilpotent2]
  rw [hJ]
  have hnil :
      (InfoGeometry.Physics.jordanNilpotent2 (K := ℂ)) ^ 2 = 0 := by
    rw [sq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [InfoGeometry.Physics.jordanNilpotent2, Matrix.mul_apply, Fin.sum_univ_two]
  exact hnil

end BostConnesLeeYangCircle

/-- Master cross-layer synthesis joining the tripotent Peirce / $\Phi_{12}$
capstone, 3-potent projectors, Drazin 4th-root index-1 law, Bost--Connes
Galois equivariance, and Lee--Yang / LogCFT Jordan coalescence. -/
theorem cyclotomic_drazin_bostConnes_leeYang_synthesis
    {A : Type*} [Ring A] [Algebra ℝ A]
    (T : A) (hT : T ^ 3 = T) (r_pot x : ℝ)
    (g : ℤ) (n : ℕ) (q : ℚ)
    (z : ℂ) (M : TransferMatrix2)
    (hroot :
      (InfoGeometry.Canonical.PrimeLeeYangConcreteN2.partitionPolyN2).IsRoot z)
    (htrace : M.trace = z + z) (hdet : M.det = z * z)
    (hscalar : M ≠ z • (1 : TransferMatrix2)) :
    (P_plus T + P_zero T + P_minus T = 1) ∧
    (npotentNonzeroProjector T 3 = P_plus T + P_minus T) ∧
    (IsFifthPowerIdempotent T ∧ IsDrazinFourthRoot T 1) ∧
    (drazinProjZero T 1 = P_zero T) ∧
    (phi12_op (algebraMap ℝ A r_pot * T) * (P_plus T + P_minus T) =
      algebraMap ℝ A ((r_pot ^ 2 - (1 / 2 : ℝ)) ^ 2 + (3 / 4 : ℝ)) *
        (P_plus T + P_minus T)) ∧
    (0 ≤ bregmanSurprisal x) ∧
    (galoisAction g (semigroupEndo n q) = semigroupEndo n (galoisAction g q)) ∧
    (InfoGeometry.Canonical.CayleyCriticalLineCircleBridge.OnLeeYangCircle
      (cyclotomicPhase q)) ∧
    (∃ P : TransferMatrix2,
      P.det ≠ 0 ∧
      (M - z • (1 : TransferMatrix2)) * P = P * InfoGeometry.Physics.N_log ∧
      (InfoGeometry.Physics.N_log : TransferMatrix2) ^ 2 = 0 ∧
      InfoGeometry.Canonical.CayleyCriticalLineCircleBridge.OnLeeYangCircle z ∧
      InfoGeometry.Canonical.CayleyCriticalLineCircleBridge.OnCriticalLine
        (InfoGeometry.Canonical.CayleyCriticalLineCircleBridge.cayleyToTemperature z)) := by
  have hCap := grand_cyclotomic_tripotent_peirce_synthesis T hT r_pot x
  have hDraz := tripotent_isDrazinFourthRoot_one T hT
  have hLY := leeYangPolynomialN2_root_and_double_transfer_eigenvalue_yield_logJordan
    z M hroot htrace hdet hscalar
  rcases hLY with ⟨P, hPdet, hP, _, hzCirc, hCrit⟩
  refine ⟨hCap.1, tripotent_npotentNonzero_eq_peirce_active T, hDraz,
    tripotent_drazinProjZero_eq_peirce_zero T hT, hCap.2.2.2.2.2.2.2.1,
    hCap.2.2.2.2.2.2.2.2.1, galois_semigroup_equivariance g n q,
    cyclotomicPhase_onLeeYangCircle q,
    ⟨P, hPdet, hP, nLog_sq_zero, hzCirc, hCrit⟩⟩

end InfoGeometry.Canonical.CyclotomicDrazinBostConnesLeeYangSynthesis
