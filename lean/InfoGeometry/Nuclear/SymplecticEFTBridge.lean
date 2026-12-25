/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Basic.Real.Star
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace InfoGeometry.Nuclear.SymplecticEFTBridge

/-!
# Symplectic Effective Field Theory (Sp(3, ℝ) EFT) Bridge (arXiv:2204.08642)

Formalizes the algebraic core of Kekejian, Draayer, Mokeev, and Roberts,
*Symplectic Effective Field Theory for Nuclear Structure Studies* (`arXiv:2204.08642`):
1. `Sp3REFTFrame`: `2ℏΩ` symplectic raising/lowering operators `A, B = A⋆` and
   self-adjoint `U(3)` Elliott core `Q_u3` (Eqs. 7–8).
2. Exact self-adjointness of the total quadrupole `𝒬 = Q_u3 + A + B` and
   many-body kinetic tensor `𝒦 = Q_u3 - A - B`, plus the Elliott/breathing
   decomposition `𝒬 + 𝒦 = 2 * Q_u3` and `𝒬 - 𝒦 = 2 * (A + B)`.
3. Skew-adjointness of the Wegner `2ℏΩ`-decoupling generator `Ω = [A + B, Q_u3]`
   for BCH-free Cayley-IMSRG flow in a single symplectic irrep.
4. Self-consistent coupling scale `α(N_i, N_f) = (√(N_i * N_f))⁻¹ ^ 3` (`~ N_av^{-3/2}`).
-/

section Sp3RAlgebra

variable {A : Type*} [Ring A] [StarRing A]

/-- Symplectic `Sp(3, ℝ)` EFT operator frame (Eqs. 7–8 of `arXiv:2204.08642`):
    `A_raise` and `B_lower = star A_raise` connect `2ℏΩ` shells, while
    `Q_u3` is the self-adjoint `U(3)` Elliott core. -/
structure Sp3REFTFrame (A : Type*) [Ring A] [StarRing A] where
  A_raise : A
  B_lower : A
  Q_u3 : A
  hBA : B_lower = star A_raise
  hQ_star : star Q_u3 = Q_u3

/-- Constructive witness over `ℝ` (`A_raise = 1, B_lower = 1, Q_u3 = 1`). -/
instance : Inhabited (Sp3REFTFrame ℝ) :=
  ⟨{ A_raise := 1
     B_lower := 1
     Q_u3 := 1
     hBA := by simp
     hQ_star := by simp }⟩

namespace Sp3REFTFrame

variable (F : Sp3REFTFrame A)

/-- `2ℏΩ` breathing operator `A + B` (off-diagonal across major oscillator shells). -/
def breathingOp : A := F.A_raise + F.B_lower

/-- Total quadrupole tensor `𝒬 = Q_u3 + A + B` (Eq. 8). -/
def quadrupoleOp : A := F.Q_u3 + F.A_raise + F.B_lower

/-- Many-body kinetic tensor `𝒦 = Q_u3 - A - B` (Eq. 8). -/
def kineticOp : A := F.Q_u3 - F.A_raise - F.B_lower

/-- `2ℏΩ` breathing operator `A + B` is self-adjoint. -/
theorem breathingOp_selfAdjoint : star F.breathingOp = F.breathingOp := by
  unfold breathingOp
  rw [star_add, F.hBA, star_star, add_comm]

/-- Total quadrupole tensor `𝒬` is self-adjoint. -/
theorem quadrupoleOp_selfAdjoint : star F.quadrupoleOp = F.quadrupoleOp := by
  unfold quadrupoleOp
  rw [star_add, star_add, F.hQ_star, F.hBA, star_star]
  abel

/-- Many-body kinetic tensor `𝒦` is self-adjoint. -/
theorem kineticOp_selfAdjoint : star F.kineticOp = F.kineticOp := by
  unfold kineticOp
  rw [star_sub, star_sub, F.hQ_star, F.hBA, star_star]
  noncomm_ring

/-- **Elliott–Core Separation Identity:** `𝒬 + 𝒦 = 2 • Q_u3`. -/
theorem quadrupole_add_kinetic_eq_two_elliott :
    F.quadrupoleOp + F.kineticOp = 2 * F.Q_u3 := by
  unfold quadrupoleOp kineticOp
  noncomm_ring

/-- **`2ℏΩ` Breathing Separation Identity:** `𝒬 - 𝒦 = 2 • (A + B)`. -/
theorem quadrupole_sub_kinetic_eq_two_breathing :
    F.quadrupoleOp - F.kineticOp = 2 * F.breathingOp := by
  unfold quadrupoleOp kineticOp breathingOp
  noncomm_ring

/-- **Cayley–IMSRG `2ℏΩ` Decoupling Generator Skew-Adjointness:**
    The Wegner generator `Ω = [A + B, Q_u3]` decoupling inter-shell `2ℏΩ`
    excitations from the `U(3)` Elliott core is strictly skew-adjoint (`star Ω = -Ω`). -/
theorem intershell_wegener_gen_skew :
    let Ω := F.breathingOp * F.Q_u3 - F.Q_u3 * F.breathingOp
    star Ω = -Ω := by
  intro Ω
  dsimp [Ω]
  rw [star_sub, star_mul, star_mul, F.breathingOp_selfAdjoint, F.hQ_star]
  noncomm_ring

end Sp3REFTFrame

end Sp3RAlgebra

section SelfConsistentScale

/-- Self-consistent SpEFT coupling scale `α(N_i, N_f) = (√(N_i * N_f))⁻¹ ^ 3`
    (`α ~ N_av^{-3/2}`, Section II.A of `arXiv:2204.08642`). -/
noncomputable def spEftCouplingScale (N_i N_f : ℝ) : ℝ :=
  (Real.sqrt (N_i * N_f))⁻¹ ^ (3 : ℕ)

/-- For any positive initial and final oscillator quanta `N_i, N_f > 0`,
    the self-consistent SpEFT coupling scale is strictly positive. -/
theorem spEftCouplingScale_pos {N_i N_f : ℝ} (hNi : 0 < N_i) (hNf : 0 < N_f) :
    0 < spEftCouplingScale N_i N_f := by
  unfold spEftCouplingScale
  have hprod : 0 < N_i * N_f := mul_pos hNi hNf
  have hsqrt : 0 < Real.sqrt (N_i * N_f) := Real.sqrt_pos.mpr hprod
  positivity

end SelfConsistentScale

end InfoGeometry.Nuclear.SymplecticEFTBridge
