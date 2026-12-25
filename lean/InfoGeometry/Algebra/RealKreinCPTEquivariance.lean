/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.Tactic
import InfoGeometry.Algebra.NoncommutativeCliffordPrimitives

/-!
# Doubled-Real Krein Space CPT Equivariance

Formalizes CPT symmetry in the Hestenes–Krein doubled-real representation over
arbitrary real algebras `[Ring A] [Algebra ℝ A]`:
- The geometric complex unit `J` satisfies `J^2 = -1`.
- The real CPT involution `Θ` satisfies `Θ^2 = 1` and `Θ * J = -J * Θ`
  (the anti-linear Zitterbewegung twist in real coordinates).
- Proves:
  1. `real_coherent_JH_cpt_invariant`: if `Θ * H = -H * Θ`, then `Θ` commutes
     with the coherent Hamiltonian generator `J * H`.
  2. `real_cayley_cpt_equivariance`: if `Θ` commutes with `Ω` and `1 + τ • Ω`
     has two-sided inverse `P_inv`, then `Θ` commutes with the rational Cayley
     rotor `C = (1 - τ • Ω) * P_inv` and with the conjugated state `C * R * C#`.
  3. `concrete_real_cpt_twist_witness`: explicit `Fin 2 × Fin 2` real matrix
     witness verifying `J^2 = -1`, `Θ^2 = 1`, `Θ * J = -J * Θ`, and
     `Θ * (J * H) = (J * H) * Θ`.
-/

open Matrix
open InfoGeometry.Algebra.NoncommutativeCliffordPrimitives

namespace InfoGeometry.Algebra.RealKreinCPTEquivariance

section DoubledRealCPT

variable {A : Type*} [Ring A] [Algebra ℝ A]

/-- Conjugation by the real CPT involution `Θ` (`Θ^2 = 1`). -/
def realCPT (Θ X : A) : A :=
  Θ * X * Θ

omit [Algebra ℝ A] in
theorem realCPT_J (Θ J : A) (hΘ_sq : Θ * Θ = 1) (hanti : Θ * J = -(J * Θ)) :
    realCPT Θ J = -J := by
  unfold realCPT
  calc
    Θ * J * Θ = (-(J * Θ)) * Θ := by rw [hanti]
    _ = -(J * (Θ * Θ)) := by noncomm_ring
    _ = -(J * 1) := by rw [hΘ_sq]
    _ = -J := by noncomm_ring

omit [Algebra ℝ A] in
/-- **Coherent Generator Invariance under the Zitterbewegung Twist:**
If `Θ` anticommutes with both the geometric complex unit `J` and the symmetric
field `H` (`Θ * H = -H * Θ`), the two sign flips cancel so `Θ` commutes with
the coherent generator `J * H`. -/
theorem real_coherent_JH_cpt_invariant (Θ J H : A)
    (hanti_J : Θ * J = -(J * Θ))
    (hanti_H : Θ * H = -(H * Θ)) :
    Θ * (J * H) = (J * H) * Θ := by
  calc
    Θ * (J * H) = (Θ * J) * H := by noncomm_ring
    _ = (-(J * Θ)) * H := by rw [hanti_J]
    _ = -(J * (Θ * H)) := by noncomm_ring
    _ = -(J * (-(H * Θ))) := by rw [hanti_H]
    _ = (J * H) * Θ := by noncomm_ring

/-- **Real-Algebra CPT Equivariance of the Rational Cayley Flow:**
If `Θ` (`Θ^2 = 1`) commutes with the generator `Ω` (`Θ * Ω = Ω * Θ`) and
`1 + τ • Ω` has two-sided inverse `P_inv`, then `Θ` commutes with `P_inv`,
the Cayley rotor `C = (1 - τ • Ω) * P_inv`, and the updated state `C * R * C_adj`
whenever `Θ` commutes with `R` and `C_adj`. -/
theorem real_cayley_cpt_equivariance (Θ Ω P_inv R C_adj : A) (τ : ℝ)
    (hcomm_Ω : Θ * Ω = Ω * Θ)
    (hL_inv : P_inv * (1 + τ • Ω) = 1)
    (hR_inv : (1 + τ • Ω) * P_inv = 1)
    (hcomm_R : Θ * R = R * Θ)
    (hcomm_Cadj : Θ * C_adj = C_adj * Θ) :
    let G := τ • Ω
    let C := (1 - G) * P_inv
    let R' := C * R * C_adj
    Θ * P_inv = P_inv * Θ ∧
    Θ * C = C * Θ ∧
    Θ * R' = R' * Θ := by
  intro G C R'
  have hcomm_G : Θ * G = G * Θ := by
    dsimp [G]
    rw [mul_smul_comm, smul_mul_assoc, hcomm_Ω]
  have hcomm_1G : Θ * (1 + G) = (1 + G) * Θ := by
    calc
      Θ * (1 + G) = Θ + Θ * G := by noncomm_ring
      _ = Θ + G * Θ := by rw [hcomm_G]
      _ = (1 + G) * Θ := by noncomm_ring
  have hcomm_Pinv : Θ * P_inv = P_inv * Θ := by
    calc
      Θ * P_inv = (Θ * P_inv) * ((1 + G) * P_inv) := by rw [hR_inv, mul_one]
      _ = Θ * (P_inv * (1 + G)) * P_inv := by noncomm_ring
      _ = Θ * 1 * P_inv := by rw [hL_inv]
      _ = P_inv * (1 + G) * Θ * P_inv := by rw [hL_inv]; noncomm_ring
      _ = P_inv * ((1 + G) * Θ) * P_inv := by noncomm_ring
      _ = P_inv * (Θ * (1 + G)) * P_inv := by rw [hcomm_1G]
      _ = P_inv * Θ * ((1 + G) * P_inv) := by noncomm_ring
      _ = P_inv * Θ := by rw [hR_inv, mul_one]
  have hcomm_C : Θ * C = C * Θ := by
    dsimp [C]
    calc
      Θ * ((1 - G) * P_inv) = (Θ - Θ * G) * P_inv := by noncomm_ring
      _ = (Θ - G * Θ) * P_inv := by rw [hcomm_G]
      _ = (1 - G) * (Θ * P_inv) := by noncomm_ring
      _ = (1 - G) * (P_inv * Θ) := by rw [hcomm_Pinv]
      _ = ((1 - G) * P_inv) * Θ := by noncomm_ring
  have hcomm_R' : Θ * R' = R' * Θ := by
    dsimp [R']
    calc
      Θ * (C * R * C_adj) = (Θ * C) * R * C_adj := by noncomm_ring
      _ = C * (Θ * R) * C_adj := by rw [hcomm_C]; noncomm_ring
      _ = C * R * (Θ * C_adj) := by rw [hcomm_R]; noncomm_ring
      _ = (C * R * C_adj) * Θ := by rw [hcomm_Cadj]; noncomm_ring
  exact ⟨hcomm_Pinv, hcomm_C, hcomm_R'⟩

end DoubledRealCPT

section ConcreteWitness

/-- Concrete `Fin 2 × Fin 2` doubled-real witness:
`J = [[0, -1], [1, 0]]` (`J^2 = -1`), `Θ = [[1, 0], [0, -1]]` (`Θ^2 = 1`, `Θ J = -J Θ`),
and `H = [[0, 1], [1, 0]]` (`Θ H = -H Θ`) gives `Θ (J H) = (J H) Θ`. -/
theorem concrete_real_cpt_twist_witness :
    let J : Matrix (Fin 2) (Fin 2) ℝ := mat2 0 (-1) 1 0
    let Θ : Matrix (Fin 2) (Fin 2) ℝ := mat2 1 0 0 (-1)
    let H : Matrix (Fin 2) (Fin 2) ℝ := mat2 0 1 1 0
    J * J = -1 ∧
    Θ * Θ = 1 ∧
    Θ * J = -(J * Θ) ∧
    Θ * (J * H) = (J * H) * Θ := by
  intro J Θ H
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply ext_fin2 <;> norm_num [J, mat2]
  · apply ext_fin2 <;> norm_num [Θ, mat2]
  · apply ext_fin2 <;> norm_num [J, Θ, mat2]
  · apply ext_fin2 <;> norm_num [J, Θ, H, mat2]

end ConcreteWitness

end InfoGeometry.Algebra.RealKreinCPTEquivariance
