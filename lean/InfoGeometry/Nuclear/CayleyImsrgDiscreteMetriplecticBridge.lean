/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.Algebra.Star.Module
import Mathlib.Basic.Real.Basic
import Mathlib.Basic.Real.Star
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import InfoGeometry.OperatorAlgebra.SymmetryAdaptedCayleyMetriplectic
import InfoGeometry.OperatorAlgebra.NewtonSchulzClineDrazinBridge
import InfoGeometry.Canonical.OzakiIICRTExactness
import InfoGeometry.Canonical.OzakiISliceExactness
import InfoGeometry.Canonical.OzakiCantorProfinitePeirceBridge
import InfoGeometry.Nuclear.TDRHBSplitKreinOzakiBridge
import InfoGeometry.SuperGrassmannian.SuperMetriplecticGrassmannian
import InfoGeometry.Physics.HfbOrthogonalGrassmannian
import InfoGeometry.Algebraic.SplitChargeLattice
import InfoGeometry.Physics.DoubleFieldTheoryO55NarainCapstone
import InfoGeometry.Canonical.MetriplecticCausalPlabicKreinYangianBridge

set_option autoImplicit false

namespace InfoGeometry.Nuclear.CayleyImsrgDiscreteMetriplecticBridge

open scoped BigOperators
open Matrix

/-!
# Cayley-IMSRG, Discrete-Gradient Metriplectic Brackets, & Narain η-Cayley Invariance
# 1. SVD-Free, BCH-Free Cayley-IMSRG Unitarity & Spectral/Projector Isospectrality
# 2. Wegner-Peirce Diagonal/Off-Diagonal Generator Parity ([H_diag, H_od] odd, H_od² even)
# 3. Gonzales-Kraus Discrete-Gradient Metriplectic Exact Energy Conservation (ΔH = 0)
#    and Monotonic Entropy Production (ΔS ≥ 0) at Finite Step Size Δt
# 4. Narain O(d,d) / Twisted-Plabic η-Skew Cayley Isometry (C⋆ η C = η)
# 5. Concrete Matrix (Fin 2) (Fin 2) ℝ Noncommutative & Narain Witness
-/

-- ============================================================================
-- Section 1: BCH-Free Cayley-IMSRG Unitarity & Flow Invariance
-- ============================================================================

section CayleyIMSRG

variable {A : Type*} [Ring A] [StarRing A]

/-- Cayley-IMSRG unitary step `U = (1 - Ω) * A_inv` where `A_inv = (1 + Ω)⁻¹`. -/
def cayleyUnitary (Ω A_inv : A) : A := (1 - Ω) * A_inv

/--
**Cayley-IMSRG Exact Unitarity Theorem:**
For any skew-adjoint generator `Ω` (`star Ω = -Ω`) and two-sided inverse `A_inv` of `1 + Ω`
that commutes with `1 - Ω`, `U = (1 - Ω) * A_inv` is strictly unitary (`U⋆ U = 1 ∧ U U⋆ = 1`),
eliminating Baker–Campbell–Hausdorff truncation errors of Magnus-IMSRG.
-/
theorem cayley_unitary_star_eq_one {Ω A_inv : A}
    (hΩ : star Ω = -Ω)
    (hL : A_inv * (1 + Ω) = 1) (hR : (1 + Ω) * A_inv = 1)
    (hcomm : (1 - Ω) * A_inv = A_inv * (1 - Ω)) :
    let U := cayleyUnitary Ω A_inv
    star U * U = 1 ∧ U * star U = 1 := by
  intro U
  have hLstar : (1 - Ω) * star A_inv = 1 := by
    have h := congrArg star hL
    simpa [star_mul, star_add, star_one, hΩ, sub_eq_add_neg] using h
  have hRstar : star A_inv * (1 - Ω) = 1 := by
    have h := congrArg star hR
    simpa [star_mul, star_add, star_one, hΩ, sub_eq_add_neg] using h
  have hstarU : star U = star A_inv * (1 + Ω) := by
    unfold U cayleyUnitary
    rw [star_mul, star_sub, star_one, hΩ, sub_neg_eq_add]
  have hcomm_prod : (1 + Ω) * (1 - Ω) = (1 - Ω) * (1 + Ω) := by noncomm_ring
  refine ⟨?_, ?_⟩
  · calc star U * U = (star A_inv * (1 + Ω)) * ((1 - Ω) * A_inv) := by rw [hstarU]; rfl
      _ = star A_inv * ((1 + Ω) * (1 - Ω)) * A_inv := by noncomm_ring
      _ = star A_inv * ((1 - Ω) * (1 + Ω)) * A_inv := by rw [hcomm_prod]
      _ = (star A_inv * (1 - Ω)) * ((1 + Ω) * A_inv) := by noncomm_ring
      _ = 1 * 1 := by rw [hRstar, hR]
      _ = 1 := mul_one 1
  · calc U * star U = (A_inv * (1 - Ω)) * (star A_inv * (1 + Ω)) := by
          rw [hstarU]; unfold U cayleyUnitary; rw [hcomm]
      _ = A_inv * ((1 - Ω) * star A_inv) * (1 + Ω) := by noncomm_ring
      _ = A_inv * 1 * (1 + Ω) := by rw [hLstar]
      _ = A_inv * (1 + Ω) := by rw [mul_one]
      _ = 1 := hL

/--
**Cayley-IMSRG Flow Isospectrality & Projector Preservation:**
Conjugating any Hamiltonian `H` by a unitary `U` (`U⋆ U = 1`, `U U⋆ = 1`) preserves
all powers (`(U H U⋆)² = U H² U⋆`) and idempotency (`P² = P → (U P U⋆)² = U P U⋆`).
-/
theorem cayley_imsrg_flow_preserves_sq {U H : A} (hU : star U * U = 1) :
    (U * H * star U) * (U * H * star U) = U * (H * H) * star U := by
  calc (U * H * star U) * (U * H * star U)
      = U * H * (star U * U) * H * star U := by noncomm_ring
    _ = U * (H * H) * star U := by rw [hU]; noncomm_ring

theorem cayley_imsrg_flow_preserves_idem {U P : A}
    (hU : star U * U = 1) (hP : P * P = P) :
    (U * P * star U) * (U * P * star U) = U * P * star U := by
  rw [cayley_imsrg_flow_preserves_sq hU, hP]

end CayleyIMSRG

-- ============================================================================
-- Section 2: Wegner-Peirce Diagonal / Off-Diagonal Parity
-- ============================================================================

section WegnerPeirceGenerator

variable {A : Type*} [Ring A]

/--
**Wegner / White IMSRG Generator Parity Theorem:**
Given a model-space projector `P` (`P² = P`), any Peirce-even operator `H_diag`
(`P H_diag = H_diag P`) and Peirce-odd operator `H_od` (`H_od = P X (1 - P) + (1 - P) X P`)
satisfy:
1. `H_od²` commutes with `P` (Peirce-even decoupling back-reaction),
2. `[H_diag, H_od]` is purely Peirce-odd (`P * [H_diag, H_od] * P = 0`).
-/
theorem imsrg_wegner_od_sq_comm {P X : A} (hP : P * P = P) :
    let H_od := P * X * (1 - P) + (1 - P) * X * P
    P * (H_od * H_od) = (H_od * H_od) * P := by
  intro H_od
  have hP1 : P * (1 - P) = 0 := by
    calc P * (1 - P) = P - P * P := by noncomm_ring
      _ = 0 := by rw [hP, sub_self]
  have h1P : (1 - P) * P = 0 := by
    calc (1 - P) * P = P - P * P := by noncomm_ring
      _ = 0 := by rw [hP, sub_self]
  have h11 : (1 - P) * (1 - P) = 1 - P := by
    calc (1 - P) * (1 - P) = 1 - 2 * P + P * P := by noncomm_ring
      _ = 1 - P := by rw [hP]; noncomm_ring
  have h_sq : H_od * H_od =
      P * X * (1 - P) * X * P + (1 - P) * X * P * X * (1 - P) := by
    dsimp [H_od]
    calc (P * X * (1 - P) + (1 - P) * X * P) * (P * X * (1 - P) + (1 - P) * X * P)
        = P * X * ((1 - P) * P) * X * (1 - P) + P * X * ((1 - P) * (1 - P)) * X * P +
          (1 - P) * X * (P * P) * X * (1 - P) + (1 - P) * X * (P * (1 - P)) * X * P := by
            noncomm_ring
      _ = P * X * (1 - P) * X * P + (1 - P) * X * P * X * (1 - P) := by
          rw [h1P, hP1, h11, hP]; noncomm_ring
  rw [h_sq]
  calc P * (P * X * (1 - P) * X * P + (1 - P) * X * P * X * (1 - P))
      = (P * P) * X * (1 - P) * X * P + (P * (1 - P)) * X * P * X * (1 - P) := by noncomm_ring
    _ = P * X * (1 - P) * X * P := by rw [hP, hP1]; noncomm_ring
    _ = P * X * (1 - P) * X * (P * P) + (1 - P) * X * P * X * ((1 - P) * P) := by
        rw [hP, h1P]; noncomm_ring
    _ = (P * X * (1 - P) * X * P + (1 - P) * X * P * X * (1 - P)) * P := by noncomm_ring

theorem imsrg_wegner_comm_diag_od_corner_zero {P H_diag X : A}
    (hP : P * P = P) (hdiag : P * H_diag = H_diag * P) :
    let H_od := P * X * (1 - P) + (1 - P) * X * P
    P * (H_diag * H_od - H_od * H_diag) * P = 0 := by
  intro H_od
  have hP1 : P * (1 - P) = 0 := by
    calc P * (1 - P) = P - P * P := by noncomm_ring
      _ = 0 := by rw [hP, sub_self]
  have h1P : (1 - P) * P = 0 := by
    calc (1 - P) * P = P - P * P := by noncomm_ring
      _ = 0 := by rw [hP, sub_self]
  have hPH : P * H_od * P = 0 := by
    dsimp [H_od]
    calc P * (P * X * (1 - P) + (1 - P) * X * P) * P
        = (P * P) * X * ((1 - P) * P) + (P * (1 - P)) * X * (P * P) := by noncomm_ring
      _ = 0 := by rw [hP1, h1P]; noncomm_ring
  calc P * (H_diag * H_od - H_od * H_diag) * P
      = (P * H_diag) * H_od * P - P * H_od * (H_diag * P) := by noncomm_ring
    _ = (H_diag * P) * H_od * P - P * H_od * (P * H_diag) := by rw [hdiag]
    _ = H_diag * (P * H_od * P) - (P * H_od * P) * H_diag := by noncomm_ring
    _ = 0 := by rw [hPH]; noncomm_ring

end WegnerPeirceGenerator

-- ============================================================================
-- Section 3: Discrete-Gradient Metriplectic Bracket Conservation
-- ============================================================================

section DiscreteGradientMetriplectic

variable {A R : Type*} [Ring A] [AddCommGroup R] [Preorder R]

omit [Preorder R] in
/--
**Gonzales–Kraus Discrete-Gradient Metriplectic Conservation Theorem:**
For a finite-`Δt` discrete-gradient step `Δx = J_step + M_step` (splitting into
a Poisson step `J_step` and a metric dissipation step `M_step`), whenever `J_step`
preserves energy (`τ (dH * J_step) = 0`) and `M_step` is orthogonal to the energy
gradient (`τ (dH * M_step) = 0`, degeneracy condition), total energy is conserved
identically at finite `Δt`: `ΔE = τ (dH * Δx) = 0`.
-/
theorem discrete_metriplectic_energy_conserved (τ : A →+ R) (dH J_step M_step : A)
    (hJ_E : τ (dH * J_step) = 0)
    (hM_E : τ (dH * M_step) = 0) :
    τ (dH * (J_step + M_step)) = 0 := by
  rw [mul_add, map_add, hJ_E, hM_E, add_zero]

/--
**Discrete-Gradient Metriplectic Entropy Production Theorem:**
Whenever the Poisson step `J_step` is Casimir-degenerate (`τ (dS * J_step) = 0`)
and the metric step satisfies `0 ≤ τ (dS * M_step)`, discrete entropy production
is strictly non-negative at finite `Δt`: `0 ≤ τ (dS * Δx)`.
-/
theorem discrete_metriplectic_entropy_nonneg (τ : A →+ R) (dS J_step M_step : A)
    (hJ_S : τ (dS * J_step) = 0)
    (hM_S : 0 ≤ τ (dS * M_step)) :
    0 ≤ τ (dS * (J_step + M_step)) := by
  rw [mul_add, map_add, hJ_S, zero_add]
  exact hM_S

end DiscreteGradientMetriplectic

-- ============================================================================
-- Section 4: Narain O(d,d) / Twisted-Plabic η-Skew Cayley Invariance
-- ============================================================================

section NarainTwistedPlabicCayley

variable {A : Type*} [Ring A] [StarRing A]

/--
**Narain `O(d, d)` / Twisted-Plabic `η`-Cayley Isometry Theorem:**
For any self-adjoint Narain lattice involution `η` (`η² = 1`, `star η = η`)
and any `η`-skew generator `Ω` (`star Ω * η + η * Ω = 0`), the Cayley transform
`C = (1 - Ω) * A_inv` preserves the Narain lattice bilinear form:
`star C * η * C = η`.
-/
theorem narain_eta_cayley_preserves_metric {η Ω A_inv : A}
    (hΩ_skew : star Ω * η + η * Ω = 0)
    (hR : (1 + Ω) * A_inv = 1) :
    let C := (1 - Ω) * A_inv
    star C * η * C = η := by
  intro C
  have hstarC : star C = star A_inv * (1 - star Ω) := by
    dsimp [C]
    rw [star_mul, star_sub, star_one]
  have hη_intertwine : (1 - star Ω) * η * (1 - Ω) = (1 + star Ω) * η * (1 + Ω) := by
    have h1 : (1 - star Ω) * η * (1 - Ω) = η - (star Ω * η + η * Ω) + star Ω * η * Ω := by
      noncomm_ring
    have h2 : (1 + star Ω) * η * (1 + Ω) = η + (star Ω * η + η * Ω) + star Ω * η * Ω := by
      noncomm_ring
    rw [h1, h2, hΩ_skew, sub_zero, add_zero]
  have hLstar : star A_inv * (1 + star Ω) = 1 := by
    have h := congrArg star hR
    simpa [star_mul, star_add, star_one] using h
  calc star C * η * C
      = (star A_inv * (1 - star Ω)) * η * ((1 - Ω) * A_inv) := by rw [hstarC]
    _ = star A_inv * ((1 - star Ω) * η * (1 - Ω)) * A_inv := by noncomm_ring
    _ = star A_inv * ((1 + star Ω) * η * (1 + Ω)) * A_inv := by rw [hη_intertwine]
    _ = (star A_inv * (1 + star Ω)) * η * ((1 + Ω) * A_inv) := by noncomm_ring
    _ = 1 * η * 1 := by rw [hLstar, hR]
    _ = η := by rw [one_mul, mul_one]

end NarainTwistedPlabicCayley

-- ============================================================================
-- Section 5: Concrete Matrix (Fin 2) (Fin 2) ℝ Noncommutative & Narain Witness
-- ============================================================================

section ConcreteWitness

/-- Standard `2 × 2` Narain / Krein split-signature involution `η = diag(1, -1)`. -/
def narainEta2 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]

/-- `2 × 2` off-diagonal `η`-skew boost generator `Ω = [[0, 1], [1, 0]]`. -/
def narainBoostGen2 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

theorem narainEta2_sq : narainEta2 * narainEta2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [narainEta2, Matrix.mul_apply, Fin.sum_univ_two]

theorem narainBoostGen2_eta_skew :
    star narainBoostGen2 * narainEta2 + narainEta2 * narainBoostGen2 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [narainBoostGen2, narainEta2, Matrix.mul_apply, Fin.sum_univ_two]

theorem narain_mat2_noncomm_witness :
    narainEta2 * narainBoostGen2 ≠ narainBoostGen2 * narainEta2 := by
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h
  simp [narainEta2, narainBoostGen2, Matrix.mul_apply, Fin.sum_univ_two] at h01
  exact absurd h01 (by norm_num)

end ConcreteWitness

-- ============================================================================
-- Section 6: White/Wegner Cayley-IMSRG, Newton–Schulz & Ozaki-II CRT Hooks
-- ============================================================================

section WhiteWegnerNewtonSchulzOzaki2

/-- Peirce diagonal block `P X P + (1 - P) X (1 - P)` with respect to projector `P`. -/
def peirceDiag {A : Type*} [Ring A] (P X : A) : A :=
  P * X * P + (1 - P) * X * (1 - P)

/-- Peirce off-diagonal block `P X (1 - P) + (1 - P) X P` with respect to projector `P`. -/
def peirceOd {A : Type*} [Ring A] (P X : A) : A :=
  P * X * (1 - P) + (1 - P) * X * P

/-- Exact Peirce decomposition `H = H_diag + H_od`. -/
theorem peirceDiag_add_peirceOd {A : Type*} [Ring A] (P X : A) :
    peirceDiag P X + peirceOd P X = X := by
  unfold peirceDiag peirceOd
  noncomm_ring

/-- For an idempotent projector `P² = P`, `peirceDiag P X` commutes with `P`. -/
theorem peirceDiag_comm_P {A : Type*} [Ring A] {P : A} (hP : P * P = P) (X : A) :
    P * peirceDiag P X = peirceDiag P X * P := by
  have hP1 : P * (1 - P) = 0 := by
    calc P * (1 - P) = P - P * P := by noncomm_ring
      _ = 0 := by rw [hP, sub_self]
  have h1P : (1 - P) * P = 0 := by
    calc (1 - P) * P = P - P * P := by noncomm_ring
      _ = 0 := by rw [hP, sub_self]
  unfold peirceDiag
  calc P * (P * X * P + (1 - P) * X * (1 - P))
      = (P * P) * X * P + (P * (1 - P)) * X * (1 - P) := by noncomm_ring
    _ = P * X * P := by rw [hP, hP1]; noncomm_ring
    _ = P * X * (P * P) + (1 - P) * X * ((1 - P) * P) := by rw [hP, h1P]; noncomm_ring
    _ = (P * X * P + (1 - P) * X * (1 - P)) * P := by noncomm_ring

/-- For an idempotent projector `P² = P`, both diagonal corners of `peirceOd P X` vanish. -/
theorem peirceOd_corner_zero {A : Type*} [Ring A] {P : A} (hP : P * P = P) (X : A) :
    P * peirceOd P X * P = 0 ∧ (1 - P) * peirceOd P X * (1 - P) = 0 := by
  have hP1 : P * (1 - P) = 0 := by
    calc P * (1 - P) = P - P * P := by noncomm_ring
      _ = 0 := by rw [hP, sub_self]
  have h1P : (1 - P) * P = 0 := by
    calc (1 - P) * P = P - P * P := by noncomm_ring
      _ = 0 := by rw [hP, sub_self]
  unfold peirceOd
  refine ⟨?_, ?_⟩
  · calc P * (P * X * (1 - P) + (1 - P) * X * P) * P
        = (P * P) * X * ((1 - P) * P) + (P * (1 - P)) * X * (P * P) := by noncomm_ring
      _ = 0 := by rw [h1P, hP1]; noncomm_ring
  · calc (1 - P) * (P * X * (1 - P) + (1 - P) * X * P) * (1 - P)
        = ((1 - P) * P) * X * ((1 - P) * (1 - P)) +
            ((1 - P) * (1 - P)) * X * (P * (1 - P)) := by noncomm_ring
      _ = 0 := by rw [h1P, hP1]; noncomm_ring

/-- **Wegner Generator Skew-Adjointness & Peirce-Odd Theorem**:
For self-adjoint projector `P` (`P² = P`, `P⋆ = P`) and Hamiltonian `H` (`H⋆ = H`),
`η := [peirceDiag P H, peirceOd P H]` is skew-adjoint (`η⋆ = -η`) and purely Peirce-odd. -/
theorem imsrg_wegner_gen_skew_and_od {A : Type*} [Ring A] [StarRing A] {P H : A}
    (hP : P * P = P) (hPstar : star P = P) (hH : star H = H) :
    let η := OperatorAlgebra.SymmetryAdaptedCayleyMetriplectic.comm (peirceDiag P H) (peirceOd P H)
    star η = -η ∧ P * η * P = 0 ∧ (1 - P) * η * (1 - P) = 0 := by
  intro η
  have h1Pstar : star (1 - P) = 1 - P := by
    rw [star_sub, star_one, hPstar]
  have hdiag_star : star (peirceDiag P H) = peirceDiag P H := by
    unfold peirceDiag
    rw [star_add, star_mul, star_mul, star_mul, star_mul, hPstar, h1Pstar, hH]
    noncomm_ring
  have hod_star : star (peirceOd P H) = peirceOd P H := by
    unfold peirceOd
    rw [star_add, star_mul, star_mul, star_mul, star_mul, hPstar, h1Pstar, hH]
    noncomm_ring
  have hη_skew : star η = -η :=
    OperatorAlgebra.SymmetryAdaptedCayleyMetriplectic.comm_skew_adjoint hdiag_star hod_star
  have hPdiag : P * peirceDiag P H = peirceDiag P H * P := peirceDiag_comm_P hP H
  have h1Pdiag : (1 - P) * peirceDiag P H = peirceDiag P H * (1 - P) := by
    calc (1 - P) * peirceDiag P H
        = peirceDiag P H - P * peirceDiag P H := by noncomm_ring
      _ = peirceDiag P H - peirceDiag P H * P := by rw [hPdiag]
      _ = peirceDiag P H * (1 - P) := by noncomm_ring
  have hcorners := peirceOd_corner_zero hP H
  refine ⟨hη_skew, ?_, ?_⟩
  · dsimp [η, OperatorAlgebra.SymmetryAdaptedCayleyMetriplectic.comm]
    calc P * (peirceDiag P H * peirceOd P H - peirceOd P H * peirceDiag P H) * P
        = (P * peirceDiag P H) * peirceOd P H * P - P * peirceOd P H * (peirceDiag P H * P) := by
            noncomm_ring
      _ = (peirceDiag P H * P) * peirceOd P H * P - P * peirceOd P H * (P * peirceDiag P H) := by
            rw [hPdiag]
      _ = peirceDiag P H * (P * peirceOd P H * P) - (P * peirceOd P H * P) * peirceDiag P H := by
            noncomm_ring
      _ = 0 := by rw [hcorners.1]; noncomm_ring
  · dsimp [η, OperatorAlgebra.SymmetryAdaptedCayleyMetriplectic.comm]
    calc (1 - P) * (peirceDiag P H * peirceOd P H - peirceOd P H * peirceDiag P H) * (1 - P)
        = ((1 - P) * peirceDiag P H) * peirceOd P H * (1 - P) -
            (1 - P) * peirceOd P H * (peirceDiag P H * (1 - P)) := by noncomm_ring
      _ = (peirceDiag P H * (1 - P)) * peirceOd P H * (1 - P) -
            (1 - P) * peirceOd P H * ((1 - P) * peirceDiag P H) := by rw [h1Pdiag]
      _ = peirceDiag P H * ((1 - P) * peirceOd P H * (1 - P)) -
            ((1 - P) * peirceOd P H * (1 - P)) * peirceDiag P H := by noncomm_ring
      _ = 0 := by rw [hcorners.2]; noncomm_ring

/-- **White (2002) Generator Cayley-IMSRG Unitarity & Peirce-Odd Preservation**:
For any Peirce-odd skew-adjoint generator `η` (`P² = P`, `P η P = 0`, `(1 - P) η (1 - P) = 0`,
`η⋆ = -η`), the scaled Cayley generator `Ω := -(ds / 2 : ℝ) • η` stays skew-adjoint and
Peirce-odd (`P Ω P = 0`, `(1 - P) Ω (1 - P) = 0`, `peirceDiag P Ω = 0`, `peirceOd P Ω = Ω`,
`[P, Ω²] = 0`), while `U := cayleyUnitary Ω A_inv` is strictly unitary and preserves
Hermiticity and squared spectra of any self-adjoint Hamiltonian `H`. -/
theorem white_generator_cayley_unitary
    {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A]
    {P η H A_inv : A} (ds : ℝ)
    (hP : P * P = P)
    (hη_P : P * η * P = 0)
    (hη_Q : (1 - P) * η * (1 - P) = 0)
    (hη_skew : star η = -η)
    (hH : star H = H)
    (hL : A_inv * (1 + (-(ds / 2 : ℝ) • η)) = 1)
    (hR : (1 + (-(ds / 2 : ℝ) • η)) * A_inv = 1) :
    let Ω := -(ds / 2 : ℝ) • η
    let U := cayleyUnitary Ω A_inv
    star Ω = -Ω ∧
      P * Ω * P = 0 ∧
      (1 - P) * Ω * (1 - P) = 0 ∧
      peirceDiag P Ω = 0 ∧
      peirceOd P Ω = Ω ∧
      P * (Ω * Ω) = (Ω * Ω) * P ∧
      (star U * U = 1 ∧ U * star U = 1) ∧
      star (U * H * star U) = U * H * star U ∧
      (U * H * star U) * (U * H * star U) = U * (H * H) * star U := by
  intro Ω U
  have hΩ_skew : star Ω = -Ω := by
    dsimp [Ω]
    rw [star_smul, star_trivial, hη_skew, smul_neg, neg_smul]
  have hPΩP : P * Ω * P = 0 := by
    dsimp [Ω]
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hη_P, smul_zero]
  have hQΩQ : (1 - P) * Ω * (1 - P) = 0 := by
    dsimp [Ω]
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hη_Q, smul_zero]
  have hdiag : peirceDiag P Ω = 0 := by
    unfold peirceDiag
    rw [hPΩP, hQΩQ, zero_add]
  have hod : peirceOd P Ω = Ω := by
    have hsum := peirceDiag_add_peirceOd P Ω
    rw [hdiag, zero_add] at hsum
    exact hsum
  have hΩsq_comm : P * (Ω * Ω) = (Ω * Ω) * P := by
    have hcomm := imsrg_wegner_od_sq_comm (X := Ω) hP
    dsimp only at hcomm
    change P * (peirceOd P Ω * peirceOd P Ω) = (peirceOd P Ω * peirceOd P Ω) * P at hcomm
    rwa [hod] at hcomm
  have hcomm_inv : (1 - Ω) * A_inv = A_inv * (1 - Ω) :=
    OperatorAlgebra.SymmetryAdaptedCayleyMetriplectic.cayleyTransform_comm_inv hL hR
  have hU_unit := cayley_unitary_star_eq_one hΩ_skew hL hR hcomm_inv
  have hU_herm : star (U * H * star U) = U * H * star U := by
    rw [star_mul, star_mul, star_star, hH, mul_assoc]
  have hU_sq : (U * H * star U) * (U * H * star U) = U * (H * H) * star U :=
    cayley_imsrg_flow_preserves_sq hU_unit.1
  exact ⟨hΩ_skew, hPΩP, hQΩQ, hdiag, hod, hΩsq_comm, hU_unit, hU_herm, hU_sq⟩

/-- **Newton–Schulz Cayley-IMSRG Defect Identity**:
For skew-adjoint `Ω` (`star Ω = -Ω`) and commuting approximate inverse `A_inv`
(`(1 + Ω) * A_inv = A_inv * (1 + Ω)`) with residual `E := 1 - (1 + Ω) * A_inv`,
the approximate Cayley matrix `U := cayleyUnitary Ω A_inv` satisfies exact factored defects
`star U * U = (1 - star E) * (1 - E)` and `U * star U = (1 - E) * (1 - star E)`. -/
theorem cayleyUnitary_ns_defect_identity {A : Type*} [Ring A] [StarRing A] (Ω A_inv : A)
    (hΩ : star Ω = -Ω) (hcomm : (1 + Ω) * A_inv = A_inv * (1 + Ω)) :
    let E := 1 - (1 + Ω) * A_inv
    let U := cayleyUnitary Ω A_inv
    star U * U = (1 - star E) * (1 - E) ∧ U * star U = (1 - E) * (1 - star E) := by
  intro E U
  have hE : 1 - E = (1 + Ω) * A_inv := by
    dsimp [E]
    abel
  have hE_star : 1 - star E = star A_inv * (1 - Ω) := by
    dsimp [E]
    rw [star_sub, star_one, star_mul, star_add, star_one, hΩ, ← sub_eq_add_neg]
    abel
  have hstarU : star U = star A_inv * (1 + Ω) := by
    unfold U cayleyUnitary
    rw [star_mul, star_sub, star_one, hΩ, sub_neg_eq_add]
  have hcomm_prod : (1 + Ω) * (1 - Ω) = (1 - Ω) * (1 + Ω) := by noncomm_ring
  have hΩ_comm : Ω * A_inv = A_inv * Ω := by
    have h1 : (1 + Ω) * A_inv = A_inv + Ω * A_inv := by noncomm_ring
    have h2 : A_inv * (1 + Ω) = A_inv + A_inv * Ω := by noncomm_ring
    rw [h1, h2] at hcomm
    exact add_left_cancel hcomm
  have h1mΩ_comm : (1 - Ω) * A_inv = A_inv * (1 - Ω) := by
    calc (1 - Ω) * A_inv = A_inv - Ω * A_inv := by noncomm_ring
      _ = A_inv - A_inv * Ω := by rw [hΩ_comm]
      _ = A_inv * (1 - Ω) := by noncomm_ring
  have h1pΩ_star_comm : (1 + Ω) * star A_inv = star A_inv * (1 + Ω) := by
    have hst := congrArg star h1mΩ_comm
    simpa [star_mul, star_sub, star_one, hΩ, sub_neg_eq_add] using hst.symm
  have h1mΩ_star_comm : (1 - Ω) * star A_inv = star A_inv * (1 - Ω) := by
    have hst := congrArg star hcomm
    simpa [star_mul, star_add, star_one, hΩ, sub_eq_add_neg] using hst.symm
  refine ⟨?_, ?_⟩
  · calc star U * U
        = (star A_inv * (1 + Ω)) * ((1 - Ω) * A_inv) := by rw [hstarU]; rfl
      _ = star A_inv * ((1 + Ω) * (1 - Ω)) * A_inv := by noncomm_ring
      _ = star A_inv * ((1 - Ω) * (1 + Ω)) * A_inv := by rw [hcomm_prod]
      _ = (star A_inv * (1 - Ω)) * ((1 + Ω) * A_inv) := by noncomm_ring
      _ = (1 - star E) * (1 - E) := by rw [← hE_star, ← hE]
  · calc U * star U
        = ((1 - Ω) * A_inv) * (star A_inv * (1 + Ω)) := by rw [hstarU]; rfl
      _ = (A_inv * (1 - Ω)) * ((1 + Ω) * star A_inv) := by rw [h1mΩ_comm, h1pΩ_star_comm]
      _ = A_inv * ((1 - Ω) * (1 + Ω)) * star A_inv := by noncomm_ring
      _ = A_inv * ((1 + Ω) * (1 - Ω)) * star A_inv := by rw [← hcomm_prod]
      _ = (A_inv * (1 + Ω)) * ((1 - Ω) * star A_inv) := by noncomm_ring
      _ = ((1 + Ω) * A_inv) * (star A_inv * (1 - Ω)) := by rw [← hcomm, ← h1mΩ_star_comm]
      _ = (1 - E) * (1 - star E) := by rw [← hE, ← hE_star]

/-- **Hyperpower `2^m` Unitarity Convergence of Newton–Schulz Cayley-IMSRG**:
Specializing `A_inv = nsIter (1 + Ω) x₀ m` from a commuting seed `(1 + Ω) * x₀ = x₀ * (1 + Ω)`
yields `(1 + Ω) * nsIter (1 + Ω) x₀ m = 1 - E₀ ^ (2 ^ m)` and exact `(2 ^ m)`-power unitarity defects. -/
theorem cayleyUnitary_nsIter_residual_pow {A : Type*} [Ring A] [StarRing A]
    (Ω x₀ : A) (m : ℕ) (hΩ : star Ω = -Ω)
    (hcomm : (1 + Ω) * x₀ = x₀ * (1 + Ω)) :
    let E₀ := 1 - (1 + Ω) * x₀
    let A_inv := OperatorAlgebra.NewtonSchulzClineDrazinBridge.nsIter (1 + Ω) x₀ m
    let U_m := cayleyUnitary Ω A_inv
    (1 + Ω) * A_inv = 1 - E₀ ^ (2 ^ m) ∧
      star U_m * U_m = (1 - star (E₀ ^ (2 ^ m))) * (1 - E₀ ^ (2 ^ m)) ∧
      U_m * star U_m = (1 - E₀ ^ (2 ^ m)) * (1 - star (E₀ ^ (2 ^ m))) := by
  intro E₀ A_inv U_m
  have hres : 1 - (1 + Ω) * A_inv = E₀ ^ (2 ^ m) :=
    OperatorAlgebra.NewtonSchulzClineDrazinBridge.nsIter_residual_pow (1 + Ω) x₀ m
  have hA : (1 + Ω) * A_inv = 1 - E₀ ^ (2 ^ m) := by
    calc (1 + Ω) * A_inv = 1 - (1 - (1 + Ω) * A_inv) := by abel
      _ = 1 - E₀ ^ (2 ^ m) := by rw [hres]
  have hcomm_m : (1 + Ω) * A_inv = A_inv * (1 + Ω) :=
    OperatorAlgebra.NewtonSchulzClineDrazinBridge.nsIter_preserves_comm hcomm m
  have hdef := cayleyUnitary_ns_defect_identity Ω A_inv hΩ hcomm_m
  dsimp only at hdef
  rw [hres] at hdef
  exact ⟨hA, hdef.1, hdef.2⟩

/-- **Ozaki-II CRT Cayley Conjugation Peirce Split**:
Across CRT residue channels `Φ := crtMatrixProdEquiv (n := d) m hm_pos hm_cop`,
Cayley similarity conjugation `U * H * Uᵀ` splits channel-wise (`Φ (U * H * Uᵀ) j = Φ U j * Φ H j * (Φ U j)ᵀ`)
and reconstructs via the orthogonal CRT Peirce projector sum `∑ j, E j * ((E j * U) * (E j * H) * (E j * U)ᵀ)`. -/
theorem ozaki2_crt_cayley_conjugation_peirce_split {d L : ℕ} (m : Fin L → ℕ)
    (hm_pos : ∀ j, 0 < m j)
    (hm_cop : Pairwise (fun i j => Nat.Coprime (m i) (m j)))
    (U H : Matrix (Fin d) (Fin d) (ZMod (∏ k : Fin L, m k))) :
    let e := (Canonical.OzakiCantorProfinitePeirceBridge.crtPeircePartition m hm_pos hm_cop).proj
    let E : Fin L → Matrix (Fin d) (Fin d) (ZMod (∏ k : Fin L, m k)) :=
      fun j => e j • (1 : Matrix (Fin d) (Fin d) (ZMod (∏ k : Fin L, m k)))
    let Φ := Canonical.OzakiCantorProfinitePeirceBridge.crtMatrixProdEquiv (n := d) m hm_pos hm_cop
    (∀ j, Φ (U * H * Uᵀ) j = Φ U j * Φ H j * (Φ U j)ᵀ) ∧
      (∑ j : Fin L, E j * ((E j * U) * (E j * H) * (E j * U)ᵀ)) = U * H * Uᵀ := by
  intro e E Φ
  have hΦ_trans : ∀ j, Φ (Uᵀ) j = (Φ U j)ᵀ := by
    intro j
    ext i k
    rfl
  have hE_idem : ∀ j, E j * E j = E j := by
    intro j
    dsimp [E, e]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      (Canonical.OzakiCantorProfinitePeirceBridge.crtPeircePartition m hm_pos hm_cop).idem j]
  have hE_sum : ∑ j : Fin L, E j = 1 := by
    dsimp [E, e]
    rw [← Finset.sum_smul,
      (Canonical.OzakiCantorProfinitePeirceBridge.crtPeircePartition m hm_pos hm_cop).complete, one_smul]
  have hE_comm : ∀ j : Fin L, ∀ Z : Matrix (Fin d) (Fin d) (ZMod (∏ k : Fin L, m k)),
      E j * Z = Z * E j := by
    intro j Z
    dsimp [E]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  have hE_trans : ∀ j : Fin L, (E j)ᵀ = E j := by
    intro j
    ext i k
    simp [E, Matrix.one_apply, eq_comm]
  refine ⟨fun j => ?_, ?_⟩
  · rw [map_mul, map_mul]
    exact congrArg (fun M => Φ U j * Φ H j * M) (hΦ_trans j)
  · have hterm : ∀ j : Fin L,
        E j * ((E j * U) * (E j * H) * (E j * U)ᵀ) = E j * (U * H * Uᵀ) := by
      intro j
      rw [Matrix.transpose_mul, hE_trans j]
      calc E j * ((E j * U) * (E j * H) * (Uᵀ * E j))
          = E j * (E j * (U * E j) * H * (Uᵀ * E j)) := by simp only [Matrix.mul_assoc]
        _ = E j * (E j * (E j * U) * H * (Uᵀ * E j)) := by rw [← hE_comm j U]
        _ = (E j * E j) * E j * (U * H * Uᵀ) * E j := by simp only [Matrix.mul_assoc]
        _ = E j * (U * H * Uᵀ) * E j := by rw [hE_idem j, hE_idem j]
        _ = E j * ((U * H * Uᵀ) * E j) := by simp only [Matrix.mul_assoc]
        _ = E j * (E j * (U * H * Uᵀ)) := by rw [hE_comm j (U * H * Uᵀ)]
        _ = (E j * E j) * (U * H * Uᵀ) := by simp only [Matrix.mul_assoc]
        _ = E j * (U * H * Uᵀ) := by rw [hE_idem j]
    calc (∑ j : Fin L, E j * ((E j * U) * (E j * H) * (E j * U)ᵀ))
        = ∑ j : Fin L, E j * (U * H * Uᵀ) := Finset.sum_congr rfl fun j _ => hterm j
      _ = (∑ j : Fin L, E j) * (U * H * Uᵀ) := by rw [← Finset.sum_mul]
      _ = U * H * Uᵀ := by rw [hE_sum, Matrix.one_mul]

/-- **Parametric Ozaki-II Wegner Commutator & Cayley Conjugation Garner CRT Recovery**:
For any pairwise-coprime positive moduli list `ms` (`2 * |entry| < ms.prod`), Garner
reconstruction recovers both `[H_diag, H_od]` and `U * H * Uᵀ` identically over `ℤ`, and links
their canonical `ℤ → ZMod (∏ j, m j)` projections directly to
`ozaki2_crt_matrix_commutator_peirce_split` and `ozaki2_crt_cayley_conjugation_peirce_split`. -/
theorem ozaki2_wegner_comm_garner_recovery_of_list {d : ℕ}
    (ms : List ℕ) (hpos : ∀ p ∈ ms, 0 < p) (hpair : ms.Pairwise Nat.Coprime)
    (H_diag H_od U H : Matrix (Fin d) (Fin d) ℤ)
    (resComm resConj : ℕ → Matrix (Fin d) (Fin d) ℤ)
    (hboundComm : ∀ i j, 2 * |(H_diag * H_od - H_od * H_diag) i j| < (ms.prod : ℤ))
    (hboundConj : ∀ i j, 2 * |(U * H * Uᵀ) i j| < (ms.prod : ℤ))
    (hresComm : ∀ p ∈ ms, ∀ i j,
      resComm p i j ≡ (H_diag * H_od - H_od * H_diag) i j [ZMOD (p : ℤ)])
    (hresConj : ∀ p ∈ ms, ∀ i j,
      resConj p i j ≡ (U * H * Uᵀ) i j [ZMOD (p : ℤ)]) :
    let m := Canonical.OzakiCantorProfinitePeirceBridge.listModuli ms
    let hm_pos := Canonical.OzakiCantorProfinitePeirceBridge.listModuli_pos hpos
    let hm_cop := Canonical.OzakiCantorProfinitePeirceBridge.listModuli_pairwise_coprime hpair
    let castM : Matrix (Fin d) (Fin d) ℤ →+*
        Matrix (Fin d) (Fin d) (ZMod (∏ j : Fin ms.length, m j)) :=
      (Int.castRingHom (ZMod (∏ j : Fin ms.length, m j))).mapMatrix
    let Φ := Canonical.OzakiCantorProfinitePeirceBridge.crtMatrixProdEquiv (n := d) m hm_pos hm_cop
    (∀ i j,
      Canonical.OzakiIICRTExactness.symmetricCenter ms.prod
        (Canonical.OzakiIICRTExactness.garnerReconstruct ms (ms.map fun p => resComm p i j % (p : ℤ))) =
          (H_diag * H_od - H_od * H_diag) i j) ∧
      (∀ i j,
        Canonical.OzakiIICRTExactness.symmetricCenter ms.prod
          (Canonical.OzakiIICRTExactness.garnerReconstruct ms (ms.map fun p => resConj p i j % (p : ℤ))) =
            (U * H * Uᵀ) i j) ∧
      (∀ j, Φ (castM (H_diag * H_od - H_od * H_diag)) j =
        Φ (castM H_diag) j * Φ (castM H_od) j - Φ (castM H_od) j * Φ (castM H_diag) j) ∧
      (∀ j, Φ (castM (U * H * Uᵀ)) j =
        Φ (castM U) j * Φ (castM H) j * (Φ (castM U) j)ᵀ) := by
  intro m hm_pos hm_cop castM Φ
  have hrecComm := TDRHBSplitKreinOzakiBridge.ozaki2_garner_matrix_comm_recovery ms
    hpos hpair H_diag H_od resComm hboundComm hresComm
  have hrecConj := TDRHBSplitKreinOzakiBridge.ozaki2_garner_matrix_mul_recovery ms
    hpos hpair (U * H) Uᵀ resConj (by simpa [Matrix.mul_assoc] using hboundConj)
    (by simpa [Matrix.mul_assoc] using hresConj)
  have hsplitComm := (TDRHBSplitKreinOzakiBridge.ozaki2_crt_matrix_commutator_peirce_split
    m hm_pos hm_cop (castM H_diag) (castM H_od) (castM U)).2.2.2.2.2.2.1
  have hsplitConj := (ozaki2_crt_cayley_conjugation_peirce_split
    m hm_pos hm_cop (castM U) (castM H)).1
  have hcast_comm :
      castM (H_diag * H_od - H_od * H_diag) =
        castM H_diag * castM H_od - castM H_od * castM H_diag := by
    simp only [map_sub, map_mul]
  have hcast_conj :
      castM (U * H * Uᵀ) = castM U * castM H * (castM U)ᵀ := by
    simp only [map_mul]
    congr 1
  refine ⟨hrecComm, ?_, fun j => ?_, fun j => ?_⟩
  · simpa [Matrix.mul_assoc] using hrecConj
  · rw [hcast_comm]
    exact hsplitComm j
  · rw [hcast_conj]
    exact hsplitConj j

/-- **Ozaki-II Wegner Commutator & Cayley Conjugation Garner CRT Recovery**:
Over `gb10Moduli16` (`|entry| ≤ 2¹¹⁷`), Garner reconstruction recovers both `[H_diag, H_od]` and
`U * H * Uᵀ` identically over `ℤ`, and links their canonical `ℤ → ZMod (∏ k, m k)` projections
directly to `ozaki2_crt_matrix_commutator_peirce_split` and
`ozaki2_crt_cayley_conjugation_peirce_split`. -/
theorem ozaki2_wegner_comm_garner_recovery {d : ℕ}
    (H_diag H_od U H : Matrix (Fin d) (Fin d) ℤ)
    (resComm resConj : ℕ → Matrix (Fin d) (Fin d) ℤ)
    (hboundComm : ∀ i j, |(H_diag * H_od - H_od * H_diag) i j| ≤ 2 ^ 117)
    (hboundConj : ∀ i j, |(U * H * Uᵀ) i j| ≤ 2 ^ 117)
    (hresComm : ∀ m ∈ Canonical.OzakiISliceExactness.gb10Moduli16, ∀ i j,
      resComm m i j ≡ (H_diag * H_od - H_od * H_diag) i j [ZMOD (m : ℤ)])
    (hresConj : ∀ m ∈ Canonical.OzakiISliceExactness.gb10Moduli16, ∀ i j,
      resConj m i j ≡ (U * H * Uᵀ) i j [ZMOD (m : ℤ)]) :
    let ms := Canonical.OzakiISliceExactness.gb10Moduli16
    let castM : Matrix (Fin d) (Fin d) ℤ →+*
        Matrix (Fin d) (Fin d) (ZMod (∏ j : Fin Canonical.OzakiISliceExactness.gb10Moduli16.length,
          Canonical.OzakiCantorProfinitePeirceBridge.listModuli
            Canonical.OzakiISliceExactness.gb10Moduli16 j)) :=
      (Int.castRingHom (ZMod (∏ j : Fin Canonical.OzakiISliceExactness.gb10Moduli16.length,
        Canonical.OzakiCantorProfinitePeirceBridge.listModuli
          Canonical.OzakiISliceExactness.gb10Moduli16 j))).mapMatrix
    let Φ := Canonical.OzakiCantorProfinitePeirceBridge.gb10Moduli16_matrixEquiv d
    (∀ i j,
      Canonical.OzakiIICRTExactness.symmetricCenter ms.prod
        (Canonical.OzakiIICRTExactness.garnerReconstruct ms (ms.map fun p => resComm p i j % (p : ℤ))) =
          (H_diag * H_od - H_od * H_diag) i j) ∧
      (∀ i j,
        Canonical.OzakiIICRTExactness.symmetricCenter ms.prod
          (Canonical.OzakiIICRTExactness.garnerReconstruct ms (ms.map fun p => resConj p i j % (p : ℤ))) =
            (U * H * Uᵀ) i j) ∧
      (∀ j, Φ (castM (H_diag * H_od - H_od * H_diag)) j =
        Φ (castM H_diag) j * Φ (castM H_od) j - Φ (castM H_od) j * Φ (castM H_diag) j) ∧
      (∀ j, Φ (castM (U * H * Uᵀ)) j =
        Φ (castM U) j * Φ (castM H) j * (Φ (castM U) j)ᵀ) := by
  intro ms castM Φ
  have hbComm : ∀ i j, 2 * |(H_diag * H_od - H_od * H_diag) i j| < (ms.prod : ℤ) := by
    intro i j
    have h1 := hboundComm i j
    have h2 : 2 * |(H_diag * H_od - H_od * H_diag) i j| ≤ (2 ^ 125 : ℤ) := by
      have hpow : (2 : ℤ) * 2 ^ 117 = 2 ^ 118 := by norm_num
      have hle : (2 ^ 118 : ℤ) ≤ 2 ^ 125 := by norm_num
      linarith
    exact lt_of_le_of_lt h2 Canonical.OzakiISliceExactness.gb10Moduli16_prod_gt_two_pow_125
  have hbConj : ∀ i j, 2 * |(U * H * Uᵀ) i j| < (ms.prod : ℤ) := by
    intro i j
    have h1 := hboundConj i j
    have h2 : 2 * |(U * H * Uᵀ) i j| ≤ (2 ^ 125 : ℤ) := by
      have hpow : (2 : ℤ) * 2 ^ 117 = 2 ^ 118 := by norm_num
      have hle : (2 ^ 118 : ℤ) ≤ 2 ^ 125 := by norm_num
      linarith
    exact lt_of_le_of_lt h2 Canonical.OzakiISliceExactness.gb10Moduli16_prod_gt_two_pow_125
  have hrecComm := TDRHBSplitKreinOzakiBridge.ozaki2_garner_matrix_comm_recovery ms
    Canonical.OzakiISliceExactness.gb10Moduli16_pos
    Canonical.OzakiISliceExactness.gb10Moduli16_pairwise_coprime
    H_diag H_od resComm hbComm hresComm
  have hrecConj := TDRHBSplitKreinOzakiBridge.ozaki2_garner_matrix_mul_recovery ms
    Canonical.OzakiISliceExactness.gb10Moduli16_pos
    Canonical.OzakiISliceExactness.gb10Moduli16_pairwise_coprime
    (U * H) Uᵀ resConj (by simpa [Matrix.mul_assoc] using hbConj)
    (by simpa [Matrix.mul_assoc] using hresConj)
  have hcast_comm :
      castM (H_diag * H_od - H_od * H_diag) =
        castM H_diag * castM H_od - castM H_od * castM H_diag := by
    simp only [map_sub, map_mul]
  have hcast_conj :
      castM (U * H * Uᵀ) = castM U * castM H * (castM U)ᵀ := by
    simp only [map_mul]
    congr 1
  refine ⟨hrecComm, ?_, fun j => ?_, fun j => ?_⟩
  · simpa [Matrix.mul_assoc] using hrecConj
  · rw [hcast_comm, map_sub, map_mul, map_mul]
    rfl
  · rw [hcast_conj, map_mul, map_mul]
    refine congrArg (fun M => Φ (castM U) j * Φ (castM H) j * M) ?_
    ext i k
    rfl

end WhiteWegnerNewtonSchulzOzaki2

-- ============================================================================
-- Section 7: Finite-Δt Gonzalez Discrete-Gradient Metriplectic TD-RHB
-- ============================================================================

section GonzalezDiscreteGradientTDRHB

/-- **Exact Finite-`Δt` Cayley Retraction Congruence Difference**:
For `star Ω = -Ω`, `C := cayleyTransform ((Δt / 2 : ℝ) • Ω) W`, and two-sided inverse `W` of
`1 + (Δt / 2 : ℝ) • Ω`, the finite step satisfies `C * R * star C - R = Δt • (W * (R * Ω - Ω * R) * star W)`
with no `O(Δt²)` truncation. -/
theorem cayley_retraction_congruence_diff
    {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A]
    {Ω R W : A} (Δt : ℝ)
    (hΩ : star Ω = -Ω)
    (hWL : W * (1 + (Δt / 2 : ℝ) • Ω) = 1)
    (hWR : (1 + (Δt / 2 : ℝ) • Ω) * W = 1) :
    let K := (Δt / 2 : ℝ) • Ω
    let C := OperatorAlgebra.SymmetryAdaptedCayleyMetriplectic.cayleyTransform K W
    C * R * star C - R = Δt • (W * (R * Ω - Ω * R) * star W) := by
  intro K C
  have hK_star : star K = -K := by
    dsimp [K]
    rw [star_smul, star_trivial, hΩ, smul_neg]
  have hC_comm : C = W * (1 - K) :=
    OperatorAlgebra.SymmetryAdaptedCayleyMetriplectic.cayleyTransform_comm_inv hWL hWR
  have hstar_WL : (1 - K) * star W = 1 := by
    have h := congrArg star hWL
    simpa [K, star_mul, star_add, star_one, hΩ, smul_neg, sub_eq_add_neg] using h
  have hstar_WR : star W * (1 - K) = 1 := by
    have h := congrArg star hWR
    simpa [K, star_mul, star_add, star_one, hΩ, smul_neg, sub_eq_add_neg] using h
  have hstarW_comm : star W * (1 + K) = (1 + K) * star W := by
    simpa [sub_neg_eq_add] using
      (OperatorAlgebra.SymmetryAdaptedCayleyMetriplectic.cayleyTransform_comm_inv (K := -K)
        (by simpa [sub_eq_add_neg] using hstar_WR)
        (by simpa [sub_eq_add_neg] using hstar_WL)).symm
  have hstarC : star C = (1 + K) * star W := by
    dsimp [C, OperatorAlgebra.SymmetryAdaptedCayleyMetriplectic.cayleyTransform]
    rw [star_mul, star_sub, star_one, hK_star, sub_neg_eq_add, hstarW_comm]
  have hR_id : R = W * (1 + K) * R * (1 - K) * star W := by
    calc R = 1 * R * 1 := by noncomm_ring
      _ = (W * (1 + K)) * R * ((1 - K) * star W) := by rw [hWL, hstar_WL]
      _ = W * (1 + K) * R * (1 - K) * star W := by noncomm_ring
  have hdiff_inner :
      (1 - K) * R * (1 + K) - (1 + K) * R * (1 - K) = (2 : ℝ) • (R * K - K * R) := by
    have h2 : (2 : ℝ) • (R * K - K * R) = (R * K - K * R) + (R * K - K * R) := two_smul ℝ _
    rw [h2]
    noncomm_ring
  have h2K : (2 : ℝ) • (R * K - K * R) = Δt • (R * Ω - Ω * R) := by
    dsimp [K]
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_sub, smul_smul]
    congr 1
    ring
  calc C * R * star C - R
      = (W * (1 - K)) * R * ((1 + K) * star W) - W * (1 + K) * R * (1 - K) * star W := by
          rw [hstarC]
          conv_lhs => arg 1; arg 1; arg 1; rw [hC_comm]
          conv_lhs => arg 2; rw [hR_id]
    _ = W * ((1 - K) * R * (1 + K) - (1 + K) * R * (1 - K)) * star W := by noncomm_ring
    _ = W * (Δt • (R * Ω - Ω * R)) * star W := by rw [hdiff_inner, h2K]
    _ = Δt • (W * (R * Ω - Ω * R) * star W) := by
          rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]

/-- **Exact Cyclic-Trace Discrete Pairing for Cayley Retraction**:
Under any cyclic trace `τ : A →ₗ[ℝ] ℝ`, `τ (G * (C * R * star C - R)) = Δt * τ (star T_G * Ω)`
where `G_tilde := star W * G * W` and `T_G := SymmetryAdaptedCayleyMetriplectic.comm R G_tilde`. -/
theorem cayley_retraction_trace_pairing
    {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A]
    (τ : A →ₗ[ℝ] ℝ) (hcyc : ∀ X Y : A, τ (X * Y) = τ (Y * X))
    {Ω R G W : A} (Δt : ℝ)
    (hΩ : star Ω = -Ω) (hR : star R = R) (hG : star G = G)
    (hWL : W * (1 + (Δt / 2 : ℝ) • Ω) = 1)
    (hWR : (1 + (Δt / 2 : ℝ) • Ω) * W = 1) :
    let C := OperatorAlgebra.SymmetryAdaptedCayleyMetriplectic.cayleyTransform ((Δt / 2 : ℝ) • Ω) W
    let G_tilde := star W * G * W
    let T_G := OperatorAlgebra.SymmetryAdaptedCayleyMetriplectic.comm R G_tilde
    τ (G * (C * R * star C - R)) = Δt * τ (star T_G * Ω) := by
  intro C G_tilde T_G
  have hdiff := cayley_retraction_congruence_diff (R := R) Δt hΩ hWL hWR
  have hGtilde_star : star G_tilde = G_tilde := by
    dsimp [G_tilde]
    rw [star_mul, star_mul, star_star, hG, mul_assoc]
  have hTG_star : star T_G = -T_G :=
    OperatorAlgebra.SymmetryAdaptedCayleyMetriplectic.comm_skew_adjoint hR hGtilde_star
  have h1 : τ (G * (W * (R * Ω - Ω * R) * star W)) = τ (G_tilde * (R * Ω - Ω * R)) := by
    have hassoc1 : G * (W * (R * Ω - Ω * R) * star W) = (G * W * (R * Ω - Ω * R)) * star W := by
      noncomm_ring
    have hassoc2 : star W * (G * W * (R * Ω - Ω * R)) = G_tilde * (R * Ω - Ω * R) := by
      dsimp [G_tilde]; noncomm_ring
    rw [hassoc1, hcyc _ (star W), hassoc2]
  have h2 : τ (G_tilde * (R * Ω - Ω * R)) = τ ((-T_G) * Ω) := by
    have ha : G_tilde * (R * Ω - Ω * R) = (G_tilde * R) * Ω - G_tilde * (Ω * R) := by
      noncomm_ring
    have hb : (Ω * R) * G_tilde = Ω * (R * G_tilde) := by noncomm_ring
    have hc : (G_tilde * R) * Ω - (R * G_tilde) * Ω = (-T_G) * Ω := by
      dsimp [T_G, OperatorAlgebra.SymmetryAdaptedCayleyMetriplectic.comm]
      noncomm_ring
    rw [ha, map_sub, hcyc G_tilde (Ω * R), hb, hcyc Ω (R * G_tilde), ← map_sub, hc]
  calc τ (G * (C * R * star C - R))
      = τ (G * (Δt • (W * (R * Ω - Ω * R) * star W))) := by
          dsimp [C]; rw [hdiff]
    _ = Δt * τ (G * (W * (R * Ω - Ω * R) * star W)) := by
          rw [Algebra.mul_smul_comm, map_smul, smul_eq_mul]
    _ = Δt * τ (star T_G * Ω) := by rw [h1, h2, hTG_star]

/-- McWeeny quartic/cubic purification polynomial `3 R² - 2 R³`. -/
def mcWeenyPoly {A : Type*} [Ring A] [Algebra ℝ A] (R : A) : A :=
  (3 : ℝ) • (R * R) - (2 : ℝ) • (R * R * R)

/-- Every Grassmannian projector `R² = R` is an exact fixed point of McWeeny purification. -/
theorem mcWeenyPoly_idem_fixed {A : Type*} [Ring A] [Algebra ℝ A] {R : A} (hR : R * R = R) :
    mcWeenyPoly R = R := by
  unfold mcWeenyPoly
  rw [hR, hR, ← sub_smul]
  norm_num

/-- Unitary Cayley updates preserve McWeeny fixed-point consistency without re-projection. -/
theorem mcWeenyPoly_cayley_fixed {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    {C R : A} (hC : star C * C = 1) (hR : R * R = R) :
    mcWeenyPoly (C * R * star C) = C * R * star C :=
  mcWeenyPoly_idem_fixed (cayley_imsrg_flow_preserves_idem hC hR)

/-- Gonzalez midpoint discrete gradient `h0 + (1 / 2) • (gammaOp R_next + gammaOp R)` for
quadratic energy `E(R) = τ (h0 * R) + (1 / 2) * τ (R * gammaOp R)`. -/
noncomputable def gonzalezMidpointGrad {A : Type*} [Ring A] [Algebra ℝ A]
    (h0 : A) (gammaOp : A → A) (R_next R : A) : A :=
  h0 + (1 / 2 : ℝ) • (gammaOp R_next + gammaOp R)

/-- **Exact Finite-`Δt` Gonzalez Discrete-Gradient Energy Law**:
For any cyclic trace `τ` and symmetric mean-field operator `gammaOp`
(`τ (X * gammaOp Y) = τ (Y * gammaOp X)`), `E(R') - E(R) = τ (gonzalezMidpointGrad h0 gammaOp R' R * (R' - R))`
holds identically at arbitrary finite step size `Δt`. -/
theorem gonzalezMidpointGrad_exact {A : Type*} [Ring A] [Algebra ℝ A]
    (τ : A →ₗ[ℝ] ℝ)
    (hcyc : ∀ X Y : A, τ (X * Y) = τ (Y * X))
    (h0 : A) (gammaOp : A → A)
    (hsymm : ∀ X Y : A, τ (X * gammaOp Y) = τ (Y * gammaOp X))
    (R_next R : A) :
    (τ (h0 * R_next) + (1 / 2 : ℝ) * τ (R_next * gammaOp R_next)) -
        (τ (h0 * R) + (1 / 2 : ℝ) * τ (R * gammaOp R)) =
      τ (gonzalezMidpointGrad h0 gammaOp R_next R * (R_next - R)) := by
  unfold gonzalezMidpointGrad
  rw [add_mul, map_add, Algebra.smul_mul_assoc, map_smul, smul_eq_mul]
  have h1 : τ (h0 * (R_next - R)) = τ (h0 * R_next) - τ (h0 * R) := by
    rw [mul_sub, map_sub]
  have h2 :
      τ ((gammaOp R_next + gammaOp R) * (R_next - R)) =
        τ (R_next * gammaOp R_next) - τ (R * gammaOp R) := by
    have hexp :
        (gammaOp R_next + gammaOp R) * (R_next - R) =
          (gammaOp R_next * R_next - gammaOp R * R) + (gammaOp R * R_next - gammaOp R_next * R) := by
      noncomm_ring
    rw [hexp, map_add, map_sub, map_sub]
    have hcross : τ (gammaOp R * R_next) = τ (gammaOp R_next * R) := by
      rw [hcyc (gammaOp R) R_next, hsymm R_next R, hcyc R (gammaOp R_next)]
    rw [hcross, sub_self, add_zero, hcyc (gammaOp R_next) R_next, hcyc (gammaOp R) R]
  rw [h1, h2]
  ring

/-- Division-free Morrison–Kaufman skew tangent projection
`⟨T_H, T_H⟩_F • T_S - ⟨T_H, T_S⟩_F • T_H` on `NambuMat n`. -/
def morrisonSkewProj {n : ℕ}
    (T_H T_S : SuperGrassmannian.NambuMat n) : SuperGrassmannian.NambuMat n :=
  SuperGrassmannian.frobInner T_H T_H • T_S - SuperGrassmannian.frobInner T_H T_S • T_H

/-- **Finite-`Δt` Gonzalez Discrete-Gradient Metriplectic TD-RHB Step on `SO(2N)/U(N)`**:
On `NambuMat n` with `IsHfbProjector R`, finite step `Δt ≥ 0`, dissipation `γ ≥ 0`,
symmetric discrete gradients `dH_disc, dS_disc` whose congruence lifts
`dH_tilde := Wᵀ * dH_disc * W` and `dS_tilde := Wᵀ * dS_disc * W` are PH-odd
(`IsHfbHamiltonian`), and skew-symmetric PH-commuting reversible generator `Ω_J`
orthogonal to `T_H, T_S` in `frobInner`:
1. `R' := C * R * Cᵀ` stays strictly on the HFB Grassmannian `IsHfbProjector R'`
   (`R'² = R'`, `R'ᵀ = R'`, `Σₓ R' Σₓ = 1 - R'`) without inner-loop re-projection,
2. `R'` is an exact McWeeny fixed point (`mcWeenyPoly R' = R'`),
3. Discrete energy is conserved identically at finite `Δt`: `(dH_disc * (R' - R)).trace = 0`,
4. Discrete entropy production is monotonically non-negative at finite `Δt`:
   `0 ≤ (dS_disc * (R' - R)).trace` (`= Δt * γ * morrisonMetric (frobeniusMetric n) T_H T_S T_S`),
   compatible with `discrete_metriplectic_energy_conserved` and
   `discrete_metriplectic_entropy_nonneg`. -/
theorem gonzalez_tdrhb_grassmannian_metriplectic_step {n : ℕ}
    {R dH_disc dS_disc Ω_J W : SuperGrassmannian.NambuMat n} (Δt γ : ℝ)
    (hΔt : 0 ≤ Δt) (hγ : 0 ≤ γ)
    (hR : Physics.HfbOrthogonalGrassmannian.IsHfbProjector R)
    (hH_sym : dH_discᵀ = dH_disc)
    (hS_sym : dS_discᵀ = dS_disc)
    (hH_tilde_ph : Physics.HfbOrthogonalGrassmannian.sigmaX n * (Wᵀ * dH_disc * W) *
      Physics.HfbOrthogonalGrassmannian.sigmaX n = -(Wᵀ * dH_disc * W))
    (hS_tilde_ph : Physics.HfbOrthogonalGrassmannian.sigmaX n * (Wᵀ * dS_disc * W) *
      Physics.HfbOrthogonalGrassmannian.sigmaX n = -(Wᵀ * dS_disc * W))
    (hΩJ_skew : Ω_Jᵀ = -Ω_J)
    (hΩJ_σ : Physics.HfbOrthogonalGrassmannian.sigmaX n * Ω_J =
      Ω_J * Physics.HfbOrthogonalGrassmannian.sigmaX n)
    (hΩJ_H : SuperGrassmannian.frobInner
      (OperatorAlgebra.SymmetryAdaptedCayleyMetriplectic.comm R (Wᵀ * dH_disc * W)) Ω_J = 0)
    (hΩJ_S : SuperGrassmannian.frobInner
      (OperatorAlgebra.SymmetryAdaptedCayleyMetriplectic.comm R (Wᵀ * dS_disc * W)) Ω_J = 0)
    (hWL : W * (1 + (Δt / 2 : ℝ) • (Ω_J + γ • morrisonSkewProj
      (OperatorAlgebra.SymmetryAdaptedCayleyMetriplectic.comm R (Wᵀ * dH_disc * W))
      (OperatorAlgebra.SymmetryAdaptedCayleyMetriplectic.comm R (Wᵀ * dS_disc * W)))) = 1)
    (hWR : (1 + (Δt / 2 : ℝ) • (Ω_J + γ • morrisonSkewProj
      (OperatorAlgebra.SymmetryAdaptedCayleyMetriplectic.comm R (Wᵀ * dH_disc * W))
      (OperatorAlgebra.SymmetryAdaptedCayleyMetriplectic.comm R (Wᵀ * dS_disc * W)))) * W = 1) :
    let dH_tilde := Wᵀ * dH_disc * W
    let dS_tilde := Wᵀ * dS_disc * W
    let T_H := OperatorAlgebra.SymmetryAdaptedCayleyMetriplectic.comm R dH_tilde
    let T_S := OperatorAlgebra.SymmetryAdaptedCayleyMetriplectic.comm R dS_tilde
    let Ω_M := γ • morrisonSkewProj T_H T_S
    let Ω := Ω_J + Ω_M
    let C := OperatorAlgebra.SymmetryAdaptedCayleyMetriplectic.cayleyTransform ((Δt / 2 : ℝ) • Ω) W
    let R' := C * R * Cᵀ
    Physics.HfbOrthogonalGrassmannian.IsHfbProjector R' ∧
      mcWeenyPoly R' = R' ∧
      (dH_disc * (R' - R)).trace = 0 ∧
      (dS_disc * (R' - R)).trace =
        Δt * γ * SuperGrassmannian.morrisonMetric (SuperGrassmannian.frobeniusMetric n) T_H T_S T_S ∧
      0 ≤ (dS_disc * (R' - R)).trace := by
  intro dH_tilde dS_tilde T_H T_S Ω_M Ω C R'
  have hH_tilde : Physics.HfbOrthogonalGrassmannian.IsHfbHamiltonian dH_tilde :=
    { symm := by
        dsimp [dH_tilde]
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hH_sym, Matrix.mul_assoc]
      ph_odd := hH_tilde_ph }
  have hS_tilde : Physics.HfbOrthogonalGrassmannian.IsHfbHamiltonian dS_tilde :=
    { symm := by
        dsimp [dS_tilde]
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hS_sym, Matrix.mul_assoc]
      ph_odd := hS_tilde_ph }
  have hTH_eq : T_H = -Physics.HfbOrthogonalGrassmannian.hfbGradient dH_tilde R := by
    dsimp [T_H, OperatorAlgebra.SymmetryAdaptedCayleyMetriplectic.comm,
      Physics.HfbOrthogonalGrassmannian.hfbGradient]
    abel
  have hTS_eq : T_S = -Physics.HfbOrthogonalGrassmannian.hfbGradient dS_tilde R := by
    dsimp [T_S, OperatorAlgebra.SymmetryAdaptedCayleyMetriplectic.comm,
      Physics.HfbOrthogonalGrassmannian.hfbGradient]
    abel
  have hTH_skew : T_Hᵀ = -T_H := by
    rw [hTH_eq, Matrix.transpose_neg,
      Physics.HfbOrthogonalGrassmannian.hfbGradient_skew hH_tilde hR, neg_neg]
  have hTS_skew : T_Sᵀ = -T_S := by
    rw [hTS_eq, Matrix.transpose_neg,
      Physics.HfbOrthogonalGrassmannian.hfbGradient_skew hS_tilde hR, neg_neg]
  have hTH_σ :
      Physics.HfbOrthogonalGrassmannian.sigmaX n * T_H =
        T_H * Physics.HfbOrthogonalGrassmannian.sigmaX n := by
    have hconj := Physics.HfbOrthogonalGrassmannian.hfbGradient_comm_sigmaX hH_tilde hR
    have hconj' :
        Physics.HfbOrthogonalGrassmannian.sigmaX n * T_H *
          Physics.HfbOrthogonalGrassmannian.sigmaX n = T_H := by
      rw [hTH_eq, Matrix.mul_neg, Matrix.neg_mul, hconj]
    calc Physics.HfbOrthogonalGrassmannian.sigmaX n * T_H
        = (Physics.HfbOrthogonalGrassmannian.sigmaX n * T_H) *
            (Physics.HfbOrthogonalGrassmannian.sigmaX n *
              Physics.HfbOrthogonalGrassmannian.sigmaX n) := by
            rw [Physics.HfbOrthogonalGrassmannian.sigmaX_sq, Matrix.mul_one]
      _ = (Physics.HfbOrthogonalGrassmannian.sigmaX n * T_H *
            Physics.HfbOrthogonalGrassmannian.sigmaX n) *
            Physics.HfbOrthogonalGrassmannian.sigmaX n := by simp only [Matrix.mul_assoc]
      _ = T_H * Physics.HfbOrthogonalGrassmannian.sigmaX n := by rw [hconj']
  have hTS_σ :
      Physics.HfbOrthogonalGrassmannian.sigmaX n * T_S =
        T_S * Physics.HfbOrthogonalGrassmannian.sigmaX n := by
    have hconj := Physics.HfbOrthogonalGrassmannian.hfbGradient_comm_sigmaX hS_tilde hR
    have hconj' :
        Physics.HfbOrthogonalGrassmannian.sigmaX n * T_S *
          Physics.HfbOrthogonalGrassmannian.sigmaX n = T_S := by
      rw [hTS_eq, Matrix.mul_neg, Matrix.neg_mul, hconj]
    calc Physics.HfbOrthogonalGrassmannian.sigmaX n * T_S
        = (Physics.HfbOrthogonalGrassmannian.sigmaX n * T_S) *
            (Physics.HfbOrthogonalGrassmannian.sigmaX n *
              Physics.HfbOrthogonalGrassmannian.sigmaX n) := by
            rw [Physics.HfbOrthogonalGrassmannian.sigmaX_sq, Matrix.mul_one]
      _ = (Physics.HfbOrthogonalGrassmannian.sigmaX n * T_S *
            Physics.HfbOrthogonalGrassmannian.sigmaX n) *
            Physics.HfbOrthogonalGrassmannian.sigmaX n := by simp only [Matrix.mul_assoc]
      _ = T_S * Physics.HfbOrthogonalGrassmannian.sigmaX n := by rw [hconj']
  have hΩM_skew : Ω_Mᵀ = -Ω_M := by
    simp only [Ω_M, morrisonSkewProj, Matrix.transpose_smul, Matrix.transpose_sub,
      hTS_skew, hTH_skew, smul_neg]
    module
  have hΩM_σ :
      Physics.HfbOrthogonalGrassmannian.sigmaX n * Ω_M =
        Ω_M * Physics.HfbOrthogonalGrassmannian.sigmaX n := by
    dsimp [Ω_M, morrisonSkewProj]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, hTS_σ, hTH_σ]
  have hΩ_skew : Ωᵀ = -Ω := by
    dsimp [Ω]
    rw [Matrix.transpose_add, hΩJ_skew, hΩM_skew]
    abel
  have hΩ_σ :
      Physics.HfbOrthogonalGrassmannian.sigmaX n * Ω =
        Ω * Physics.HfbOrthogonalGrassmannian.sigmaX n := by
    dsimp [Ω]
    rw [Matrix.mul_add, Matrix.add_mul, hΩJ_σ, hΩM_σ]
  have hK_skew : ((Δt / 2 : ℝ) • Ω)ᵀ = -((Δt / 2 : ℝ) • Ω) := by
    rw [Matrix.transpose_smul, hΩ_skew, smul_neg]
  have hK_σ :
      Physics.HfbOrthogonalGrassmannian.sigmaX n * ((Δt / 2 : ℝ) • Ω) =
        ((Δt / 2 : ℝ) • Ω) * Physics.HfbOrthogonalGrassmannian.sigmaX n := by
    rw [Matrix.mul_smul, Matrix.smul_mul, hΩ_σ]
  have hC_eq :
      C = W * (1 - (Δt / 2 : ℝ) • Ω) :=
    OperatorAlgebra.SymmetryAdaptedCayleyMetriplectic.cayleyTransform_comm_inv hWL hWR
  have hR'_proj : Physics.HfbOrthogonalGrassmannian.IsHfbProjector R' := by
    dsimp [R']
    rw [hC_eq]
    exact Physics.HfbOrthogonalGrassmannian.isHfbProjector_cayley_retraction
      hK_skew hK_σ hWL hWR hR
  have hR'_mcWeeny : mcWeenyPoly R' = R' :=
    mcWeenyPoly_idem_fixed hR'_proj.idem
  let trMap : SuperGrassmannian.NambuMat n →ₗ[ℝ] ℝ :=
    { toFun := Matrix.trace
      map_add' := Matrix.trace_add
      map_smul' := Matrix.trace_smul }
  have hcyc : ∀ X Y : SuperGrassmannian.NambuMat n, trMap (X * Y) = trMap (Y * X) :=
    Matrix.trace_mul_comm
  have hΩ_star : star Ω = -Ω := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial, hΩ_skew]
  have hR_star : star R = R := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial, hR.symm]
  have hH_star : star dH_disc = dH_disc := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial, hH_sym]
  have hS_star : star dS_disc = dS_disc := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial, hS_sym]
  have hWstar : star W = Wᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hCstar : star C = Cᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hpair_H := cayley_retraction_trace_pairing trMap hcyc Δt hΩ_star hR_star hH_star hWL hWR
  have hpair_S := cayley_retraction_trace_pairing trMap hcyc Δt hΩ_star hR_star hS_star hWL hWR
  have hH_frob : (dH_disc * (R' - R)).trace = Δt * SuperGrassmannian.frobInner T_H Ω := by
    simpa [trMap, R', hCstar, hWstar, dH_tilde, T_H, SuperGrassmannian.frobInner,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hpair_H
  have hS_frob : (dS_disc * (R' - R)).trace = Δt * SuperGrassmannian.frobInner T_S Ω := by
    simpa [trMap, R', hCstar, hWstar, dS_tilde, T_S, SuperGrassmannian.frobInner,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hpair_S
  have hTH_ΩM : SuperGrassmannian.frobInner T_H Ω_M = 0 := by
    dsimp [Ω_M, morrisonSkewProj]
    rw [SuperGrassmannian.frobInner_smul_right, sub_eq_add_neg,
      SuperGrassmannian.frobInner_add_right, ← neg_smul,
      SuperGrassmannian.frobInner_smul_right, SuperGrassmannian.frobInner_smul_right]
    ring
  have hTS_ΩM :
      SuperGrassmannian.frobInner T_S Ω_M =
        γ * SuperGrassmannian.morrisonMetric (SuperGrassmannian.frobeniusMetric n) T_H T_S T_S := by
    dsimp [Ω_M, morrisonSkewProj, SuperGrassmannian.morrisonMetric,
      SuperGrassmannian.frobeniusMetric]
    rw [SuperGrassmannian.frobInner_smul_right, sub_eq_add_neg,
      SuperGrassmannian.frobInner_add_right, ← neg_smul,
      SuperGrassmannian.frobInner_smul_right, SuperGrassmannian.frobInner_smul_right]
    rw [SuperGrassmannian.frobInner_comm T_S T_H]
    ring
  have hdH_zero : (dH_disc * (R' - R)).trace = 0 := by
    rw [hH_frob]
    dsimp [Ω]
    rw [SuperGrassmannian.frobInner_add_right, hΩJ_H, hTH_ΩM, add_zero, mul_zero]
  have hdS_eq :
      (dS_disc * (R' - R)).trace =
        Δt * γ *
          SuperGrassmannian.morrisonMetric (SuperGrassmannian.frobeniusMetric n) T_H T_S T_S := by
    rw [hS_frob]
    dsimp [Ω]
    rw [SuperGrassmannian.frobInner_add_right, hΩJ_S, hTS_ΩM, zero_add, mul_assoc]
  have hdS_nonneg : 0 ≤ (dS_disc * (R' - R)).trace := by
    rw [hdS_eq]
    exact mul_nonneg (mul_nonneg hΔt hγ)
      (SuperGrassmannian.morrisonMetric_psd (SuperGrassmannian.frobeniusMetric n) T_H T_S)
  exact ⟨hR'_proj, hR'_mcWeeny, hdH_zero, hdS_eq, hdS_nonneg⟩

end GonzalezDiscreteGradientTDRHB

-- ============================================================================
-- Section 8: Split-O(d,d) Narain & Plabic–Krein–Yangian Compatibility
-- ============================================================================

section SplitOddNarainAndPlabicKreinBridge

/-- General `2d × 2d` split-signature Narain metric `diag(I_d, -I_d)`. -/
def narainSplitEta (d : ℕ) : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
  Matrix.fromBlocks (1 : Matrix (Fin d) (Fin d) ℝ) 0 0 (-1)

/-- General `2d × 2d` off-diagonal hyperbolic Narain metric `[[0, I_d], [I_d, 0]]`. -/
def narainOffDiagEta (d : ℕ) : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
  Matrix.fromBlocks 0 (1 : Matrix (Fin d) (Fin d) ℝ) 1 0

/-- Block Walsh–Hadamard involution `[[I_d, I_d], [I_d, -I_d]]` intertwining `narainOffDiagEta d`
and `narainSplitEta d`. -/
def narainBlockHadamard (d : ℕ) : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
  Matrix.fromBlocks (1 : Matrix (Fin d) (Fin d) ℝ) 1 1 (-1)

theorem narainSplitEta_sq_and_symm (d : ℕ) :
    narainSplitEta d * narainSplitEta d = 1 ∧ (narainSplitEta d)ᵀ = narainSplitEta d := by
  refine ⟨?_, ?_⟩
  · simp [narainSplitEta, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
  · simp [narainSplitEta, Matrix.fromBlocks_transpose]

theorem narainOffDiagEta_sq_and_symm (d : ℕ) :
    narainOffDiagEta d * narainOffDiagEta d = 1 ∧ (narainOffDiagEta d)ᵀ = narainOffDiagEta d := by
  refine ⟨?_, ?_⟩
  · simp [narainOffDiagEta, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
  · simp [narainOffDiagEta, Matrix.fromBlocks_transpose]

/-- Block Walsh–Hadamard conjugation transforms `narainOffDiagEta d` into `2 • narainSplitEta d`. -/
theorem narainOffDiagEta_hadamard_conjugation (d : ℕ) :
    narainBlockHadamard d * narainOffDiagEta d * narainBlockHadamard d =
      (2 : ℝ) • narainSplitEta d := by
  simp only [narainBlockHadamard, narainOffDiagEta, narainSplitEta, Matrix.fromBlocks_multiply,
    Matrix.mul_one, Matrix.mul_zero, Matrix.mul_neg, add_zero, zero_add]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    by_cases hij : i = j <;> simp [hij] <;> norm_num

/-- **General Split-`O(d, d)` Narain `η`-Cayley Isometry & Quadratic-Form Preservation**:
Any `narainSplitEta d`-skew generator `Ω` (`Ωᵀ * η + η * Ω = 0`) generates a Cayley
transform `C = cayleyUnitary Ω A_inv` preserving `Cᵀ * η * C = η` and every quadratic form
`vᵀ η v`. -/
theorem narainSplit_cayley_preserves_metric_and_charge {d : ℕ}
    {Ω A_inv : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ}
    (hΩ_skew : Ωᵀ * narainSplitEta d + narainSplitEta d * Ω = 0)
    (hR : (1 + Ω) * A_inv = 1) (v : Fin d ⊕ Fin d → ℝ) :
    let C := cayleyUnitary Ω A_inv
    Cᵀ * narainSplitEta d * C = narainSplitEta d ∧
      dotProduct (C.mulVec v) ((narainSplitEta d).mulVec (C.mulVec v)) =
        dotProduct v ((narainSplitEta d).mulVec v) := by
  intro C
  have hΩ_star : star Ω * narainSplitEta d + narainSplitEta d * Ω = 0 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hΩ_skew
  have hC_met : Cᵀ * narainSplitEta d * C = narainSplitEta d := by
    simpa [C, cayleyUnitary, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using
      narain_eta_cayley_preserves_metric hΩ_star hR
  refine ⟨hC_met, ?_⟩
  calc dotProduct (C.mulVec v) ((narainSplitEta d).mulVec (C.mulVec v))
      = dotProduct ((narainSplitEta d).mulVec (C.mulVec v)) (C.mulVec v) := dotProduct_comm _ _
    _ = dotProduct (Matrix.vecMul ((narainSplitEta d).mulVec (C.mulVec v)) C) v :=
          Matrix.dotProduct_mulVec _ _ _
    _ = dotProduct (Cᵀ.mulVec ((narainSplitEta d).mulVec (C.mulVec v))) v := by
          rw [Matrix.mulVec_transpose]
    _ = dotProduct v (Cᵀ.mulVec ((narainSplitEta d).mulVec (C.mulVec v))) := dotProduct_comm _ _
    _ = dotProduct v ((Cᵀ * narainSplitEta d * C).mulVec v) := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = dotProduct v ((narainSplitEta d).mulVec v) := by rw [hC_met]

/-- **Split-Charge Lattice Hyperbolic Pairing Compatibility**:
Realifying `SplitCharge d` via `Sum.elim (momentum) (winding)` identifies the matrix pairing
`dotProduct (toRealVec q) ((narainOffDiagEta d).mulVec (toRealVec r))` with
`SplitCharge.hyperbolicPair q r`, and preserves it under any `O(d,d)` Cayley transform. -/
theorem narainOffDiag_preserves_splitCharge_pair {d : ℕ}
    {Ω A_inv : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ}
    (hΩ_skew : Ωᵀ * narainOffDiagEta d + narainOffDiagEta d * Ω = 0)
    (hR : (1 + Ω) * A_inv = 1)
    (q r : Algebraic.Split.SplitCharge d) :
    let toRealVec : Algebraic.Split.SplitCharge d → (Fin d ⊕ Fin d → ℝ) := fun c =>
      Sum.elim (fun i => (c.momentum i : ℝ)) (fun i => (c.winding i : ℝ))
    let C := cayleyUnitary Ω A_inv
    dotProduct (toRealVec q) ((narainOffDiagEta d).mulVec (toRealVec r)) =
        (Algebraic.Split.SplitCharge.hyperbolicPair q r : ℝ) ∧
      dotProduct (C.mulVec (toRealVec q)) ((narainOffDiagEta d).mulVec (C.mulVec (toRealVec r))) =
        (Algebraic.Split.SplitCharge.hyperbolicPair q r : ℝ) := by
  intro toRealVec C
  have hpair :
      dotProduct (toRealVec q) ((narainOffDiagEta d).mulVec (toRealVec r)) =
        (Algebraic.Split.SplitCharge.hyperbolicPair q r : ℝ) := by
    have hmul :
        (narainOffDiagEta d).mulVec (toRealVec r) =
          Sum.elim (fun i => (r.winding i : ℝ)) (fun i => (r.momentum i : ℝ)) := by
      ext x
      rcases x with i | i
      · simp [narainOffDiagEta, Matrix.mulVec, dotProduct, toRealVec, Matrix.fromBlocks_apply₁₁,
          Matrix.fromBlocks_apply₁₂, Matrix.one_apply]
      · simp [narainOffDiagEta, Matrix.mulVec, dotProduct, toRealVec, Matrix.fromBlocks_apply₂₁,
          Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
    rw [hmul]
    simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, toRealVec]
    rw [← Finset.sum_add_distrib]
    simp [Algebraic.Split.SplitCharge.hyperbolicPair]
  have hΩ_star : star Ω * narainOffDiagEta d + narainOffDiagEta d * Ω = 0 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hΩ_skew
  have hC_met : Cᵀ * narainOffDiagEta d * C = narainOffDiagEta d := by
    simpa [C, cayleyUnitary, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using
      narain_eta_cayley_preserves_metric hΩ_star hR
  refine ⟨hpair, ?_⟩
  calc dotProduct (C.mulVec (toRealVec q)) ((narainOffDiagEta d).mulVec (C.mulVec (toRealVec r)))
      = dotProduct ((narainOffDiagEta d).mulVec (C.mulVec (toRealVec r))) (C.mulVec (toRealVec q)) :=
          dotProduct_comm _ _
    _ = dotProduct (Matrix.vecMul ((narainOffDiagEta d).mulVec (C.mulVec (toRealVec r))) C)
          (toRealVec q) := Matrix.dotProduct_mulVec _ _ _
    _ = dotProduct (Cᵀ.mulVec ((narainOffDiagEta d).mulVec (C.mulVec (toRealVec r))))
          (toRealVec q) := by rw [Matrix.mulVec_transpose]
    _ = dotProduct (toRealVec q)
          (Cᵀ.mulVec ((narainOffDiagEta d).mulVec (C.mulVec (toRealVec r)))) :=
          dotProduct_comm _ _
    _ = dotProduct (toRealVec q) ((Cᵀ * narainOffDiagEta d * C).mulVec (toRealVec r)) := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = dotProduct (toRealVec q) ((narainOffDiagEta d).mulVec (toRealVec r)) := by rw [hC_met]
    _ = (Algebraic.Split.SplitCharge.hyperbolicPair q r : ℝ) := hpair

/-- **Master Compatibility Bridge: Cayley-IMSRG + Discrete-Gradient Metriplectic TD-RHB +
`D₂` Symmetry-Adapted Cayley + `SO(2M)` Split-Krein Ozaki + Split-`O(d,d)` Narain +
Plabic–Krein–Yangian–Foldy–Wouthuysen Synthesis**:
Certifies simultaneous structural compatibility across all five repository bridge owners with zero
symbol duplication or proxy surrogates. -/
theorem cayleyImsrg_metriplectic_plabic_krein_compatibility
    {A B : Type*} [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A]
    [Ring B] [StarRing B]
    {P_im Ω_im A_inv_im : A} (hP_im : P_im * P_im = P_im)
    (hΩ_skew_im : star Ω_im = -Ω_im)
    (hL_im : A_inv_im * (1 + Ω_im) = 1) (hR_im : (1 + Ω_im) * A_inv_im = 1)
    (τ_mp : A →+ ℝ) (dH_mp dS_mp J_mp M_mp : A)
    (hJ_E : τ_mp (dH_mp * J_mp) = 0) (hM_E : τ_mp (dH_mp * M_mp) = 0)
    (hJ_S : τ_mp (dS_mp * J_mp) = 0) (hM_S : 0 ≤ τ_mp (dS_mp * M_mp))
    (sys : OperatorAlgebra.SymmetryAdaptedCayleyMetriplectic.D2ParitySignatureSystem A)
    {J_d2 Sigma_x H_d2 R_d2 inv_d2 : A} (τ_d2 : ℝ)
    (hJsq_d2 : J_d2 * J_d2 = 1) (hJstar_d2 : star J_d2 = J_d2)
    (hSig_sq_d2 : Sigma_x * Sigma_x = 1) (hSig_star_d2 : star Sigma_x = Sigma_x)
    (hSig_J_d2 : Sigma_x * J_d2 = J_d2 * Sigma_x)
    (hH_ksym_d2 : OperatorAlgebra.SymmetryAdaptedCayleyMetriplectic.kreinAdjoint J_d2 H_d2 = H_d2)
    (hH_ph_d2 : Sigma_x * H_d2 * Sigma_x = -H_d2)
    (hR_idem_d2 : R_d2 * R_d2 = R_d2) (hR_star_d2 : star R_d2 = R_d2)
    (hR_ph_d2 : Sigma_x * R_d2 * Sigma_x = 1 - R_d2) (hR_J_d2 : J_d2 * R_d2 = R_d2 * J_d2)
    (hSJ_d2 : OperatorAlgebra.SymmetryAdaptedCayleyMetriplectic.CommutesWithD2Parity sys J_d2)
    (hSH_d2 : OperatorAlgebra.SymmetryAdaptedCayleyMetriplectic.CommutesWithD2Parity sys H_d2)
    (hSR_d2 : OperatorAlgebra.SymmetryAdaptedCayleyMetriplectic.CommutesWithD2Parity sys R_d2)
    (hL_d2 : inv_d2 * (1 + (τ_d2 / 2 : ℝ) •
      OperatorAlgebra.SymmetryAdaptedCayleyMetriplectic.coolingGenerator R_d2
        (OperatorAlgebra.SymmetryAdaptedCayleyMetriplectic.evenizeByFundamentalSymmetry J_d2 H_d2)) = 1)
    (hR_inv_d2 : (1 + (τ_d2 / 2 : ℝ) •
      OperatorAlgebra.SymmetryAdaptedCayleyMetriplectic.coolingGenerator R_d2
        (OperatorAlgebra.SymmetryAdaptedCayleyMetriplectic.evenizeByFundamentalSymmetry J_d2 H_d2)) * inv_d2 = 1)
    {n_rhb : ℕ} {J_rhb R_rhb H_rhb invC_rhb invP_rhb : SuperGrassmannian.NambuMat n_rhb} (τ_rhb : ℝ)
    (hJsq_rhb : J_rhb * J_rhb = 1) (hJsym_rhb : J_rhbᵀ = J_rhb)
    (hR_rhb : Physics.HfbOrthogonalGrassmannian.IsHfbProjector R_rhb)
    (hH_rhb : Physics.HfbOrthogonalGrassmannian.IsHfbHamiltonian H_rhb)
    (hR_ksym_rhb : OperatorAlgebra.SymmetryAdaptedCayleyMetriplectic.kreinAdjoint J_rhb R_rhb = R_rhb)
    (hH_ksym_rhb : OperatorAlgebra.SymmetryAdaptedCayleyMetriplectic.kreinAdjoint J_rhb H_rhb = H_rhb)
    (hRJ_rhb : R_rhb * J_rhb = J_rhb * R_rhb)
    (hσJ_rhb : Physics.HfbOrthogonalGrassmannian.sigmaX n_rhb * J_rhb =
        J_rhb * Physics.HfbOrthogonalGrassmannian.sigmaX n_rhb ∨
      Physics.HfbOrthogonalGrassmannian.sigmaX n_rhb * J_rhb =
        -J_rhb * Physics.HfbOrthogonalGrassmannian.sigmaX n_rhb)
    (hCL_rhb : invC_rhb * (1 + (τ_rhb / 2 : ℝ) •
      TDRHBSplitKreinOzakiBridge.omegaComm J_rhb
        (OperatorAlgebra.SymmetryAdaptedCayleyMetriplectic.comm R_rhb H_rhb)) = 1)
    (hCR_rhb : (1 + (τ_rhb / 2 : ℝ) •
      TDRHBSplitKreinOzakiBridge.omegaComm J_rhb
        (OperatorAlgebra.SymmetryAdaptedCayleyMetriplectic.comm R_rhb H_rhb)) * invC_rhb = 1)
    (hPL_rhb : invP_rhb * (1 + (τ_rhb / 2 : ℝ) •
      TDRHBSplitKreinOzakiBridge.omegaComm J_rhb
        (OperatorAlgebra.SymmetryAdaptedCayleyMetriplectic.comm R_rhb H_rhb) +
      (1 / 3 : ℝ) • (((τ_rhb / 2 : ℝ) •
        TDRHBSplitKreinOzakiBridge.omegaComm J_rhb
          (OperatorAlgebra.SymmetryAdaptedCayleyMetriplectic.comm R_rhb H_rhb)) *
        ((τ_rhb / 2 : ℝ) •
          TDRHBSplitKreinOzakiBridge.omegaComm J_rhb
            (OperatorAlgebra.SymmetryAdaptedCayleyMetriplectic.comm R_rhb H_rhb)))) = 1)
    (hPR_rhb : (1 + (τ_rhb / 2 : ℝ) •
      TDRHBSplitKreinOzakiBridge.omegaComm J_rhb
        (OperatorAlgebra.SymmetryAdaptedCayleyMetriplectic.comm R_rhb H_rhb) +
      (1 / 3 : ℝ) • (((τ_rhb / 2 : ℝ) •
        TDRHBSplitKreinOzakiBridge.omegaComm J_rhb
          (OperatorAlgebra.SymmetryAdaptedCayleyMetriplectic.comm R_rhb H_rhb)) *
        ((τ_rhb / 2 : ℝ) •
          TDRHBSplitKreinOzakiBridge.omegaComm J_rhb
            (OperatorAlgebra.SymmetryAdaptedCayleyMetriplectic.comm R_rhb H_rhb)))) * invP_rhb = 1)
    {d_nar : ℕ} {Ω_nar A_inv_nar : Matrix (Fin d_nar ⊕ Fin d_nar) (Fin d_nar ⊕ Fin d_nar) ℝ}
    (hΩ_nar : Ω_narᵀ * narainSplitEta d_nar + narainSplitEta d_nar * Ω_nar = 0)
    (hR_nar : (1 + Ω_nar) * A_inv_nar = 1)
    (v_nar : Fin d_nar ⊕ Fin d_nar → ℝ)
    (n_tow : ℕ)
    (X_tow S_tow K_tow : OperatorAlgebra.PeirceSpine.MetriplecticCausalPlabicKreinYangianPoset.OpMatTower B n_tow)
    (S₀ K₀ : B) (hS₀ : star S₀ = S₀) (hK₀ : star K₀ = -K₀)
    (wBar dw g u v theta eta t_pk : ℝ) :
    (star (cayleyUnitary Ω_im A_inv_im) * cayleyUnitary Ω_im A_inv_im = 1 ∧
      P_im * (peirceOd P_im Ω_im * peirceOd P_im Ω_im) =
        (peirceOd P_im Ω_im * peirceOd P_im Ω_im) * P_im ∧
      τ_mp (dH_mp * (J_mp + M_mp)) = 0 ∧
      0 ≤ τ_mp (dS_mp * (J_mp + M_mp))) ∧
    (let H_even := OperatorAlgebra.SymmetryAdaptedCayleyMetriplectic.evenizeByFundamentalSymmetry J_d2 H_d2
     let Ω_cool := OperatorAlgebra.SymmetryAdaptedCayleyMetriplectic.coolingGenerator R_d2 H_even
     let C := OperatorAlgebra.SymmetryAdaptedCayleyMetriplectic.cayleyCoolingStep τ_d2 Ω_cool inv_d2
     let R_next := C * R_d2 * star C
     OperatorAlgebra.SymmetryAdaptedCayleyMetriplectic.CommutesWithD2Parity sys R_next ∧
       R_next * R_next = R_next ∧ Sigma_x * R_next * Sigma_x = 1 - R_next) ∧
    (let Ω_comm := TDRHBSplitKreinOzakiBridge.omegaComm J_rhb
       (OperatorAlgebra.SymmetryAdaptedCayleyMetriplectic.comm R_rhb H_rhb)
     (H_rhb * OperatorAlgebra.SymmetryAdaptedCayleyMetriplectic.comm Ω_comm R_rhb).trace =
       -SuperGrassmannian.frobInner Ω_comm Ω_comm ∧
     (H_rhb * OperatorAlgebra.SymmetryAdaptedCayleyMetriplectic.comm Ω_comm R_rhb).trace ≤ 0) ∧
    (let C_nar := cayleyUnitary Ω_nar A_inv_nar
     C_narᵀ * narainSplitEta d_nar * C_nar = narainSplitEta d_nar ∧
       dotProduct (C_nar.mulVec v_nar) ((narainSplitEta d_nar).mulVec (C_nar.mulVec v_nar)) =
         dotProduct v_nar ((narainSplitEta d_nar).mulVec v_nar)) ∧
    (OperatorAlgebra.PeirceSpine.MetriplecticCausalPlabicKreinYangianPoset.gramianOut S₀ K₀ -
       OperatorAlgebra.PeirceSpine.MetriplecticCausalPlabicKreinYangianPoset.gramianIn S₀ K₀ =
       -(OperatorAlgebra.PeirceSpine.comm S₀ K₀ +
         OperatorAlgebra.PeirceSpine.comm S₀ K₀) ∧
     OperatorAlgebra.PeirceSpine.MetriplecticCausalPlabicKreinYangianPoset.towerKreinJ B n_tow *
       OperatorAlgebra.PeirceSpine.MetriplecticCausalPlabicKreinYangianPoset.towerKreinJ B n_tow =
       (1 : OperatorAlgebra.PeirceSpine.MetriplecticCausalPlabicKreinYangianPoset.OpMatTower B (n_tow + 1)) ∧
     OperatorAlgebra.PeirceSpine.anticomm
       (OperatorAlgebra.PeirceSpine.MetriplecticCausalPlabicKreinYangianPoset.towerParaK B n_tow)
       (OperatorAlgebra.PeirceSpine.MetriplecticCausalPlabicKreinYangianPoset.towerKreinLift n_tow X_tow) = 0 ∧
     OperatorAlgebra.PeirceSpine.MetriplecticCausalPlabicKreinYangianPoset.chiralDiracBlock S_tow K_tow *
       OperatorAlgebra.PeirceSpine.MetriplecticCausalPlabicKreinYangianPoset.chiralDiracBlock S_tow K_tow =
       !![OperatorAlgebra.PeirceSpine.MetriplecticCausalPlabicKreinYangianPoset.gramianOut S_tow K_tow, 0;
          0, OperatorAlgebra.PeirceSpine.MetriplecticCausalPlabicKreinYangianPoset.gramianIn S_tow K_tow] ∧
     (OperatorAlgebra.PeirceSpine.MetriplecticCausalPlabicKreinYangianPoset.kreinMetric4 :
         Matrix (Fin 4) (Fin 4) ℝ) *
       (OperatorAlgebra.PeirceSpine.MetriplecticCausalPlabicKreinYangianPoset.kreinHopfGenerator wBar dw g)ᵀ *
       OperatorAlgebra.PeirceSpine.MetriplecticCausalPlabicKreinYangianPoset.kreinMetric4 =
       -OperatorAlgebra.PeirceSpine.MetriplecticCausalPlabicKreinYangianPoset.kreinHopfGenerator wBar dw g ∧
     OperatorAlgebra.PeirceSpine.MetriplecticCausalPlabicKreinYangianPoset.kreinCrashNilpotent dw *
       OperatorAlgebra.PeirceSpine.MetriplecticCausalPlabicKreinYangianPoset.kreinCrashNilpotent dw = 0 ∧
     (u - v) • OperatorAlgebra.PeirceSpine.comm
       (OperatorAlgebra.PeirceSpine.MetriplecticCausalPlabicKreinYangianPoset.laxBlockB eta)
       (OperatorAlgebra.PeirceSpine.MetriplecticCausalPlabicKreinYangianPoset.laxBlockC eta) =
       eta • (OperatorAlgebra.PeirceSpine.MetriplecticCausalPlabicKreinYangianPoset.laxBlockA u theta eta *
           OperatorAlgebra.PeirceSpine.MetriplecticCausalPlabicKreinYangianPoset.laxBlockD v theta eta -
         OperatorAlgebra.PeirceSpine.MetriplecticCausalPlabicKreinYangianPoset.laxBlockA v theta eta *
           OperatorAlgebra.PeirceSpine.MetriplecticCausalPlabicKreinYangianPoset.laxBlockD u theta eta) ∧
     (1 - t_pk • OperatorAlgebra.PeirceSpine.MetriplecticCausalPlabicKreinYangianPoset.kreinCrashNilpotent dw) *
       OperatorAlgebra.PeirceSpine.MetriplecticCausalPlabicKreinYangianPoset.diracKreinA *
       (1 + t_pk • OperatorAlgebra.PeirceSpine.MetriplecticCausalPlabicKreinYangianPoset.kreinCrashNilpotent dw) =
       OperatorAlgebra.PeirceSpine.MetriplecticCausalPlabicKreinYangianPoset.diracKreinA +
         (2 * dw * t_pk) • OperatorAlgebra.PeirceSpine.MetriplecticCausalPlabicKreinYangianPoset.diracKreinVelocity +
         (2 * dw * t_pk ^ 2) • OperatorAlgebra.PeirceSpine.MetriplecticCausalPlabicKreinYangianPoset.kreinCrashNilpotent dw) := by
  have hU_im := cayley_unitary_star_eq_one hΩ_skew_im hL_im hR_im
    (OperatorAlgebra.SymmetryAdaptedCayleyMetriplectic.cayleyTransform_comm_inv hL_im hR_im)
  have hOd_im := imsrg_wegner_od_sq_comm (X := Ω_im) hP_im
  have hE_mp := discrete_metriplectic_energy_conserved τ_mp dH_mp J_mp M_mp hJ_E hM_E
  have hS_mp := discrete_metriplectic_entropy_nonneg τ_mp dS_mp J_mp M_mp hJ_S hM_S
  have hd2 := OperatorAlgebra.SymmetryAdaptedCayleyMetriplectic.cayley_metriplectic_d2_coset_one_step sys τ_d2
    hJsq_d2 hJstar_d2 hSig_sq_d2 hSig_star_d2 hSig_J_d2 hH_ksym_d2 hH_ph_d2
    hR_idem_d2 hR_star_d2 hR_ph_d2 hR_J_d2 hSJ_d2 hSH_d2 hSR_d2 hL_d2 hR_inv_d2
  have hrhb := TDRHBSplitKreinOzakiBridge.tdrhb_so2m_splitKrein_cayley_and_pade22_bridge τ_rhb
    hJsq_rhb hJsym_rhb hR_rhb hH_rhb hR_ksym_rhb hH_ksym_rhb hRJ_rhb hσJ_rhb
    hCL_rhb hCR_rhb hPL_rhb hPR_rhb
  have hnar := narainSplit_cayley_preserves_metric_and_charge hΩ_nar hR_nar v_nar
  have htow := Canonical.MetriplecticCausalPlabicKreinYangianBridge.canonical_tensor_tower_and_metriplectic_krein_synthesis
    n_tow X_tow S_tow K_tow S₀ K₀ hS₀ hK₀
  have hpk := Canonical.MetriplecticCausalPlabicKreinYangianBridge.canonical_plabic_krein_yangian_fw_synthesis
    wBar dw g u v theta eta t_pk
  refine ⟨⟨hU_im.1, hOd_im, hE_mp, hS_mp⟩,
    ⟨hd2.2.2.2.2.1, hd2.2.2.2.2.2.1, hd2.2.2.2.2.2.2.2.1⟩,
    hrhb.2.2,
    hnar,
    ⟨htow.2.2, htow.1.1, htow.1.2.2.2.1, htow.1.2.2.2.2.2,
     hpk.1.1, hpk.1.2.2.1, hpk.2.1.1, hpk.2.2.1⟩⟩

end SplitOddNarainAndPlabicKreinBridge

end InfoGeometry.Nuclear.CayleyImsrgDiscreteMetriplecticBridge
