/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare
import InfoGeometry.Canonical.Drazin
import InfoGeometry.Physics.CovariantSouriauPoincarePairing
import InfoGeometry.Physics.BakamjianThomasDiracBridge
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Erlangen Nuclear Spacetime Bridge

Generalized, repository-native formalization reusing
`InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare.TripotentFrame`
and `InfoGeometry.Canonical.Drazin.IsDrazinInverse`:

1. **Poincaré & Pauli–Lubanski Covariance (`PoincarePauliLubanski`)**:
   Full `x`, `y`, and `z` Lorentz boost covariance of the Pauli–Lubanski vector,
   invariance of `P²` and `W²`, rest-frame and cranked-`z` Casimir evaluations,
   and uniqueness of the nonnegative effective spin `effectiveSpin`.
2. **5-Graded Tripotent Filtration (`FiveGradedSuperPoincare`)**:
   Reuses `TripotentFrame`: completeness of the 5-grade resolution, `g₊₁ * g₊₁ ⊆ g₊₂`,
   `{g₊₁, g₊₁} ⊆ g₊₂`, `g₊₂` nilpotency and centrality over `g₊₁`, and `g₀` subalgebra closure.
3. **Rectangular Berezinian Schur Factorization & Pauli Barrier**:
   Generalizes `L * M * R = diag(A - B D⁻¹ C, D)` to arbitrary finite index types
   `ι, κ` over any unital ring `R`, plus the logarithmic potential split and strict
   positivity of the Pauli barrier `-ln(r(1-r))` on `(0, 1)`.
4. **Krein–Drazin Core Isolation (`KreinAndDrazinCoreIsolation`)**:
   Reuses `IsDrazinInverse`: proves zero radial leakage `Q * (C * R * C#) = 0` and
   `(C * R * C#) * Q = 0` for the Cayley rotor `C = (1 - G) * (1 + G)⁻¹` on `im(P_core)`.
5. **Souriau Momentum Map & Grand Potential (`SouriauMomentumMap`)**:
   Generalized `Fin n` pairing plus the `Fin 6` nuclear `(E, Jx, Jy, Jz, Z, N)` specialization
   and Massieu free-energy identity.
6. **Covariant `iso(3,1)` Souriau–Poincaré Bridge (`CovariantSouriauPoincareBridge`)**:
   Reuses `InfoGeometry.Physics.CovariantSouriauPoincarePairing`: bridges the Lorentz-invariant
   Poincaré Lie-algebra pairing `⟨ζ, Q⟩ + α_p Z + α_n N` directly to `souriauPair`,
   `souriauVec`, `nuclearMomentumMap`, `souriau_pairing_eq_grand_potential`, and
   `souriau_massieu_free_energy`, together with future-directed timelike preservation and
   arbitrary `IsLorentzMatrix` / `IsProperOrthochronousLorentz` boost invariance.
7. **Dirac Polar Split, Non-Compact No-Go & Bakamjian–Thomas Bridge (`DiracBakamjianThomasBridge`)**:
   Reuses `InfoGeometry.Physics.BakamjianThomasDiracBridge`: records and bridges the classical
   no-go theorems for finite-dimensional nontrivial unitary representations of non-compact
   `SL(2,ℂ)` and `ISO⁺(3,1)`, the `4 × 4` Dirac square-root factorization and polar-split
   sheet idempotents, the Bakamjian–Thomas `iso(3,1)` closure and Casimirs `P² = M_inv²`
   and `W² = -M_inv² j²` on `SmoothMomentumSpinor` (`C^∞(ℝ³, ℂ²)`), and the exact bridges to
   `pauliLubanski J (fun i => -K i) P` and `effectiveSpin_spec`.
-/

set_option autoImplicit false

namespace InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge

open scoped BigOperators Matrix
open InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare
open InfoGeometry.Canonical.Drazin

-- ============================================================================
-- Section 1: Poincaré & Pauli–Lubanski Covariance (x, y, z Boosts)
-- ============================================================================

section PoincarePauliLubanski

def dot3 (u v : Fin 3 → ℝ) : ℝ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

def minkDot (a b : Fin 4 → ℝ) : ℝ :=
  a 0 * b 0 - a 1 * b 1 - a 2 * b 2 - a 3 * b 3

def pauliLubanski (J K : Fin 3 → ℝ) (P : Fin 4 → ℝ) : Fin 4 → ℝ
  | 0 => P 1 * J 0 + P 2 * J 1 + P 3 * J 2
  | 1 => P 0 * J 0 + (P 3 * K 1 - P 2 * K 2)
  | 2 => P 0 * J 1 + (P 1 * K 2 - P 3 * K 0)
  | 3 => P 0 * J 2 + (P 2 * K 0 - P 1 * K 1)

def boostXVec (c s : ℝ) (P : Fin 4 → ℝ) : Fin 4 → ℝ
  | 0 => c * P 0 - s * P 1
  | 1 => -s * P 0 + c * P 1
  | 2 => P 2
  | 3 => P 3

def boostXJ (c s : ℝ) (J K : Fin 3 → ℝ) : Fin 3 → ℝ
  | 0 => J 0
  | 1 => c * J 1 + s * K 2
  | 2 => c * J 2 - s * K 1

def boostXK (c s : ℝ) (J K : Fin 3 → ℝ) : Fin 3 → ℝ
  | 0 => K 0
  | 1 => c * K 1 - s * J 2
  | 2 => c * K 2 + s * J 1

def boostYVec (c s : ℝ) (P : Fin 4 → ℝ) : Fin 4 → ℝ
  | 0 => c * P 0 - s * P 2
  | 1 => P 1
  | 2 => -s * P 0 + c * P 2
  | 3 => P 3

def boostYJ (c s : ℝ) (J K : Fin 3 → ℝ) : Fin 3 → ℝ
  | 0 => c * J 0 - s * K 2
  | 1 => J 1
  | 2 => c * J 2 + s * K 0

def boostYK (c s : ℝ) (J K : Fin 3 → ℝ) : Fin 3 → ℝ
  | 0 => c * K 0 + s * J 2
  | 1 => K 1
  | 2 => c * K 2 - s * J 0

def boostZVec (c s : ℝ) (P : Fin 4 → ℝ) : Fin 4 → ℝ
  | 0 => c * P 0 - s * P 3
  | 1 => P 1
  | 2 => P 2
  | 3 => -s * P 0 + c * P 3

def boostZJ (c s : ℝ) (J K : Fin 3 → ℝ) : Fin 3 → ℝ
  | 0 => c * J 0 + s * K 1
  | 1 => c * J 1 - s * K 0
  | 2 => J 2

def boostZK (c s : ℝ) (J K : Fin 3 → ℝ) : Fin 3 → ℝ
  | 0 => c * K 0 - s * J 1
  | 1 => c * K 1 + s * J 0
  | 2 => K 2

theorem pauliLubanski_orth_momentum (J K : Fin 3 → ℝ) (P : Fin 4 → ℝ) :
    minkDot (pauliLubanski J K P) P = 0 := by
  unfold minkDot pauliLubanski
  ring

theorem pauliLubanski_rest_casimirs (m : ℝ) (J K : Fin 3 → ℝ) :
    let P : Fin 4 → ℝ := fun i => if i = 0 then m else 0
    minkDot P P = m ^ 2 ∧
    minkDot (pauliLubanski J K P) (pauliLubanski J K P) = -(m ^ 2 * dot3 J J) := by
  intro P
  constructor
  · unfold minkDot P; simp; ring
  · unfold minkDot pauliLubanski dot3 P; simp; ring

theorem pauliLubanski_boostX_covariant (c s : ℝ) (hcs : c ^ 2 - s ^ 2 = 1)
    (J K : Fin 3 → ℝ) (P : Fin 4 → ℝ) :
    pauliLubanski (boostXJ c s J K) (boostXK c s J K) (boostXVec c s P) =
      boostXVec c s (pauliLubanski J K P) := by
  ext i
  fin_cases i <;> simp [pauliLubanski, boostXJ, boostXK, boostXVec]
  · ring
  · ring
  · calc (c * P 0 - s * P 1) * (c * J 1 + s * K 2) +
          ((-(s * P 0) + c * P 1) * (c * K 2 + s * J 1) - P 3 * K 0)
        = (c ^ 2 - s ^ 2) * (P 0 * J 1 + P 1 * K 2) - P 3 * K 0 := by ring
      _ = P 0 * J 1 + (P 1 * K 2 - P 3 * K 0) := by rw [hcs]; ring
  · calc (c * P 0 - s * P 1) * (c * J 2 - s * K 1) +
          (P 2 * K 0 - (-(s * P 0) + c * P 1) * (c * K 1 - s * J 2))
        = (c ^ 2 - s ^ 2) * (P 0 * J 2 - P 1 * K 1) + P 2 * K 0 := by ring
      _ = P 0 * J 2 + (P 2 * K 0 - P 1 * K 1) := by rw [hcs]; ring

theorem pauliLubanski_boostY_covariant (c s : ℝ) (hcs : c ^ 2 - s ^ 2 = 1)
    (J K : Fin 3 → ℝ) (P : Fin 4 → ℝ) :
    pauliLubanski (boostYJ c s J K) (boostYK c s J K) (boostYVec c s P) =
      boostYVec c s (pauliLubanski J K P) := by
  ext i
  fin_cases i <;> simp [pauliLubanski, boostYJ, boostYK, boostYVec]
  · ring
  · calc (c * P 0 - s * P 2) * (c * J 0 - s * K 2) +
          (P 3 * K 1 - (-(s * P 0) + c * P 2) * (c * K 2 - s * J 0))
        = (c ^ 2 - s ^ 2) * (P 0 * J 0 - P 2 * K 2) + P 3 * K 1 := by ring
      _ = P 0 * J 0 + (P 3 * K 1 - P 2 * K 2) := by rw [hcs]; ring
  · ring
  · calc (c * P 0 - s * P 2) * (c * J 2 + s * K 0) +
          ((-(s * P 0) + c * P 2) * (c * K 0 + s * J 2) - P 1 * K 1)
        = (c ^ 2 - s ^ 2) * (P 0 * J 2 + P 2 * K 0) - P 1 * K 1 := by ring
      _ = P 0 * J 2 + (P 2 * K 0 - P 1 * K 1) := by rw [hcs]; ring

theorem pauliLubanski_boostZ_covariant (c s : ℝ) (hcs : c ^ 2 - s ^ 2 = 1)
    (J K : Fin 3 → ℝ) (P : Fin 4 → ℝ) :
    pauliLubanski (boostZJ c s J K) (boostZK c s J K) (boostZVec c s P) =
      boostZVec c s (pauliLubanski J K P) := by
  ext i
  fin_cases i <;> simp [pauliLubanski, boostZJ, boostZK, boostZVec]
  · ring
  · calc (c * P 0 - s * P 3) * (c * J 0 + s * K 1) +
          ((-(s * P 0) + c * P 3) * (c * K 1 + s * J 0) - P 2 * K 2)
        = (c ^ 2 - s ^ 2) * (P 0 * J 0 + P 3 * K 1) - P 2 * K 2 := by ring
      _ = P 0 * J 0 + (P 3 * K 1 - P 2 * K 2) := by rw [hcs]; ring
  · calc (c * P 0 - s * P 3) * (c * J 1 - s * K 0) +
          (P 1 * K 2 - (-(s * P 0) + c * P 3) * (c * K 0 - s * J 1))
        = (c ^ 2 - s ^ 2) * (P 0 * J 1 - P 3 * K 0) + P 1 * K 2 := by ring
      _ = P 0 * J 1 + (P 1 * K 2 - P 3 * K 0) := by rw [hcs]; ring
  · ring

theorem minkDot_boostX_invariant (c s : ℝ) (hcs : c ^ 2 - s ^ 2 = 1) (a b : Fin 4 → ℝ) :
    minkDot (boostXVec c s a) (boostXVec c s b) = minkDot a b := by
  unfold minkDot boostXVec
  calc (c * a 0 - s * a 1) * (c * b 0 - s * b 1) -
       (-s * a 0 + c * a 1) * (-s * b 0 + c * b 1) - a 2 * b 2 - a 3 * b 3
      = (c ^ 2 - s ^ 2) * (a 0 * b 0 - a 1 * b 1) - a 2 * b 2 - a 3 * b 3 := by ring
    _ = a 0 * b 0 - a 1 * b 1 - a 2 * b 2 - a 3 * b 3 := by rw [hcs]; ring

theorem minkDot_boostY_invariant (c s : ℝ) (hcs : c ^ 2 - s ^ 2 = 1) (a b : Fin 4 → ℝ) :
    minkDot (boostYVec c s a) (boostYVec c s b) = minkDot a b := by
  unfold minkDot boostYVec
  calc (c * a 0 - s * a 2) * (c * b 0 - s * b 2) - a 1 * b 1 -
       (-s * a 0 + c * a 2) * (-s * b 0 + c * b 2) - a 3 * b 3
      = (c ^ 2 - s ^ 2) * (a 0 * b 0 - a 2 * b 2) - a 1 * b 1 - a 3 * b 3 := by ring
    _ = a 0 * b 0 - a 1 * b 1 - a 2 * b 2 - a 3 * b 3 := by rw [hcs]; ring

theorem minkDot_boostZ_invariant (c s : ℝ) (hcs : c ^ 2 - s ^ 2 = 1) (a b : Fin 4 → ℝ) :
    minkDot (boostZVec c s a) (boostZVec c s b) = minkDot a b := by
  unfold minkDot boostZVec
  calc (c * a 0 - s * a 3) * (c * b 0 - s * b 3) - a 1 * b 1 - a 2 * b 2 -
       (-s * a 0 + c * a 3) * (-s * b 0 + c * b 3)
      = (c ^ 2 - s ^ 2) * (a 0 * b 0 - a 3 * b 3) - a 1 * b 1 - a 2 * b 2 := by ring
    _ = a 0 * b 0 - a 1 * b 1 - a 2 * b 2 - a 3 * b 3 := by rw [hcs]; ring

theorem casimirs_boostX_invariant (c s : ℝ) (hcs : c ^ 2 - s ^ 2 = 1)
    (J K : Fin 3 → ℝ) (P : Fin 4 → ℝ) :
    let P' := boostXVec c s P
    let W' := pauliLubanski (boostXJ c s J K) (boostXK c s J K) P'
    minkDot P' P' = minkDot P P ∧
    minkDot W' W' = minkDot (pauliLubanski J K P) (pauliLubanski J K P) := by
  intro P' W'
  refine ⟨minkDot_boostX_invariant c s hcs P P, ?_⟩
  dsimp [W', P']
  rw [pauliLubanski_boostX_covariant c s hcs J K P]
  exact minkDot_boostX_invariant c s hcs _ _

theorem casimirs_boostY_invariant (c s : ℝ) (hcs : c ^ 2 - s ^ 2 = 1)
    (J K : Fin 3 → ℝ) (P : Fin 4 → ℝ) :
    let P' := boostYVec c s P
    let W' := pauliLubanski (boostYJ c s J K) (boostYK c s J K) P'
    minkDot P' P' = minkDot P P ∧
    minkDot W' W' = minkDot (pauliLubanski J K P) (pauliLubanski J K P) := by
  intro P' W'
  refine ⟨minkDot_boostY_invariant c s hcs P P, ?_⟩
  dsimp [W', P']
  rw [pauliLubanski_boostY_covariant c s hcs J K P]
  exact minkDot_boostY_invariant c s hcs _ _

theorem casimirs_boostZ_invariant (c s : ℝ) (hcs : c ^ 2 - s ^ 2 = 1)
    (J K : Fin 3 → ℝ) (P : Fin 4 → ℝ) :
    let P' := boostZVec c s P
    let W' := pauliLubanski (boostZJ c s J K) (boostZK c s J K) P'
    minkDot P' P' = minkDot P P ∧
    minkDot W' W' = minkDot (pauliLubanski J K P) (pauliLubanski J K P) := by
  intro P' W'
  refine ⟨minkDot_boostZ_invariant c s hcs P P, ?_⟩
  dsimp [W', P']
  rw [pauliLubanski_boostZ_covariant c s hcs J K P]
  exact minkDot_boostZ_invariant c s hcs _ _

theorem pauliLubanski_cranked_z_state (E Px Jz Kx : ℝ) :
    let P : Fin 4 → ℝ := ![E, Px, 0, 0]
    let J : Fin 3 → ℝ := ![0, 0, Jz]
    let K : Fin 3 → ℝ := ![Kx, 0, 0]
    let W := pauliLubanski J K P
    W = ![0, 0, 0, E * Jz] ∧
    minkDot W P = 0 ∧
    minkDot P P = E ^ 2 - Px ^ 2 ∧
    minkDot W W = -(E * Jz) ^ 2 := by
  intro P J K W
  have hW : W = ![0, 0, 0, E * Jz] := by
    ext i
    fin_cases i <;> simp [W, pauliLubanski, P, J, K]
  refine ⟨hW, pauliLubanski_orth_momentum J K P, ?_, ?_⟩
  · simp [minkDot, P]; ring
  · rw [hW]; simp [minkDot]; ring

noncomputable def effectiveSpin (lam : ℝ) : ℝ :=
  (-1 + Real.sqrt (1 + 4 * lam)) / 2

theorem effectiveSpin_spec {lam : ℝ} (hlam : 0 ≤ lam) :
    0 ≤ effectiveSpin lam ∧
    effectiveSpin lam * (effectiveSpin lam + 1) = lam ∧
    ∀ s : ℝ, 0 ≤ s → s * (s + 1) = lam → s = effectiveSpin lam := by
  have hd : 0 ≤ 1 + 4 * lam := by linarith [hlam]
  have hsq : Real.sqrt (1 + 4 * lam) ^ 2 = 1 + 4 * lam := Real.sq_sqrt hd
  have hsqrt_ge : 1 ≤ Real.sqrt (1 + 4 * lam) := by
    have hnn : 0 ≤ Real.sqrt (1 + 4 * lam) := Real.sqrt_nonneg _
    nlinarith
  refine ⟨by unfold effectiveSpin; linarith, ?_, ?_⟩
  · unfold effectiveSpin; nlinarith [hsq]
  · intro s hs hse
    unfold effectiveSpin
    have hfac : (2 * s + 1) ^ 2 = Real.sqrt (1 + 4 * lam) ^ 2 := by
      rw [hsq]; nlinarith
    have h2s : 0 ≤ 2 * s + 1 := by linarith
    have hrt : 0 ≤ Real.sqrt (1 + 4 * lam) := Real.sqrt_nonneg _
    nlinarith

end PoincarePauliLubanski

-- ============================================================================
-- Section 2: 5-Graded Tripotent Filtration (Reusing Repo `TripotentFrame`)
-- ============================================================================

section FiveGradedSuperPoincare

variable {A : Type*} [Ring A] (F : TripotentFrame A)

private lemma hP0_idem : F.P0 * F.P0 = F.P0 := by
  unfold TripotentFrame.P0
  calc (1 - F.Pp - F.Pm) * (1 - F.Pp - F.Pm)
      = 1 - 2 * F.Pp - 2 * F.Pm + F.Pp * F.Pp + F.Pm * F.Pm + F.Pp * F.Pm + F.Pm * F.Pp := by
          noncomm_ring
    _ = 1 - F.Pp - F.Pm := by rw [F.hpp, F.hmm, F.hpm, F.hmp]; noncomm_ring

private lemma hPp_P0 : F.Pp * F.P0 = 0 := by
  unfold TripotentFrame.P0
  calc F.Pp * (1 - F.Pp - F.Pm) = F.Pp - F.Pp * F.Pp - F.Pp * F.Pm := by noncomm_ring
    _ = 0 := by rw [F.hpp, F.hpm]; noncomm_ring

private lemma hP0_Pp : F.P0 * F.Pp = 0 := by
  unfold TripotentFrame.P0
  calc (1 - F.Pp - F.Pm) * F.Pp = F.Pp - F.Pp * F.Pp - F.Pm * F.Pp := by noncomm_ring
    _ = 0 := by rw [F.hpp, F.hmp]; noncomm_ring

private lemma hPm_P0 : F.Pm * F.P0 = 0 := by
  unfold TripotentFrame.P0
  calc F.Pm * (1 - F.Pp - F.Pm) = F.Pm - F.Pm * F.Pp - F.Pm * F.Pm := by noncomm_ring
    _ = 0 := by rw [F.hmp, F.hmm]; noncomm_ring

private lemma hP0_Pm : F.P0 * F.Pm = 0 := by
  unfold TripotentFrame.P0
  calc (1 - F.Pp - F.Pm) * F.Pm = F.Pm - F.Pp * F.Pm - F.Pm * F.Pm := by noncomm_ring
    _ = 0 := by rw [F.hpm, F.hmm]; noncomm_ring

theorem five_grade_resolution_eq (X : A) :
    F.gradeM2 X + F.gradeM1 X + F.grade0 X + F.gradeP1 X + F.gradeP2 X = X := by
  unfold TripotentFrame.gradeM2 TripotentFrame.gradeM1 TripotentFrame.grade0
    TripotentFrame.gradeP1 TripotentFrame.gradeP2
  calc F.Pm * X * F.Pp + (F.P0 * X * F.Pp + F.Pm * X * F.P0) +
        (F.Pp * X * F.Pp + F.P0 * X * F.P0 + F.Pm * X * F.Pm) +
        (F.Pp * X * F.P0 + F.P0 * X * F.Pm) + F.Pp * X * F.Pm
      = (F.Pp + F.P0 + F.Pm) * X * (F.Pp + F.P0 + F.Pm) := by noncomm_ring
    _ = 1 * X * 1 := by
          have hs : F.Pp + F.P0 + F.Pm = 1 := by unfold TripotentFrame.P0; abel
          rw [hs]
    _ = X := by noncomm_ring

theorem gradeP1_mul_gradeP1_eq_gradeP2 (X Y : A) :
    F.gradeP1 X * F.gradeP1 Y = F.gradeP2 (X * F.P0 * Y) := by
  unfold TripotentFrame.gradeP1 TripotentFrame.gradeP2
  calc (F.Pp * X * F.P0 + F.P0 * X * F.Pm) * (F.Pp * Y * F.P0 + F.P0 * Y * F.Pm)
      = F.Pp * X * (F.P0 * F.Pp) * Y * F.P0 +
        F.Pp * X * (F.P0 * F.P0) * Y * F.Pm +
        F.P0 * X * (F.Pm * F.Pp) * Y * F.P0 +
        F.P0 * X * (F.Pm * F.P0) * Y * F.Pm := by noncomm_ring
    _ = F.Pp * (X * F.P0 * Y) * F.Pm := by
          rw [hP0_Pp F, hP0_idem F, F.hmp, hPm_P0 F]; simp [mul_assoc]

theorem gradeP1_anticomm_eq_gradeP2 (Q₁ Q₂ : A) :
    F.gradeP1 Q₁ * F.gradeP1 Q₂ + F.gradeP1 Q₂ * F.gradeP1 Q₁ =
      F.gradeP2 (Q₁ * F.P0 * Q₂ + Q₂ * F.P0 * Q₁) := by
  rw [gradeP1_mul_gradeP1_eq_gradeP2 F Q₁ Q₂, gradeP1_mul_gradeP1_eq_gradeP2 F Q₂ Q₁]
  unfold TripotentFrame.gradeP2
  noncomm_ring

theorem gradeP2_nilpotent_and_comm (Q X Y : A) :
    F.gradeP2 X * F.gradeP2 Y = 0 ∧
    F.gradeP1 Q * F.gradeP2 X = 0 ∧
    F.gradeP2 X * F.gradeP1 Q = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold TripotentFrame.gradeP2
    calc F.Pp * X * F.Pm * (F.Pp * Y * F.Pm)
        = F.Pp * X * (F.Pm * F.Pp) * Y * F.Pm := by noncomm_ring
      _ = 0 := by rw [F.hmp]; simp
  · unfold TripotentFrame.gradeP1 TripotentFrame.gradeP2
    calc (F.Pp * Q * F.P0 + F.P0 * Q * F.Pm) * (F.Pp * X * F.Pm)
        = F.Pp * Q * (F.P0 * F.Pp) * X * F.Pm +
          F.P0 * Q * (F.Pm * F.Pp) * X * F.Pm := by noncomm_ring
      _ = 0 := by rw [hP0_Pp F, F.hmp]; simp
  · unfold TripotentFrame.gradeP1 TripotentFrame.gradeP2
    calc F.Pp * X * F.Pm * (F.Pp * Q * F.P0 + F.P0 * Q * F.Pm)
        = F.Pp * X * (F.Pm * F.Pp) * Q * F.P0 +
          F.Pp * X * (F.Pm * F.P0) * Q * F.Pm := by noncomm_ring
      _ = 0 := by rw [F.hmp, hPm_P0 F]; simp

theorem grade0_is_subalgebra (X Y : A) :
    F.grade0 (F.grade0 X * F.grade0 Y) = F.grade0 X * F.grade0 Y := by
  have hXY_diag : F.grade0 X * F.grade0 Y =
      F.Pp * (X * F.Pp * Y) * F.Pp +
      F.P0 * (X * F.P0 * Y) * F.P0 +
      F.Pm * (X * F.Pm * Y) * F.Pm := by
    unfold TripotentFrame.grade0
    calc (F.Pp * X * F.Pp + F.P0 * X * F.P0 + F.Pm * X * F.Pm) *
         (F.Pp * Y * F.Pp + F.P0 * Y * F.P0 + F.Pm * Y * F.Pm)
        = F.Pp * X * (F.Pp * F.Pp) * Y * F.Pp +
          F.P0 * X * (F.P0 * F.P0) * Y * F.P0 +
          F.Pm * X * (F.Pm * F.Pm) * Y * F.Pm +
          (F.Pp * X * (F.Pp * F.P0) * Y * F.P0 + F.Pp * X * (F.Pp * F.Pm) * Y * F.Pm +
           F.P0 * X * (F.P0 * F.Pp) * Y * F.Pp + F.P0 * X * (F.P0 * F.Pm) * Y * F.Pm +
           F.Pm * X * (F.Pm * F.Pp) * Y * F.Pp + F.Pm * X * (F.Pm * F.P0) * Y * F.P0) := by
            noncomm_ring
      _ = F.Pp * (X * F.Pp * Y) * F.Pp + F.P0 * (X * F.P0 * Y) * F.P0 +
          F.Pm * (X * F.Pm * Y) * F.Pm := by
            rw [F.hpp, hP0_idem F, F.hmm, hPp_P0 F, F.hpm, hP0_Pp F, hP0_Pm F, F.hmp, hPm_P0 F]
            simp [mul_assoc]
  rw [hXY_diag]
  unfold TripotentFrame.grade0
  calc F.Pp * (F.Pp * (X * F.Pp * Y) * F.Pp + F.P0 * (X * F.P0 * Y) * F.P0 +
          F.Pm * (X * F.Pm * Y) * F.Pm) * F.Pp +
       F.P0 * (F.Pp * (X * F.Pp * Y) * F.Pp + F.P0 * (X * F.P0 * Y) * F.P0 +
          F.Pm * (X * F.Pm * Y) * F.Pm) * F.P0 +
       F.Pm * (F.Pp * (X * F.Pp * Y) * F.Pp + F.P0 * (X * F.P0 * Y) * F.P0 +
          F.Pm * (X * F.Pm * Y) * F.Pm) * F.Pm
      = (F.Pp * F.Pp) * (X * F.Pp * Y) * (F.Pp * F.Pp) +
        (F.P0 * F.P0) * (X * F.P0 * Y) * (F.P0 * F.P0) +
        (F.Pm * F.Pm) * (X * F.Pm * Y) * (F.Pm * F.Pm) +
        ((F.Pp * F.P0) * (X * F.P0 * Y) * (F.P0 * F.Pp) +
         (F.Pp * F.Pm) * (X * F.Pm * Y) * (F.Pm * F.Pp) +
         (F.P0 * F.Pp) * (X * F.Pp * Y) * (F.Pp * F.P0) +
         (F.P0 * F.Pm) * (X * F.Pm * Y) * (F.Pm * F.P0) +
         (F.Pm * F.Pp) * (X * F.Pp * Y) * (F.Pp * F.Pm) +
         (F.Pm * F.P0) * (X * F.P0 * Y) * (F.P0 * F.Pm)) := by noncomm_ring
    _ = F.Pp * (X * F.Pp * Y) * F.Pp + F.P0 * (X * F.P0 * Y) * F.P0 +
        F.Pm * (X * F.Pm * Y) * F.Pm := by
          rw [F.hpp, hP0_idem F, F.hmm, hPp_P0 F, F.hpm, hP0_Pp F, hP0_Pm F, F.hmp, hPm_P0 F]
          simp

end FiveGradedSuperPoincare

/-- Constructive non-degenerate `TripotentFrame` witness on `Matrix (Fin 3) (Fin 3) ℝ`. -/
def tripotentFrame_matrix3_witness : TripotentFrame (Matrix (Fin 3) (Fin 3) ℝ) where
  Pp := !![1, 0, 0; 0, 0, 0; 0, 0, 0]
  Pm := !![0, 0, 0; 0, 0, 0; 0, 0, 1]
  hpp := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  hmm := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  hpm := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  hmp := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

-- ============================================================================
-- Section 3: Rectangular Berezinian Schur Factorization & Pauli Barrier
-- ============================================================================

section BerezinianAndPauliBarrier

def matE01 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
def matE10 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0]

/-- Non-commutativity witness for `Matrix (Fin 2) (Fin 2) ℝ` (Trap T16). -/
theorem matrix2_noncommute : matE01 * matE10 ≠ matE10 * matE01 := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
  simp [matE01, matE10, Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- Generalized rectangular U-D-L factorization over any unital ring `R`. -/
theorem block_schur_factorization
    {R ι κ : Type*} [Ring R] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι ι R) (B : Matrix ι κ R) (C : Matrix κ ι R) (D Dinv : Matrix κ κ R)
    (hDL : Dinv * D = 1) (hDR : D * Dinv = 1) :
    Matrix.fromBlocks (1 : Matrix ι ι R) (B * Dinv) 0 1 *
      Matrix.fromBlocks (A - B * Dinv * C) 0 0 D *
      Matrix.fromBlocks (1 : Matrix ι ι R) 0 (Dinv * C) 1 =
      Matrix.fromBlocks A B C D := by
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add]
  congr 1
  · rw [Matrix.mul_assoc B Dinv D, hDL, Matrix.mul_one, ← Matrix.mul_assoc B Dinv C]
    exact sub_add_cancel A (B * Dinv * C)
  · rw [Matrix.mul_assoc B Dinv D, hDL, Matrix.mul_one]
  · rw [← Matrix.mul_assoc D Dinv C, hDR, Matrix.one_mul]

theorem berezinian_log_potential_split
    {detSD detD detA detSA : ℝ}
    (hSD : 0 < detSD) (hD : 0 < detD) (hA : 0 < detA) (hSA : 0 < detSA)
    (h_eq : detSD / detD = detA / detSA) :
    -Real.log (detSD / detD) = -Real.log detSD + Real.log detD ∧
    -Real.log (detSD / detD) = -Real.log detA + Real.log detSA := by
  refine ⟨?_, ?_⟩
  · rw [Real.log_div (ne_of_gt hSD) (ne_of_gt hD)]; ring
  · rw [h_eq, Real.log_div (ne_of_gt hA) (ne_of_gt hSA)]; ring

theorem pauli_log_barrier_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    0 < -Real.log (r * (1 - r)) := by
  have hpos : 0 < r * (1 - r) := mul_pos hr0 (sub_pos.mpr hr1)
  have hlt1 : r * (1 - r) < 1 := by nlinarith [sq_nonneg (r - 1 / 2)]
  exact neg_pos.mpr (Real.log_neg hpos hlt1)

end BerezinianAndPauliBarrier

-- ============================================================================
-- Section 4: Krein–Drazin Core Isolation (Reusing Repo `IsDrazinInverse`)
-- ============================================================================

section KreinAndDrazinCoreIsolation

variable {A : Type*} [Ring A] [StarRing A]

def kreinAdj (K X : A) : A := K * star X * K

/-- Zero radial leakage for a Krein-conjugated Cayley rotor on `im(P_core)`
using `InfoGeometry.Canonical.Drazin.IsDrazinInverse`. -/
theorem krein_drazin_zero_leakage
    (K M MD H R P_inv τ : A) {k : ℕ} (hDrazin : IsDrazinInverse M MD k)
    (hK_sq : K * K = 1)
    (hPK : IsDrazinInverse.projection M MD * K = K * IsDrazinInverse.projection M MD)
    (hP_star : star (IsDrazinInverse.projection M MD) = IsDrazinInverse.projection M MD)
    (hτP : IsDrazinInverse.projection M MD * τ = τ * IsDrazinInverse.projection M MD)
    (hR_core : R = IsDrazinInverse.projection M MD * R * IsDrazinInverse.projection M MD)
    (hL_inv : P_inv * (1 + τ * (R * (IsDrazinInverse.projection M MD * H *
        IsDrazinInverse.projection M MD) -
      (IsDrazinInverse.projection M MD * H * IsDrazinInverse.projection M MD) * R)) = 1)
    (hR_inv : (1 + τ * (R * (IsDrazinInverse.projection M MD * H *
        IsDrazinInverse.projection M MD) -
      (IsDrazinInverse.projection M MD * H * IsDrazinInverse.projection M MD) * R)) * P_inv = 1) :
    let P := IsDrazinInverse.projection M MD
    let Q := IsDrazinInverse.complementaryProjection M MD
    let Hc := P * H * P
    let Ω := R * Hc - Hc * R
    let G := τ * Ω
    let C := (1 - G) * P_inv
    P * P = P ∧ Q * Q = Q ∧ P * Q = 0 ∧ Q * P = 0 ∧
    Q * Ω = 0 ∧ Ω * Q = 0 ∧
    Q * (C * R * kreinAdj K C) = 0 ∧
    (C * R * kreinAdj K C) * Q = 0 := by
  intro P Q Hc Ω G C
  have hP_sq : P * P = P := IsDrazinInverse.projection_is_idempotent hDrazin
  have hPQ : P * Q = 0 := IsDrazinInverse.projection_mul_complementaryProjection hDrazin
  have hQP : Q * P = 0 := IsDrazinInverse.complementaryProjection_mul_projection hDrazin
  have hQ_sq : Q * Q = Q := by
    change (1 - P) * (1 - P) = 1 - P
    calc (1 - P) * (1 - P) = 1 - P - P + P * P := by noncomm_ring
      _ = 1 - P := by rw [hP_sq]; noncomm_ring
  have hQR : Q * R = 0 := by
    calc Q * R = Q * (P * R * P) := by rw [← hR_core]
      _ = (Q * P) * R * P := by noncomm_ring
      _ = 0 := by rw [hQP]; simp
  have hRQ : R * Q = 0 := by
    calc R * Q = (P * R * P) * Q := by rw [← hR_core]
      _ = P * R * (P * Q) := by noncomm_ring
      _ = 0 := by rw [hPQ]; simp
  have hQHc : Q * Hc = 0 := by
    dsimp [Hc]; calc Q * (P * H * P) = (Q * P) * H * P := by noncomm_ring
      _ = 0 := by rw [hQP]; simp
  have hHcQ : Hc * Q = 0 := by
    dsimp [Hc]; calc (P * H * P) * Q = P * H * (P * Q) := by noncomm_ring
      _ = 0 := by rw [hPQ]; simp
  have hQΩ : Q * Ω = 0 := by
    dsimp [Ω]; calc Q * (R * Hc - Hc * R) = (Q * R) * Hc - (Q * Hc) * R := by noncomm_ring
      _ = 0 := by rw [hQR, hQHc]; simp
  have hΩQ : Ω * Q = 0 := by
    dsimp [Ω]; calc (R * Hc - Hc * R) * Q = R * (Hc * Q) - Hc * (R * Q) := by noncomm_ring
      _ = 0 := by rw [hHcQ, hRQ]; simp
  have hQτ : Q * τ = τ * Q := by
    change (1 - P) * τ = τ * (1 - P)
    calc (1 - P) * τ = τ - P * τ := by noncomm_ring
      _ = τ - τ * P := by rw [hτP]
      _ = τ * (1 - P) := by noncomm_ring
  have hQG : Q * G = 0 := by
    dsimp [G]; calc Q * (τ * Ω) = (Q * τ) * Ω := by noncomm_ring
      _ = (τ * Q) * Ω := by rw [hQτ]
      _ = τ * (Q * Ω) := by noncomm_ring
      _ = 0 := by rw [hQΩ]; simp
  have hGQ : G * Q = 0 := by
    dsimp [G]; calc (τ * Ω) * Q = τ * (Ω * Q) := by noncomm_ring
      _ = 0 := by rw [hΩQ]; simp
  have hQP_inv : Q * P_inv = Q := by
    have hQ1 : Q * (1 + G) = Q := by
      calc Q * (1 + G) = Q + Q * G := by noncomm_ring
        _ = Q := by rw [hQG, add_zero]
    calc Q * P_inv = (Q * (1 + G)) * P_inv := by rw [hQ1]
      _ = Q * ((1 + G) * P_inv) := by noncomm_ring
      _ = Q * 1 := by rw [hR_inv]
      _ = Q := mul_one Q
  have hP_invQ : P_inv * Q = Q := by
    have h1Q : (1 + G) * Q = Q := by
      calc (1 + G) * Q = Q + G * Q := by noncomm_ring
        _ = Q := by rw [hGQ, add_zero]
    calc P_inv * Q = P_inv * ((1 + G) * Q) := by rw [h1Q]
      _ = (P_inv * (1 + G)) * Q := by noncomm_ring
      _ = 1 * Q := by rw [hL_inv]
      _ = Q := one_mul Q
  have hQC : Q * C = Q := by
    dsimp [C]; calc Q * ((1 - G) * P_inv) = (Q - Q * G) * P_inv := by noncomm_ring
      _ = Q * P_inv := by rw [hQG, sub_zero]
      _ = Q := hQP_inv
  have hQK : Q * K = K * Q := by
    change (1 - P) * K = K * (1 - P)
    calc (1 - P) * K = K - P * K := by noncomm_ring
      _ = K - K * P := by rw [hPK]
      _ = K * (1 - P) := by noncomm_ring
  have hQ_star : star Q = Q := by
    change star (1 - P) = 1 - P
    rw [star_sub, star_one, hP_star]
  have h_left : Q * (C * R * kreinAdj K C) = 0 := by
    calc Q * (C * R * kreinAdj K C) = (Q * C) * R * kreinAdj K C := by noncomm_ring
      _ = (Q * R) * kreinAdj K C := by rw [hQC]
      _ = 0 := by rw [hQR]; simp
  have h_right : (C * R * kreinAdj K C) * Q = 0 := by
    have hKQ : kreinAdj K C * Q = Q := by
      unfold kreinAdj
      calc (K * star C * K) * Q = K * star C * (K * Q) := by noncomm_ring
        _ = K * star C * (Q * K) := by rw [← hQK]
        _ = K * (star C * Q) * K := by noncomm_ring
        _ = K * (star C * star Q) * K := by rw [hQ_star]
        _ = K * star (Q * C) * K := by rw [← star_mul]
        _ = K * star Q * K := by rw [hQC]
        _ = K * Q * K := by rw [hQ_star]
        _ = (Q * K) * K := by rw [hQK]
        _ = Q * (K * K) := by noncomm_ring
        _ = Q := by rw [hK_sq, mul_one]
    calc (C * R * kreinAdj K C) * Q = C * R * (kreinAdj K C * Q) := by noncomm_ring
      _ = C * (R * Q) := by rw [hKQ]; noncomm_ring
      _ = 0 := by rw [hRQ]; simp
  exact ⟨hP_sq, hQ_sq, hPQ, hQP, hQΩ, hΩQ, h_left, h_right⟩

/-- Outer-inverse specialization of Krein–Drazin zero leakage: requires only `MD * M * MD = MD`
and a right inverse `P_inv` for `1 + τ * Ω`. -/
theorem krein_outer_zero_leakage
    (K M MD H R P_inv τ : A)
    (hK_sq : K * K = 1)
    (h_outer : MD * M * MD = MD)
    (hP_star : star (M * MD) = M * MD)
    (hKP : K * (M * MD) = (M * MD) * K)
    (hτ : τ * (M * MD) = (M * MD) * τ)
    (hR_core : R = (M * MD) * R * (M * MD))
    (hR_inv : (1 + τ * (R * (M * MD * H * (M * MD)) - (M * MD * H * (M * MD)) * R)) * P_inv = 1) :
    let P := M * MD
    let Q := 1 - P
    let Hc := P * H * P
    let Ω := R * Hc - Hc * R
    let G := τ * Ω
    let C := (1 - G) * P_inv
    P * P = P ∧ Q * Q = Q ∧ P * Q = 0 ∧ Q * P = 0 ∧
    Q * Ω = 0 ∧ Ω * Q = 0 ∧
    Q * (C * R * kreinAdj K C) = 0 ∧
    (C * R * kreinAdj K C) * Q = 0 := by
  intro P Q Hc Ω G C
  have hP_sq : P * P = P := by
    dsimp [P]
    calc (M * MD) * (M * MD) = M * (MD * M * MD) := by noncomm_ring
      _ = M * MD := by rw [h_outer]
  have hPQ : P * Q = 0 := by
    dsimp [Q]
    calc P * (1 - P) = P - P * P := by noncomm_ring
      _ = 0 := by rw [hP_sq, sub_self]
  have hQP : Q * P = 0 := by
    dsimp [Q]
    calc (1 - P) * P = P - P * P := by noncomm_ring
      _ = 0 := by rw [hP_sq, sub_self]
  have hQ_sq : Q * Q = Q := by
    dsimp [Q]
    calc (1 - P) * (1 - P) = 1 - 2 * P + P * P := by noncomm_ring
      _ = 1 - P := by rw [hP_sq]; noncomm_ring
  have hQR : Q * R = 0 := by
    calc Q * R = Q * (P * R * P) := by rw [← hR_core]
      _ = (Q * P) * R * P := by noncomm_ring
      _ = 0 := by rw [hQP]; simp
  have hRQ : R * Q = 0 := by
    calc R * Q = (P * R * P) * Q := by rw [← hR_core]
      _ = P * R * (P * Q) := by noncomm_ring
      _ = 0 := by rw [hPQ]; simp
  have hQHc : Q * Hc = 0 := by
    dsimp [Hc]; calc Q * (P * H * P) = (Q * P) * H * P := by noncomm_ring
      _ = 0 := by rw [hQP]; simp
  have hHcQ : Hc * Q = 0 := by
    dsimp [Hc]; calc (P * H * P) * Q = P * H * (P * Q) := by noncomm_ring
      _ = 0 := by rw [hPQ]; simp
  have hQΩ : Q * Ω = 0 := by
    dsimp [Ω]; calc Q * (R * Hc - Hc * R) = (Q * R) * Hc - (Q * Hc) * R := by noncomm_ring
      _ = 0 := by rw [hQR, hQHc]; simp
  have hΩQ : Ω * Q = 0 := by
    dsimp [Ω]; calc (R * Hc - Hc * R) * Q = R * (Hc * Q) - Hc * (R * Q) := by noncomm_ring
      _ = 0 := by rw [hHcQ, hRQ]; simp
  have hQτ : Q * τ = τ * Q := by
    dsimp [Q, P]
    calc (1 - M * MD) * τ = τ - (M * MD) * τ := by noncomm_ring
      _ = τ - τ * (M * MD) := by rw [hτ]
      _ = τ * (1 - M * MD) := by noncomm_ring
  have hQG : Q * G = 0 := by
    dsimp [G]; calc Q * (τ * Ω) = (Q * τ) * Ω := by noncomm_ring
      _ = τ * (Q * Ω) := by rw [hQτ]; noncomm_ring
      _ = 0 := by rw [hQΩ, mul_zero]
  have hQP_inv : Q * P_inv = Q := by
    have h1G : Q * (1 + G) = Q := by
      calc Q * (1 + G) = Q + Q * G := by noncomm_ring
        _ = Q := by rw [hQG, add_zero]
    calc Q * P_inv = (Q * (1 + G)) * P_inv := by rw [h1G]
      _ = Q * ((1 + G) * P_inv) := by noncomm_ring
      _ = Q * 1 := by
            have hR' : (1 + G) * P_inv = 1 := hR_inv
            rw [hR']
      _ = Q := mul_one Q
  have hQC : Q * C = Q := by
    dsimp [C]; calc Q * ((1 - G) * P_inv) = (Q - Q * G) * P_inv := by noncomm_ring
      _ = Q * P_inv := by rw [hQG, sub_zero]
      _ = Q := hQP_inv
  have hQ_left : Q * (C * R * kreinAdj K C) = 0 := by
    calc Q * (C * R * kreinAdj K C) = ((Q * C) * R) * kreinAdj K C := by noncomm_ring
      _ = (Q * R) * kreinAdj K C := by rw [hQC]
      _ = 0 := by rw [hQR, zero_mul]
  have hQ_star : star Q = Q := by
    dsimp [Q, P]; rw [star_sub, star_one, hP_star]
  have hstarC_Q : star C * Q = Q := by
    have hstar := congrArg star hQC
    rw [star_mul, hQ_star] at hstar
    exact hstar
  have hKQ : K * Q = Q * K := by
    dsimp [Q, P]
    calc K * (1 - M * MD) = K - K * (M * MD) := by noncomm_ring
      _ = K - (M * MD) * K := by rw [hKP]
      _ = (1 - M * MD) * K := by noncomm_ring
  have hKadj_Q : kreinAdj K C * Q = Q := by
    dsimp [kreinAdj]
    calc (K * star C * K) * Q = K * star C * (K * Q) := by noncomm_ring
      _ = K * (star C * Q) * K := by rw [hKQ]; noncomm_ring
      _ = K * Q * K := by rw [hstarC_Q]
      _ = K * (Q * K) := by noncomm_ring
      _ = K * (K * Q) := by rw [← hKQ]
      _ = (K * K) * Q := by noncomm_ring
      _ = Q := by rw [hK_sq, one_mul]
  have hQ_right : (C * R * kreinAdj K C) * Q = 0 := by
    calc (C * R * kreinAdj K C) * Q = C * R * (kreinAdj K C * Q) := by noncomm_ring
      _ = C * (R * Q) := by rw [hKadj_Q]; noncomm_ring
      _ = 0 := by rw [hRQ, mul_zero]
  exact ⟨hP_sq, hQ_sq, hPQ, hQP, hQΩ, hΩQ, hQ_left, hQ_right⟩

end KreinAndDrazinCoreIsolation

-- ============================================================================
-- Section 5: Generalized Souriau Momentum Map & Nuclear Grand Potential
-- ============================================================================

section SouriauMomentumMap

/-- Generalized `n`-component Souriau pairing `⟨β, Q⟩`. -/
def souriauPairGen {n : ℕ} (β Q : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, β i * Q i

/-- Massieu shift identity for a generalized Souriau pairing: `⟨β, Q - ψ e⟩ = ⟨β, Q⟩ - ψ ⟨β, e⟩`. -/
theorem souriauPairGen_shift {n : ℕ} (β Q e : Fin n → ℝ) (ψ : ℝ) :
    souriauPairGen β (fun i => Q i - ψ * e i) =
      souriauPairGen β Q - ψ * souriauPairGen β e := by
  unfold souriauPairGen
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

def souriauPair (β Q : Fin 6 → ℝ) : ℝ :=
  souriauPairGen β Q

noncomputable def souriauVec (T : ℝ) (ω : Fin 3 → ℝ) (μp μn : ℝ) : Fin 6 → ℝ
  | 0 => 1 / T
  | 1 => -ω 0 / T
  | 2 => -ω 1 / T
  | 3 => -ω 2 / T
  | 4 => -μp / T
  | 5 => -μn / T

def nuclearMomentumMap (E : ℝ) (J : Fin 3 → ℝ) (Z N : ℝ) : Fin 6 → ℝ
  | 0 => E
  | 1 => J 0
  | 2 => J 1
  | 3 => J 2
  | 4 => Z
  | 5 => N

theorem souriau_pairing_eq_grand_potential (T : ℝ) (ω J : Fin 3 → ℝ) (E μp μn Z N : ℝ) :
    souriauPair (souriauVec T ω μp μn) (nuclearMomentumMap E J Z N) =
      (E - dot3 ω J - μp * Z - μn * N) / T := by
  unfold souriauPair souriauPairGen souriauVec nuclearMomentumMap dot3
  simp [Fin.sum_univ_six]
  ring

theorem souriau_massieu_free_energy (T S : ℝ) (hT : T ≠ 0)
    (ω J : Fin 3 → ℝ) (E μp μn Z N : ℝ) :
    T * (souriauPair (souriauVec T ω μp μn) (nuclearMomentumMap E J Z N) - S) =
      E - T * S - dot3 ω J - μp * Z - μn * N := by
  rw [souriau_pairing_eq_grand_potential]
  field_simp [hT]
  ring

end SouriauMomentumMap

-- ============================================================================
-- Section 6: Covariant iso(3,1) Souriau–Poincaré Bridge
-- ============================================================================

section CovariantSouriauPoincareBridge

/-- Bridge from the covariant `iso(3,1)` Souriau pairing in the rest frame (`a = 0`)
directly to the `Fin 6` nuclear pairing `souriauPair (souriauVec T ω μp μn) (nuclearMomentumMap E J Z N)`. -/
theorem covariantSouriauPairing_eq_souriauPair
    (T : ℝ) (ω P3 J K : Fin 3 → ℝ) (E μp μn Z N : ℝ) :
    InfoGeometry.Physics.CovariantSouriauPoincarePairing.covariantSouriauPairing
        (InfoGeometry.Physics.CovariantSouriauPoincarePairing.restFrameSouriauTemp T ω 0 μp μn)
        (InfoGeometry.Physics.CovariantSouriauPoincarePairing.restFramePoincareCharge E P3 J K Z N) =
      souriauPair (souriauVec T ω μp μn) (nuclearMomentumMap E J Z N) := by
  rw [InfoGeometry.Physics.CovariantSouriauPoincarePairing.covariantSouriauPairing_rest_eq_grand_potential,
    souriau_pairing_eq_grand_potential]
  rfl

/-- General rest-frame bridge with nonzero acceleration `a`, isolating the `-dot3 a K / T` boost shift. -/
theorem covariantSouriauPairing_rest_with_boost_eq_souriauPair
    (T : ℝ) (ω a P3 J K : Fin 3 → ℝ) (E μp μn Z N : ℝ) :
    InfoGeometry.Physics.CovariantSouriauPoincarePairing.covariantSouriauPairing
        (InfoGeometry.Physics.CovariantSouriauPoincarePairing.restFrameSouriauTemp T ω a μp μn)
        (InfoGeometry.Physics.CovariantSouriauPoincarePairing.restFramePoincareCharge E P3 J K Z N) =
      souriauPair (souriauVec T ω μp μn) (nuclearMomentumMap E J Z N) - dot3 a K / T := by
  rw [InfoGeometry.Physics.CovariantSouriauPoincarePairing.covariantSouriauPairing_rest_with_boost_term,
    souriau_pairing_eq_grand_potential]
  change (E - dot3 ω J - dot3 a K - μp * Z - μn * N) / T =
    (E - dot3 ω J - μp * Z - μn * N) / T - dot3 a K / T
  ring

/-- Proper orthochronous Lorentz transformations `SO⁺(3,1)` preserve future-directed timelike
4-temperature vectors `β^μ` and their Minkowski norm `β_μ β^μ = 1 / T²`. -/
theorem lorentzActTemp_preserves_futureTimelike
    {Λ : Matrix (Fin 4) (Fin 4) ℝ}
    (hΛ : InfoGeometry.Physics.CovariantSouriauPoincarePairing.IsProperOrthochronousLorentz Λ)
    {ζ : InfoGeometry.Physics.CovariantSouriauPoincarePairing.PoincareLieTemp}
    (hβ : InfoGeometry.Physics.CovariantSouriauPoincarePairing.IsFutureTimelike ζ.beta) :
    InfoGeometry.Physics.CovariantSouriauPoincarePairing.IsFutureTimelike
        (InfoGeometry.Physics.CovariantSouriauPoincarePairing.lorentzActTemp Λ ζ).beta ∧
      InfoGeometry.Physics.CovariantSouriauPoincarePairing.minkDot4
          (InfoGeometry.Physics.CovariantSouriauPoincarePairing.lorentzActTemp Λ ζ).beta
          (InfoGeometry.Physics.CovariantSouriauPoincarePairing.lorentzActTemp Λ ζ).beta =
        InfoGeometry.Physics.CovariantSouriauPoincarePairing.minkDot4 ζ.beta ζ.beta :=
  InfoGeometry.Physics.CovariantSouriauPoincarePairing.lorentzActTemp_preserves_futureTimelike hΛ hβ

/-- Full Lorentz invariance of the covariant Souriau pairing `⟨ζ, Q⟩ + α_p Z + α_n N`
under arbitrary `IsLorentzMatrix Λ` (hence all `SO⁺(3,1)` transformations). -/
theorem covariantSouriauPairing_lorentz_invariant
    {Λ : Matrix (Fin 4) (Fin 4) ℝ}
    (hΛ : InfoGeometry.Physics.CovariantSouriauPoincarePairing.IsLorentzMatrix Λ)
    (ζ : InfoGeometry.Physics.CovariantSouriauPoincarePairing.PoincareLieTemp)
    (Q : InfoGeometry.Physics.CovariantSouriauPoincarePairing.PoincareCharge) :
    InfoGeometry.Physics.CovariantSouriauPoincarePairing.covariantSouriauPairing
        (InfoGeometry.Physics.CovariantSouriauPoincarePairing.lorentzActTemp Λ ζ)
        (InfoGeometry.Physics.CovariantSouriauPoincarePairing.lorentzActCharge Λ Q) =
      InfoGeometry.Physics.CovariantSouriauPoincarePairing.covariantSouriauPairing ζ Q :=
  InfoGeometry.Physics.CovariantSouriauPoincarePairing.covariantSouriauPairing_lorentz_invariant hΛ ζ Q

/-- Specialization of `covariantSouriauPairing_lorentz_invariant` to proper orthochronous
transformations `IsProperOrthochronousLorentz Λ`. -/
theorem covariantSouriauPairing_properOrthochronous_invariant
    {Λ : Matrix (Fin 4) (Fin 4) ℝ}
    (hΛ : InfoGeometry.Physics.CovariantSouriauPoincarePairing.IsProperOrthochronousLorentz Λ)
    (ζ : InfoGeometry.Physics.CovariantSouriauPoincarePairing.PoincareLieTemp)
    (Q : InfoGeometry.Physics.CovariantSouriauPoincarePairing.PoincareCharge) :
    InfoGeometry.Physics.CovariantSouriauPoincarePairing.covariantSouriauPairing
        (InfoGeometry.Physics.CovariantSouriauPoincarePairing.lorentzActTemp Λ ζ)
        (InfoGeometry.Physics.CovariantSouriauPoincarePairing.lorentzActCharge Λ Q) =
      InfoGeometry.Physics.CovariantSouriauPoincarePairing.covariantSouriauPairing ζ Q :=
  covariantSouriauPairing_lorentz_invariant hΛ.1 ζ Q

/-- Covariant Massieu free-energy identity bridged to `souriau_massieu_free_energy`. -/
theorem covariantSouriau_massieu_free_energy
    (T S : ℝ) (hT : T ≠ 0) (ω P3 J K : Fin 3 → ℝ) (E μp μn Z N : ℝ) :
    T * (InfoGeometry.Physics.CovariantSouriauPoincarePairing.covariantSouriauPairing
        (InfoGeometry.Physics.CovariantSouriauPoincarePairing.restFrameSouriauTemp T ω 0 μp μn)
        (InfoGeometry.Physics.CovariantSouriauPoincarePairing.restFramePoincareCharge E P3 J K Z N) - S) =
      T * (souriauPair (souriauVec T ω μp μn) (nuclearMomentumMap E J Z N) - S) ∧
    T * (InfoGeometry.Physics.CovariantSouriauPoincarePairing.covariantSouriauPairing
        (InfoGeometry.Physics.CovariantSouriauPoincarePairing.restFrameSouriauTemp T ω 0 μp μn)
        (InfoGeometry.Physics.CovariantSouriauPoincarePairing.restFramePoincareCharge E P3 J K Z N) - S) =
      E - T * S - dot3 ω J - μp * Z - μn * N := by
  refine ⟨?_, ?_⟩
  · rw [covariantSouriauPairing_eq_souriauPair]
  · rw [covariantSouriauPairing_eq_souriauPair]
    exact souriau_massieu_free_energy T S hT ω J E μp μn Z N

/-- Lorentz-boosted covariant Massieu free-energy invariance theorem: in any Lorentz frame
`Λ` (`IsLorentzMatrix Λ`), `T * (⟨Λ⋅ζ_rest, Λ⋅Q_rest⟩ - S)` equals the rest-frame grand potential
`E - T*S - ω⋅J - μ_p Z - μ_n N`. -/
theorem covariantSouriau_massieu_free_energy_lorentz
    {Λ : Matrix (Fin 4) (Fin 4) ℝ}
    (hΛ : InfoGeometry.Physics.CovariantSouriauPoincarePairing.IsLorentzMatrix Λ)
    (T S : ℝ) (hT : T ≠ 0) (ω P3 J K : Fin 3 → ℝ) (E μp μn Z N : ℝ) :
    T * (InfoGeometry.Physics.CovariantSouriauPoincarePairing.covariantSouriauPairing
        (InfoGeometry.Physics.CovariantSouriauPoincarePairing.lorentzActTemp Λ
          (InfoGeometry.Physics.CovariantSouriauPoincarePairing.restFrameSouriauTemp T ω 0 μp μn))
        (InfoGeometry.Physics.CovariantSouriauPoincarePairing.lorentzActCharge Λ
          (InfoGeometry.Physics.CovariantSouriauPoincarePairing.restFramePoincareCharge E P3 J K Z N)) - S) =
      E - T * S - dot3 ω J - μp * Z - μn * N := by
  rw [covariantSouriauPairing_lorentz_invariant hΛ]
  exact (covariantSouriau_massieu_free_energy T S hT ω P3 J K E μp μn Z N).2

/-- Compatibility of Section 1's `boostXVec` with `CovariantSouriauPoincarePairing.lorentzBoostX`. -/
theorem lorentzBoostX_mulVec_eq_boostXVec (c s : ℝ) (P : Fin 4 → ℝ) :
    InfoGeometry.Physics.CovariantSouriauPoincarePairing.lorentzBoostX c s *ᵥ P =
      boostXVec c s P := by
  ext i
  fin_cases i
  all_goals
    simp [InfoGeometry.Physics.CovariantSouriauPoincarePairing.lorentzBoostX,
      boostXVec, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  ring

end CovariantSouriauPoincareBridge

-- ============================================================================
-- Section 7: Dirac Polar Split, Non-Compact No-Go & Bakamjian–Thomas Bridge
-- ============================================================================

section DiracBakamjianThomasBridge

-- ----------------------------------------------------------------------------
-- 7.1 Classical Finite-Dimensional Non-Compact SL(2,ℂ) / ISO⁺(3,1) No-Go
-- ----------------------------------------------------------------------------
-- No finite-dimensional matrix representation can carry a nontrivial unitary
-- representation of non-compact SL(2,ℂ) or ISO⁺(3,1). Therefore:
--   * Finite-dimensional 4 × 4 Dirac matrices are used strictly for sheet
--     separation (square-root factorization & polar split), NOT as a unitary
--     representation of ISO⁺(3,1);
--   * True unitary Poincaré realizations require infinite-dimensional carriers
--     such as `SmoothMomentumSpinor` (C^∞(ℝ³, ℂ²)) in the Bakamjian–Thomas construction.

/-- Classical no-go (`SL(2,ℂ)`): any finite-dimensional Hermitian matrix representation of
`so(3,1) ≅ sl(2,ℂ)` is identically trivial (`J_a = 0`, `K_a = 0`). -/
theorem sl2c_finite_hermitian_rep_trivial {n : ℕ}
    (rep : InfoGeometry.Physics.BakamjianThomasDiracBridge.LorentzLieMatRep n)
    (hJ : ∀ a, (rep.J a)ᴴ = rep.J a) (hK : ∀ a, (rep.K a)ᴴ = rep.K a) :
    (∀ a, rep.J a = 0) ∧ (∀ a, rep.K a = 0) :=
  InfoGeometry.Physics.BakamjianThomasDiracBridge.sl2c_finite_hermitian_rep_trivial rep hJ hK

/-- Classical no-go (`ISO⁺(3,1)` trace obstruction): in any finite-dimensional representation
of `iso(3,1)`, every translation generator `P_μ` is traceless (`tr(P_μ) = 0`), forbidding a
positive-definite Hamiltonian `P₀`. -/
theorem iso31_finite_rep_trace_zero {n : ℕ}
    (rep : InfoGeometry.Physics.BakamjianThomasDiracBridge.PoincareLieMatRep n) :
    ∀ μ : Fin 4, Matrix.trace (rep.P μ) = 0 :=
  InfoGeometry.Physics.BakamjianThomasDiracBridge.iso31_finite_rep_trace_zero rep

/-- Classical no-go (`ISO⁺(3,1)`): any finite-dimensional complex matrix representation of
`iso(3,1)` with Hermitian Lorentz generators `J_a, K_a` is completely trivial (`J = K = P = 0`). -/
theorem iso31_finite_hermitian_rep_trivial {n : ℕ}
    (rep : InfoGeometry.Physics.BakamjianThomasDiracBridge.PoincareLieMatRep n)
    (hJ : ∀ a, (rep.J a)ᴴ = rep.J a) (hK : ∀ a, (rep.K a)ᴴ = rep.K a) :
    (∀ a, rep.J a = 0) ∧ (∀ a, rep.K a = 0) ∧ (∀ μ, rep.P μ = 0) :=
  InfoGeometry.Physics.BakamjianThomasDiracBridge.iso31_finite_hermitian_rep_trivial rep hJ hK

/-- Explicit `SL(2,ℂ)` non-unitarity witness: the fundamental boost `diag(e^{η/2}, e^{-η/2})`
has determinant `1` yet is non-unitary (`Bᴴ * B ≠ 1`) whenever `η ≠ 0`. -/
theorem sl2c_fundamental_boost_not_unitary (η : ℝ) (hη : η ≠ 0) :
    let B : Matrix (Fin 2) (Fin 2) ℂ :=
      !![Complex.exp (η / 2), 0; 0, Complex.exp (-(η / 2))]
    B.det = 1 ∧ Bᴴ * B ≠ 1 :=
  InfoGeometry.Physics.BakamjianThomasDiracBridge.sl2c_fundamental_boost_not_unitary η hη

-- ----------------------------------------------------------------------------
-- 7.2 Dirac Square-Root Factorization & Polar Sheet Split
-- ----------------------------------------------------------------------------

/-- Dirac Feynman-slash square identity `P̸² = (P_μ P^μ) I₄`. -/
theorem diracSlash4_sq (P : Fin 4 → ℂ) :
    InfoGeometry.Physics.BakamjianThomasDiracBridge.diracSlash4 P *
        InfoGeometry.Physics.BakamjianThomasDiracBridge.diracSlash4 P =
      (P 0 ^ 2 - P 1 ^ 2 - P 2 ^ 2 - P 3 ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℂ) :=
  InfoGeometry.Physics.BakamjianThomasDiracBridge.diracSlash4_sq P

/-- Dirac square-root factorization `(P̸ - m I₄)(P̸ + m I₄) = (P_μ P^μ - m²) I₄`. -/
theorem dirac_square_root_factorization (P : Fin 4 → ℂ) (m : ℂ) :
    (InfoGeometry.Physics.BakamjianThomasDiracBridge.diracSlash4 P -
          m • (1 : Matrix (Fin 4) (Fin 4) ℂ)) *
        (InfoGeometry.Physics.BakamjianThomasDiracBridge.diracSlash4 P +
          m • (1 : Matrix (Fin 4) (Fin 4) ℂ)) =
      (P 0 ^ 2 - P 1 ^ 2 - P 2 ^ 2 - P 3 ^ 2 - m ^ 2) •
        (1 : Matrix (Fin 4) (Fin 4) ℂ) :=
  InfoGeometry.Physics.BakamjianThomasDiracBridge.dirac_square_root_factorization P m

/-- Ring-theoretic polar-split orthogonal idempotents `P₊ = ½(1 + S)` and `P₋ = ½(1 - S)`
for any involution `S² = 1` commuting with `H`. -/
theorem polar_split_idempotents {A : Type*} [Ring A] [Algebra ℝ A] (H S : A)
    (hS2 : S * S = 1) (hHS : H * S = S * H) :
    let Pp : A := (1 / 2 : ℝ) • (1 + S)
    let Pm : A := (1 / 2 : ℝ) • (1 - S)
    Pp * Pp = Pp ∧ Pm * Pm = Pm ∧ Pp * Pm = 0 ∧ Pm * Pp = 0 ∧
      Pp + Pm = 1 ∧ Pp - Pm = S ∧ H * Pp = Pp * H ∧ H * Pm = Pm * H :=
  InfoGeometry.Physics.BakamjianThomasDiracBridge.polar_split_idempotents H S hS2 hHS

/-- Concrete `4 × 4` Dirac Hamiltonian polar split separating the positive-energy particle
sheet `H_D P₊ = +E_p P₊` from the negative-energy Dirac sea `H_D P₋ = -E_p P₋`. -/
theorem diracHam4_polar_split (p : Fin 3 → ℝ) (m : ℝ)
    (hm : 0 < m ^ 2 + p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) :
    let Ep : ℝ := Real.sqrt (m ^ 2 + p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2)
    let S : Matrix (Fin 4) (Fin 4) ℂ :=
      ((1 / Ep : ℝ) : ℂ) • InfoGeometry.Physics.BakamjianThomasDiracBridge.diracHam4 p m
    let Pp : Matrix (Fin 4) (Fin 4) ℂ := (1 / 2 : ℝ) • (1 + S)
    let Pm : Matrix (Fin 4) (Fin 4) ℂ := (1 / 2 : ℝ) • (1 - S)
    S * S = 1 ∧
      Pp * Pp = Pp ∧ Pm * Pm = Pm ∧ Pp * Pm = 0 ∧ Pm * Pp = 0 ∧ Pp + Pm = 1 ∧
      InfoGeometry.Physics.BakamjianThomasDiracBridge.diracHam4 p m * Pp = (Ep : ℂ) • Pp ∧
      InfoGeometry.Physics.BakamjianThomasDiracBridge.diracHam4 p m * Pm = -((Ep : ℂ) • Pm) :=
  InfoGeometry.Physics.BakamjianThomasDiracBridge.diracHam4_polar_split p m hm

-- ----------------------------------------------------------------------------
-- 7.3 Bakamjian–Thomas Poincaré Closure, Casimirs & Pauli–Lubanski Bridge
-- ----------------------------------------------------------------------------

theorem bt_poincare_PP_comm {A : Type*} [Ring A] [Algebra ℂ A]
    (bt : InfoGeometry.Physics.BakamjianThomasDiracBridge.BakamjianThomasAlgebra A)
    (μ ν : Fin 4) :
    bt.btP4 μ * bt.btP4 ν - bt.btP4 ν * bt.btP4 μ = 0 :=
  bt.bt_poincare_PP_comm μ ν

theorem bt_poincare_JP0_comm {A : Type*} [Ring A] [Algebra ℂ A]
    (bt : InfoGeometry.Physics.BakamjianThomasDiracBridge.BakamjianThomasAlgebra A)
    (a : Fin 3) :
    bt.btJ a * bt.P0 - bt.P0 * bt.btJ a = 0 :=
  bt.bt_poincare_JP0_comm a

theorem bt_poincare_JJ_comm {A : Type*} [Ring A] [Algebra ℂ A]
    (bt : InfoGeometry.Physics.BakamjianThomasDiracBridge.BakamjianThomasAlgebra A)
    (a b : Fin 3) :
    bt.btJ a * bt.btJ b - bt.btJ b * bt.btJ a =
      Complex.I • ∑ c : Fin 3,
        InfoGeometry.Physics.BakamjianThomasDiracBridge.eps3 a b c • bt.btJ c :=
  bt.bt_poincare_JJ_comm a b

theorem bt_poincare_JP_comm {A : Type*} [Ring A] [Algebra ℂ A]
    (bt : InfoGeometry.Physics.BakamjianThomasDiracBridge.BakamjianThomasAlgebra A)
    (a b : Fin 3) :
    bt.btJ a * bt.P b - bt.P b * bt.btJ a =
      Complex.I • ∑ c : Fin 3,
        InfoGeometry.Physics.BakamjianThomasDiracBridge.eps3 a b c • bt.P c :=
  bt.bt_poincare_JP_comm a b

theorem bt_poincare_KP0_comm {A : Type*} [Ring A] [Algebra ℂ A]
    (bt : InfoGeometry.Physics.BakamjianThomasDiracBridge.BakamjianThomasAlgebra A)
    (a : Fin 3) :
    bt.btK a * bt.P0 - bt.P0 * bt.btK a = Complex.I • bt.P a :=
  bt.bt_poincare_KP0_comm a

theorem bt_poincare_KP_comm {A : Type*} [Ring A] [Algebra ℂ A]
    (bt : InfoGeometry.Physics.BakamjianThomasDiracBridge.BakamjianThomasAlgebra A)
    (a b : Fin 3) :
    bt.btK a * bt.P b - bt.P b * bt.btK a = (if a = b then Complex.I • bt.P0 else 0) :=
  bt.bt_poincare_KP_comm a b

theorem bt_poincare_JK_comm {A : Type*} [Ring A] [Algebra ℂ A]
    (bt : InfoGeometry.Physics.BakamjianThomasDiracBridge.BakamjianThomasAlgebra A)
    (a b : Fin 3) :
    bt.btJ a * bt.btK b - bt.btK b * bt.btJ a =
      Complex.I • ∑ c : Fin 3,
        InfoGeometry.Physics.BakamjianThomasDiracBridge.eps3 a b c • bt.btK c :=
  bt.bt_poincare_JK_comm a b

theorem bt_poincare_KK_comm {A : Type*} [Ring A] [Algebra ℂ A]
    (bt : InfoGeometry.Physics.BakamjianThomasDiracBridge.BakamjianThomasAlgebra A)
    (a b : Fin 3) :
    bt.btK a * bt.btK b - bt.btK b * bt.btK a =
      -(Complex.I • ∑ c : Fin 3,
        InfoGeometry.Physics.BakamjianThomasDiracBridge.eps3 a b c • bt.btJ c) :=
  bt.bt_poincare_KK_comm a b

theorem bt_casimir_P_sq {A : Type*} [Ring A] [Algebra ℂ A]
    (bt : InfoGeometry.Physics.BakamjianThomasDiracBridge.BakamjianThomasAlgebra A) :
    bt.btP4 0 ^ 2 - bt.btP4 1 ^ 2 - bt.btP4 2 ^ 2 - bt.btP4 3 ^ 2 = bt.Minv ^ 2 :=
  bt.bt_casimir_P_sq

theorem bt_casimir_W_sq {A : Type*} [Ring A] [Algebra ℂ A]
    (bt : InfoGeometry.Physics.BakamjianThomasDiracBridge.BakamjianThomasAlgebra A) :
    bt.btW 0 ^ 2 - bt.btW 1 ^ 2 - bt.btW 2 ^ 2 - bt.btW 3 ^ 2 =
      -(bt.Minv ^ 2 * (bt.j 0 ^ 2 + bt.j 1 ^ 2 + bt.j 2 ^ 2)) :=
  bt.bt_casimir_W_sq

theorem bt_casimir_W_sq_of_spin {A : Type*} [Ring A] [Algebra ℂ A]
    (bt : InfoGeometry.Physics.BakamjianThomasDiracBridge.BakamjianThomasAlgebra A) (s : ℝ)
    (hj : bt.j 0 ^ 2 + bt.j 1 ^ 2 + bt.j 2 ^ 2 = ((s * (s + 1) : ℝ) : ℂ) • (1 : A)) :
    bt.btW 0 ^ 2 - bt.btW 1 ^ 2 - bt.btW 2 ^ 2 - bt.btW 3 ^ 2 =
      -(((s * (s + 1) : ℝ) : ℂ) • bt.Minv ^ 2) :=
  bt.bt_casimir_W_sq_of_spin s hj

/-- Constructive infinite-dimensional Bakamjian–Thomas realization on `SmoothMomentumSpinor`
(`C^∞(ℝ³, ℂ²)`). -/
noncomputable def smoothMomentumSpinorBT (m : ℝ) (hm : 0 < m) :
    InfoGeometry.Physics.BakamjianThomasDiracBridge.BakamjianThomasAlgebra
      (Module.End ℂ InfoGeometry.Physics.BakamjianThomasDiracBridge.SmoothMomentumSpinor) :=
  InfoGeometry.Physics.BakamjianThomasDiracBridge.smoothMomentumSpinorBT m hm

/-- **Operator-level Bakamjian–Thomas to `pauliLubanski` sign reconciliation**:
Because `[K_a, P_b] = i δ_{ab} P⁰` vanishes whenever `a ≠ b`, every off-diagonal product
`bt.btK a * bt.P b` (`a ≠ b`) in `cross3 bt.btK bt.P` commutes even in the noncommutative
`BakamjianThomasAlgebra A`. Consequently, `bt.btW` matches the exact component structure of
`pauliLubanski J (fun i => -K i) P` (`P⁰ J - K × P`). -/
theorem btW_eq_pauliLubanski_negK_ops {A : Type*} [Ring A] [Algebra ℂ A]
    (bt : InfoGeometry.Physics.BakamjianThomasDiracBridge.BakamjianThomasAlgebra A) :
    bt.btW 0 = bt.btP4 1 * bt.btJ 0 + bt.btP4 2 * bt.btJ 1 + bt.btP4 3 * bt.btJ 2 ∧
    bt.btW 1 = bt.btP4 0 * bt.btJ 0 +
      (bt.btP4 3 * (-bt.btK 1) - bt.btP4 2 * (-bt.btK 2)) ∧
    bt.btW 2 = bt.btP4 0 * bt.btJ 1 +
      (bt.btP4 1 * (-bt.btK 2) - bt.btP4 3 * (-bt.btK 0)) ∧
    bt.btW 3 = bt.btP4 0 * bt.btJ 2 +
      (bt.btP4 2 * (-bt.btK 0) - bt.btP4 1 * (-bt.btK 1)) := by
  have hKP12 : bt.btK 1 * bt.P 2 = bt.P 2 * bt.btK 1 := by
    have h := bt.bt_poincare_KP_comm 1 2
    simp only [show (1 : Fin 3) ≠ 2 by decide, ↓reduceIte] at h
    exact sub_eq_zero.mp h
  have hKP21 : bt.btK 2 * bt.P 1 = bt.P 1 * bt.btK 2 := by
    have h := bt.bt_poincare_KP_comm 2 1
    simp only [show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte] at h
    exact sub_eq_zero.mp h
  have hKP20 : bt.btK 2 * bt.P 0 = bt.P 0 * bt.btK 2 := by
    have h := bt.bt_poincare_KP_comm 2 0
    simp only [show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte] at h
    exact sub_eq_zero.mp h
  have hKP02 : bt.btK 0 * bt.P 2 = bt.P 2 * bt.btK 0 := by
    have h := bt.bt_poincare_KP_comm 0 2
    simp only [show (0 : Fin 3) ≠ 2 by decide, ↓reduceIte] at h
    exact sub_eq_zero.mp h
  have hKP01 : bt.btK 0 * bt.P 1 = bt.P 1 * bt.btK 0 := by
    have h := bt.bt_poincare_KP_comm 0 1
    simp only [show (0 : Fin 3) ≠ 1 by decide, ↓reduceIte] at h
    exact sub_eq_zero.mp h
  have hKP10 : bt.btK 1 * bt.P 0 = bt.P 0 * bt.btK 1 := by
    have h := bt.bt_poincare_KP_comm 1 0
    simp only [show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte] at h
    exact sub_eq_zero.mp h
  refine ⟨rfl, ?_, ?_, ?_⟩
  · change bt.P0 * bt.btJ 0 - (bt.btK 1 * bt.P 2 - bt.btK 2 * bt.P 1) =
      bt.P0 * bt.btJ 0 + (bt.P 2 * (-bt.btK 1) - bt.P 1 * (-bt.btK 2))
    rw [hKP12, hKP21]
    simp only [mul_neg]
    abel
  · change bt.P0 * bt.btJ 1 - (bt.btK 2 * bt.P 0 - bt.btK 0 * bt.P 2) =
      bt.P0 * bt.btJ 1 + (bt.P 0 * (-bt.btK 2) - bt.P 2 * (-bt.btK 0))
    rw [hKP20, hKP02]
    simp only [mul_neg]
    abel
  · change bt.P0 * bt.btJ 2 - (bt.btK 0 * bt.P 1 - bt.btK 1 * bt.P 0) =
      bt.P0 * bt.btJ 2 + (bt.P 1 * (-bt.btK 0) - bt.P 0 * (-bt.btK 1))
    rw [hKP01, hKP10]
    simp only [mul_neg]
    abel

/-- Semiclassical / real-expectation Pauli–Lubanski vector in Bakamjian–Thomas sign convention
`W⁰ = P · J`, `W_a = P⁰ J_a - (K × P)_a`. -/
def btWReal (J K : Fin 3 → ℝ) (P : Fin 4 → ℝ) : Fin 4 → ℝ
  | 0 => P 1 * J 0 + P 2 * J 1 + P 3 * J 2
  | 1 => P 0 * J 0 - (K 1 * P 3 - K 2 * P 2)
  | 2 => P 0 * J 1 - (K 2 * P 1 - K 0 * P 3)
  | 3 => P 0 * J 2 - (K 0 * P 2 - K 1 * P 1)

/-- **Exact Bridge (`btWReal` ↔ Section 1 `pauliLubanski`)**:
On commuting real expectations `(P, J, K)`, the Bakamjian–Thomas Pauli–Lubanski vector
`P⁰ J - K × P` equals `pauliLubanski J (fun i => -K i) P` identically, inheriting Section 1's
orthogonality `W · P = 0` and Lorentz Casimir invariance. -/
theorem btWReal_eq_pauliLubanski (J K : Fin 3 → ℝ) (P : Fin 4 → ℝ) :
    btWReal J K P = pauliLubanski J (fun i => -K i) P := by
  ext i
  fin_cases i <;> simp [btWReal, pauliLubanski] <;> ring

/-- **Bridge (`bt_casimir_W_sq` ↔ Section 1 `effectiveSpin_spec`)**:
When the intrinsic RHB spin Casimir satisfies `j² = (lam : ℂ) • 1` with `0 ≤ lam`, the unique
nonnegative spin `s = effectiveSpin lam` satisfies `s * (s + 1) = lam` and
`bt.btW² = -(s * (s + 1)) • bt.Minv²`. -/
theorem bt_casimir_W_sq_of_effectiveSpin {A : Type*} [Ring A] [Algebra ℂ A]
    (bt : InfoGeometry.Physics.BakamjianThomasDiracBridge.BakamjianThomasAlgebra A)
    {lam : ℝ} (hlam : 0 ≤ lam)
    (hj : bt.j 0 ^ 2 + bt.j 1 ^ 2 + bt.j 2 ^ 2 = (lam : ℂ) • (1 : A)) :
    let s := effectiveSpin lam
    0 ≤ s ∧
    s * (s + 1) = lam ∧
    bt.btW 0 ^ 2 - bt.btW 1 ^ 2 - bt.btW 2 ^ 2 - bt.btW 3 ^ 2 =
      -(((s * (s + 1) : ℝ) : ℂ) • bt.Minv ^ 2) := by
  intro s
  obtain ⟨hs0, hslam, _⟩ := effectiveSpin_spec hlam
  refine ⟨hs0, hslam, bt.bt_casimir_W_sq_of_spin s ?_⟩
  rw [hslam]
  exact hj

end DiracBakamjianThomasBridge

#print axioms pauliLubanski_boostY_covariant
#print axioms pauliLubanski_boostZ_covariant
#print axioms casimirs_boostX_invariant
#print axioms gradeP1_anticomm_eq_gradeP2
#print axioms grade0_is_subalgebra
#print axioms matrix2_noncommute
#print axioms block_schur_factorization
#print axioms krein_drazin_zero_leakage
#print axioms krein_outer_zero_leakage
#print axioms souriau_massieu_free_energy
#print axioms covariantSouriauPairing_eq_souriauPair
#print axioms covariantSouriauPairing_rest_with_boost_eq_souriauPair
#print axioms lorentzActTemp_preserves_futureTimelike
#print axioms covariantSouriauPairing_lorentz_invariant
#print axioms covariantSouriauPairing_properOrthochronous_invariant
#print axioms covariantSouriau_massieu_free_energy
#print axioms covariantSouriau_massieu_free_energy_lorentz
#print axioms sl2c_finite_hermitian_rep_trivial
#print axioms iso31_finite_rep_trace_zero
#print axioms iso31_finite_hermitian_rep_trivial
#print axioms sl2c_fundamental_boost_not_unitary
#print axioms diracSlash4_sq
#print axioms dirac_square_root_factorization
#print axioms polar_split_idempotents
#print axioms diracHam4_polar_split
#print axioms bt_poincare_PP_comm
#print axioms bt_poincare_JK_comm
#print axioms bt_poincare_KK_comm
#print axioms bt_casimir_P_sq
#print axioms bt_casimir_W_sq
#print axioms bt_casimir_W_sq_of_spin
#print axioms smoothMomentumSpinorBT
#print axioms btW_eq_pauliLubanski_negK_ops
#print axioms btWReal_eq_pauliLubanski
#print axioms bt_casimir_W_sq_of_effectiveSpin

end InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge
