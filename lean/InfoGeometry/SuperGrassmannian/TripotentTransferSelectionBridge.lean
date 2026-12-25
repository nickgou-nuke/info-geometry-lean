/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum

namespace InfoGeometry.SuperGrassmannian.TripotentTransferSelectionBridge

open InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare

/-!
# Off-Diagonal `TripotentFrame` Nuclear Transfer Observables (`gradeP1`, `gradeP2`)
# 1. Single-Nucleon Transfer (`gradeP1`, Δq = +1): `(d, p)` / `(³He, d)` Sector Routing
# 2. Two-Nucleon Pair Transfer (`gradeP2`, Δq = +2): `(t, p)` / `(³He, p)` Composition Law
# 3. Transfer Nilpotency & Adjoint Pair-Transfer Sum-Rule Carrier
-/

section TripotentTransferAlgebra

variable {A : Type*} [Ring A]

/--
**Single-Nucleon Transfer (`gradeP1`, Δq = +1) Sector Routing:**
Acting on the lower sector `Pm` lands strictly in `P0`; projecting the output
onto `Pp` isolates the `P0 → Pp` step.
-/
theorem gradeP1_maps_Pm_to_P0 (F : TripotentFrame A) (X : A) :
    F.gradeP1 X * F.Pm = F.P0 * X * F.Pm ∧
    F.Pp * (F.gradeP1 X * F.Pm) = 0 := by
  unfold TripotentFrame.gradeP1
  constructor
  · calc (F.Pp * X * F.P0 + F.P0 * X * F.Pm) * F.Pm
        = F.Pp * X * (F.P0 * F.Pm) + F.P0 * X * (F.Pm * F.Pm) := by noncomm_ring
      _ = F.P0 * X * F.Pm := by rw [F.P0_Pm, F.hmm]; noncomm_ring
  · calc F.Pp * ((F.Pp * X * F.P0 + F.P0 * X * F.Pm) * F.Pm)
        = F.Pp * F.Pp * X * (F.P0 * F.Pm) + (F.Pp * F.P0) * X * (F.Pm * F.Pm) := by noncomm_ring
      _ = 0 := by rw [F.P0_Pm, F.Pp_P0, F.hpp]; noncomm_ring

theorem gradeP1_maps_P0_to_Pp (F : TripotentFrame A) (X : A) :
    F.gradeP1 X * F.P0 = F.Pp * X * F.P0 := by
  unfold TripotentFrame.gradeP1
  calc (F.Pp * X * F.P0 + F.P0 * X * F.Pm) * F.P0
      = F.Pp * X * (F.P0 * F.P0) + F.P0 * X * (F.Pm * F.P0) := by noncomm_ring
    _ = F.Pp * X * F.P0 := by rw [F.P0_idem, F.Pm_P0]; noncomm_ring

/--
**Sequential Two-Step Transfer Composition (`(d, p)` ∘ `(d, p)` = `(t, p)` / `(³He, p)`):**
Composing two `gradeP1` single-nucleon transfers produces a pure `gradeP2`
two-nucleon pair transfer `Pp * (X * P0 * Y) * Pm`.
-/
theorem gradeP1_comp_gradeP1_eq_gradeP2 (F : TripotentFrame A) (X Y : A) :
    F.gradeP1 X * F.gradeP1 Y = F.gradeP2 (X * F.P0 * Y) := by
  unfold TripotentFrame.gradeP1 TripotentFrame.gradeP2
  calc (F.Pp * X * F.P0 + F.P0 * X * F.Pm) * (F.Pp * Y * F.P0 + F.P0 * Y * F.Pm)
      = F.Pp * X * (F.P0 * F.Pp) * Y * F.P0 +
        F.Pp * X * (F.P0 * F.P0) * Y * F.Pm +
        F.P0 * X * (F.Pm * F.Pp) * Y * F.P0 +
        F.P0 * X * (F.Pm * F.P0) * Y * F.Pm := by noncomm_ring
    _ = F.Pp * (X * F.P0 * Y) * F.Pm := by
        rw [F.P0_Pp, F.P0_idem, F.hmp, F.Pm_P0]; noncomm_ring

/--
**Two-Nucleon Transfer (`gradeP2`, Δq = +2) Exact Support & Nilpotency:**
`gradeP2 Y` maps `Pm` directly into `Pp` and squares to zero (`(gradeP2 Y)² = 0`).
-/
theorem gradeP2_support_and_nilpotent (F : TripotentFrame A) (X Y : A) :
    F.Pp * F.gradeP2 Y * F.Pm = F.gradeP2 Y ∧
    F.gradeP2 X * F.gradeP2 Y = 0 := by
  unfold TripotentFrame.gradeP2
  constructor
  · calc F.Pp * (F.Pp * Y * F.Pm) * F.Pm
        = (F.Pp * F.Pp) * Y * (F.Pm * F.Pm) := by noncomm_ring
      _ = F.Pp * Y * F.Pm := by rw [F.hpp, F.hmm]
  · calc (F.Pp * X * F.Pm) * (F.Pp * Y * F.Pm)
        = F.Pp * X * (F.Pm * F.Pp) * Y * F.Pm := by noncomm_ring
      _ = 0 := by rw [F.hmp]; noncomm_ring

theorem gradeP2_comp_gradeP1_eq_zero (F : TripotentFrame A) (X Y : A) :
    F.gradeP2 X * F.gradeP1 Y = 0 := by
  unfold TripotentFrame.gradeP2 TripotentFrame.gradeP1
  calc (F.Pp * X * F.Pm) * (F.Pp * Y * F.P0 + F.P0 * Y * F.Pm)
      = F.Pp * X * (F.Pm * F.Pp) * Y * F.P0 +
        F.Pp * X * (F.Pm * F.P0) * Y * F.Pm := by noncomm_ring
    _ = 0 := by rw [F.hmp, F.Pm_P0]; noncomm_ring

/--
**Sequential Two-Step Removal Composition (`(p, d)` ∘ `(p, d)` = `(p, t)` / `(p, ³He)`):**
Composing two `gradeM1` single-nucleon removal transfers produces a pure `gradeM2`
two-nucleon removal transfer `Pm * (X * P0 * Y) * Pp`.
-/
theorem gradeM1_comp_gradeM1_eq_gradeM2 (F : TripotentFrame A) (X Y : A) :
    F.gradeM1 X * F.gradeM1 Y = F.gradeM2 (X * F.P0 * Y) := by
  unfold TripotentFrame.gradeM1 TripotentFrame.gradeM2
  calc (F.P0 * X * F.Pp + F.Pm * X * F.P0) * (F.P0 * Y * F.Pp + F.Pm * Y * F.P0)
      = F.P0 * X * (F.Pp * F.P0) * Y * F.Pp +
        F.P0 * X * (F.Pp * F.Pm) * Y * F.P0 +
        F.Pm * X * (F.P0 * F.P0) * Y * F.Pp +
        F.Pm * X * (F.P0 * F.Pm) * Y * F.P0 := by noncomm_ring
    _ = F.Pm * (X * F.P0 * Y) * F.Pp := by
        rw [F.Pp_P0, F.hpm, F.P0_idem, F.P0_Pm]; noncomm_ring

end TripotentTransferAlgebra

section TransferSumRuleAdjoint

variable {A : Type*} [Ring A] [StarRing A]

/--
**Adjoint Pair-Transfer Sum-Rule Carrier:**
For a self-adjoint `TripotentFrame` (`star Pp = Pp`, `star Pm = Pm`),
the pair-transfer strength operator `star (F.gradeP2 Y) * F.gradeP2 Y`
is strictly supported on the initial `Pm` subspace.
-/
theorem gradeP2_star_mul_supported_on_Pm
    (F : TripotentFrame A) (hPp : star F.Pp = F.Pp) (hPm : star F.Pm = F.Pm) (Y : A) :
    F.Pm * (star (F.gradeP2 Y) * F.gradeP2 Y) * F.Pm =
      star (F.gradeP2 Y) * F.gradeP2 Y := by
  unfold TripotentFrame.gradeP2
  have hstar : star (F.Pp * Y * F.Pm) = F.Pm * star Y * F.Pp := by
    rw [star_mul, star_mul, hPp, hPm]; noncomm_ring
  rw [hstar]
  calc F.Pm * ((F.Pm * star Y * F.Pp) * (F.Pp * Y * F.Pm)) * F.Pm
      = (F.Pm * F.Pm) * star Y * F.Pp * F.Pp * Y * (F.Pm * F.Pm) := by noncomm_ring
    _ = (F.Pm * star Y * F.Pp) * (F.Pp * Y * F.Pm) := by rw [F.hmm]; noncomm_ring

/--
**Isospin Mirror Symmetry of Pair Transfer Strengths:**
Under an involution `T` (`T * T = 1`, `star T = T`) swapping `Pp ↔ Pm`,
pair addition (`gradeP2`) on `T * X * T` conjugates cleanly to pair removal (`gradeM2`) on `X`.
-/
theorem gradeP2_isospin_mirror_invariance
    (F : TripotentFrame A) (T X : A)
    (hT_sq : T * T = 1) (hT_star : star T = T)
    (hPp : star F.Pp = F.Pp) (hPm : star F.Pm = F.Pm)
    (h_swap_p : T * F.Pp * T = F.Pm) (h_swap_m : T * F.Pm * T = F.Pp) :
    star (F.gradeP2 (T * X * T)) * F.gradeP2 (T * X * T) =
      T * (star (F.gradeM2 X) * F.gradeM2 X) * T := by
  unfold TripotentFrame.gradeP2 TripotentFrame.gradeM2
  rw [star_mul, star_mul, star_mul, star_mul, star_mul, star_mul]
  rw [hPp, hPm, hT_star]
  have h2 : F.Pp * T = T * F.Pm := by
    calc F.Pp * T = (T * T) * F.Pp * T := by rw [hT_sq, one_mul]
      _ = T * (T * F.Pp * T) := by noncomm_ring
      _ = T * F.Pm := by rw [h_swap_p]
  have h4 : F.Pm * T = T * F.Pp := by
    calc F.Pm * T = (T * T) * F.Pm * T := by rw [hT_sq, one_mul]
      _ = T * (T * F.Pm * T) := by noncomm_ring
      _ = T * F.Pp := by rw [h_swap_m]
  calc F.Pm * (T * (star X * T) * F.Pp) * (F.Pp * (T * X * T) * F.Pm)
      = (F.Pm * T) * star X * (T * F.Pp * F.Pp * T) * X * (T * F.Pm) := by noncomm_ring
    _ = (F.Pm * T) * star X * (T * F.Pp * F.Pp * T) * X * (T * F.Pm * (T * T)) := by
        rw [hT_sq, mul_one]
    _ = (F.Pm * T) * star X * ((T * F.Pp * T) * (T * F.Pp * T)) * X * (T * F.Pm * T) * T := by
        calc (F.Pm * T) * star X * (T * F.Pp * F.Pp * T) * X * (T * F.Pm * (T * T))
            = (F.Pm * T) * star X * (T * F.Pp * 1 * F.Pp * T) * X * (T * F.Pm * T) * T := by
                simp only [mul_one, mul_assoc]
          _ = (F.Pm * T) * star X * (T * F.Pp * (T * T) * F.Pp * T) * X * (T * F.Pm * T) * T := by
                rw [hT_sq]
          _ = (F.Pm * T) * star X * ((T * F.Pp * T) * (T * F.Pp * T)) * X * (T * F.Pm * T) * T := by
                noncomm_ring
    _ = (T * F.Pp) * star X * (F.Pm * F.Pm) * X * F.Pp * T := by
        rw [h4, h_swap_p, h_swap_m]
    _ = T * (F.Pp * (star X * F.Pm) * (F.Pm * X * F.Pp)) * T := by noncomm_ring

end TransferSumRuleAdjoint

-- ============================================================================
-- Section 4: 1933 Majorana Space-Exchange, 1937 Dirac Velocity, & Bosonic Boost
-- ============================================================================

section Majorana1933And1937

variable {A : Type*} [Ring A]

/-- Majorana 1933 spin-isospin exchange algebra `P_M = -P_σ P_τ`. -/
structure SpinIsospinExchange (A : Type*) [Ring A] where
  Pσ : A
  Pτ : A
  hσ_sq : Pσ * Pσ = 1
  hτ_sq : Pτ * Pτ = 1
  h_comm : Pσ * Pτ = Pτ * Pσ

namespace SpinIsospinExchange

def trivial (A : Type*) [Ring A] : SpinIsospinExchange A where
  Pσ := 1; Pτ := 1
  hσ_sq := mul_one 1
  hτ_sq := mul_one 1
  h_comm := rfl

instance (A : Type*) [Ring A] : Inhabited (SpinIsospinExchange A) where
  default := trivial A

variable (E : SpinIsospinExchange A)

def PM : A := -(E.Pσ * E.Pτ)

theorem PM_sq_one : E.PM * E.PM = 1 := by
  unfold PM
  calc (-(E.Pσ * E.Pτ)) * (-(E.Pσ * E.Pτ))
      = E.Pσ * (E.Pτ * E.Pσ) * E.Pτ := by noncomm_ring
    _ = (E.Pσ * E.Pσ) * (E.Pτ * E.Pτ) := by rw [← E.h_comm]; noncomm_ring
    _ = 1 := by rw [E.hσ_sq, E.hτ_sq, mul_one]

theorem PM_deuteron_channel {v : A} (hσ : E.Pσ * v = v) (hτ : E.Pτ * v = -v) :
    E.PM * v = v := by
  unfold PM
  calc (-(E.Pσ * E.Pτ)) * v = -(E.Pσ * (E.Pτ * v)) := by noncomm_ring
    _ = E.Pσ * v := by rw [hτ]; noncomm_ring
    _ = v := hσ

theorem PM_singlet_channel {v : A} (hσ : E.Pσ * v = -v) (hτ : E.Pτ * v = v) :
    E.PM * v = v := by
  unfold PM
  calc (-(E.Pσ * E.Pτ)) * v = -(E.Pσ * (E.Pτ * v)) := by noncomm_ring
    _ = v := by rw [hτ, hσ]; abel

theorem PM_triplet_channel {v : A} (hσ : E.Pσ * v = v) (hτ : E.Pτ * v = v) :
    E.PM * v = -v := by
  unfold PM
  calc (-(E.Pσ * E.Pτ)) * v = -(E.Pσ * (E.Pτ * v)) := by noncomm_ring
    _ = -v := by rw [hτ, hσ]

end SpinIsospinExchange

theorem pair_transfer_exchange_covariant (F : TripotentFrame A) (P_M X : A)
    (hPM_Pp : P_M * F.Pp = F.Pp * P_M)
    (hPM_Pm : P_M * F.Pm = F.Pm * P_M) :
    P_M * F.gradeP2 X * P_M = F.gradeP2 (P_M * X * P_M) := by
  unfold TripotentFrame.gradeP2
  calc P_M * (F.Pp * X * F.Pm) * P_M
      = (P_M * F.Pp) * X * (F.Pm * P_M) := by noncomm_ring
    _ = F.Pp * (P_M * X * P_M) * F.Pm := by rw [hPM_Pp, ← hPM_Pm]; noncomm_ring

/--
**Exact Pair-Transfer Isospin Selection Rule (explaining `S(³He,p) = 0` on `T=1` `⁶⁶As(9⁺)`):**
Opposite exchange-parity states (`w * P_M = w`, `P_M * v = -v`) satisfy
`2 * (w * gradeP2 X * v) = 0`.
-/
theorem pair_transfer_selection_forbidden (F : TripotentFrame A) (P_M X w v : A)
    (hPM_sq : P_M * P_M = 1)
    (hPM_Pp : P_M * F.Pp = F.Pp * P_M)
    (hPM_Pm : P_M * F.Pm = F.Pm * P_M)
    (hX_comm : P_M * X = X * P_M)
    (hw_even : w * P_M = w)
    (hv_odd  : P_M * v = -v) :
    w * F.gradeP2 X * v + w * F.gradeP2 X * v = 0 := by
  have hX_conj : P_M * X * P_M = X := by
    calc P_M * X * P_M = X * (P_M * P_M) := by rw [hX_comm]; noncomm_ring
      _ = X := by rw [hPM_sq, mul_one]
  have hcov : P_M * F.gradeP2 X * P_M = F.gradeP2 X := by
    rw [pair_transfer_exchange_covariant F P_M X hPM_Pp hPM_Pm, hX_conj]
  have hneg : w * F.gradeP2 X * v = -(w * F.gradeP2 X * v) := by
    calc w * F.gradeP2 X * v
        = (w * P_M) * F.gradeP2 X * v := by rw [hw_even]
      _ = -(w * (P_M * F.gradeP2 X) * (P_M * v)) := by rw [hv_odd]; noncomm_ring
      _ = -(w * (P_M * F.gradeP2 X * P_M) * v) := by noncomm_ring
      _ = -(w * F.gradeP2 X * v) := by rw [hcov]
  calc w * F.gradeP2 X * v + w * F.gradeP2 X * v
      = w * F.gradeP2 X * v + (-(w * F.gradeP2 X * v)) := by rw [← hneg]
    _ = 0 := by noncomm_ring

/-- 1932 Majorana infinite-component bosonic boost commutator `[K₊, K₋] = -K₃`. -/
theorem majorana_bosonic_boost_commutator (a1 a1d a2 a2d : A)
    (ccr1 : a1 * a1d - a1d * a1 = 1) (ccr2 : a2 * a2d - a2d * a2 = 1)
    (comm_a1d2 : a1 * a2d = a2d * a1) (comm_a2d1 : a2 * a1d = a1d * a2) :
    let Kplus  := a1d * a2d
    let Kminus := a1 * a2
    let Kthree := a1d * a1 + a2d * a2 + 1
    Kplus * Kminus - Kminus * Kplus = -Kthree := by
  intro Kplus Kminus Kthree
  have h1 : a1 * a1d = a1d * a1 + 1 := by
    calc a1 * a1d = (a1 * a1d - a1d * a1) + a1d * a1 := by noncomm_ring
      _ = a1d * a1 + 1 := by rw [ccr1]; abel
  have h2 : a2 * a2d = a2d * a2 + 1 := by
    calc a2 * a2d = (a2 * a2d - a2d * a2) + a2d * a2 := by noncomm_ring
      _ = a2d * a2 + 1 := by rw [ccr2]; abel
  have h_prod1 : (a1 * a2) * (a1d * a2d) = (a1d * a1 + 1) * (a2d * a2 + 1) := by
    calc (a1 * a2) * (a1d * a2d) = a1 * (a2 * a1d) * a2d := by noncomm_ring
      _ = (a1 * a1d) * (a2 * a2d) := by rw [comm_a2d1]; noncomm_ring
      _ = (a1d * a1 + 1) * (a2d * a2 + 1) := by rw [h1, h2]
  have h_prod2 : (a1d * a2d) * (a1 * a2) = a1d * a1 * a2d * a2 := by
    calc (a1d * a2d) * (a1 * a2) = a1d * (a2d * a1) * a2 := by noncomm_ring
      _ = a1d * a1 * a2d * a2 := by rw [← comm_a1d2]; noncomm_ring
  dsimp [Kplus, Kminus, Kthree]
  rw [h_prod1, h_prod2]
  noncomm_ring

/-- Majorana 1937 Dirac Gamma pair (`i γ^μ` real): `γ⁰⋆ = γ⁰`, `γᵏ⋆ = -γᵏ`. -/
structure Majorana1937Gamma (A : Type*) [Ring A] [StarRing A] where
  g0 : A
  gk : A
  h0_sq : g0 * g0 = 1
  hk_sq : gk * gk = -1
  h0_star : star g0 = g0
  hk_star : star gk = -gk
  anticomm : g0 * gk + gk * g0 = 0

namespace Majorana1937Gamma

def alphaK {A : Type*} [Ring A] [StarRing A] (G : Majorana1937Gamma A) : A := G.g0 * G.gk

theorem alphaK_self_adjoint {A : Type*} [Ring A] [StarRing A] (G : Majorana1937Gamma A) :
    star G.alphaK = G.alphaK := by
  unfold alphaK
  rw [star_mul, G.hk_star, G.h0_star]
  have hgk0 : G.gk * G.g0 = -(G.g0 * G.gk) := by
    calc G.gk * G.g0 = (G.g0 * G.gk + G.gk * G.g0) - G.g0 * G.gk := by noncomm_ring
      _ = -(G.g0 * G.gk) := by rw [G.anticomm]; noncomm_ring
  calc (-G.gk) * G.g0 = -(G.gk * G.g0) := by noncomm_ring
    _ = G.g0 * G.gk := by rw [hgk0]; abel

theorem alphaK_sq_one {A : Type*} [Ring A] [StarRing A] (G : Majorana1937Gamma A) :
    G.alphaK * G.alphaK = 1 := by
  unfold alphaK
  have hgk0 : G.gk * G.g0 = -(G.g0 * G.gk) := by
    calc G.gk * G.g0 = (G.g0 * G.gk + G.gk * G.g0) - G.g0 * G.gk := by noncomm_ring
      _ = -(G.g0 * G.gk) := by rw [G.anticomm]; noncomm_ring
  calc (G.g0 * G.gk) * (G.g0 * G.gk) = G.g0 * (G.gk * G.g0) * G.gk := by noncomm_ring
    _ = -((G.g0 * G.g0) * (G.gk * G.gk)) := by rw [hgk0]; noncomm_ring
    _ = 1 := by rw [G.h0_sq, G.hk_sq]; noncomm_ring

end Majorana1937Gamma

def majG0 : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, -1]
def majGk : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; -1, 0]

def majorana1937Witness : Majorana1937Gamma (Matrix (Fin 2) (Fin 2) ℤ) where
  g0 := majG0
  gk := majGk
  h0_sq := by decide
  hk_sq := by decide
  h0_star := by decide
  hk_star := by decide
  anticomm := by decide

theorem majorana1937Witness_noncomm : majG0 * majGk ≠ majGk * majG0 := by
  decide

end Majorana1933And1937

end InfoGeometry.SuperGrassmannian.TripotentTransferSelectionBridge
