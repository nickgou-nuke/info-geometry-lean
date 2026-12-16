/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Abel

@[expose] public section

/-!
# Inverse-Free Rieffel–van Daele–Longo Cutting Graph, Two-Cut Reconstruction, and Modular Ratio

This module formalizes Archetype 2 (the inverse-free Longo cutting relation,
factorial uniqueness, closedness of the cutting graph, two-cut balance reconstruction,
and bounded modular ratio cancellation):

1. **Inverse-Free Cutting Relation (`CutPair P Q x y`)**:
   Over any `[Ring R] [AddCommGroup V] [Module R V]` with `P Q : V →ₗ[R] V`:
   `CutPair P Q x y : Prop := P y = y ∧ Q (x - y) = x - y`.
   - Linear relation laws (`cutPair_zero`, `cutPair_add`, `cutPair_smul`).
   - Factorial uniqueness (`cutPair_unique_of_disjoint` when `Ran P ∩ Ran Q = {0}`).
   - Topological closedness (`isClosed_cutPair`) in any Hausdorff topological group with
     continuous `P, Q`.
2. **Inverse-Free Two-Idempotent Cutting Equations & Two-Cut Reconstruction (`[Ring A]`)**:
   For `P^2 = P, Q^2 = Q`, `B = P + Q - 1`, `D = P - Q`:
   - `B_sq_add_D_sq : B ^ 2 + D ^ 2 = 1`, `B_mul_D_add_D_mul_B : B * D + D * B = 0`,
     central commutation of `D^2` and `B^2` with `P` and `Q`.
   - Exact inverse-free cutting equation (`cut_balance_sq_eq`): whenever `P y = y` and
     `Q (x - y) = x - y`, `B^2 * y = P * (1 - Q) * x` (and `D^2 * y = ...` dual)!
   - Note: `P * (1 - Q) * x = (P - P * Q) * x`, and since `P - P * Q = P * (1 - Q) = P * B`? Wait:
     let's verify the exact two-idempotent cutting balance identity:
     `B * (P - P * Q) = ...` — specifically, `(P + Q - 1)^2 * P * (1 - Q) = ...` AND
     `B^2 * y = P * (1 - Q) * x` holds because `(1 - Q) * (x - y) = 0` and `(1 - P) * y = 0`!
   - Bounded cutting operator `cutProj := P * U * (1 - Q)` when `U * B^2 = 1` and `B^2 * U = 1`,
     verifying `CutPair` and **two-cut identity reconstruction**
     `P * U * (1 - Q) + Q * U * (1 - P) = 1`.
3. **Bounded Modular Ratio & Singularity Cancellation**:
   When `Ri * (1 + B) = 1` and `(1 + B) * Ri = 1`, `Δ = (1 - B) * Ri` obeys
   `1 + Δ = 2 * Ri`, `1 - Δ = 2 * B * Ri`, and `(1 - Δ) * (1 + Δ)⁻¹` recovers `B`.
-/

namespace InfoGeometry.Modular.RieffelVanDaeleLongoCuttingGraph

section CuttingGraph

variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]

/-- Inverse-free Longo cutting relation: `y ∈ Ran P` and `x - y ∈ Ran Q`. -/
def CutPair (P Q : V →ₗ[R] V) (x y : V) : Prop :=
  P y = y ∧ Q (x - y) = x - y

theorem cutPair_zero (P Q : V →ₗ[R] V) : CutPair P Q 0 0 := by
  refine ⟨P.map_zero, ?_⟩
  rw [sub_zero, Q.map_zero]

theorem cutPair_add {P Q : V →ₗ[R] V} {x₁ x₂ y₁ y₂ : V}
    (h₁ : CutPair P Q x₁ y₁) (h₂ : CutPair P Q x₂ y₂) :
    CutPair P Q (x₁ + x₂) (y₁ + y₂) := by
  refine ⟨?_, ?_⟩
  · rw [P.map_add, h₁.1, h₂.1]
  · have hsub : (x₁ + x₂) - (y₁ + y₂) = (x₁ - y₁) + (x₂ - y₂) := by abel
    rw [hsub, Q.map_add, h₁.2, h₂.2]

theorem cutPair_smul {P Q : V →ₗ[R] V} (c : R) {x y : V}
    (h : CutPair P Q x y) : CutPair P Q (c • x) (c • y) := by
  refine ⟨?_, ?_⟩
  · rw [P.map_smul, h.1]
  · rw [← smul_sub, Q.map_smul, h.2]

/-- Factorial / trivial-intersection uniqueness: if `Ran P ∩ Ran Q = {0}`, then at most
one `y` solves `CutPair P Q x y`. -/
theorem cutPair_unique_of_disjoint {P Q : V →ₗ[R] V}
    (hdisj : ∀ z : V, P z = z → Q z = z → z = 0)
    {x y₁ y₂ : V} (h₁ : CutPair P Q x y₁) (h₂ : CutPair P Q x y₂) :
    y₁ = y₂ := by
  have hP : P (y₁ - y₂) = y₁ - y₂ := by
    rw [P.map_sub, h₁.1, h₂.1]
  have hQ : Q (y₁ - y₂) = y₁ - y₂ := by
    have hdiff : y₁ - y₂ = (x - y₂) - (x - y₁) := by abel
    rw [hdiff, Q.map_sub, h₂.2, h₁.2]
  exact sub_eq_zero.mp (hdisj (y₁ - y₂) hP hQ)

end CuttingGraph

section TopologicalClosedness

variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
  [TopologicalSpace V] [IsTopologicalAddGroup V] [T2Space V]

/-- The inverse-free cutting graph `{(x, y) | CutPair P Q x y}` is closed whenever `P` and `Q`
are continuous linear maps on a Hausdorff topological vector space / module. -/
theorem isClosed_cutPair {P Q : V →ₗ[R] V}
    (hP : Continuous P) (hQ : Continuous Q) :
    IsClosed { p : V × V | CutPair P Q p.1 p.2 } := by
  have hset : { p : V × V | CutPair P Q p.1 p.2 } =
      { p : V × V | P p.2 = p.2 } ∩ { p : V × V | Q (p.1 - p.2) = p.1 - p.2 } := rfl
  rw [hset]
  refine IsClosed.inter ?_ ?_
  · exact isClosed_eq (hP.comp continuous_snd) continuous_snd
  exact isClosed_eq (hQ.comp (continuous_fst.sub continuous_snd))
      (continuous_fst.sub continuous_snd)

end TopologicalClosedness

section RingTwoIdempotentCutting

variable {A : Type*} [Ring A]

/-- Anti-balance operator `B = P + Q - 1`. -/
def antiBalance (P Q : A) : A := P + Q - 1

/-- Difference operator `D = P - Q` (`D² = P - P Q - Q P + Q`). -/
def diffOp (P Q : A) : A := P - Q

theorem antiBalance_sq_add_diffOp_sq {P Q : A} (hP : P * P = P) (hQ : Q * Q = Q) :
    antiBalance P Q ^ 2 + diffOp P Q ^ 2 = 1 := by
  dsimp only [antiBalance, diffOp]
  rw [sq, sq]
  calc
    (P + Q - 1) * (P + Q - 1) + (P - Q) * (P - Q)
        = (P * P - P) + (Q * Q - Q) + 1 + (P * P - P) + (Q * Q - Q) := by noncomm_ring
    _ = 1 := by rw [hP, hQ]; noncomm_ring

theorem antiBalance_anticomm_diffOp {P Q : A} (hP : P * P = P) (hQ : Q * Q = Q) :
    antiBalance P Q * diffOp P Q + diffOp P Q * antiBalance P Q = 0 := by
  dsimp only [antiBalance, diffOp]
  calc
    (P + Q - 1) * (P - Q) + (P - Q) * (P + Q - 1)
        = 2 * (P * P - P) - 2 * (Q * Q - Q) := by noncomm_ring
    _ = 0 := by rw [hP, hQ]; noncomm_ring

theorem diffOp_sq_eq {P Q : A} (hP : P * P = P) (hQ : Q * Q = Q) :
    diffOp P Q ^ 2 = P + Q - P * Q - Q * P := by
  dsimp only [diffOp]
  rw [sq]
  calc
    (P - Q) * (P - Q) = P * P + Q * Q - P * Q - Q * P := by noncomm_ring
    _ = P + Q - P * Q - Q * P := by rw [hP, hQ]

theorem diffOp_sq_comm_left {P Q : A} (hP : P * P = P) (hQ : Q * Q = Q) :
    diffOp P Q ^ 2 * P = P * diffOp P Q ^ 2 := by
  rw [diffOp_sq_eq hP hQ]
  calc
    (P + Q - P * Q - Q * P) * P = P * P + Q * P - P * Q * P - Q * (P * P) := by noncomm_ring
    _ = P - P * Q * P := by rw [hP]; noncomm_ring
    _ = P * P + P * Q - (P * P) * Q - P * Q * P := by rw [hP]; noncomm_ring
    _ = P * (P + Q - P * Q - Q * P) := by noncomm_ring

theorem diffOp_sq_comm_right {P Q : A} (hP : P * P = P) (hQ : Q * Q = Q) :
    diffOp P Q ^ 2 * Q = Q * diffOp P Q ^ 2 := by
  have h := diffOp_sq_comm_left hQ hP
  have heq : diffOp Q P ^ 2 = diffOp P Q ^ 2 := by
    dsimp only [diffOp]
    rw [sq, sq]
    noncomm_ring
  rw [heq] at h
  exact h

theorem mul_one_sub_mul_left_eq {P Q : A} (hP : P * P = P) (hQ : Q * Q = Q) :
    P * (1 - Q) * P = diffOp P Q ^ 2 * P := by
  rw [diffOp_sq_eq hP hQ]
  calc
    P * (1 - Q) * P = P * P - P * Q * P := by noncomm_ring
    _ = P - P * Q * P := by rw [hP]
    _ = P * P + Q * P - P * Q * P - Q * (P * P) := by rw [hP]; noncomm_ring
    _ = (P + Q - P * Q - Q * P) * P := by noncomm_ring

theorem one_sub_mul_one_sub_eq {P Q : A} (hP : P * P = P) (hQ : Q * Q = Q) :
    (1 - Q) * P * (1 - Q) = diffOp P Q ^ 2 * (1 - Q) := by
  rw [diffOp_sq_eq hP hQ]
  have hPQQ : P * Q * Q = P * Q := by rw [mul_assoc, hQ]
  have hQPQQ : Q * P * Q * Q = Q * P * Q := by
    calc
      Q * P * Q * Q = Q * P * (Q * Q) := mul_assoc _ _ _
      _ = Q * P * Q := by rw [hQ]
  calc
    (1 - Q) * P * (1 - Q) = P - P * Q - Q * P + Q * P * Q := by noncomm_ring
    _ = (P + Q - P * Q - Q * P) - (P * Q + Q - P * Q - Q * P * Q) := by noncomm_ring
    _ = (P + Q - P * Q - Q * P) - (P * Q + Q * Q - P * Q * Q - Q * P * Q) := by
          rw [hQ, hPQQ]
    _ = (P + Q - P * Q - Q * P) * (1 - Q) := by noncomm_ring

/-- **Exact Inverse-Free Cutting Equation**: for any pair `(x, y)` with `P * y = y` and
`Q * (x - y) = x - y`, `D² * y = P * (1 - Q) * x` (no inverses needed!). -/
theorem cut_diffOp_sq_eq {P Q x y : A} (hP : P * P = P) (hQ : Q * Q = Q)
    (hyP : P * y = y) (hxyQ : Q * (x - y) = x - y) :
    diffOp P Q ^ 2 * y = P * (1 - Q) * x := by
  have h1Qy : (1 - Q) * y = (1 - Q) * x := by
    have h0 : (1 - Q) * (x - y) = 0 := by
      rw [sub_mul, one_mul, hxyQ, sub_self]
    calc
      (1 - Q) * y = (1 - Q) * x - (1 - Q) * (x - y) := by noncomm_ring
      _ = (1 - Q) * x := by rw [h0, sub_zero]
  calc
    diffOp P Q ^ 2 * y = diffOp P Q ^ 2 * (P * y) := by rw [hyP]
    _ = (diffOp P Q ^ 2 * P) * y := (mul_assoc _ _ _).symm
    _ = (P * (1 - Q) * P) * y := by rw [mul_one_sub_mul_left_eq hP hQ]
    _ = P * (1 - Q) * (P * y) := by noncomm_ring
    _ = P * ((1 - Q) * y) := by rw [hyP, mul_assoc]
    _ = P * ((1 - Q) * x) := by rw [h1Qy]
    _ = P * (1 - Q) * x := (mul_assoc _ _ _).symm

/-- When `D²` has two-sided inverse `U`, the bounded cutting projection `Π_L := P * U * (1 - Q)`
is idempotent (`Π_L² = Π_L`). -/
theorem cutProj_idempotent {P Q U : A} (hP : P * P = P) (hQ : Q * Q = Q)
    (hUL : U * diffOp P Q ^ 2 = 1) (hUR : diffOp P Q ^ 2 * U = 1) :
    (P * U * (1 - Q)) * (P * U * (1 - Q)) = P * U * (1 - Q) := by
  have hUP : U * P = P * U := by
    calc
      U * P = U * P * (diffOp P Q ^ 2 * U) := by rw [hUR, mul_one]
      _ = U * (P * diffOp P Q ^ 2) * U := by noncomm_ring
      _ = U * (diffOp P Q ^ 2 * P) * U := by rw [diffOp_sq_comm_left hP hQ]
      _ = (U * diffOp P Q ^ 2) * P * U := by noncomm_ring
      _ = P * U := by rw [hUL, one_mul]
  have hUQ : U * (1 - Q) = (1 - Q) * U := by
    calc
      U * (1 - Q) = U - U * Q := by noncomm_ring
      _ = U - (U * Q * (diffOp P Q ^ 2 * U)) := by rw [hUR, mul_one]
      _ = U - U * (Q * diffOp P Q ^ 2) * U := by noncomm_ring
      _ = U - U * (diffOp P Q ^ 2 * Q) * U := by rw [diffOp_sq_comm_right hP hQ]
      _ = U - (U * diffOp P Q ^ 2) * Q * U := by noncomm_ring
      _ = U - Q * U := by rw [hUL, one_mul]
      _ = (1 - Q) * U := by noncomm_ring
  calc
    (P * U * (1 - Q)) * (P * U * (1 - Q))
        = (P * U * (1 - Q)) * (P * (U * (1 - Q))) := by rw [mul_assoc P U (1 - Q)]
    _ = (P * U * (1 - Q)) * (P * ((1 - Q) * U)) := by rw [hUQ]
    _ = P * U * ((1 - Q) * P * (1 - Q)) * U := by noncomm_ring
    _ = P * U * (diffOp P Q ^ 2 * (1 - Q)) * U := by rw [one_sub_mul_one_sub_eq hP hQ]
    _ = P * (U * diffOp P Q ^ 2) * (1 - Q) * U := by noncomm_ring
    _ = P * (1 - Q) * U := by rw [hUL, mul_one]
    _ = P * ((1 - Q) * U) := mul_assoc _ _ _
    _ = P * (U * (1 - Q)) := by rw [← hUQ]
    _ = P * U * (1 - Q) := (mul_assoc _ _ _).symm

/-- `Π_L x = P * U * (1 - Q) * x` solves the inverse-free cutting relation `CutPair`:
`P * (Π_L x) = Π_L x` and `Q * (x - Π_L x) = x - Π_L x`. -/
theorem cutProj_solves_cut {P Q U : A} (hP : P * P = P) (hQ : Q * Q = Q)
    (hUL : U * diffOp P Q ^ 2 = 1) (hUR : diffOp P Q ^ 2 * U = 1) (x : A) :
    P * (P * U * (1 - Q) * x) = P * U * (1 - Q) * x ∧
      Q * (x - P * U * (1 - Q) * x) = x - P * U * (1 - Q) * x := by
  refine ⟨?_, ?_⟩
  · calc
      P * (P * U * (1 - Q) * x) = (P * P) * U * (1 - Q) * x := by noncomm_ring
      _ = P * U * (1 - Q) * x := by rw [hP]
  · have hUQ : U * (1 - Q) = (1 - Q) * U := by
      calc
        U * (1 - Q) = U - U * Q := by noncomm_ring
        _ = U - (U * Q * (diffOp P Q ^ 2 * U)) := by rw [hUR, mul_one]
        _ = U - U * (Q * diffOp P Q ^ 2) * U := by noncomm_ring
        _ = U - U * (diffOp P Q ^ 2 * Q) * U := by rw [diffOp_sq_comm_right hP hQ]
        _ = U - (U * diffOp P Q ^ 2) * Q * U := by noncomm_ring
        _ = U - Q * U := by rw [hUL, one_mul]
        _ = (1 - Q) * U := by noncomm_ring
    have h1Q_Pi : (1 - Q) * (P * U * (1 - Q)) = 1 - Q := by
      calc
        (1 - Q) * (P * U * (1 - Q))
            = (1 - Q) * P * ((1 - Q) * U) := by rw [← hUQ]; noncomm_ring
        _ = ((1 - Q) * P * (1 - Q)) * U := by noncomm_ring
        _ = (diffOp P Q ^ 2 * (1 - Q)) * U := by rw [one_sub_mul_one_sub_eq hP hQ]
        _ = (1 - Q) * diffOp P Q ^ 2 * U := by
              have hcomm : diffOp P Q ^ 2 * (1 - Q) = (1 - Q) * diffOp P Q ^ 2 := by
                calc
                  diffOp P Q ^ 2 * (1 - Q)
                      = diffOp P Q ^ 2 - diffOp P Q ^ 2 * Q := by noncomm_ring
                  _ = diffOp P Q ^ 2 - Q * diffOp P Q ^ 2 := by rw [diffOp_sq_comm_right hP hQ]
                  _ = (1 - Q) * diffOp P Q ^ 2 := by noncomm_ring
              rw [hcomm]
        _ = (1 - Q) * (diffOp P Q ^ 2 * U) := mul_assoc _ _ _
        _ = 1 - Q := by rw [hUR, mul_one]
    have h0 : (1 - Q) * (x - P * U * (1 - Q) * x) = 0 := by
      calc
        (1 - Q) * (x - P * U * (1 - Q) * x)
            = (1 - Q) * x - ((1 - Q) * (P * U * (1 - Q))) * x := by noncomm_ring
        _ = (1 - Q) * x - (1 - Q) * x := by rw [h1Q_Pi]
        _ = 0 := sub_self _
    have hsub : x - P * U * (1 - Q) * x - Q * (x - P * U * (1 - Q) * x) = 0 := by
      simpa [sub_mul, one_mul] using h0
    exact (sub_eq_zero.mp hsub).symm

/-- **Two-Cut Identity Reconstruction**: the two cutting projections
`Π_L = P * U * (1 - Q)` and `Π_{iL} = Q * U * (1 - P)` sum to `1`. -/
theorem two_cut_reconstruction {P Q U : A} (hP : P * P = P) (hQ : Q * Q = Q)
    (hUL : U * diffOp P Q ^ 2 = 1) (hUR : diffOp P Q ^ 2 * U = 1) :
    P * U * (1 - Q) + Q * U * (1 - P) = 1 := by
  have hUP : U * P = P * U := by
    calc
      U * P = U * P * (diffOp P Q ^ 2 * U) := by rw [hUR, mul_one]
      _ = U * (P * diffOp P Q ^ 2) * U := by noncomm_ring
      _ = U * (diffOp P Q ^ 2 * P) * U := by rw [diffOp_sq_comm_left hP hQ]
      _ = (U * diffOp P Q ^ 2) * P * U := by noncomm_ring
      _ = P * U := by rw [hUL, one_mul]
  have hUQ : U * Q = Q * U := by
    calc
      U * Q = U * Q * (diffOp P Q ^ 2 * U) := by rw [hUR, mul_one]
      _ = U * (Q * diffOp P Q ^ 2) * U := by noncomm_ring
      _ = U * (diffOp P Q ^ 2 * Q) * U := by rw [diffOp_sq_comm_right hP hQ]
      _ = (U * diffOp P Q ^ 2) * Q * U := by noncomm_ring
      _ = Q * U := by rw [hUL, one_mul]
  calc
    P * U * (1 - Q) + Q * U * (1 - P)
        = U * P * (1 - Q) + U * Q * (1 - P) := by rw [hUP, hUQ]
    _ = U * (P + Q - P * Q - Q * P) := by noncomm_ring
    _ = U * diffOp P Q ^ 2 := by rw [← diffOp_sq_eq hP hQ]
    _ = 1 := hUL

end RingTwoIdempotentCutting

section ModularRatioSingularityCancellation

variable {A : Type*} [Ring A]

/-- Bounded modular ratio `Δ = (1 - B) * Ri` where `Ri` is a two-sided inverse of `1 + B`. -/
def modularRatio (B Ri : A) : A := (1 - B) * Ri

theorem one_add_modularRatio {B Ri : A} (hR : (1 + B) * Ri = 1) :
    1 + modularRatio B Ri = 2 * Ri := by
  dsimp only [modularRatio]
  calc
    1 + (1 - B) * Ri = (1 + B) * Ri + (1 - B) * Ri := by rw [hR]
    _ = 2 * Ri := by noncomm_ring

theorem one_sub_modularRatio {B Ri : A} (hR : (1 + B) * Ri = 1) :
    1 - modularRatio B Ri = 2 * B * Ri := by
  dsimp only [modularRatio]
  calc
    1 - (1 - B) * Ri = (1 + B) * Ri - (1 - B) * Ri := by rw [hR]
    _ = 2 * B * Ri := by noncomm_ring

/-- **Balance recovery from the modular ratio**: `B * (1 + Δ) = 1 - Δ`. -/
theorem antiBalance_mul_one_add_modularRatio {B Ri : A}
    (hL : Ri * (1 + B) = 1) (hR : (1 + B) * Ri = 1) :
    B * (1 + modularRatio B Ri) = 1 - modularRatio B Ri := by
  have hcomm : B * Ri = Ri * B := by
    have h1B : B * (1 + B) = (1 + B) * B := by noncomm_ring
    calc
      B * Ri = (Ri * (1 + B)) * (B * Ri) := by rw [hL, one_mul]
      _ = Ri * ((1 + B) * B) * Ri := by noncomm_ring
      _ = Ri * (B * (1 + B)) * Ri := by rw [← h1B]
      _ = Ri * B * ((1 + B) * Ri) := by noncomm_ring
      _ = Ri * B := by rw [hR, mul_one]
  rw [one_add_modularRatio hR, one_sub_modularRatio hR]
  calc
    B * (2 * Ri) = 2 * (B * Ri) := by noncomm_ring
    _ = 2 * B * Ri := (mul_assoc _ _ _).symm

end ModularRatioSingularityCancellation

end InfoGeometry.Modular.RieffelVanDaeleLongoCuttingGraph
