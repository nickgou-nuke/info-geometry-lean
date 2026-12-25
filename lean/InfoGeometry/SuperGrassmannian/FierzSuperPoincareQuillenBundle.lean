/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.CliffordWeyl.DiracFierzShirokovBridge
import InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare
import InfoGeometry.SuperGrassmannian.OrthosymplecticSupermatrixBerezinian
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace InfoGeometry.SuperGrassmannian.FierzSuperPoincareQuillenBundle

open InfoGeometry.Clifford.CrawfordDiracBispinorDensities
open InfoGeometry.CliffordWeyl.DiracBilinearChannels
open InfoGeometry.CliffordWeyl.DiracFierzShirokovBridge
open InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare
open InfoGeometry.SuperGrassmannian.OrthosymplecticSupermatrixBerezinian

/-!
# Coordinate-Free Fierz Base, 5-Graded Super-Poincaré Parabolic Action,
# and Quillen–Berezinian Determinant Line Bundle

Connects three canonical repository pillars with zero carrier duplication:
1. **Universal Fierz Base (`UniversalFierzBase`)**: Dirac conjugation `Ψbar = Ψ⋆ * J`
   turns rank-1/rank-`k` Fierz dyads `M = Ψ * Ψbar` into homogeneous quadratic varieties
   `M² = Ψ * (Ψbar * Ψ) * Ψbar` (`R² = R` away from the horizon, `M² = 0` at `G = 0`),
   invariant under internal frame changes `Ψ ↦ Ψ * U` (and specialized concretely to the
   16-channel 4D Dirac dyad `diracDyad`).
2. **5-Graded Super-Poincaré Parabolic Stabilizer (`SuperPoincareFierzAction`)**: inside
   `TripotentFrame`, `gradeP1 ⊕ gradeP2` stabilizes the base projector `Pp`, closes
   `{Q₁, Q₂} ∈ gradeP2`, and forms a cubic-nilpotent (`N³ = 0`) super-translation radical.
3. **Quillen–Berezinian Line Bundle (`QuillenBerezinianFiberCocycle`)**: frame gauge
   transformations on the base act on sections via the multiplicative Berezinian 1-cocycle
   (`berezinianRatio (M * U) = berezinianRatio M * berezinianRatio U`, trivial on unipotent
   parabolic shifts), while the projector curvature `F₁₂ = R [d₁R, d₂R] R` transforms covariantly.
-/

section UniversalFierzBase

variable {A : Type*} [Ring A] [StarRing A]

/-- Noncommutativity witness for matrix/operator realizations of the Fierz algebra. -/
theorem fierz_noncomm_witness :
    let E1 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
    let E2 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
    E1 * E2 ≠ E2 * E1 := by
  intro E1 E2 h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h
  simp [E1, E2, Matrix.mul_apply, Fin.sum_univ_two] at h01

/-- Universal associative Fierz-dyad quadratic identity:
`(Ψ Ψbar)² = Ψ (Ψbar Ψ) Ψbar`, where `Ψbar = star Ψ * J`. -/
theorem fierz_dyad_sq_eq (J Ψ : A) :
    let Ψbar := star Ψ * J
    (Ψ * Ψbar) * (Ψ * Ψbar) = Ψ * (Ψbar * Ψ) * Ψbar := by
  intro Ψbar
  noncomm_ring

/-- Away from the Gram/Bruhat horizon (`(Ψbar * Ψ) * Ginv = 1`), the normalized Fierz operator
`R := Ψ * Ginv * Ψbar` is an exact idempotent Grassmannian projector fixing the frame. -/
theorem fierz_base_projector_idem {J Ψ Ginv : A}
    (hGR : ((star Ψ * J) * Ψ) * Ginv = 1)
    (hGL : Ginv * ((star Ψ * J) * Ψ) = 1) :
    let Ψbar := star Ψ * J
    let R := Ψ * Ginv * Ψbar
    R * R = R ∧ R * Ψ = Ψ ∧ Ψbar * R = Ψbar := by
  intro Ψbar R
  refine ⟨?_, ?_, ?_⟩
  · calc R * R = Ψ * (Ginv * ((Ψbar * Ψ) * Ginv)) * Ψbar := by dsimp [R]; noncomm_ring
      _ = Ψ * (Ginv * 1) * Ψbar := by rw [hGR]
      _ = Ψ * Ginv * Ψbar := by rw [mul_one]
  · calc R * Ψ = Ψ * (Ginv * (Ψbar * Ψ)) := by dsimp [R]; noncomm_ring
      _ = Ψ * 1 := by rw [hGL]
      _ = Ψ := mul_one Ψ
  · calc Ψbar * R = ((Ψbar * Ψ) * Ginv) * Ψbar := by dsimp [R]; noncomm_ring
      _ = 1 * Ψbar := by rw [hGR]
      _ = Ψbar := one_mul Ψbar

/-- When `J` is a self-adjoint Krein metric (`J⋆ = J`, `J² = 1`) and `Ginv⋆ = Ginv`,
the Fierz base projector `R` is Krein self-adjoint: `J * R⋆ * J = R`. -/
theorem fierz_base_projector_krein_selfadjoint {J Ψ Ginv : A}
    (hJ_sq : J * J = 1) (hJ_star : star J = J) (hG_star : star Ginv = Ginv) :
    let R := Ψ * Ginv * (star Ψ * J)
    J * star R * J = R := by
  intro R
  dsimp [R]
  rw [star_mul, star_mul, star_mul, star_star, hG_star, hJ_star]
  calc J * ((J * Ψ) * (Ginv * star Ψ)) * J
      = (J * J) * Ψ * Ginv * (star Ψ * J) := by noncomm_ring
    _ = Ψ * Ginv * (star Ψ * J) := by rw [hJ_sq, one_mul]

/-- **Gauge Invariance of the Coordinate-Free Fierz Base:**
Under any invertible internal frame change `Ψ ↦ Ψ * U` with `U * Uinv = 1`, `Uinv * U = 1`,
`star U * UstarInv = 1`, `UstarInv * star U = 1`, the transformed Fierz projector
`R' := Ψ' * Ginv' * Ψbar'` equals `R = Ψ * Ginv * Ψbar`. -/
theorem fierz_base_projector_gauge_invariant
    {J Ψ Ginv U Uinv UstarInv : A}
    (hGR : ((star Ψ * J) * Ψ) * Ginv = 1)
    (hU_R : U * Uinv = 1)
    (hUs_R : star U * UstarInv = 1) (hUs_L : UstarInv * star U = 1) :
    let Ψbar := star Ψ * J
    let Ψ' := Ψ * U
    let Ψbar' := star U * Ψbar
    let Ginv' := Uinv * Ginv * UstarInv
    ((Ψbar' * Ψ') * Ginv' = 1) ∧ (Ψ' * Ginv' * Ψbar' = Ψ * Ginv * Ψbar) := by
  intro Ψbar Ψ' Ψbar' Ginv'
  have h1 : (Ψbar' * Ψ') * Ginv' = 1 := by
    calc ((star U * Ψbar) * (Ψ * U)) * (Uinv * Ginv * UstarInv)
        = star U * (Ψbar * Ψ) * (U * Uinv) * Ginv * UstarInv := by noncomm_ring
      _ = star U * (((Ψbar * Ψ) * Ginv) * UstarInv) := by rw [hU_R, mul_one]; noncomm_ring
      _ = star U * UstarInv := by rw [hGR, one_mul]
      _ = 1 := hUs_R
  have h2 : Ψ' * Ginv' * Ψbar' = Ψ * Ginv * Ψbar := by
    calc (Ψ * U) * (Uinv * Ginv * UstarInv) * (star U * Ψbar)
        = Ψ * (U * Uinv) * Ginv * (UstarInv * star U) * Ψbar := by noncomm_ring
      _ = Ψ * Ginv * Ψbar := by rw [hU_R, hUs_L]; noncomm_ring
  exact ⟨h1, h2⟩

/-- At a null / chiral / Bruhat horizon where the Gram pairing vanishes (`Ψbar * Ψ = 0`),
the Fierz bispinor operator is square-zero (`M² = 0`) yet retains all unnormalized currents. -/
theorem fierz_horizon_nilpotent_of_gram_zero {J Ψ : A}
    (h_null : (star Ψ * J) * Ψ = 0) :
    let Ψbar := star Ψ * J
    (Ψ * Ψbar) * (Ψ * Ψbar) = 0 := by
  intro Ψbar
  calc (Ψ * Ψbar) * (Ψ * Ψbar) = Ψ * (Ψbar * Ψ) * Ψbar := fierz_dyad_sq_eq J Ψ
    _ = Ψ * 0 * Ψbar := by rw [h_null]
    _ = 0 := by noncomm_ring

/-- Concrete 4D Dirac specialization: `U(1)` phase invariance of `diracDyad` and of all 16
Clifford Fierz tensor currents `channelCoefficient`, plus horizon nilpotency when
`diracScalarPairing ψ ψ = 0`. -/
theorem dirac_fierz_u1_invariance_and_horizon (c : ℂ) (ψ : DiracSpinor)
    (hc : c * star c = 1) :
    (diracDyad (c • ψ) (c • ψ) = diracDyad ψ ψ) ∧
    (∀ idx : Fin 16,
      channelCoefficient (diracDyad (c • ψ) (c • ψ)) idx =
        channelCoefficient (diracDyad ψ ψ) idx) ∧
    (diracScalarPairing ψ ψ = 0 → diracDyad ψ ψ * diracDyad ψ ψ = 0) := by
  have hdyad : diracDyad (c • ψ) (c • ψ) = diracDyad ψ ψ := by
    ext i j
    simp only [diracDyad, Matrix.vecMulVec_apply, Matrix.vecMul, dotProduct]
    change (c * ψ i) * ∑ x : Fin 4, star (c * ψ x) * gamma0 x j =
      ψ i * ∑ x : Fin 4, star (ψ x) * gamma0 x j
    have hsum : ∑ x : Fin 4, star (c * ψ x) * gamma0 x j =
        star c * ∑ x : Fin 4, star (ψ x) * gamma0 x j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [star_mul]
      ring
    rw [hsum]
    calc (c * ψ i) * (star c * ∑ x : Fin 4, star (ψ x) * gamma0 x j)
        = (c * star c) * (ψ i * ∑ x : Fin 4, star (ψ x) * gamma0 x j) := by ring
      _ = ψ i * ∑ x : Fin 4, star (ψ x) * gamma0 x j := by rw [hc, one_mul]
  refine ⟨hdyad, fun idx => by rw [hdyad], fun hzero => ?_⟩
  rw [← channel_reconstruction (diracDyad ψ ψ * diracDyad ψ ψ)]
  refine Finset.sum_eq_zero ?_
  intro idx _
  rw [diracDyad_fierz_channel_quadratic ψ ψ idx, hzero, zero_mul, zero_smul]

end UniversalFierzBase

section SuperPoincareFierzAction

variable {A : Type*} [Ring A]

/-- Inside a 5-graded `TripotentFrame`, the positive super-Poincaré radical
`N := gradeP1 X + gradeP2 Y` annihilates the base projector `Pp` on the right and is
strictly cubic-nilpotent (`N³ = 0`). -/
theorem superPoincare_radical_stabilizes_base_and_nilpotent
    (F : TripotentFrame A) (X Y : A) :
    let N := F.gradeP1 X + F.gradeP2 Y
    N * F.Pp = 0 ∧ N * N * N = 0 := by
  intro N
  have hNPp : N * F.Pp = 0 := by
    dsimp [N]
    unfold TripotentFrame.gradeP1 TripotentFrame.gradeP2
    calc (F.Pp * X * F.P0 + F.P0 * X * F.Pm + F.Pp * Y * F.Pm) * F.Pp
        = F.Pp * X * (F.P0 * F.Pp) + F.P0 * X * (F.Pm * F.Pp) + F.Pp * Y * (F.Pm * F.Pp) := by
            noncomm_ring
      _ = 0 := by rw [F.P0_Pp, F.hmp]; noncomm_ring
  have hP12 := F.gradeP1_mul_gradeP2 X Y
  have hP21 := (F.five_grade_multiplication_laws Y X).2.2.1
  have hP22 := (F.five_grade_multiplication_laws Y Y).2.2.2
  have hP11 := (F.five_grade_multiplication_laws X X).1
  have hNN : N * N = F.gradeP2 (X * F.P0 * X) := by
    dsimp [N]
    calc (F.gradeP1 X + F.gradeP2 Y) * (F.gradeP1 X + F.gradeP2 Y)
        = F.gradeP1 X * F.gradeP1 X + F.gradeP1 X * F.gradeP2 Y +
          F.gradeP2 Y * F.gradeP1 X + F.gradeP2 Y * F.gradeP2 Y := by noncomm_ring
      _ = F.gradeP2 (X * F.P0 * X) + 0 + 0 + 0 := by rw [hP11, hP12, hP21, hP22]
      _ = F.gradeP2 (X * F.P0 * X) := by noncomm_ring
  have hNNN : N * N * N = 0 := by
    rw [hNN]
    dsimp [N]
    calc F.gradeP2 (X * F.P0 * X) * (F.gradeP1 X + F.gradeP2 Y)
        = F.gradeP2 (X * F.P0 * X) * F.gradeP1 X +
          F.gradeP2 (X * F.P0 * X) * F.gradeP2 Y := by noncomm_ring
      _ = 0 + 0 := by
            rw [(F.five_grade_multiplication_laws (X * F.P0 * X) X).2.2.1,
                (F.five_grade_multiplication_laws (X * F.P0 * X) Y).2.2.2]
      _ = 0 := add_zero 0
  exact ⟨hNPp, hNNN⟩

/-- Anticommutator `{Q₁, Q₂}` of odd `gradeP1` supercharges lands cleanly in the even
translation sector `gradeP2` and commutes trivially with every `gradeP2` translation. -/
theorem superPoincare_odd_anticommutator_in_gradeP2
    (F : TripotentFrame A) (A₁ A₂ B : A) :
    let Q₁ := F.gradeP1 A₁
    let Q₂ := F.gradeP1 A₂
    let P  := F.gradeP2 B
    (Q₁ * Q₂ + Q₂ * Q₁ = F.gradeP2 (A₁ * F.P0 * A₂ + A₂ * F.P0 * A₁)) ∧
    ((Q₁ * Q₂ + Q₂ * Q₁) * P = 0 ∧ P * (Q₁ * Q₂ + Q₂ * Q₁) = 0) := by
  intro Q₁ Q₂ P
  have h12 := (F.five_grade_multiplication_laws A₁ A₂).1
  have h21 := (F.five_grade_multiplication_laws A₂ A₁).1
  have h_sum : Q₁ * Q₂ + Q₂ * Q₁ = F.gradeP2 (A₁ * F.P0 * A₂ + A₂ * F.P0 * A₁) := by
    dsimp [Q₁, Q₂]
    rw [h12, h21, ← F.gradeP2_add]
  refine ⟨h_sum, ?_, ?_⟩
  · rw [h_sum]
    exact (F.five_grade_multiplication_laws (A₁ * F.P0 * A₂ + A₂ * F.P0 * A₁) B).2.2.2
  · rw [h_sum]
    exact (F.five_grade_multiplication_laws B (A₁ * F.P0 * A₂ + A₂ * F.P0 * A₁)).2.2.2

end SuperPoincareFierzAction

section QuillenBerezinianFiberCocycle

/-- **Berezinian 1-Cocycle Law for Quantum Bundle Sections:**
On even body gauge changes `M ↦ M * U`, the Berezinian section multiplier composes
multiplicatively (`Ber(M * U) = Ber(M) * Ber(U)`), while upper/lower unipotent parabolic
Super-Poincaré shifts act trivially (`Ber = 1`). -/
theorem quillen_berezinian_body_cocycle {n b : ℕ}
    {M U : OSpMat n b ℝ}
    (hM : IsEvenSuperMat M) (hU : IsEvenSuperMat U)
    (DinvM DinvU DinvMU : Matrix (Fin b ⊕ Fin b) (Fin b ⊕ Fin b) ℝ)
    (B : Matrix (Fin n ⊕ Fin n) (Fin b ⊕ Fin b) ℝ)
    (C : Matrix (Fin b ⊕ Fin b) (Fin n ⊕ Fin n) ℝ) :
    berezinianRatio (M * U) DinvMU = berezinianRatio M DinvM * berezinianRatio U DinvU ∧
    berezinianRatio (Matrix.fromBlocks (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) B 0 1) 1 = 1 ∧
    berezinianRatio (Matrix.fromBlocks (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) 0 C 1) 1 = 1 :=
  ⟨berezinianRatio_body_mul hM hU DinvM DinvU DinvMU,
   berezinianRatio_unipotent_upper_one B,
   berezinianRatio_unipotent_lower_one C⟩

/-- **Gauge Covariance of the Berry / Quillen Curvature Form on Base Projectors:**
For any base Grassmannian projector `R * R = R`, the curvature 2-form
`F₁₂ := R * [d₁R, d₂R] * R` is supported on `R` (`R F₁₂ = F₁₂ R = F₁₂`) and transforms
strictly adjointly (`F₁₂(g R g⁻¹) = g F₁₂(R) g⁻¹`) under internal bundle automorphisms. -/
theorem quillen_berry_curvature_projector_covariant
    {A : Type*} [Ring A] (R d₁R d₂R g ginv : A)
    (hR : R * R = R) (hRL : ginv * g = 1) :
    let F₁₂ := R * (d₁R * d₂R - d₂R * d₁R) * R
    let R' := g * R * ginv
    let d₁R' := g * d₁R * ginv
    let d₂R' := g * d₂R * ginv
    R * F₁₂ = F₁₂ ∧ F₁₂ * R = F₁₂ ∧
    R' * (d₁R' * d₂R' - d₂R' * d₁R') * R' = g * F₁₂ * ginv := by
  intro F₁₂ R' d₁R' d₂R'
  refine ⟨?_, ?_, ?_⟩
  · calc R * F₁₂ = (R * R) * (d₁R * d₂R - d₂R * d₁R) * R := by dsimp [F₁₂]; noncomm_ring
      _ = F₁₂ := by rw [hR]
  · calc F₁₂ * R = R * (d₁R * d₂R - d₂R * d₁R) * (R * R) := by dsimp [F₁₂]; noncomm_ring
      _ = F₁₂ := by rw [hR]
  · calc R' * (d₁R' * d₂R' - d₂R' * d₁R') * R'
        = (g * R) * (ginv * g) * (d₁R * (ginv * g) * d₂R - d₂R * (ginv * g) * d₁R) *
            (ginv * g) * (R * ginv) := by
          dsimp [R', d₁R', d₂R']; noncomm_ring
      _ = g * (R * (d₁R * d₂R - d₂R * d₁R) * R) * ginv := by
          rw [hRL]; noncomm_ring

end QuillenBerezinianFiberCocycle

end InfoGeometry.SuperGrassmannian.FierzSuperPoincareQuillenBundle

private theorem noncomm_witness_mat_2_Real :
    ∃ X Y : Matrix (Fin 2) (Fin 2) ℝ, X * Y ≠ Y * X := by
  let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0
  let Y : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j => if i = 1 ∧ j = 0 then 1 else 0
  refine ⟨X, Y, ?_⟩
  intro h
  have h00 : (X * Y) 0 0 = (Y * X) 0 0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
  rw [Matrix.mul_apply, Matrix.mul_apply] at h00
  have h1 : (∑ k : Fin 2, X 0 k * Y k 0) = 1 := by
    rw [Finset.sum_eq_single (1 : Fin 2)]
    · simp [X, Y]
    · intro k _ hk; simp [X, Y, hk]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have h0 : (∑ k : Fin 2, Y 0 k * X k 0) = 0 := by
    simp [X, Y]
  rw [h1, h0] at h00
  exact one_ne_zero h00
