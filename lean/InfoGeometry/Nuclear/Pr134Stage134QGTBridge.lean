/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import InfoGeometry.Nuclear.RelativisticNambuPeirceKreinRHB
import InfoGeometry.OperatorAlgebra.SymmetryAdaptedCayleyMetriplectic
import InfoGeometry.Nuclear.KleinPluckerTriaxialCartesianTMR
import InfoGeometry.Nuclear.TriaxialPRMRealD2Bridge
import InfoGeometry.Singular.CoupledInvSqrtNormedConvergence
import InfoGeometry.Nuclear.MajoranaConstellationMultipoles
import InfoGeometry.Canonical.ParaKahlerMaurerCartanQGT

set_option autoImplicit false

namespace InfoGeometry.Nuclear.Pr134Stage134QGTBridge

open Matrix
open scoped BigOperators
open InfoGeometry.Nuclear.RelativisticNambuPeirceKreinRHB
open InfoGeometry.OperatorAlgebra.SymmetryAdaptedCayleyMetriplectic
open InfoGeometry.Nuclear.KleinPluckerTriaxialCartesianTMR
open InfoGeometry.Nuclear.TriaxialPRMRealD2Bridge
open InfoGeometry.Singular.CoupledInvSqrtNormedConvergence
open InfoGeometry.Nuclear.MajoranaConstellationMultipoles
open InfoGeometry.Canonical.ParaKahlerMaurerCartanQGT

/-!
# ¹³⁴Pr Nuclear Chirality: Stage 1 Core, Stage 3 AMP+GCM, & Stage 4 Berry/QGT Bridge

Exact mathematical formalization of Stages 1, 3, and 4 of the 5-stage 3D nuclear chirality
pipeline for `¹³⁴Pr` (`π 0h₁₁/₂ ⊗ ν 0h₁₁/₂⁻¹ ⊗ ¹³²Ce` triaxial core):

1. **Stage 1 — Microscopic Core, Krein–Majorana, Cayley–Metriplectic Cooling & Triaxial PES:**
   - Doubled-real Krein structure `J_doubled² = -I`, `[J_doubled, doubledReal R H] = 0`,
     and para-Kähler polarization `K_parakahler(1)² = +I` (`RelativisticNambuPeirceKreinRHB`).
   - Symmetry-adapted rational Cayley retraction `C = (1 - Ω)(1 + Ω)⁻¹` with `Ω = (τ/2)[R, H]`,
     preserving `Cᵀ C = C Cᵀ = I`, Grassmannian idempotency `R'² = R'`, symmetry `R'ᵀ = R'`,
     and all three `D₂ₕ` discrete reflection sectors `Sx, Sy, Sz`.
   - Brockett matrix energy descent `Tr(H [R, [H, R]]) = -‖[H, R]‖_F² ≤ 0` with exact
     SCF stationarity characterization `Tr(H [R, [H, R]]) = 0 ↔ [H, R] = 0`.
   - Hydrodynamic triaxial PES intermediate-axis dominance on `γ ∈ (0, π/3)`:
     `𝒥₁ > max(𝒥₂, 𝒥₃)` and `A₁ < min(A₂, A₃)` (`triaxialInertia`, `hydroRotParam`).

2. **Stage 3 — SVD-Free Projected Coupled Newton–Schulz & Robledo Pfaffian Across Kato–Bruhat Horizon:**
   - `coupled_ns_projected_error_law`: for idempotent `P = P²`, `P Z = Z`, `Y P = Y`, `Z P = Z`,
     `T = (1/2)(3P - ZY)`, `Y' = Y T`, `Z' = T Z`, and residual `E = P - ZY`,
     `P - Z' Y' = (3/4) E² + (1/4) E³ = (1/4) E² (3P + E) = (1/4) E² (4P - ZY)`
     (fixing the `3P + ZY` typo in prose, verified at `ZY = 0` where `E = P`), together with
     `ker(N)` annihilation invariance (`N v = 0`, `Y₀ = α N` implies `Yₘ v = 0` for all `m`).
   - `robledo_pfaffian_congruence_horizon`: for skew-symmetric `Aᵀ = -A` on `2n × 2n` and
     chart matrix `B`, `(Bᵀ A B)ᵀ = -(Bᵀ A B)`, `det(Bᵀ A B) = det(B)² det(A)`, and exact
     Kato–Bruhat sign-continuity across `det(B) > 0` (versus sign-flip across `det(B) < 0`
     lost by the Onishi `±√det` branch).

3. **Stage 4 — Real-Doublet Diabolical `π`-Holonomy & Majorana Hemisphere Berry `π`-Flux / QGT Bound:**
   - `real_doublet_diabolical_pi_holonomy`: for `H(θ) = E₀ I + r (cos θ σ_z + sin θ σ_x)`
     and `v(θ) = (cos(θ/2), sin(θ/2))ᵀ`, proves `H(θ) v(θ) = (E₀ + r) v(θ)` and
     `v(θ + 2π) = -v(θ)` (exact Longuet–Higgins `π`-phase holonomy around the planar barrier).
   - `majorana_hemisphere_berry_pi_flux`: connects `bruno_monopole_flux_eq_neg_half_solid_angle`
     at hemisphere equator `θ = π/2` (`Ω = 2π`, `Φ_Berry = -π ≡ π (mod 2π)`) with the
     Robertson–Schrödinger QGT determinant bound `qgt_robertson_schrodinger_det_bound`
     saturated on `ℂP¹ ≅ S²`.
-/

-- ============================================================================
-- Section 1: Stage 1 — Krein–Majorana, Cayley–Brockett & Triaxial PES Bridge
-- ============================================================================

section Stage1CoreAndPES

/-- Frobenius norm squared identity: for any real `n × n` matrix `M`,
`Tr(Mᵀ M) = ∑ i, ∑ j, (M i j)² ≥ 0`, vanishing iff `M = 0`. -/
theorem matrix_frobenius_sq_eq_trace_mul_self {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) :
    (Mᵀ * M).trace = ∑ i : n, ∑ j : n, (M i j) ^ 2 ∧
    0 ≤ (Mᵀ * M).trace ∧
    ((Mᵀ * M).trace = 0 ↔ M = 0) := by
  have htr : (Mᵀ * M).trace = ∑ i : n, ∑ j : n, (M i j) ^ 2 := by
    calc (Mᵀ * M).trace
        = ∑ j : n, ∑ i : n, M i j * M i j := by
            simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
      _ = ∑ i : n, ∑ j : n, M i j * M i j := Finset.sum_comm
      _ = ∑ i : n, ∑ j : n, (M i j) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            exact (sq (M i j)).symm
  have hnonneg : 0 ≤ (Mᵀ * M).trace := by
    rw [htr]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hzero : (Mᵀ * M).trace = 0 ↔ M = 0 := by
    rw [htr]
    constructor
    · intro hsum
      have hi : ∀ i ∈ (Finset.univ : Finset n), (∑ j : n, (M i j) ^ 2) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
          Finset.sum_nonneg fun j _ => sq_nonneg (M i j)).mp hsum
      ext i j
      have hij : (M i j) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg (M i k)).mp
          (hi i (Finset.mem_univ i)) j (Finset.mem_univ j)
      exact sq_eq_zero_iff.mp hij
    · intro hM
      subst hM
      simp
  exact ⟨htr, hnonneg, hzero⟩

/-- **Brockett Matrix Energy-Descent Law:**
For real symmetric `R, H : Matrix n n ℝ` (`Rᵀ = R`, `Hᵀ = H`), the gradient `[R, H]` is
skew-symmetric and the Brockett tangent `dR = [R, [H, R]] = [[R, H], R]` satisfies
`Tr(H dR) = -‖[H, R]‖_F² ≤ 0`, with equality iff `[H, R] = 0` (SCF stationarity). -/
theorem brockett_matrix_energy_descent {n : Type*} [Fintype n] [DecidableEq n]
    {R H : Matrix n n ℝ} (hR : Rᵀ = R) (hH : Hᵀ = H) :
    let G := R * H - H * R
    let dR := R * (H * R - R * H) - (H * R - R * H) * R
    Gᵀ = -G ∧
    (H * dR).trace = -(∑ i : n, ∑ j : n, (H * R - R * H) i j ^ 2) ∧
    (H * dR).trace ≤ 0 ∧
    ((H * dR).trace = 0 ↔ H * R = R * H) := by
  intro G dR
  have hGskew : Gᵀ = -G := by
    dsimp [G]
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, hR, hH]
    abel
  have hCskew : (H * R - R * H)ᵀ = -(H * R - R * H) := by
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, hR, hH]
    abel
  have hcyc : (H * dR).trace = ((H * R - R * H) * (H * R - R * H)).trace := by
    have hsplit : H * dR = (H * (R * (H * R - R * H))) - (H * ((H * R - R * H) * R)) := by
      dsimp [dR]; noncomm_ring
    rw [hsplit, Matrix.trace_sub]
    have htr1 : (H * (R * (H * R - R * H))).trace = ((H * R) * (H * R - R * H)).trace := by
      rw [Matrix.mul_assoc]
    have htr2 : (H * ((H * R - R * H) * R)).trace = ((R * H) * (H * R - R * H)).trace := by
      calc (H * ((H * R - R * H) * R)).trace
          = ((H * (H * R - R * H)) * R).trace := by rw [← Matrix.mul_assoc]
        _ = (R * (H * (H * R - R * H))).trace := Matrix.trace_mul_comm _ _
        _ = ((R * H) * (H * R - R * H)).trace := by rw [Matrix.mul_assoc]
    rw [htr1, htr2, ← Matrix.trace_sub, ← Matrix.sub_mul]
  have hfrob := matrix_frobenius_sq_eq_trace_mul_self (H * R - R * H)
  have htr_neg : (H * dR).trace = -((H * R - R * H)ᵀ * (H * R - R * H)).trace := by
    rw [hcyc, hCskew, Matrix.neg_mul, Matrix.trace_neg, neg_neg]
  refine ⟨hGskew, ?_, ?_, ?_⟩
  · rw [htr_neg, hfrob.1]
  · rw [htr_neg]
    exact neg_nonpos.mpr hfrob.2.1
  · rw [htr_neg, neg_eq_zero, hfrob.2.2, sub_eq_zero]

/-- **Triaxial PES Intermediate-Axis Dominance:**
On the entire sextant `γ ∈ (0, π/3)` with `B > 0` and `β ≠ 0`, hydrodynamic moments
`triaxialInertia B β γ k` satisfy `𝒥₁ > max(𝒥₂, 𝒥₃) > 0` (Axis 1 = `k = 0` Intermediate). -/
theorem triaxialInertia_axis1_dominant {B beta gamma : ℝ}
    (hB : 0 < B) (hbeta : beta ≠ 0) (h0 : 0 < gamma) (h60 : gamma < Real.pi / 3) :
    triaxialInertia B beta gamma 1 < triaxialInertia B beta gamma 0 ∧
    triaxialInertia B beta gamma 2 < triaxialInertia B beta gamma 0 ∧
    0 < triaxialInertia B beta gamma 0 ∧
    0 < triaxialInertia B beta gamma 1 ∧
    0 < triaxialInertia B beta gamma 2 := by
  have hpos_pref : 0 < 4 * B * beta ^ 2 :=
    mul_pos (mul_pos (by norm_num) hB) (sq_pos_of_ne_zero hbeta)
  have ⟨hs1, hs2, hs3⟩ := axisSineSq_pos_on_sextant h0 h60
  have ⟨h21, h31⟩ := axis_ordering_on_sextant h0 h60
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold triaxialInertia
    exact mul_lt_mul_of_pos_left h21 hpos_pref
  · unfold triaxialInertia
    exact mul_lt_mul_of_pos_left h31 hpos_pref
  · unfold triaxialInertia
    exact mul_pos hpos_pref hs1
  · unfold triaxialInertia
    exact mul_pos hpos_pref hs2
  · unfold triaxialInertia
    exact mul_pos hpos_pref hs3

/-- **Stage-1 Unified Core Certificate (`¹³⁴Pr` / `¹³²Ce` Microscopic Core & Triaxial PES):**
Composes:
1. Doubled-real Krein–Majorana algebra (`J_doubled² = -I`, `[J_doubled, doubledReal R H] = 0`,
   and para-Kähler `K_parakahler(1)² = +I` from `RelativisticNambuPeirceKreinRHB`);
2. Symmetry-adapted rational Cayley retraction `C = (1 - Ω)(1 + Ω)⁻¹` (`Ω = (τ/2)[R, H]`)
   preserving orthogonality `C Cᵀ = Cᵀ C = I`, Grassmannian idempotency `R'² = R'`,
   symmetry `R'ᵀ = R'`, and all three `D₂ₕ` discrete symmetries `Sx, Sy, Sz`
   (`SymmetryAdaptedCayleyMetriplectic`, `KleinPluckerTriaxialCartesianTMR`);
3. Brockett energy descent `Tr(H dR) = -‖[H, R]‖_F² ≤ 0` and SCF stationarity iff;
4. Triaxial PES intermediate-axis dominance (`𝒥₁ > 𝒥₂, 𝒥₃` and `A₁ < min(A₂, A₃)` on `(0, π/3)`
   from `TriaxialPRMRealD2Bridge`). -/
theorem pr134_core_krein_cayley_brockett_pes {n : Type*} [Fintype n] [DecidableEq n]
    (R H Sx Sy Sz inv1pΩ : Matrix n n ℝ) (τ B beta gamma J0_inv : ℝ)
    (hRsym : Rᵀ = R) (hHsym : Hᵀ = H) (hRidem : R * R = R)
    (hSx_sym : Sxᵀ = Sx) (hSy_sym : Syᵀ = Sy) (hSz_sym : Szᵀ = Sz)
    (hxR : Sx * R = R * Sx) (hyR : Sy * R = R * Sy) (hzR : Sz * R = R * Sz)
    (hxH : Sx * H = H * Sx) (hyH : Sy * H = H * Sy) (hzH : Sz * H = H * Sz)
    (hL : inv1pΩ * (1 + (τ / 2 : ℝ) • (R * H - H * R)) = 1)
    (hRinv : (1 + (τ / 2 : ℝ) • (R * H - H * R)) * inv1pΩ = 1)
    (hB : 0 < B) (hbeta : beta ≠ 0) (hJ0 : 0 < J0_inv)
    (h0 : 0 < gamma) (h60 : gamma < Real.pi / 3) :
    let Ω : Matrix n n ℝ := (τ / 2 : ℝ) • (R * H - H * R)
    let C : Matrix n n ℝ := cayleyTransform Ω inv1pΩ
    let R' : Matrix n n ℝ := C * R * Cᵀ
    let dR : Matrix n n ℝ := R * (H * R - R * H) - (H * R - R * H) * R
    -- (1) Doubled-real Krein–Majorana structure
    ((J_doubled : Matrix (Fin 2) (Fin 2) (Matrix n n ℝ)) * J_doubled = -1 ∧
     J_doubled * doubledReal R H = doubledReal R H * J_doubled ∧
     K_parakahler (1 : Matrix n n ℝ) * K_parakahler 1 = 1) ∧
    -- (2) Cayley unitarity & D₂ₕ Grassmannian preservation
    ((C * Cᵀ = 1 ∧ Cᵀ * C = 1) ∧
     (Sx * C = C * Sx ∧ Sy * C = C * Sy ∧ Sz * C = C * Sz) ∧
     (R' * R' = R' ∧ R'ᵀ = R' ∧
      Sx * R' = R' * Sx ∧ Sy * R' = R' * Sy ∧ Sz * R' = R' * Sz)) ∧
    -- (3) Brockett energy descent & SCF stationarity
    ((H * dR).trace = -(∑ i : n, ∑ j : n, (H * R - R * H) i j ^ 2) ∧
     (H * dR).trace ≤ 0 ∧
     ((H * dR).trace = 0 ↔ H * R = R * H)) ∧
    -- (4) Triaxial PES intermediate-axis dominance
    (triaxialInertia B beta gamma 1 < triaxialInertia B beta gamma 0 ∧
     triaxialInertia B beta gamma 2 < triaxialInertia B beta gamma 0 ∧
     hydroRotParam J0_inv gamma 1 < hydroRotParam J0_inv gamma 2 ∧
     hydroRotParam J0_inv gamma 1 < hydroRotParam J0_inv gamma 3) := by
  intro Ω C R' dR
  have hstar_real : ∀ M : Matrix n n ℝ, star M = Mᵀ := fun M => by
    ext i j; simp [Matrix.star_apply]
  have hΩ_skew : Ωᵀ = -Ω := by
    dsimp [Ω]
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, hRsym, hHsym]
    ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_apply, smul_eq_mul]
    ring
  have hΩ_star : star Ω = -Ω := by rw [hstar_real, hΩ_skew]
  have hC_unit_star := cayleyTransform_unitary hΩ_star hL hRinv
  have hC_unit : C * Cᵀ = 1 ∧ Cᵀ * C = 1 := by
    refine ⟨?_, ?_⟩
    · simpa [C, hstar_real] using hC_unit_star.1
    · simpa [C, hstar_real] using hC_unit_star.2
  have hD2h_comm := d2h_comm_preserves hxR hyR hzR hxH hyH hzH
  have hD2h_Ω : Sx * Ω = Ω * Sx ∧ Sy * Ω = Ω * Sy ∧ Sz * Ω = Ω * Sz := by
    dsimp [Ω]
    refine ⟨?_, ?_, ?_⟩
    · rw [Matrix.mul_smul, Matrix.smul_mul, hD2h_comm.1]
    · rw [Matrix.mul_smul, Matrix.smul_mul, hD2h_comm.2.1]
    · rw [Matrix.mul_smul, Matrix.smul_mul, hD2h_comm.2.2]
  have hD2h_C : Sx * C = C * Sx ∧ Sy * C = C * Sy ∧ Sz * C = C * Sz := by
    dsimp [C, cayleyTransform]
    exact d2h_cayley_preserves hD2h_Ω.1 hD2h_Ω.2.1 hD2h_Ω.2.2 hL hRinv
  have hR_star : star R = R := by rw [hstar_real, hRsym]
  have hSx_star : star Sx = Sx := by rw [hstar_real, hSx_sym]
  have hSy_star : star Sy = Sy := by rw [hstar_real, hSy_sym]
  have hSz_star : star Sz = Sz := by rw [hstar_real, hSz_sym]
  have hR'_x := cayley_conjugation_preserves_symmetry_and_grassmannian
    hC_unit_star.2 hD2h_C.1 hSx_star hxR hRidem hR_star
  have hR'_y := cayley_conjugation_preserves_symmetry_and_grassmannian
    hC_unit_star.2 hD2h_C.2.1 hSy_star hyR hRidem hR_star
  have hR'_z := cayley_conjugation_preserves_symmetry_and_grassmannian
    hC_unit_star.2 hD2h_C.2.2 hSz_star hzR hRidem hR_star
  have hR'_idem : R' * R' = R' := by simpa [R', hstar_real] using hR'_x.2.1
  have hR'_sym : R'ᵀ = R' := by simpa [R', hstar_real] using hR'_x.2.2
  have hR'_Sx : Sx * R' = R' * Sx := by simpa [R', hstar_real] using hR'_x.1
  have hR'_Sy : Sy * R' = R' * Sy := by simpa [R', hstar_real] using hR'_y.1
  have hR'_Sz : Sz * R' = R' * Sz := by simpa [R', hstar_real] using hR'_z.1
  have hbrock := brockett_matrix_energy_descent hRsym hHsym
  have hpes := triaxialInertia_axis1_dominant hB hbeta h0 h60
  have hrot := hydroRotParam_axis1_minimal hJ0 h0 h60
  refine ⟨⟨J_doubled_sq, J_doubled_comm_doubledReal R H, K_parakahler_sq (one_mul 1)⟩,
    ⟨hC_unit, hD2h_C, hR'_idem, hR'_sym, hR'_Sx, hR'_Sy, hR'_Sz⟩,
    ⟨hbrock.2.1, hbrock.2.2.1, hbrock.2.2.2⟩,
    ⟨hpes.1, hpes.2.1, hrot.1, hrot.2⟩⟩

end Stage1CoreAndPES

-- ============================================================================
-- Section 2: Stage 3 — Projected Coupled NS & Robledo Pfaffian Across Horizon
-- ============================================================================

section Stage3AMPGCM

/-- **Projected Coupled Newton–Schulz One-Step Algebraic Error Law:**
For idempotent `P = P²`, `P Z = Z`, `Y P = Y`, `Z P = Z`, `T = (1/2)(3P - ZY)`,
`Y' = Y T`, `Z' = T Z`, and `E = P - Z Y`, the residual satisfies:
`P - Z' Y' = (3/4) E² + (1/4) E³ = (1/4) E² (3P + E) = (1/4) E² (4P - ZY)`.
(Note: at `ZY = 0`, `E = P` and `P - Z' Y' = P = (1/4) P² (3P + P)`, distinguishing
exact `3P + E = 4P - ZY` from `3P + ZY`.) -/
theorem coupled_ns_projected_step_error_law {A : Type*} [Ring A] [Algebra ℝ A]
    (P Y Z : A) (hP : P * P = P) (hPZ : P * Z = Z) (hYP : Y * P = Y) (hZP : Z * P = Z) :
    let E := P - Z * Y
    let T := (1 / 2 : ℝ) • ((3 : ℝ) • P - Z * Y)
    let Y' := Y * T
    let Z' := T * Z
    P * E = E ∧ E * P = E ∧
    P * Z' = Z' ∧ Z' * P = Z' ∧ Y' * P = Y' ∧
    P - Z' * Y' = (3 / 4 : ℝ) • (E * E) + (1 / 4 : ℝ) • (E * E * E) ∧
    P - Z' * Y' = (1 / 4 : ℝ) • (E * E * ((3 : ℝ) • P + E)) ∧
    P - Z' * Y' = (1 / 4 : ℝ) • (E * E * ((4 : ℝ) • P - Z * Y)) := by
  intro E T Y' Z'
  have hPL_ZY : P * (Z * Y) = Z * Y := by rw [← mul_assoc, hPZ]
  have hPR_ZY : (Z * Y) * P = Z * Y := by rw [mul_assoc, hYP]
  have hPE : P * E = E := by dsimp [E]; rw [mul_sub, hP, hPL_ZY]
  have hEP : E * P = E := by dsimp [E]; rw [sub_mul, hP, hPR_ZY]
  have hPT : P * T = T := by
    dsimp [T]
    rw [mul_smul_comm, mul_sub, mul_smul_comm, hP, hPL_ZY]
  have hTP : T * P = T := by
    dsimp [T]
    rw [smul_mul_assoc, sub_mul, smul_mul_assoc, hP, hPR_ZY]
  have hPZ' : P * Z' = Z' := by dsimp [Z']; rw [← mul_assoc, hPT]
  have hZ'P : Z' * P = Z' := by dsimp [Z']; rw [mul_assoc, hZP]
  have hY'P : Y' * P = Y' := by dsimp [Y']; rw [mul_assoc, hTP]
  have hT_eq : T = (3 / 2 : ℝ) • P - (1 / 2 : ℝ) • (Z * Y) := by
    dsimp [T]
    rw [smul_sub, smul_smul]
    norm_num
  have hZY'_eq : Z' * Y' = T * (Z * Y) * T := by
    dsimp [Z', Y']
    noncomm_ring
  have h_core : P - Z' * Y' = (3 / 4 : ℝ) • (E * E) + (1 / 4 : ℝ) • (E * E * E) := by
    rw [hZY'_eq, hT_eq]
    exact coupledStep_error_eq hP hPL_ZY hPR_ZY
  have hEEP : (E * E) * P = E * E := by rw [mul_assoc, hEP]
  have h_fact1 :
      (1 / 4 : ℝ) • (E * E * ((3 : ℝ) • P + E)) =
        (3 / 4 : ℝ) • (E * E) + (1 / 4 : ℝ) • (E * E * E) := by
    rw [mul_add, mul_smul_comm, hEEP, smul_add, smul_smul]
    norm_num
  have h_fact2 : (4 : ℝ) • P - Z * Y = (3 : ℝ) • P + E := by
    dsimp [E]
    have h4 : (4 : ℝ) • P = (3 : ℝ) • P + (1 : ℝ) • P := by
      rw [← add_smul]; norm_num
    rw [h4, one_smul]
    abel
  refine ⟨hPE, hEP, hPZ', hZ'P, hY'P, h_core, h_core.trans h_fact1.symm, ?_⟩
  rw [h_fact2]
  exact h_core.trans h_fact1.symm

/-- **Stage-3 Projected Coupled Newton–Schulz Error Law & `ker(N)` Annihilation Invariance:**
1. Algebraic one-step error law for arbitrary `P`-localized `(Y, Z)`:
   `P - Z' Y' = (1/4) E² (3P + E) = (1/4) E² (4P - ZY)`.
2. For any PSD/Drazin-projected matrix `N : Matrix n n ℝ` with `P² = P`, `P N = N = N P`,
   scaling `α : ℝ`, and `v ∈ ker(N)` (`N *ᵥ v = 0`), the full coupled Newton–Schulz sequence
   `(Yₘ, Zₘ) = coupledIter P (α • N) m` satisfies:
   - `ker(N)` annihilation invariance: `Yₘ *ᵥ v = 0` for EVERY `m : ℕ`;
   - whitening equivalence `Zₘ * (α • N) * Zₘ = Zₘ * Yₘ`;
   - step error contraction `P - Zₘ₊₁ Yₘ₊₁ = (1/4) (P - Zₘ Yₘ)² (3P + (P - Zₘ Yₘ))`. -/
theorem coupled_ns_projected_error_law {n : Type*} [Fintype n] [DecidableEq n]
    (P N : Matrix n n ℝ) (α : ℝ) (v : n → ℝ)
    (hP : P * P = P) (hPL : P * N = N) (hPR : N * P = N) (hv : N *ᵥ v = 0) :
    (∀ (Y Z : Matrix n n ℝ), P * Z = Z → Y * P = Y → Z * P = Z →
      let E := P - Z * Y
      let T := (1 / 2 : ℝ) • ((3 : ℝ) • P - Z * Y)
      P * (T * Z) = T * Z ∧ (T * Z) * P = T * Z ∧ (Y * T) * P = Y * T ∧
      P - (T * Z) * (Y * T) = (1 / 4 : ℝ) • (E * E * ((3 : ℝ) • P + E)) ∧
      P - (T * Z) * (Y * T) = (1 / 4 : ℝ) • (E * E * ((4 : ℝ) • P - Z * Y))) ∧
    (∀ m : ℕ,
      let Ym := (coupledIter P (α • N) m).1
      let Zm := (coupledIter P (α • N) m).2
      let Em := P - Zm * Ym
      Ym *ᵥ v = 0 ∧
      Zm * (α • N) * Zm = Zm * Ym ∧
      P - (coupledIter P (α • N) (m + 1)).2 * (coupledIter P (α • N) (m + 1)).1 =
        (1 / 4 : ℝ) • (Em * Em * ((3 : ℝ) • P + Em))) := by
  have hPLs : P * (α • N) = α • N := by rw [Matrix.mul_smul, hPL]
  have hPRs : (α • N) * P = α • N := by rw [Matrix.smul_mul, hPR]
  refine ⟨?_, ?_⟩
  · intro Y Z hPZ hYP hZP
    have hstep := coupled_ns_projected_step_error_law P Y Z hP hPZ hYP hZP
    exact ⟨hstep.2.2.1, hstep.2.2.2.1, hstep.2.2.2.2.1, hstep.2.2.2.2.2.2.1,
      hstep.2.2.2.2.2.2.2⟩
  · intro m
    have hinv := coupledIter_invariants hP hPLs hPRs m
    have hwhite := coupledIter_whitening_eq_prod hP hPLs hPRs m
    have hstep := coupledIter_error_step hP hPLs hPRs m
    set Ym := (coupledIter P (α • N) m).1
    set Zm := (coupledIter P (α • N) m).2
    set Em := P - Zm * Ym
    have hYm_ker : Ym *ᵥ v = 0 := by
      rw [← hinv.2.2.1, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec, hv, smul_zero,
        Matrix.mulVec_zero]
    have hEmP : Em * P = Em := by
      dsimp [Em]
      rw [Matrix.sub_mul, hP, Matrix.mul_assoc, hinv.1.2]
    have hEm2P : (Em * Em) * P = Em * Em := by rw [Matrix.mul_assoc, hEmP]
    have h_fact :
        (3 / 4 : ℝ) • (Em * Em) + (1 / 4 : ℝ) • (Em * Em * Em) =
          (1 / 4 : ℝ) • (Em * Em * ((3 : ℝ) • P + Em)) := by
      rw [Matrix.mul_add, Matrix.mul_smul, hEm2P, smul_add, smul_smul]
      norm_num
    refine ⟨hYm_ker, hwhite, hstep.trans h_fact⟩

/-- **Robledo Pfaffian Skew-Congruence & Kato–Bruhat Horizon Sign-Continuity:**
For any even-dimensional skew-symmetric overlap matrix `Aᵀ = -A` on `Fin (2 * n)` and
congruence / chart-transition matrix `B`:
1. Skew-symmetry preservation: `(Bᵀ A B)ᵀ = -(Bᵀ A B)`.
2. Determinant square identity: `det(Bᵀ A B) = det(B)² det(A)` and `(det(B) * pf)² = det(Bᵀ A B)`
   whenever `pf² = det(A)`.
3. Kato–Bruhat chart-overlap sign-continuity (`0 < det B`): `det(B) * pf` has the exact same
   sign as `pf` (and equals `det(B) * √(det A)` with zero branch-cut jump), whereas crossing
   an orientation-reversing horizon (`det B < 0`) flips the signed Pfaffian `det(B) * pf < 0`
   while the Onishi square-root branch `√(det(Bᵀ A B)) = (-det B) * pf > 0` obscures the flip. -/
theorem robledo_pfaffian_congruence_horizon (n : ℕ)
    (A B : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (hA : Aᵀ = -A)
    (pf : ℝ) (hpf : pf ^ 2 = A.det) :
    (Bᵀ * A * B)ᵀ = -(Bᵀ * A * B) ∧
    (Bᵀ * A * B).det = B.det ^ 2 * A.det ∧
    (B.det * pf) ^ 2 = (Bᵀ * A * B).det ∧
    (0 < B.det →
      (0 < B.det * pf ↔ 0 < pf) ∧
      (B.det * pf < 0 ↔ pf < 0) ∧
      (B.det * pf = 0 ↔ pf = 0) ∧
      Real.sqrt (Bᵀ * A * B).det = B.det * |pf|) ∧
    (B.det < 0 → 0 < pf →
      B.det * pf < 0 ∧ Real.sqrt (Bᵀ * A * B).det = -(B.det * pf)) := by
  have hskew : (Bᵀ * A * B)ᵀ = -(Bᵀ * A * B) := by
    calc (Bᵀ * A * B)ᵀ
        = Bᵀ * (Bᵀ * A)ᵀ := Matrix.transpose_mul (Bᵀ * A) B
      _ = Bᵀ * (Aᵀ * Bᵀᵀ) := by rw [Matrix.transpose_mul]
      _ = Bᵀ * ((-A) * B) := by rw [hA, Matrix.transpose_transpose]
      _ = -(Bᵀ * A * B) := by noncomm_ring
  have hdet : (Bᵀ * A * B).det = B.det ^ 2 * A.det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    ring
  have hpf_sq : (B.det * pf) ^ 2 = (Bᵀ * A * B).det := by
    rw [hdet, ← hpf]
    ring
  refine ⟨hskew, hdet, hpf_sq, ?_, ?_⟩
  · intro hBpos
    have hsqrt : Real.sqrt (Bᵀ * A * B).det = B.det * |pf| := by
      rw [← hpf_sq, Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos hBpos]
    have hneg_iff : B.det * pf < 0 ↔ pf < 0 := by
      constructor
      · intro hmul
        by_contra hge
        have hnonneg : 0 ≤ B.det * pf := mul_nonneg hBpos.le (not_lt.mp hge)
        linarith
      · exact fun hpf_neg => mul_neg_of_pos_of_neg hBpos hpf_neg
    exact ⟨mul_pos_iff_of_pos_left hBpos, hneg_iff,
      mul_eq_zero_iff_left hBpos.ne', hsqrt⟩
  · intro hBneg hpf_pos
    have hprod_neg : B.det * pf < 0 := mul_neg_of_neg_of_pos hBneg hpf_pos
    have hsqrt : Real.sqrt (Bᵀ * A * B).det = -(B.det * pf) := by
      rw [← hpf_sq, Real.sqrt_sq_eq_abs, abs_of_neg hprod_neg]
    exact ⟨hprod_neg, hsqrt⟩

end Stage3AMPGCM

-- ============================================================================
-- Section 3: Stage 4 — Berry π-Holonomy & Majorana Hemisphere QGT Barrier
-- ============================================================================

section Stage4BerryAndQGT

/-- Pauli `σ_z` in the 2-level real chiral doublet basis. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]

/-- Pauli `σ_x` in the 2-level real chiral doublet basis. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

/-- Non-commutativity witness for `Matrix (Fin 2) (Fin 2) ℝ`: `σ_z σ_x ≠ σ_x σ_z`. -/
theorem pauliZ_mul_pauliX_ne : pauliZ * pauliX ≠ pauliX * pauliZ := by
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h
  simp [pauliZ, pauliX, Matrix.mul_apply, Fin.sum_univ_two] at h01
  norm_num at h01

/-- 2-level real-symmetric chiral doublet Hamiltonian around a planar diabolical point:
`H(θ) = E₀ I + r (cos θ · σ_z + sin θ · σ_x)`. -/
noncomputable def diabolicalDoubletH (E0 r θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  E0 • (1 : Matrix (Fin 2) (Fin 2) ℝ) + r • (Real.cos θ • pauliZ + Real.sin θ • pauliX)

/-- Upper adiabatic real eigenstate `v(θ) = (cos(θ/2), sin(θ/2))ᵀ` of `H(θ)`. -/
noncomputable def diabolicalEigenVec (θ : ℝ) : Fin 2 → ℝ :=
  ![Real.cos (θ / 2), Real.sin (θ / 2)]

/-- Lower adiabatic orthogonal eigenstate `v_⊥(θ) = (-sin(θ/2), cos(θ/2))ᵀ` of `H(θ)`. -/
noncomputable def diabolicalPartnerVec (θ : ℝ) : Fin 2 → ℝ :=
  ![-Real.sin (θ / 2), Real.cos (θ / 2)]

/-- **Real-Doublet Diabolical `π`-Holonomy Theorem:**
Around the planar chiral barrier loop `H(θ) = E₀ I + r (cos θ · σ_z + sin θ · σ_x)`:
1. `H(θ) v(θ) = (E₀ + r) v(θ)` and `H(θ) v_⊥(θ) = (E₀ - r) v_⊥(θ)`;
2. `{v(θ), v_⊥(θ)}` is an orthonormal frame (`v(θ) · v(θ) = 1`, `v(θ) · v_⊥(θ) = 0`);
3. Completing one `2π` loop reverses the sign of BOTH real adiabatic eigenstates:
   `v(θ + 2π) = -v(θ)` and `v_⊥(θ + 2π) = -v_⊥(θ)` (exact Berry `π`-holonomy!),
   while `v(θ + 4π) = v(θ)` and `v(θ + 2π) ≠ v(θ)`. -/
theorem real_doublet_diabolical_pi_holonomy (E0 r θ : ℝ) :
    diabolicalDoubletH E0 r θ *ᵥ diabolicalEigenVec θ = (E0 + r) • diabolicalEigenVec θ ∧
    diabolicalDoubletH E0 r θ *ᵥ diabolicalPartnerVec θ = (E0 - r) • diabolicalPartnerVec θ ∧
    diabolicalEigenVec θ ⬝ᵥ diabolicalEigenVec θ = 1 ∧
    diabolicalEigenVec θ ⬝ᵥ diabolicalPartnerVec θ = 0 ∧
    diabolicalEigenVec (θ + 2 * Real.pi) = -diabolicalEigenVec θ ∧
    diabolicalPartnerVec (θ + 2 * Real.pi) = -diabolicalPartnerVec θ ∧
    diabolicalEigenVec (θ + 4 * Real.pi) = diabolicalEigenVec θ ∧
    diabolicalEigenVec (θ + 2 * Real.pi) ≠ diabolicalEigenVec θ := by
  have hcos_sub : Real.cos θ * Real.cos (θ / 2) + Real.sin θ * Real.sin (θ / 2) = Real.cos (θ / 2) := by
    have h := (Real.cos_sub θ (θ / 2)).symm
    have harg : θ - θ / 2 = θ / 2 := by ring
    rw [harg] at h
    exact h
  have hsin_sub : Real.sin θ * Real.cos (θ / 2) - Real.cos θ * Real.sin (θ / 2) = Real.sin (θ / 2) := by
    have h := (Real.sin_sub θ (θ / 2)).symm
    have harg : θ - θ / 2 = θ / 2 := by ring
    rw [harg] at h
    exact h
  have hv_norm : diabolicalEigenVec θ ⬝ᵥ diabolicalEigenVec θ = 1 := by
    unfold diabolicalEigenVec
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hsq := Real.cos_sq_add_sin_sq (θ / 2)
    linarith [show Real.cos (θ / 2) * Real.cos (θ / 2) = Real.cos (θ / 2) ^ 2 by ring,
      show Real.sin (θ / 2) * Real.sin (θ / 2) = Real.sin (θ / 2) ^ 2 by ring]
  have hv_orth : diabolicalEigenVec θ ⬝ᵥ diabolicalPartnerVec θ = 0 := by
    unfold diabolicalEigenVec diabolicalPartnerVec
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have heig_plus :
      diabolicalDoubletH E0 r θ *ᵥ diabolicalEigenVec θ = (E0 + r) • diabolicalEigenVec θ := by
    ext i
    fin_cases i
    · simp only [diabolicalDoubletH, diabolicalEigenVec, pauliZ, pauliX, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]
      norm_num
      linear_combination r * hcos_sub
    · simp only [diabolicalDoubletH, diabolicalEigenVec, pauliZ, pauliX, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]
      norm_num
      linear_combination r * hsin_sub
  have heig_minus :
      diabolicalDoubletH E0 r θ *ᵥ diabolicalPartnerVec θ = (E0 - r) • diabolicalPartnerVec θ := by
    ext i
    fin_cases i
    · simp only [diabolicalDoubletH, diabolicalPartnerVec, pauliZ, pauliX, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]
      norm_num
      linear_combination r * hsin_sub
    · simp only [diabolicalDoubletH, diabolicalPartnerVec, pauliZ, pauliX, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]
      norm_num
      linear_combination -r * hcos_sub
  have h2pi_v : diabolicalEigenVec (θ + 2 * Real.pi) = -diabolicalEigenVec θ := by
    have ha : (θ + 2 * Real.pi) / 2 = θ / 2 + Real.pi := by ring
    ext i
    fin_cases i <;> simp [diabolicalEigenVec, ha, Real.cos_add_pi, Real.sin_add_pi]
  have h2pi_w : diabolicalPartnerVec (θ + 2 * Real.pi) = -diabolicalPartnerVec θ := by
    have ha : (θ + 2 * Real.pi) / 2 = θ / 2 + Real.pi := by ring
    ext i
    fin_cases i <;> simp [diabolicalPartnerVec, ha, Real.cos_add_pi, Real.sin_add_pi]
  have h4pi_v : diabolicalEigenVec (θ + 4 * Real.pi) = diabolicalEigenVec θ := by
    have ha : θ + 4 * Real.pi = (θ + 2 * Real.pi) + 2 * Real.pi := by ring
    have h2' : diabolicalEigenVec ((θ + 2 * Real.pi) + 2 * Real.pi) =
        -diabolicalEigenVec (θ + 2 * Real.pi) := by
      have ha2 : ((θ + 2 * Real.pi) + 2 * Real.pi) / 2 = (θ + 2 * Real.pi) / 2 + Real.pi := by ring
      ext i
      fin_cases i <;> simp [diabolicalEigenVec, ha2, Real.cos_add_pi, Real.sin_add_pi]
    rw [ha, h2', h2pi_v, neg_neg]
  have hne : diabolicalEigenVec (θ + 2 * Real.pi) ≠ diabolicalEigenVec θ := by
    intro heq
    rw [h2pi_v] at heq
    have hneg : diabolicalEigenVec θ ⬝ᵥ (-diabolicalEigenVec θ) = diabolicalEigenVec θ ⬝ᵥ diabolicalEigenVec θ :=
      congrArg (fun u => diabolicalEigenVec θ ⬝ᵥ u) heq
    rw [dotProduct_neg, hv_norm] at hneg
    linarith
  exact ⟨heig_plus, heig_minus, hv_norm, hv_orth, h2pi_v, h2pi_w, h4pi_v, hne⟩

/-- **Majorana Hemisphere Berry `π`-Flux & QGT Robertson–Schrödinger Saturation:**
1. At the planar chiral barrier equator `θ = π/2` (enclosed hemisphere solid angle `Ω(π/2) = 2π`),
   `MajoranaConstellationMultipoles.bruno_monopole_flux_eq_neg_half_solid_angle` yields
   `Φ_Berry = 2π · A_φ(π/2) = -π`, satisfying `Φ_Berry + 2π = π` and
   `exp(i Φ_Berry) = -1 = exp(i π)`.
2. The polar derivative of `diracMonopoleConn` is the monopole Berry curvature `-sin θ / 2`
   (`bruno_monopole_curvature_hasDerivAt`).
3. On `ℂP¹ ≅ S²`, the Fubini–Study QGT `(g_θθ, g_θφ, g_φφ, Ω_θφ) = (1/4, 0, (1/4)sin²θ, -sin θ / 2)`
   satisfies the positive-semidefiniteness hypothesis of
   `ParaKahlerMaurerCartanQGT.qgt_robertson_schrodinger_det_bound` and **saturates**
   the bound `g₁₁ g₂₂ - g₁₂² = (1/4) Ω₁₂²` identically for all `θ : ℝ`. -/
theorem majorana_hemisphere_berry_pi_flux (θ : ℝ) :
    let Φ_Berry := 2 * Real.pi * diracMonopoleConn (Real.pi / 2)
    let g₁₁ : ℝ := 1 / 4
    let g₁₂ : ℝ := 0
    let g₂₂ : ℝ := (1 / 4 : ℝ) * Real.sin θ ^ 2
    let Ω₁₂ : ℝ := -Real.sin θ / 2
    (2 * Real.pi * (1 - Real.cos (Real.pi / 2)) = 2 * Real.pi) ∧
    Φ_Berry = -Real.pi ∧
    Φ_Berry + 2 * Real.pi = Real.pi ∧
    Complex.exp (Complex.I * (Φ_Berry : ℂ)) = -1 ∧
    Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 ∧
    HasDerivAt diracMonopoleConn Ω₁₂ θ ∧
    (∀ a b c d : ℝ,
      0 ≤ g₁₁ * (a ^ 2 + b ^ 2) + g₂₂ * (c ^ 2 + d ^ 2) +
        2 * g₁₂ * (a * c + b * d) + Ω₁₂ * (a * d - b * c)) ∧
    g₁₁ * g₂₂ - g₁₂ ^ 2 ≥ (1 / 4 : ℝ) * Ω₁₂ ^ 2 ∧
    g₁₁ * g₂₂ - g₁₂ ^ 2 = (1 / 4 : ℝ) * Ω₁₂ ^ 2 := by
  intro Φ_Berry g₁₁ g₁₂ g₂₂ Ω₁₂
  have hΩ_hemi : 2 * Real.pi * (1 - Real.cos (Real.pi / 2)) = 2 * Real.pi := by
    rw [Real.cos_pi_div_two]
    ring
  have hPhi : Φ_Berry = -Real.pi := by
    dsimp [Φ_Berry]
    rw [bruno_monopole_flux_eq_neg_half_solid_angle (Real.pi / 2), hΩ_hemi]
    ring
  have hPhi_mod : Φ_Berry + 2 * Real.pi = Real.pi := by
    rw [hPhi]; ring
  have hexp_pi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
    simpa [mul_comm] using Complex.exp_pi_mul_I
  have hexp_Phi : Complex.exp (Complex.I * (Φ_Berry : ℂ)) = -1 := by
    rw [hPhi, Complex.ofReal_neg]
    simpa [mul_neg, mul_comm] using Complex.exp_neg_pi_mul_I
  have hderiv : HasDerivAt diracMonopoleConn Ω₁₂ θ :=
    bruno_monopole_curvature_hasDerivAt θ
  have h_psd : ∀ a b c d : ℝ,
      0 ≤ g₁₁ * (a ^ 2 + b ^ 2) + g₂₂ * (c ^ 2 + d ^ 2) +
        2 * g₁₂ * (a * c + b * d) + Ω₁₂ * (a * d - b * c) := by
    intro a b c d
    have hsq :
        g₁₁ * (a ^ 2 + b ^ 2) + g₂₂ * (c ^ 2 + d ^ 2) +
          2 * g₁₂ * (a * c + b * d) + Ω₁₂ * (a * d - b * c) =
        (1 / 4 : ℝ) * ((a - d * Real.sin θ) ^ 2 + (b + c * Real.sin θ) ^ 2) := by
      dsimp [g₁₁, g₁₂, g₂₂, Ω₁₂]
      ring
    rw [hsq]
    positivity
  have h_bound : g₁₁ * g₂₂ - g₁₂ ^ 2 ≥ (1 / 4 : ℝ) * Ω₁₂ ^ 2 :=
    qgt_robertson_schrodinger_det_bound g₁₁ g₁₂ g₂₂ Ω₁₂ h_psd
  have h_sat : g₁₁ * g₂₂ - g₁₂ ^ 2 = (1 / 4 : ℝ) * Ω₁₂ ^ 2 := by
    dsimp [g₁₁, g₁₂, g₂₂, Ω₁₂]
    ring
  exact ⟨hΩ_hemi, hPhi, hPhi_mod, hexp_Phi, hexp_pi, hderiv, h_psd, h_bound, h_sat⟩

end Stage4BerryAndQGT

end InfoGeometry.Nuclear.Pr134Stage134QGTBridge
