/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.PureMath.OddsDensityResolventPolar
import InfoGeometry.Supergeometry.BerezinianDecomposition
import InfoGeometry.NCG.SuperLogDetBarrier
import InfoGeometry.SuperGrassmannian.OrthosymplecticSupermatrixBerezinian
import InfoGeometry.Canonical.TomitaTakesakiCommutantBridge
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Tactic

/-!
# Halmos Two-Idempotent Geometry, Bogoliubov Normal-Pairing Ratios, Super-Grassmannian Berezinian Volume, and `Cl(1,1) ⊗ ℂ` Reflections

Formalizes the algebraic and spectral chain connecting ring-universal two-idempotent geometry,
exact 2D plane projections at principal angle `θ`, trigonometric half-angle normal/pairing
parameterizations, stereographic odds-density and log-det Gram identities, orthosymplectic
supermatrix Berezinian volume barriers, and `Cl(1,1) ⊗ ℂ` conjugation reflections.

## Pillar 3 & Pillar 4 Owner-Map Cross-Reference (R1)
- **Imported settled owners (read-only)**:
  - `InfoGeometry.PureMath.OddsDensityResolventPolar`: `oddsToDensityOfInv`,
    `realGramMatrix`, `gramMatrix`, `pos_def_one_add_real_gram`, `pos_def_one_add_gram`,
    `real_trace_cfc_log_one_add_gram`, `complex_log_det_one_add_gram_eq_trace_cfc_log`.
  - `InfoGeometry.Supergeometry.BerezinianDecomposition`: `berezinian`, `diagonal_berezinian`.
  - `InfoGeometry.NCG.SuperLogDetBarrier`: `superLogDetBarrierDiag`, `superLogDetBarrierDiag_eq`.
  - `InfoGeometry.SuperGrassmannian.OrthosymplecticSupermatrixBerezinian`: `OSpMat`,
    `IsEvenSuperMat`, `berezinianRatio`, `berezinianRatio_body_eq`.
  - `InfoGeometry.Canonical.TomitaTakesakiCommutantBridge`: `e1`, `e2`, `cl11_sq_e1`,
    `cl11_sq_e2`, `cl11_anti_commute`, `cl11_pseudoscalar_sq`.
- **Related settled owners (bridged downstream in `InfoGeometry.Synthesis.FourPillarOperatorGeometryBridge`)**:
  - `InfoGeometry.Analysis.HalmosTwoSubspaces` (`m11`, `m10`, `m01`, `m00`, `halmos_five_way_decomp`)
  - `InfoGeometry.Canonical.ArakiItakuraSaitoEquivalence` (`arakiRelativeEntropyVector`,
    `itakuraSaito_vector_expectation_eq_araki`)
  - `InfoGeometry.Modular.ComplexRelativeModularRN` (`relModularOp`, `relTomitaOp`)
  - `InfoGeometry.Canonical.SouriauTomitaModularFlowBridge` (`SouriauTomitaLogContext`)
- **Read-only external reference concepts (`/home/goutev/ge64-model/src/`, not imported)**:
  - `Archetypes/CausalArchetypes/AlgebraicAndFibrationArchetypes.jl` (`halmos_kato_decomposition`)
  - `Archetypes/NuclearTDualityArchetypes/NarainKreinHFB.jl` (`hfb_density_from_bogoliubov`)
  - `SuperGrassmannian/OSpSuperGrassmannianBerezinian.jl` (`g2_berezinian`, `OSp(120|24)` split)

## Epistemic Separation
- **Kernel-proved in this module (Lean 4.36.0, standard axioms only)**:
  1. Ring-universal two-idempotent identities (`halmos_two_idempotents`,
     `rieffel_van_daele_barrier`, `halmos_commutant_squares`).
  2. Exact 2D real matrix plane realization (`halmosProjP`, `halmosProjQ`,
     `halmos_plane_diff_sq`, `halmos_plane_barrier_eq`).
  3. Half-angle trigonometric normal/pairing/stereographic/log-odds identities
     (`angle_pairing_dispersion_identities`, `stereo_odds_density_bridge`,
     `log_odds_normalization_identity`).
  4. Multi-mode diagonal Gram log-det and CFC trace identities over `ℝ` and `ℂ`
     (`sum_log_one_sub_normal_eq_log_det_gram`,
     `complex_sum_log_one_sub_normal_eq_log_det_gram`).
  5. Supermatrix Berezinian logarithmic volume alignment with `SuperLogDetBarrier`
     (`even_odd_gram_log_berezinian_eq_barrier`, `even_odd_gram_log_berezinian_nonneg`,
     `even_odd_swapped_sign_flip`).
  6. `Cl(1,1) ⊗ ℂ` reflection triple `CliffordTomitaTriple`, concrete `4 × 4` matrix
     realization (`cliffordSwap4`, `cliffordGrade4`, `cliffordOsc4`), hyperbolic
     reflection (`clifford_tomita_cosh_sinh_reflection`), and exponential reflection
     (`clifford_tomita_exp_reflection`).
  7. Explicit closed T16 non-commutativity witnesses on `Matrix (Fin 2) (Fin 2) ℝ`,
     `Matrix (Fin 2) (Fin 2) ℂ`, `Matrix (Fin 4) (Fin 4) ℝ`, and general `Fin (n + 2)`.
- **Out-of-scope**: Infinite-dimensional Hilbert spaces, unbounded von Neumann modular
  operators, and physical Bogoliubov/quasiparticle interpretations.
-/

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator

namespace InfoGeometry.PureMath.HalmosBogoliubovBerezinianVolume

/-! ## Section 1: Ring-Universal Two-Idempotent Identities -/

section RingTwoIdempotents

variable {R : Type*} [Ring R]

theorem halmos_two_idempotents {P Q : R} (hP : P * P = P) (hQ : Q * Q = Q) :
    (P - Q) ^ 2 + (P + Q - 1) ^ 2 = 1 := by
  calc
    (P - Q) ^ 2 + (P + Q - 1) ^ 2
        = (P - Q) * (P - Q) + (P + Q - 1) * (P + Q - 1) := by rw [sq, sq]
    _ = (P * P - P * Q - Q * P + Q * Q) +
          (P * P + P * Q - P + Q * P + Q * Q - Q - P - Q + 1) := by noncomm_ring
    _ = (P - P * Q - Q * P + Q) +
          (P + P * Q - P + Q * P + Q - Q - P - Q + 1) := by rw [hP, hQ]
    _ = 1 := by noncomm_ring

theorem rieffel_van_daele_barrier {P Q : R} (hP : P * P = P) (hQ : Q * Q = Q) :
    (P + Q) * (2 - (P + Q)) = (P - Q) ^ 2 := by
  calc
    (P + Q) * (2 - (P + Q))
        = 2 * P + 2 * Q - P * P - P * Q - Q * P - Q * Q := by noncomm_ring
    _ = 2 * P + 2 * Q - P - P * Q - Q * P - Q := by rw [hP, hQ]
    _ = P - P * Q - Q * P + Q := by noncomm_ring
    _ = P * P - P * Q - Q * P + Q * Q := by rw [hP, hQ]
    _ = (P - Q) * (P - Q) := by noncomm_ring
    _ = (P - Q) ^ 2 := (sq (P - Q)).symm

theorem halmos_commutant_squares {P Q : R} (hP : P * P = P) (hQ : Q * Q = Q) :
    ((P - Q) ^ 2 * P = P * (P - Q) ^ 2) ∧
      ((P - Q) ^ 2 * Q = Q * (P - Q) ^ 2) ∧
      ((P + Q - 1) ^ 2 * P = P * (P + Q - 1) ^ 2) ∧
      ((P + Q - 1) ^ 2 * Q = Q * (P + Q - 1) ^ 2) := by
  have hDiffSq : (P - Q) ^ 2 = P - P * Q - Q * P + Q := by
    calc
      (P - Q) ^ 2 = (P - Q) * (P - Q) := sq (P - Q)
      _ = P * P - P * Q - Q * P + Q * Q := by noncomm_ring
      _ = P - P * Q - Q * P + Q := by rw [hP, hQ]
  have hCompSq : (P + Q - 1) ^ 2 = 1 - (P - Q) ^ 2 := by
    exact eq_sub_of_add_eq' (halmos_two_idempotents hP hQ)
  have hCommP : (P - Q) ^ 2 * P = P * (P - Q) ^ 2 := by
    rw [hDiffSq]
    calc
      (P - P * Q - Q * P + Q) * P
          = P * P - P * Q * P - Q * (P * P) + Q * P := by noncomm_ring
      _ = P - P * Q * P - Q * P + Q * P := by rw [hP]
      _ = P - P * Q * P := by noncomm_ring
      _ = P - P * Q - P * Q * P + P * Q := by noncomm_ring
      _ = P * P - (P * P) * Q - P * Q * P + P * Q := by rw [hP]
      _ = P * (P - P * Q - Q * P + Q) := by noncomm_ring
  have hCommQ : (P - Q) ^ 2 * Q = Q * (P - Q) ^ 2 := by
    rw [hDiffSq]
    calc
      (P - P * Q - Q * P + Q) * Q
          = P * Q - P * (Q * Q) - Q * P * Q + Q * Q := by noncomm_ring
      _ = P * Q - P * Q - Q * P * Q + Q := by rw [hQ]
      _ = Q - Q * P * Q := by noncomm_ring
      _ = Q * P - Q * P * Q - (Q * Q) * P + Q * Q := by rw [hQ]; noncomm_ring
      _ = Q * (P - P * Q - Q * P + Q) := by noncomm_ring
  refine ⟨hCommP, hCommQ, ?_, ?_⟩
  · rw [hCompSq]
    calc
      (1 - (P - Q) ^ 2) * P = P - (P - Q) ^ 2 * P := by noncomm_ring
      _ = P - P * (P - Q) ^ 2 := by rw [hCommP]
      _ = P * (1 - (P - Q) ^ 2) := by noncomm_ring
  · rw [hCompSq]
    calc
      (1 - (P - Q) ^ 2) * Q = Q - (P - Q) ^ 2 * Q := by noncomm_ring
      _ = Q - Q * (P - Q) ^ 2 := by rw [hCommQ]
      _ = Q * (1 - (P - Q) ^ 2) := by noncomm_ring

theorem halmos_tracial_complement {P Q : R} (hP : P * P = P) (hQ : Q * Q = Q) :
    (P + Q - 1) ^ 2 = 1 - (P - Q) ^ 2 :=
  eq_sub_of_add_eq' (halmos_two_idempotents hP hQ)

end RingTwoIdempotents

/-! ## Section 2: Exact 2D Halmos Plane in `Matrix (Fin 2) (Fin 2) ℝ` -/

section HalmosPlane2D

def halmosProjP : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 0;
     0, 0]

def halmosProjQ (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(Real.cos θ) ^ 2, Real.cos θ * Real.sin θ;
     Real.cos θ * Real.sin θ, (Real.sin θ) ^ 2]

theorem halmos_proj_p_idempotent : halmosProjP * halmosProjP = halmosProjP := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [halmosProjP, Matrix.mul_apply, Fin.sum_univ_two]

theorem halmos_proj_q_idempotent (θ : ℝ) :
    halmosProjQ θ * halmosProjQ θ = halmosProjQ θ := by
  have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [halmosProjQ, Matrix.mul_apply, Fin.sum_univ_two] <;>
    first
    | linear_combination (Real.cos θ ^ 2) * hcs
    | linear_combination (Real.cos θ * Real.sin θ) * hcs
    | linear_combination (Real.sin θ ^ 2) * hcs

theorem halmos_plane_diff_sq (θ : ℝ) :
    (halmosProjP - halmosProjQ θ) ^ 2 = (Real.sin θ) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  rw [sq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [halmosProjP, halmosProjQ, Matrix.mul_apply, Fin.sum_univ_two] <;>
    first
    | linear_combination (Real.cos θ ^ 2 - 1) * hcs
    | linear_combination (Real.cos θ * Real.sin θ) * hcs
    | linear_combination (Real.sin θ ^ 2) * hcs

theorem halmos_plane_barrier_eq (θ : ℝ) :
    (halmosProjP + halmosProjQ θ) * (2 - (halmosProjP + halmosProjQ θ)) =
      (Real.sin θ) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [rieffel_van_daele_barrier halmos_proj_p_idempotent (halmos_proj_q_idempotent θ),
    halmos_plane_diff_sq θ]

end HalmosPlane2D

/-! ## Section 3: Half-Angle Trigonometric Parameterization and Odds-Density Bridge -/

section AnglePairingOdds

def cosHalf (θ : ℝ) : ℝ := Real.cos (θ / 2)

def sinHalf (θ : ℝ) : ℝ := Real.sin (θ / 2)

def normalRatio (θ : ℝ) : ℝ := (sinHalf θ) ^ 2

def pairingCoeff (θ : ℝ) : ℝ := cosHalf θ * sinHalf θ

def stereoRatio (θ : ℝ) : ℝ := sinHalf θ / cosHalf θ

def logOddsParam (θ : ℝ) : ℝ := 2 * Real.log (cosHalf θ / sinHalf θ)

lemma cos_half_sq_add_sin_half_sq (θ : ℝ) :
    (cosHalf θ) ^ 2 + (sinHalf θ) ^ 2 = 1 :=
  Real.cos_sq_add_sin_sq (θ / 2)

lemma one_sub_normal_eq_cos_half_sq (θ : ℝ) :
    1 - normalRatio θ = (cosHalf θ) ^ 2 := by
  unfold normalRatio
  linarith [cos_half_sq_add_sin_half_sq θ]

theorem angle_pairing_dispersion_identities (θ : ℝ) :
    normalRatio θ = (1 - Real.cos θ) / 2 ∧
      pairingCoeff θ = (1 / 2) * Real.sin θ ∧
      normalRatio θ * (1 - normalRatio θ) = (pairingCoeff θ) ^ 2 ∧
      (pairingCoeff θ) ^ 2 = (1 / 4) * (Real.sin θ) ^ 2 := by
  have hθ : θ = 2 * (θ / 2) := by ring
  have hcos : Real.cos θ = 1 - 2 * (sinHalf θ) ^ 2 := by
    conv_lhs => rw [hθ]
    rw [Real.cos_two_mul]
    have hcs : (cosHalf θ) ^ 2 + (sinHalf θ) ^ 2 = 1 := cos_half_sq_add_sin_half_sq θ
    unfold cosHalf at hcs
    unfold sinHalf at hcs ⊢
    linarith
  have hsin : Real.sin θ = 2 * sinHalf θ * cosHalf θ := by
    conv_lhs => rw [hθ]
    rw [Real.sin_two_mul]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold normalRatio
    linarith
  · unfold pairingCoeff
    linarith
  · rw [one_sub_normal_eq_cos_half_sq]
    unfold normalRatio pairingCoeff
    ring
  · unfold pairingCoeff
    rw [hsin]
    ring

theorem stereo_odds_density_bridge (θ : ℝ) (hcos : cosHalf θ ≠ 0) :
    normalRatio θ = (stereoRatio θ) ^ 2 / (1 + (stereoRatio θ) ^ 2) ∧
      1 - normalRatio θ = (1 + (stereoRatio θ) ^ 2)⁻¹ ∧
      normalRatio θ =
        InfoGeometry.PureMath.OddsDensityResolventPolar.oddsToDensityOfInv
          ((stereoRatio θ) ^ 2) ((1 + (stereoRatio θ) ^ 2)⁻¹) := by
  have hcs : (cosHalf θ) ^ 2 + (sinHalf θ) ^ 2 = 1 := cos_half_sq_add_sin_half_sq θ
  have hcos2 : (cosHalf θ) ^ 2 ≠ 0 := pow_ne_zero 2 hcos
  have hden : 1 + (stereoRatio θ) ^ 2 = ((cosHalf θ) ^ 2)⁻¹ := by
    unfold stereoRatio
    field_simp [hcos]
    linarith
  have hinv : (1 + (stereoRatio θ) ^ 2)⁻¹ = (cosHalf θ) ^ 2 := by
    rw [hden, inv_inv]
  have hdiv : (stereoRatio θ) ^ 2 / (1 + (stereoRatio θ) ^ 2) = normalRatio θ := by
    rw [div_eq_mul_inv, hinv]
    unfold stereoRatio normalRatio
    field_simp [hcos]
  refine ⟨hdiv.symm, ?_, ?_⟩
  · rw [one_sub_normal_eq_cos_half_sq, hinv]
  · unfold InfoGeometry.PureMath.OddsDensityResolventPolar.oddsToDensityOfInv
    rw [← div_eq_mul_inv]
    exact hdiv.symm

theorem log_odds_normalization_identity (θ : ℝ)
    (hcos : 0 < cosHalf θ) (hsin : 0 < sinHalf θ) :
    -Real.log (1 - normalRatio θ) = Real.log (1 + Real.exp (-logOddsParam θ)) ∧
      Real.log (1 + Real.exp (-logOddsParam θ)) = Real.log (1 + (stereoRatio θ) ^ 2) := by
  have hst_pos : 0 < stereoRatio θ := div_pos hsin hcos
  have hneg : -logOddsParam θ = Real.log ((stereoRatio θ) ^ 2) := by
    have hinv_ratio : (cosHalf θ / sinHalf θ)⁻¹ = sinHalf θ / cosHalf θ := by
      field_simp [hcos.ne', hsin.ne']
    calc
      -logOddsParam θ = 2 * (-Real.log (cosHalf θ / sinHalf θ)) := by
        unfold logOddsParam; ring
      _ = 2 * Real.log ((cosHalf θ / sinHalf θ)⁻¹) := by rw [Real.log_inv]
      _ = 2 * Real.log (sinHalf θ / cosHalf θ) := by rw [hinv_ratio]
      _ = Real.log ((sinHalf θ / cosHalf θ) ^ 2) := by rw [Real.log_pow]; norm_num
      _ = Real.log ((stereoRatio θ) ^ 2) := rfl
  have hexp : Real.exp (-logOddsParam θ) = (stereoRatio θ) ^ 2 := by
    rw [hneg, Real.exp_log (sq_pos_of_pos hst_pos)]
  have h1r : 1 - normalRatio θ = (1 + (stereoRatio θ) ^ 2)⁻¹ :=
    (stereo_odds_density_bridge θ hcos.ne').2.1
  refine ⟨?_, ?_⟩
  · rw [hexp, h1r, Real.log_inv, neg_neg]
  · rw [hexp]

end AnglePairingOdds

/-! ## Section 4: Multi-Mode Matrix Bridge (`Fin n`) -/

section MultiModeMatrix

def diagWeightMatrix {n : ℕ} (z : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal z

def complexDiagWeightMatrix {n : ℕ} (z : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal (fun k => (z k : ℂ))

lemma real_gram_diag_weight_eq {n : ℕ} (z : Fin n → ℝ) :
    InfoGeometry.PureMath.OddsDensityResolventPolar.realGramMatrix (diagWeightMatrix z) =
      Matrix.diagonal (fun k => (z k) ^ 2) := by
  unfold InfoGeometry.PureMath.OddsDensityResolventPolar.realGramMatrix diagWeightMatrix
  rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij; simp [sq]
  · simp [hij]

lemma one_add_real_gram_diag_weight_eq {n : ℕ} (z : Fin n → ℝ) :
    1 + InfoGeometry.PureMath.OddsDensityResolventPolar.realGramMatrix (diagWeightMatrix z) =
      Matrix.diagonal (fun k => 1 + (z k) ^ 2) := by
  rw [real_gram_diag_weight_eq]
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

theorem sum_log_one_sub_normal_eq_log_det_gram {n : ℕ} (θ : Fin n → ℝ)
    (hcos : ∀ k, cosHalf (θ k) ≠ 0) :
    let W := diagWeightMatrix (fun k => stereoRatio (θ k));
    -∑ k : Fin n, Real.log (1 - normalRatio (θ k)) =
        Real.log (Matrix.det (1 + Wᵀ * W)) ∧
      Real.log (Matrix.det (1 + Wᵀ * W)) =
        Matrix.trace (CFC.log (1 + Wᵀ * W)) := by
  intro W
  let z : Fin n → ℝ := fun k => stereoRatio (θ k)
  have hgram : 1 + Wᵀ * W = Matrix.diagonal (fun k => 1 + (z k) ^ 2) := by
    simpa [W, z, InfoGeometry.PureMath.OddsDensityResolventPolar.realGramMatrix] using
      one_add_real_gram_diag_weight_eq z
  have hdet : Matrix.det (1 + Wᵀ * W) = ∏ k : Fin n, (1 + (z k) ^ 2) := by
    rw [hgram, Matrix.det_diagonal]
  have hpos : ∀ k : Fin n, 1 + (z k) ^ 2 ≠ 0 := by
    intro k
    have hp : 0 < 1 + (z k) ^ 2 := add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)
    exact hp.ne'
  have hlog : Real.log (Matrix.det (1 + Wᵀ * W)) = ∑ k : Fin n, Real.log (1 + (z k) ^ 2) := by
    rw [hdet, Real.log_prod (fun k _ => hpos k)]
  have hterm : ∀ k : Fin n, -Real.log (1 - normalRatio (θ k)) = Real.log (1 + (z k) ^ 2) := by
    intro k
    have h1r := (stereo_odds_density_bridge (θ k) (hcos k)).2.1
    rw [h1r, Real.log_inv, neg_neg]
  refine ⟨?_, ?_⟩
  · rw [← Finset.sum_neg_distrib, hlog]
    exact Finset.sum_congr rfl fun k _ => hterm k
  · simpa [W, InfoGeometry.PureMath.OddsDensityResolventPolar.realGramMatrix] using
      (InfoGeometry.PureMath.OddsDensityResolventPolar.real_trace_cfc_log_one_add_gram W).symm

lemma complex_gram_unitary_diag_eq {n : ℕ} (z : Fin n → ℝ)
    (U : Matrix (Fin n) (Fin n) ℂ) (hU : Uᴴ * U = 1) :
    InfoGeometry.PureMath.OddsDensityResolventPolar.gramMatrix
        (U * complexDiagWeightMatrix z) =
      Matrix.diagonal (fun k => ((z k) ^ 2 : ℂ)) := by
  unfold InfoGeometry.PureMath.OddsDensityResolventPolar.gramMatrix complexDiagWeightMatrix
  have hD : (Matrix.diagonal (fun k => (z k : ℂ)))ᴴ =
      Matrix.diagonal (fun k => (z k : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.conjTranspose_apply, Ne.symm hij, hij]
  rw [Matrix.conjTranspose_mul, hD]
  calc
    Matrix.diagonal (fun k => (z k : ℂ)) * Uᴴ *
        (U * Matrix.diagonal (fun k => (z k : ℂ)))
        = Matrix.diagonal (fun k => (z k : ℂ)) * (Uᴴ * U) *
            Matrix.diagonal (fun k => (z k : ℂ)) := by noncomm_ring
    _ = Matrix.diagonal (fun k => (z k : ℂ)) *
          Matrix.diagonal (fun k => (z k : ℂ)) := by rw [hU, mul_one]
    _ = Matrix.diagonal (fun k => ((z k) ^ 2 : ℂ)) := by
          rw [Matrix.diagonal_mul_diagonal]
          ext i j
          by_cases hij : i = j
          · subst hij; simp [sq]
          · simp [hij]

theorem complex_sum_log_one_sub_normal_eq_log_det_gram {n : ℕ} (θ : Fin n → ℝ)
    (U : Matrix (Fin n) (Fin n) ℂ) (hU : Uᴴ * U = 1)
    (hcos : ∀ k, cosHalf (θ k) ≠ 0) :
    let W := U * complexDiagWeightMatrix (fun k => stereoRatio (θ k));
    -∑ k : Fin n, Real.log (1 - normalRatio (θ k)) =
        Real.log (Matrix.det (1 + Wᴴ * W)).re ∧
      Real.log (Matrix.det (1 + Wᴴ * W)).re =
        (Matrix.trace (CFC.log (1 + Wᴴ * W))).re := by
  intro W
  let z : Fin n → ℝ := fun k => stereoRatio (θ k)
  have hgram : 1 + Wᴴ * W = Matrix.diagonal (fun k => ((1 + (z k) ^ 2 : ℝ) : ℂ)) := by
    have hg : Wᴴ * W = Matrix.diagonal (fun k => ((z k) ^ 2 : ℂ)) := by
      simpa [W, z, InfoGeometry.PureMath.OddsDensityResolventPolar.gramMatrix] using
        complex_gram_unitary_diag_eq z U hU
    rw [hg]
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hdet_re : (Matrix.det (1 + Wᴴ * W)).re = ∏ k : Fin n, (1 + (z k) ^ 2) := by
    rw [hgram, Matrix.det_diagonal, ← Complex.ofReal_prod, Complex.ofReal_re]
  have hpos : ∀ k : Fin n, 1 + (z k) ^ 2 ≠ 0 := by
    intro k
    have hp : 0 < 1 + (z k) ^ 2 := add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)
    exact hp.ne'
  have hlog : Real.log (Matrix.det (1 + Wᴴ * W)).re =
      ∑ k : Fin n, Real.log (1 + (z k) ^ 2) := by
    rw [hdet_re, Real.log_prod (fun k _ => hpos k)]
  have hterm : ∀ k : Fin n, -Real.log (1 - normalRatio (θ k)) = Real.log (1 + (z k) ^ 2) := by
    intro k
    have h1r := (stereo_odds_density_bridge (θ k) (hcos k)).2.1
    rw [h1r, Real.log_inv, neg_neg]
  refine ⟨?_, ?_⟩
  · rw [← Finset.sum_neg_distrib, hlog]
    exact Finset.sum_congr rfl fun k _ => hterm k
  · simpa [W, InfoGeometry.PureMath.OddsDensityResolventPolar.gramMatrix] using
      InfoGeometry.PureMath.OddsDensityResolventPolar.complex_log_det_one_add_gram_eq_trace_cfc_log W

end MultiModeMatrix

/-! ## Section 5: Super-Grassmannian Berezinian Volume Alignment -/

section BerezinianAlignment

open InfoGeometry.SuperGrassmannian.OrthosymplecticSupermatrixBerezinian
open InfoGeometry.NCG

def evenOddGramOSpMat {nEven nOdd : ℕ}
    (W_even : Matrix (Fin nEven ⊕ Fin nEven) (Fin nEven ⊕ Fin nEven) ℝ)
    (W_odd : Matrix (Fin nOdd ⊕ Fin nOdd) (Fin nOdd ⊕ Fin nOdd) ℝ) :
    OSpMat nEven nOdd ℝ :=
  Matrix.fromBlocks (1 - W_evenᵀ * W_even) 0 0 (1 + W_oddᵀ * W_odd)

lemma even_odd_gram_osp_mat_is_even {nEven nOdd : ℕ}
    (W_even : Matrix (Fin nEven ⊕ Fin nEven) (Fin nEven ⊕ Fin nEven) ℝ)
    (W_odd : Matrix (Fin nOdd ⊕ Fin nOdd) (Fin nOdd ⊕ Fin nOdd) ℝ) :
    IsEvenSuperMat (evenOddGramOSpMat W_even W_odd) := by
  exact ⟨Matrix.toBlocks_fromBlocks₁₂ _ _ _ _, Matrix.toBlocks_fromBlocks₂₁ _ _ _ _⟩

def evenOddGramLogBerezinian {nEven nOdd : ℕ}
    (W_even : Matrix (Fin nEven ⊕ Fin nEven) (Fin nEven ⊕ Fin nEven) ℝ)
    (W_odd : Matrix (Fin nOdd ⊕ Fin nOdd) (Fin nOdd ⊕ Fin nOdd) ℝ)
    (Dinv : Matrix (Fin nOdd ⊕ Fin nOdd) (Fin nOdd ⊕ Fin nOdd) ℝ) : ℝ :=
  -Real.log (berezinianRatio (evenOddGramOSpMat W_even W_odd) Dinv)

lemma pos_def_one_add_transpose_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Matrix ι ι ℝ) : (1 + Wᵀ * W).PosDef := by
  have hW : (Wᵀ * W).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self W
  have hHerm : (1 + Wᵀ * W).IsHermitian := Matrix.isHermitian_one.add hW.isHermitian
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun x hx => ?_
  have h1 : 0 < x† ⬝ᵥ x := by
    simpa using Matrix.PosDef.one.dotProduct_mulVec_pos hx
  have h2 : 0 ≤ x† ⬝ᵥ ((Wᵀ * W) *ᵥ x) := hW.dotProduct_mulVec_nonneg x
  rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add]
  exact add_pos_of_pos_of_nonneg h1 h2

theorem even_odd_gram_log_berezinian_split {nEven nOdd : ℕ}
    (W_even : Matrix (Fin nEven ⊕ Fin nEven) (Fin nEven ⊕ Fin nEven) ℝ)
    (W_odd : Matrix (Fin nOdd ⊕ Fin nOdd) (Fin nOdd ⊕ Fin nOdd) ℝ)
    (Dinv : Matrix (Fin nOdd ⊕ Fin nOdd) (Fin nOdd ⊕ Fin nOdd) ℝ)
    (hA_pos : 0 < Matrix.det (1 - W_evenᵀ * W_even)) :
    evenOddGramLogBerezinian W_even W_odd Dinv =
      -Real.log (Matrix.det (1 - W_evenᵀ * W_even)) +
        Real.log (Matrix.det (1 + W_oddᵀ * W_odd)) := by
  have hD_pos : 0 < Matrix.det (1 + W_oddᵀ * W_odd) :=
    (pos_def_one_add_transpose_mul_self W_odd).det_pos
  unfold evenOddGramLogBerezinian
  rw [berezinianRatio_body_eq (even_odd_gram_osp_mat_is_even W_even W_odd) Dinv]
  simp only [evenOddGramOSpMat, Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₂₂]
  rw [Real.log_div hA_pos.ne' hD_pos.ne']
  ring

theorem even_odd_gram_log_berezinian_eq_barrier {n : ℕ}
    (W_even W_odd : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (Dinv : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (hA_pos : 0 < Matrix.det (1 - W_evenᵀ * W_even)) :
    evenOddGramLogBerezinian W_even W_odd Dinv =
        superLogDetBarrierDiag (1 - W_evenᵀ * W_even) (1 + W_oddᵀ * W_odd) ∧
      superLogDetBarrierDiag (1 - W_evenᵀ * W_even) (1 + W_oddᵀ * W_odd) =
        -Real.log (Matrix.det (1 - W_evenᵀ * W_even)) +
          Real.log (Matrix.det (1 + W_oddᵀ * W_odd)) := by
  have hD_pos : 0 < Matrix.det (1 + W_oddᵀ * W_odd) :=
    (pos_def_one_add_transpose_mul_self W_odd).det_pos
  have hbar :
      superLogDetBarrierDiag (1 - W_evenᵀ * W_even) (1 + W_oddᵀ * W_odd) =
        -Real.log (Matrix.det (1 - W_evenᵀ * W_even)) +
          Real.log (Matrix.det (1 + W_oddᵀ * W_odd)) :=
    superLogDetBarrierDiag_eq (1 - W_evenᵀ * W_even) (1 + W_oddᵀ * W_odd) hA_pos hD_pos
  refine ⟨?_, hbar⟩
  rw [even_odd_gram_log_berezinian_split W_even W_odd Dinv hA_pos, hbar]

theorem even_odd_gram_log_berezinian_nonneg {nEven nOdd : ℕ}
    (W_even : Matrix (Fin nEven ⊕ Fin nEven) (Fin nEven ⊕ Fin nEven) ℝ)
    (W_odd : Matrix (Fin nOdd ⊕ Fin nOdd) (Fin nOdd ⊕ Fin nOdd) ℝ)
    (Dinv : Matrix (Fin nOdd ⊕ Fin nOdd) (Fin nOdd ⊕ Fin nOdd) ℝ)
    (hA_pos : 0 < Matrix.det (1 - W_evenᵀ * W_even))
    (hA_le : Matrix.det (1 - W_evenᵀ * W_even) ≤ 1)
    (hD_ge : 1 ≤ Matrix.det (1 + W_oddᵀ * W_odd)) :
    0 ≤ evenOddGramLogBerezinian W_even W_odd Dinv := by
  rw [even_odd_gram_log_berezinian_split W_even W_odd Dinv hA_pos]
  have h1 : 0 ≤ -Real.log (Matrix.det (1 - W_evenᵀ * W_even)) :=
    neg_nonneg.mpr (Real.log_nonpos hA_pos.le hA_le)
  have h2 : 0 ≤ Real.log (Matrix.det (1 + W_oddᵀ * W_odd)) :=
    Real.log_nonneg hD_ge
  exact add_nonneg h1 h2

theorem even_odd_swapped_sign_flip {n : ℕ}
    (W_even W_odd : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (Dinv Dinv' : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (hA_pos : 0 < Matrix.det (1 - W_evenᵀ * W_even)) :
    let Mswap : OSpMat n n ℝ :=
      Matrix.fromBlocks (1 + W_oddᵀ * W_odd) 0 0 (1 - W_evenᵀ * W_even);
    -Real.log (berezinianRatio Mswap Dinv') =
      -(evenOddGramLogBerezinian W_even W_odd Dinv) := by
  intro Mswap
  have hD_pos : 0 < Matrix.det (1 + W_oddᵀ * W_odd) :=
    (pos_def_one_add_transpose_mul_self W_odd).det_pos
  have hswap_even : IsEvenSuperMat Mswap :=
    ⟨Matrix.toBlocks_fromBlocks₁₂ _ _ _ _, Matrix.toBlocks_fromBlocks₂₁ _ _ _ _⟩
  rw [berezinianRatio_body_eq hswap_even Dinv']
  simp only [Mswap, Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₂₂]
  rw [Real.log_div hD_pos.ne' hA_pos.ne',
    even_odd_gram_log_berezinian_split W_even W_odd Dinv hA_pos]
  rw [sub_eq_add_neg, add_comm]

end BerezinianAlignment

/-! ## Section 6: `Cl(1,1) ⊗ ℂ` Tomita Reflection Algebra (`4 × 4` Real Matrix Realization) -/

section CliffordTomita

structure CliffordTomitaTriple (A : Type*) [Ring A] where
  jSwap : A
  jPara : A
  iOsc : A
  jSwap_sq : jSwap * jSwap = 1
  jPara_sq : jPara * jPara = 1
  iOsc_sq : iOsc * iOsc = -1
  anti_comm_swap_para : jSwap * jPara + jPara * jSwap = 0
  comm_osc_para : iOsc * jPara = jPara * iOsc
  comm_osc_swap : iOsc * jSwap = jSwap * iOsc

def cliffordSwap4 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0;
     0, -1, 0, 0;
     0, 0, 1, 0;
     0, 0, 0, -1]

def cliffordGrade4 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, -1, 0, 0;
     -1, 0, 0, 0;
     0, 0, 0, -1;
     0, 0, -1, 0]

def cliffordOsc4 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, -1, 0;
     0, 0, 0, -1;
     1, 0, 0, 0;
     0, 1, 0, 0]

theorem clifford_swap4_sq : cliffordSwap4 * cliffordSwap4 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [cliffordSwap4, Matrix.mul_apply, Fin.sum_univ_four]

theorem clifford_grade4_sq : cliffordGrade4 * cliffordGrade4 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [cliffordGrade4, Matrix.mul_apply, Fin.sum_univ_four]

theorem clifford_osc4_sq : cliffordOsc4 * cliffordOsc4 = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [cliffordOsc4, Matrix.mul_apply, Fin.sum_univ_four]

theorem clifford_swap4_grade4_anticomm :
    cliffordSwap4 * cliffordGrade4 + cliffordGrade4 * cliffordSwap4 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [cliffordSwap4, cliffordGrade4, Matrix.mul_apply, Fin.sum_univ_four]

theorem clifford_osc4_grade4_comm :
    cliffordOsc4 * cliffordGrade4 = cliffordGrade4 * cliffordOsc4 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [cliffordOsc4, cliffordGrade4, Matrix.mul_apply, Fin.sum_univ_four]

theorem clifford_osc4_swap4_comm :
    cliffordOsc4 * cliffordSwap4 = cliffordSwap4 * cliffordOsc4 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [cliffordOsc4, cliffordSwap4, Matrix.mul_apply, Fin.sum_univ_four]

theorem clifford_swap4_block_compat :
    (∀ i j : Fin 2,
      cliffordSwap4 ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ =
        InfoGeometry.Canonical.TomitaTakesakiCommutantBridge.e1 i j) ∧
      (∀ i j : Fin 2,
        cliffordGrade4 ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ =
          (InfoGeometry.Canonical.TomitaTakesakiCommutantBridge.e1 *
            InfoGeometry.Canonical.TomitaTakesakiCommutantBridge.e2) i j) := by
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · fin_cases i <;> fin_cases j <;>
      norm_num [cliffordSwap4, InfoGeometry.Canonical.TomitaTakesakiCommutantBridge.e1]
  · fin_cases i <;> fin_cases j <;>
      norm_num [cliffordGrade4,
        InfoGeometry.Canonical.TomitaTakesakiCommutantBridge.e1,
        InfoGeometry.Canonical.TomitaTakesakiCommutantBridge.e2,
        Matrix.mul_apply, Fin.sum_univ_two]

def canonicalCliffordTomitaTriple : CliffordTomitaTriple (Matrix (Fin 4) (Fin 4) ℝ) where
  jSwap := cliffordSwap4
  jPara := cliffordGrade4
  iOsc := cliffordOsc4
  jSwap_sq := clifford_swap4_sq
  jPara_sq := clifford_grade4_sq
  iOsc_sq := clifford_osc4_sq
  anti_comm_swap_para := clifford_swap4_grade4_anticomm
  comm_osc_para := clifford_osc4_grade4_comm
  comm_osc_swap := clifford_osc4_swap4_comm

instance : Inhabited (CliffordTomitaTriple (Matrix (Fin 4) (Fin 4) ℝ)) :=
  ⟨canonicalCliffordTomitaTriple⟩

theorem clifford_tomita_conj_para {A : Type*} [Ring A] (T : CliffordTomitaTriple A) :
    T.jSwap * T.jPara * T.jSwap = -T.jPara := by
  have hanti : T.jSwap * T.jPara = -(T.jPara * T.jSwap) :=
    eq_neg_of_add_eq_zero_left T.anti_comm_swap_para
  calc
    T.jSwap * T.jPara * T.jSwap = -(T.jPara * T.jSwap) * T.jSwap := by rw [hanti]
    _ = -T.jPara * (T.jSwap * T.jSwap) := by noncomm_ring
    _ = -T.jPara := by rw [T.jSwap_sq, mul_one]

theorem clifford_tomita_conj_osc {A : Type*} [Ring A] (T : CliffordTomitaTriple A) :
    T.jSwap * T.iOsc * T.jSwap = T.iOsc := by
  calc
    T.jSwap * T.iOsc * T.jSwap = T.jSwap * (T.iOsc * T.jSwap) := by noncomm_ring
    _ = T.jSwap * (T.jSwap * T.iOsc) := by rw [T.comm_osc_swap]
    _ = (T.jSwap * T.jSwap) * T.iOsc := by noncomm_ring
    _ = T.iOsc := by rw [T.jSwap_sq, one_mul]

theorem clifford_tomita_cosh_sinh_reflection {A : Type*} [Ring A] [Module ℝ A]
    [SMulCommClass ℝ A A] [IsScalarTower ℝ A A]
    (T : CliffordTomitaTriple A) (a : ℝ) :
    T.jSwap * (Real.cosh a • (1 : A) + Real.sinh a • T.jPara) * T.jSwap =
      Real.cosh a • (1 : A) + (-Real.sinh a) • T.jPara := by
  have h1 : T.jSwap * (Real.cosh a • (1 : A)) * T.jSwap = Real.cosh a • (1 : A) := by
    rw [mul_smul_comm, smul_mul_assoc, mul_one, T.jSwap_sq]
  have h2 : T.jSwap * (Real.sinh a • T.jPara) * T.jSwap = (-Real.sinh a) • T.jPara := by
    rw [mul_smul_comm, smul_mul_assoc, clifford_tomita_conj_para T, smul_neg, neg_smul]
  calc
    T.jSwap * (Real.cosh a • (1 : A) + Real.sinh a • T.jPara) * T.jSwap
        = T.jSwap * (Real.cosh a • (1 : A)) * T.jSwap +
            T.jSwap * (Real.sinh a • T.jPara) * T.jSwap := by noncomm_ring
    _ = Real.cosh a • (1 : A) + (-Real.sinh a) • T.jPara := by rw [h1, h2]

theorem clifford_tomita_exp_reflection {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] (T : CliffordTomitaTriple A) (a ω : ℝ) :
    (T.jSwap * NormedSpace.exp (a • T.jPara) * T.jSwap =
        NormedSpace.exp ((-a) • T.jPara)) ∧
      (T.jSwap * NormedSpace.exp (ω • T.iOsc) * T.jSwap =
        NormedSpace.exp (ω • T.iOsc)) := by
  let +nondep : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  let u : Aˣ := ⟨T.jSwap, T.jSwap, T.jSwap_sq, T.jSwap_sq⟩
  have hu : (u : A) = T.jSwap := rfl
  have huInv : ((u⁻¹ : Aˣ) : A) = T.jSwap := rfl
  have hconj_para : (u : A) * (a • T.jPara) * ((u⁻¹ : Aˣ) : A) = (-a) • T.jPara := by
    rw [hu, huInv, mul_smul_comm, smul_mul_assoc, clifford_tomita_conj_para T,
      smul_neg, neg_smul]
  have hconj_osc : (u : A) * (ω • T.iOsc) * ((u⁻¹ : Aˣ) : A) = ω • T.iOsc := by
    rw [hu, huInv, mul_smul_comm, smul_mul_assoc, clifford_tomita_conj_osc T]
  refine ⟨?_, ?_⟩
  · calc
      T.jSwap * NormedSpace.exp (a • T.jPara) * T.jSwap
          = (u : A) * NormedSpace.exp (a • T.jPara) * ((u⁻¹ : Aˣ) : A) := rfl
      _ = NormedSpace.exp ((u : A) * (a • T.jPara) * ((u⁻¹ : Aˣ) : A)) :=
            (NormedSpace.exp_units_conj u (a • T.jPara)).symm
      _ = NormedSpace.exp ((-a) • T.jPara) := by rw [hconj_para]
  · calc
      T.jSwap * NormedSpace.exp (ω • T.iOsc) * T.jSwap
          = (u : A) * NormedSpace.exp (ω • T.iOsc) * ((u⁻¹ : Aˣ) : A) := rfl
      _ = NormedSpace.exp ((u : A) * (ω • T.iOsc) * ((u⁻¹ : Aˣ) : A)) :=
            (NormedSpace.exp_units_conj u (ω • T.iOsc)).symm
      _ = NormedSpace.exp (ω • T.iOsc) := by rw [hconj_osc]

end CliffordTomita

/-! ## Section 7: Closed Non-Commutativity Witnesses (Trap T16) -/

section NoncommutativityWitnesses

theorem halmos_mat2_real_noncomm :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A :=
  InfoGeometry.PureMath.OddsDensityResolventPolar.mat2_real_noncomm

theorem halmos_mat2_complex_noncomm :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A :=
  InfoGeometry.PureMath.OddsDensityResolventPolar.mat2_complex_noncomm

theorem clifford_mat4_real_noncomm :
    ∃ A B : Matrix (Fin 4) (Fin 4) ℝ, A * B ≠ B * A := by
  refine ⟨cliffordSwap4, cliffordGrade4, ?_⟩
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 0 1) h
  norm_num [cliffordSwap4, cliffordGrade4, Matrix.mul_apply, Fin.sum_univ_four] at h01

theorem halmos_proj_noncomm_witness :
    halmosProjP * halmosProjQ (Real.pi / 4) ≠ halmosProjQ (Real.pi / 4) * halmosProjP := by
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h
  have hcos : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
  have hsin : Real.sin (Real.pi / 4) = Real.sqrt 2 / 2 := Real.sin_pi_div_four
  simp [halmosProjP, halmosProjQ, Matrix.mul_apply, Fin.sum_univ_two, hcos, hsin] at h01

theorem halmos_mat_n_add_two_real_noncomm (n : ℕ) :
    ∃ A B : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ, A * B ≠ B * A := by
  let A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
    Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0
  let B : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
    Matrix.of fun i j => if i = 1 ∧ j = 1 then 1 else 0
  refine ⟨A, B, ?_⟩
  intro h
  have h01 := congrArg (fun M : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ => M 0 1) h
  have hne : (0 : Fin (n + 2)) ≠ (1 : Fin (n + 2)) := by
    intro heq
    have hv := congrArg Fin.val heq
    simp at hv
  have hAB : (A * B) 0 1 = 1 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (1 : Fin (n + 2))]
    · simp [A, B]
    · intro k _ hk
      simp [A, B, hk]
    · intro hmem
      exact absurd (Finset.mem_univ (1 : Fin (n + 2))) hmem
  have hBA : (B * A) 0 1 = 0 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    simp [A, B, hne]
  rw [hAB, hBA] at h01
  exact one_ne_zero h01

theorem halmos_mat_n_add_two_complex_noncomm (n : ℕ) :
    ∃ A B : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ, A * B ≠ B * A := by
  let A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ :=
    Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0
  let B : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ :=
    Matrix.of fun i j => if i = 1 ∧ j = 1 then 1 else 0
  refine ⟨A, B, ?_⟩
  intro h
  have h01 := congrArg (fun M : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ => M 0 1) h
  have hne : (0 : Fin (n + 2)) ≠ (1 : Fin (n + 2)) := by
    intro heq
    have hv := congrArg Fin.val heq
    simp at hv
  have hAB : (A * B) 0 1 = 1 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (1 : Fin (n + 2))]
    · simp [A, B]
    · intro k _ hk
      simp [A, B, hk]
    · intro hmem
      exact absurd (Finset.mem_univ (1 : Fin (n + 2))) hmem
  have hBA : (B * A) 0 1 = 0 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    simp [A, B, hne]
  rw [hAB, hBA] at h01
  exact one_ne_zero h01

end NoncommutativityWitnesses

end InfoGeometry.PureMath.HalmosBogoliubovBerezinianVolume

end
