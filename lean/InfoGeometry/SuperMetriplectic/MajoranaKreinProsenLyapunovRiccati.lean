/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Quantum.NeutralKreinMajoranaFrame
import InfoGeometry.Physics.MajoranaKreinPfaffianCarrier
import InfoGeometry.Nuclear.SuperGrassmannianKreinCayleyBridge
import InfoGeometry.SuperMetriplectic.CoadjointPluckerMetriplectic
import InfoGeometry.Thermo.AssociatorGramDissipation
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Doubled-Real 4N × 4N Majorana-Krein Prosen Lyapunov-Riccati & Morrison-Kaufman Bridge

Reuses `NeutralKreinMajoranaFrame.Matrix2 (2 * N)`, `grading`, `exchange`, `kreinMetric`, and
`majoranaForm`, `MajoranaKreinPfaffianCarrier.offDiagonalPairing`,
`SuperGrassmannianKreinCayleyBridge.cayley`, `CoadjointPluckerMetriplectic`, and
`AssociatorGramDissipation.gramForm` to formalize:
1. Pure (`M² = -I`) vs. admissible mixed (`I + M² ⪰ 0`) `4N × 4N` Majorana covariances and
   explicit `4N × 4N` TFD purification of `2N × 2N` mixed covariances.
2. Prosen third-quantization Lyapunov generator `X M + M Xᵀ + Y`, skew preservation, and
   `η`-Krein symplectic / dissipative splitting `X = X_symp + X_diss`.
3. Exact algebraic Krein-Cayley Riccati conjugacy.
4. Morrison-Kaufman metriplectic bridge to `CoadjointPluckerMetriplectic` and `gramForm`.
-/

namespace InfoGeometry.SuperMetriplectic.MajoranaKreinProsenLyapunovRiccati

open Matrix
open InfoGeometry.Quantum.NeutralKreinMajoranaFrame
open InfoGeometry.Physics.MajoranaKreinPfaffianCarrier
open InfoGeometry.Nuclear.SuperGrassmannianKreinCayleyBridge
open InfoGeometry.SuperMetriplectic.CoadjointPluckerMetriplectic
open InfoGeometry.Thermo.AssociatorGramDissipation
open InfoGeometry.Canonical.NoncommutativeOperatorBridge

section FrameAndTFD

abbrev Mat2N (N : ℕ) := Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ
abbrev Mat4N (N : ℕ) := Matrix2 (2 * N)

/-- Compatibility of the `4N × 4N` para-Kähler / Krein-Majorana frame reused from
`NeutralKreinMajoranaFrame`. -/
theorem frame_para_kahler_compat (N : ℕ) :
    grading (2 * N) * grading (2 * N) = (1 : Mat4N N) ∧
    exchange (2 * N) * exchange (2 * N) = (1 : Mat4N N) ∧
    grading (2 * N) * exchange (2 * N) = -(exchange (2 * N) * grading (2 * N)) ∧
    (majoranaForm (2 * N)).transpose = -(majoranaForm (2 * N)) ∧
    majoranaForm (2 * N) * majoranaForm (2 * N) = -(1 : Mat4N N) ∧
    kreinMetric (2 * N) * majoranaForm (2 * N) = -(grading (2 * N)) := by
  exact ⟨grading_sq (2 * N), exchange_sq (2 * N), grading_exchange_anticommute (2 * N),
    majoranaForm_is_skew (2 * N), majoranaForm_squared (2 * N),
    majoranaForm_from_metric_and_grading (2 * N)⟩

theorem star_eq_transpose_mat4N {N : ℕ} (M : Mat4N N) :
    star M = Mᵀ := by
  exact Matrix.conjTranspose_eq_transpose_of_trivial M

/-- Pure `4N × 4N` Majorana covariance: skew-symmetric and complex structure `M² = -1`. -/
def IsPureMajoranaCov {N : ℕ} (M : Mat4N N) : Prop :=
  Mᵀ = -M ∧ M * M = -(1 : Mat4N N)

/-- Admissible mixed `4N × 4N` Majorana covariance: skew-symmetric with `1 + M² ⪰ 0`. -/
def IsAdmissibleMixedCov {N : ℕ} (M : Mat4N N) : Prop :=
  Mᵀ = -M ∧ ∀ v : Carrier (2 * N) → ℝ, 0 ≤ dotProduct v (((1 : Mat4N N) + M * M).mulVec v)

theorem isPureMajoranaCov_admissible {N : ℕ} {M : Mat4N N} (hM : IsPureMajoranaCov M) :
    IsAdmissibleMixedCov M := by
  refine ⟨hM.1, fun v => ?_⟩
  rw [hM.2, add_neg_cancel, Matrix.zero_mulVec, dotProduct_zero]

/-- Explicit `4N × 4N` Thermo-Field Dynamics purification of a `2N × 2N` covariance `M_S`
with square-root bath coupling `B` (`1 + M_S² = B Bᵀ`). -/
def tfdPurification {N : ℕ} (M_S B : Mat2N N) : Mat4N N :=
  Matrix.fromBlocks M_S B (-B) (-M_S)

theorem subCov_admissible_of_factor {N : ℕ} (M_S B : Mat2N N)
    (hFactor : (1 : Mat2N N) + M_S * M_S = B * Bᵀ) (v : Fin (2 * N) → ℝ) :
    0 ≤ dotProduct v (((1 : Mat2N N) + M_S * M_S).mulVec v) := by
  rw [hFactor, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg ((v ᵥ* B) i)

theorem tfd_purification_pure {N : ℕ} (M_S B : Mat2N N)
    (hM_skew : M_Sᵀ = -M_S)
    (hB_symm : Bᵀ = B)
    (hComm : M_S * B = B * M_S)
    (hFactor : (1 : Mat2N N) + M_S * M_S = B * Bᵀ) :
    IsPureMajoranaCov (tfdPurification M_S B) := by
  constructor
  · dsimp [tfdPurification]
    simp only [Matrix.fromBlocks_transpose, Matrix.transpose_neg, hM_skew, hB_symm,
      Matrix.fromBlocks_neg, neg_neg]
  · dsimp [tfdPurification]
    rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one, Matrix.fromBlocks_neg]
    have hdiag : M_S * M_S + B * (-B) = -(1 : Mat2N N) := by
      have hBB : B * B = (1 : Mat2N N) + M_S * M_S := by
        calc B * B = B * Bᵀ := by rw [hB_symm]
          _ = 1 + M_S * M_S := hFactor.symm
      calc M_S * M_S + B * (-B) = M_S * M_S - B * B := by noncomm_ring
        _ = M_S * M_S - (1 + M_S * M_S) := by rw [hBB]
        _ = -1 := by noncomm_ring
    have hdiagR : (-B) * B + (-M_S) * (-M_S) = -(1 : Mat2N N) := by
      calc (-B) * B + (-M_S) * (-M_S) = M_S * M_S + B * (-B) := by noncomm_ring
        _ = -1 := hdiag
    have hTR : M_S * B + B * (-M_S) = 0 := by
      calc M_S * B + B * (-M_S) = M_S * B - B * M_S := by noncomm_ring
        _ = 0 := sub_eq_zero.mpr hComm
    have hBL : (-B) * M_S + (-M_S) * (-B) = 0 := by
      calc (-B) * M_S + (-M_S) * (-B) = M_S * B - B * M_S := by noncomm_ring
        _ = 0 := sub_eq_zero.mpr hComm
    simp only [hdiag, hdiagR, hTR, hBL, neg_zero]

theorem tfdPurification_zero_one (N : ℕ) :
    tfdPurification (0 : Mat2N N) 1 = majoranaForm (2 * N) := by
  dsimp [tfdPurification, majoranaForm]
  rw [neg_zero]

theorem tfdPurification_zero_eq_offDiagonalPairing {N : ℕ} (B : Mat2N N) (hB : Bᵀ = B) :
    tfdPurification (0 : Mat2N N) B = offDiagonalPairing B := by
  dsimp [tfdPurification, offDiagonalPairing]
  rw [neg_zero, hB]

end FrameAndTFD

section ProsenLyapunovSplitting

/-- Prosen third-quantization Lyapunov generator `X M + M Xᵀ + Y`. -/
def prosenLyapunovRHS {N : ℕ} (X Y M : Mat4N N) : Mat4N N :=
  X * M + M * Xᵀ + Y

theorem prosenLyapunovRHS_skew {N : ℕ} {X Y M : Mat4N N}
    (hM : Mᵀ = -M) (hY : Yᵀ = -Y) :
    (prosenLyapunovRHS X Y M)ᵀ = -(prosenLyapunovRHS X Y M) := by
  dsimp [prosenLyapunovRHS]
  rw [Matrix.transpose_add, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hM, hY]
  noncomm_ring

/-- Krein-skew-adjoint (symplectic) part of `X` with respect to `η = kreinMetric (2 * N)`. -/
noncomputable def X_symp {N : ℕ} (X : Mat4N N) : Mat4N N :=
  (1 / 2 : ℝ) • (X - kreinMetric (2 * N) * Xᵀ * kreinMetric (2 * N))

/-- Krein-self-adjoint (dissipative) part of `X` with respect to `η = kreinMetric (2 * N)`. -/
noncomputable def X_diss {N : ℕ} (X : Mat4N N) : Mat4N N :=
  (1 / 2 : ℝ) • (X + kreinMetric (2 * N) * Xᵀ * kreinMetric (2 * N))

theorem X_symp_add_X_diss {N : ℕ} (X : Mat4N N) :
    X_symp X + X_diss X = X := by
  dsimp [X_symp, X_diss]
  rw [← smul_add]
  have hsum : (X - kreinMetric (2 * N) * Xᵀ * kreinMetric (2 * N)) +
      (X + kreinMetric (2 * N) * Xᵀ * kreinMetric (2 * N)) = (2 : ℝ) • X := by
    rw [two_smul]
    abel
  rw [hsum, smul_smul]
  norm_num

theorem X_symp_kreinSkew {N : ℕ} (X : Mat4N N) :
    kreinMetric (2 * N) * X_symp X + (X_symp X)ᵀ * kreinMetric (2 * N) = 0 := by
  have hηT : (kreinMetric (2 * N))ᵀ = kreinMetric (2 * N) := kreinMetric_transpose (2 * N)
  have hη2 : kreinMetric (2 * N) * kreinMetric (2 * N) = (1 : Mat4N N) := by
    rw [kreinMetric_is_neutral, exchange_sq]
  dsimp [X_symp]
  rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hηT, Matrix.mul_smul, Matrix.smul_mul, ← smul_add]
  have hinner : kreinMetric (2 * N) * (X - kreinMetric (2 * N) * Xᵀ * kreinMetric (2 * N)) +
      (Xᵀ - kreinMetric (2 * N) * (X * kreinMetric (2 * N))) * kreinMetric (2 * N) = 0 := by
    calc kreinMetric (2 * N) * (X - kreinMetric (2 * N) * Xᵀ * kreinMetric (2 * N)) +
          (Xᵀ - kreinMetric (2 * N) * (X * kreinMetric (2 * N))) * kreinMetric (2 * N)
        = kreinMetric (2 * N) * X -
            (kreinMetric (2 * N) * kreinMetric (2 * N)) * Xᵀ * kreinMetric (2 * N) +
            Xᵀ * kreinMetric (2 * N) -
            kreinMetric (2 * N) * X * (kreinMetric (2 * N) * kreinMetric (2 * N)) := by
            noncomm_ring
      _ = kreinMetric (2 * N) * X - Xᵀ * kreinMetric (2 * N) +
            Xᵀ * kreinMetric (2 * N) - kreinMetric (2 * N) * X := by
            rw [hη2, one_mul, mul_one]
      _ = 0 := by abel
  rw [hinner, smul_zero]

theorem X_diss_kreinSelfAdjoint {N : ℕ} (X : Mat4N N) :
    kreinMetric (2 * N) * X_diss X = (X_diss X)ᵀ * kreinMetric (2 * N) := by
  have hηT : (kreinMetric (2 * N))ᵀ = kreinMetric (2 * N) := kreinMetric_transpose (2 * N)
  have hη2 : kreinMetric (2 * N) * kreinMetric (2 * N) = (1 : Mat4N N) := by
    rw [kreinMetric_is_neutral, exchange_sq]
  dsimp [X_diss]
  rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hηT, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  calc kreinMetric (2 * N) * (X + kreinMetric (2 * N) * Xᵀ * kreinMetric (2 * N))
      = kreinMetric (2 * N) * X +
          (kreinMetric (2 * N) * kreinMetric (2 * N)) * Xᵀ * kreinMetric (2 * N) := by
          noncomm_ring
    _ = kreinMetric (2 * N) * X + Xᵀ * kreinMetric (2 * N) := by rw [hη2, one_mul]
    _ = Xᵀ * kreinMetric (2 * N) +
          kreinMetric (2 * N) * X * (kreinMetric (2 * N) * kreinMetric (2 * N)) := by
          rw [hη2, mul_one, add_comm]
    _ = (Xᵀ + kreinMetric (2 * N) * (X * kreinMetric (2 * N))) * kreinMetric (2 * N) := by
          noncomm_ring

theorem prosenLyapunovRHS_split {N : ℕ} (X Y M : Mat4N N) :
    prosenLyapunovRHS X Y M =
      prosenLyapunovRHS (X_symp X) 0 M + prosenLyapunovRHS (X_diss X) Y M := by
  have hsplit : X = X_symp X + X_diss X := (X_symp_add_X_diss X).symm
  conv_lhs => rw [hsplit]
  dsimp [prosenLyapunovRHS]
  rw [Matrix.transpose_add]
  noncomm_ring

theorem prosenLyapunovRHS_pure_defect_rate {N : ℕ} {X Y M : Mat4N N}
    (hPure : M * M = -(1 : Mat4N N)) :
    prosenLyapunovRHS X Y M * M + M * prosenLyapunovRHS X Y M =
      -(X + Xᵀ) + M * (X + Xᵀ) * M + (Y * M + M * Y) := by
  dsimp [prosenLyapunovRHS]
  calc (X * M + M * Xᵀ + Y) * M + M * (X * M + M * Xᵀ + Y)
      = X * (M * M) + M * (Xᵀ + X) * M + (M * M) * Xᵀ + (Y * M + M * Y) := by noncomm_ring
    _ = X * (-1) + M * (X + Xᵀ) * M + (-1) * Xᵀ + (Y * M + M * Y) := by
          rw [hPure, add_comm Xᵀ X]
    _ = -(X + Xᵀ) + M * (X + Xᵀ) * M + (Y * M + M * Y) := by noncomm_ring

theorem prosenLyapunovRHS_pure_preserved_of_skew {N : ℕ} {X M : Mat4N N}
    (hPure : M * M = -(1 : Mat4N N)) (hX : Xᵀ = -X) :
    prosenLyapunovRHS X 0 M * M + M * prosenLyapunovRHS X 0 M = 0 := by
  rw [prosenLyapunovRHS_pure_defect_rate hPure]
  simp only [hX, add_neg_cancel, mul_zero, zero_mul, neg_zero, add_zero]

theorem krein_cayley_preserves_krein_metric_mat4N {N : ℕ} (Ω inv1pΩ : Mat4N N)
    (hSkew : kreinMetric (2 * N) * Ω + Ωᵀ * kreinMetric (2 * N) = 0)
    (hR : (1 + Ω) * inv1pΩ = 1) :
    (cayley Ω inv1pΩ)ᵀ * kreinMetric (2 * N) * cayley Ω inv1pΩ = kreinMetric (2 * N) := by
  have hSkew' : kreinMetric (2 * N) * Ω + star Ω * kreinMetric (2 * N) = 0 := by
    rw [star_eq_transpose_mat4N]
    exact hSkew
  have h := krein_cayley_preserves_metric hSkew' hR
  rwa [star_eq_transpose_mat4N] at h

end ProsenLyapunovSplitting

section KreinCayleyRiccatiConjugacy

/-- Unconstrained quadratic Riccati RHS in homogeneous Thouless coordinates `Z` around `J₀`. -/
def prosenRiccatiRHS {N : ℕ} (X Y J₀ Z : Mat4N N) : Mat4N N :=
  let Xt := -(J₀ * Xᵀ * J₀)
  let Yt := -(Y * J₀)
  (X + Xt + Yt) + Z * (X - Xt + Yt) + (-X + Xt + Yt) * Z + Z * (-X - Xt + Yt) * Z

/-- Exact algebraic Krein-Cayley Riccati conjugacy: conjugating the linear Lyapunov RHS at
`M = cayley Z inv1pZ * J₀` by `(1 + Z)` and `(-J₀ * (1 + Z))` produces `prosenRiccatiRHS`. -/
theorem krein_cayley_riccati_conjugacy {N : ℕ} (X Y J₀ Z inv1pZ : Mat4N N)
    (hJ : J₀ * J₀ = -(1 : Mat4N N))
    (hL : inv1pZ * (1 + Z) = 1) (hR : (1 + Z) * inv1pZ = 1) :
    (1 + Z) * prosenLyapunovRHS X Y (cayley Z inv1pZ * J₀) * (-J₀ * (1 + Z)) =
      prosenRiccatiRHS X Y J₀ Z := by
  have hcomm : (1 - Z) * inv1pZ = inv1pZ * (1 - Z) := krein_cayley_comm_inv hL hR
  have hLeftCancel : (1 + Z) * cayley Z inv1pZ = 1 - Z := by
    dsimp [cayley]
    rw [hcomm, ← mul_assoc, hR, one_mul]
  have hRightCancel : cayley Z inv1pZ * (1 + Z) = 1 - Z := by
    dsimp [cayley]
    rw [mul_assoc, hL, mul_one]
  have hJinv : J₀ * (-J₀) = 1 := by
    calc J₀ * (-J₀) = -(J₀ * J₀) := by noncomm_ring
      _ = -(-1) := by rw [hJ]
      _ = 1 := neg_neg 1
  have hTerm1 : (1 + Z) * (X * (cayley Z inv1pZ * J₀)) * (-J₀ * (1 + Z)) =
      (1 + Z) * X * (1 - Z) := by
    calc (1 + Z) * (X * (cayley Z inv1pZ * J₀)) * (-J₀ * (1 + Z))
        = (1 + Z) * X * (cayley Z inv1pZ * (J₀ * (-J₀)) * (1 + Z)) := by noncomm_ring
      _ = (1 + Z) * X * (cayley Z inv1pZ * (1 + Z)) := by rw [hJinv, mul_one]
      _ = (1 + Z) * X * (1 - Z) := by rw [hRightCancel]
  have hTerm2 : (1 + Z) * ((cayley Z inv1pZ * J₀) * Xᵀ) * (-J₀ * (1 + Z)) =
      (1 - Z) * (-(J₀ * Xᵀ * J₀)) * (1 + Z) := by
    calc (1 + Z) * ((cayley Z inv1pZ * J₀) * Xᵀ) * (-J₀ * (1 + Z))
        = ((1 + Z) * cayley Z inv1pZ) * (-(J₀ * Xᵀ * J₀)) * (1 + Z) := by noncomm_ring
      _ = (1 - Z) * (-(J₀ * Xᵀ * J₀)) * (1 + Z) := by rw [hLeftCancel]
  have hTerm3 : (1 + Z) * Y * (-J₀ * (1 + Z)) = (1 + Z) * (-(Y * J₀)) * (1 + Z) := by
    noncomm_ring
  dsimp [prosenLyapunovRHS, prosenRiccatiRHS]
  calc (1 + Z) * (X * (cayley Z inv1pZ * J₀) + (cayley Z inv1pZ * J₀) * Xᵀ + Y) *
          (-J₀ * (1 + Z))
      = (1 + Z) * (X * (cayley Z inv1pZ * J₀)) * (-J₀ * (1 + Z)) +
          (1 + Z) * ((cayley Z inv1pZ * J₀) * Xᵀ) * (-J₀ * (1 + Z)) +
          (1 + Z) * Y * (-J₀ * (1 + Z)) := by noncomm_ring
    _ = (1 + Z) * X * (1 - Z) + (1 - Z) * (-(J₀ * Xᵀ * J₀)) * (1 + Z) +
          (1 + Z) * (-(Y * J₀)) * (1 + Z) := by rw [hTerm1, hTerm2, hTerm3]
    _ = (X + -(J₀ * Xᵀ * J₀) + -(Y * J₀)) +
          Z * (X - -(J₀ * Xᵀ * J₀) + -(Y * J₀)) +
          (-X + -(J₀ * Xᵀ * J₀) + -(Y * J₀)) * Z +
          Z * (-X - -(J₀ * Xᵀ * J₀) + -(Y * J₀)) * Z := by noncomm_ring

theorem krein_cayley_lyapunov_zero_iff_riccati_zero {N : ℕ} (X Y J₀ Z inv1pZ : Mat4N N)
    (hJ : J₀ * J₀ = -(1 : Mat4N N))
    (hL : inv1pZ * (1 + Z) = 1) (hR : (1 + Z) * inv1pZ = 1) :
    prosenLyapunovRHS X Y (cayley Z inv1pZ * J₀) = 0 ↔ prosenRiccatiRHS X Y J₀ Z = 0 := by
  constructor
  · intro hLyap
    rw [← krein_cayley_riccati_conjugacy X Y J₀ Z inv1pZ hJ hL hR, hLyap, mul_zero, zero_mul]
  · intro hRic
    rw [← krein_cayley_riccati_conjugacy X Y J₀ Z inv1pZ hJ hL hR] at hRic
    have hconj := congrArg (fun M : Mat4N N => inv1pZ * M * (inv1pZ * J₀)) hRic
    have hRightInv : (-J₀ * (1 + Z)) * (inv1pZ * J₀) = 1 := by
      calc (-J₀ * (1 + Z)) * (inv1pZ * J₀)
          = -J₀ * ((1 + Z) * inv1pZ) * J₀ := by noncomm_ring
        _ = -(J₀ * J₀) := by rw [hR]; noncomm_ring
        _ = 1 := by rw [hJ, neg_neg]
    calc prosenLyapunovRHS X Y (cayley Z inv1pZ * J₀)
        = (inv1pZ * (1 + Z)) * prosenLyapunovRHS X Y (cayley Z inv1pZ * J₀) *
            ((-J₀ * (1 + Z)) * (inv1pZ * J₀)) := by rw [hL, hRightInv, one_mul, mul_one]
      _ = inv1pZ * ((1 + Z) * prosenLyapunovRHS X Y (cayley Z inv1pZ * J₀) *
            (-J₀ * (1 + Z))) * (inv1pZ * J₀) := by noncomm_ring
      _ = inv1pZ * 0 * (inv1pZ * J₀) := hconj
      _ = 0 := by noncomm_ring

theorem krein_cayley_lyapunov_tangent_iff_riccati {N : ℕ}
    (X Y J₀ Z inv1pZ Mdot Zdot : Mat4N N)
    (hJ : J₀ * J₀ = -(1 : Mat4N N))
    (hL : inv1pZ * (1 + Z) = 1) (hR : (1 + Z) * inv1pZ = 1)
    (hTangent : Mdot = -(2 : ℝ) • (inv1pZ * Zdot * inv1pZ * J₀)) :
    Mdot = prosenLyapunovRHS X Y (cayley Z inv1pZ * J₀) ↔
      -(2 : ℝ) • Zdot = prosenRiccatiRHS X Y J₀ Z := by
  have hLHS : (1 + Z) * Mdot * (-J₀ * (1 + Z)) = -(2 : ℝ) • Zdot := by
    have hJinv : J₀ * (-J₀) = 1 := by
      calc J₀ * (-J₀) = -(J₀ * J₀) := by noncomm_ring
        _ = 1 := by rw [hJ, neg_neg]
    rw [hTangent, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    calc (1 + Z) * (inv1pZ * Zdot * inv1pZ * J₀) * (-J₀ * (1 + Z))
        = ((1 + Z) * inv1pZ) * Zdot * (inv1pZ * (J₀ * (-J₀)) * (1 + Z)) := by noncomm_ring
      _ = Zdot * (inv1pZ * (1 + Z)) := by rw [hR, one_mul, hJinv, mul_one]
      _ = Zdot := by rw [hL, mul_one]
  constructor
  · intro hM
    rw [← hLHS, hM, krein_cayley_riccati_conjugacy X Y J₀ Z inv1pZ hJ hL hR]
  · intro hZ
    rw [← hLHS, ← krein_cayley_riccati_conjugacy X Y J₀ Z inv1pZ hJ hL hR] at hZ
    have hRightInv : (-J₀ * (1 + Z)) * (inv1pZ * J₀) = 1 := by
      calc (-J₀ * (1 + Z)) * (inv1pZ * J₀)
          = -J₀ * ((1 + Z) * inv1pZ) * J₀ := by noncomm_ring
        _ = -(J₀ * J₀) := by rw [hR]; noncomm_ring
        _ = 1 := by rw [hJ, neg_neg]
    calc Mdot
        = (inv1pZ * (1 + Z)) * Mdot * ((-J₀ * (1 + Z)) * (inv1pZ * J₀)) := by
            rw [hL, hRightInv, one_mul, mul_one]
      _ = inv1pZ * ((1 + Z) * Mdot * (-J₀ * (1 + Z))) * (inv1pZ * J₀) := by noncomm_ring
      _ = inv1pZ * ((1 + Z) * prosenLyapunovRHS X Y (cayley Z inv1pZ * J₀) *
            (-J₀ * (1 + Z))) * (inv1pZ * J₀) := by rw [hZ]
      _ = (inv1pZ * (1 + Z)) * prosenLyapunovRHS X Y (cayley Z inv1pZ * J₀) *
            ((-J₀ * (1 + Z)) * (inv1pZ * J₀)) := by noncomm_ring
      _ = prosenLyapunovRHS X Y (cayley Z inv1pZ * J₀) := by rw [hL, hRightInv, one_mul, mul_one]

end KreinCayleyRiccatiConjugacy

section MorrisonKaufmanMetriplecticBridge

/-- Covariance-evaluated linear state functional `φ_M(A) = Tr(M * A)` on `Mat4N N`. -/
def covState {N : ℕ} (M : Mat4N N) : Mat4N N →ₗ[ℝ] ℝ where
  toFun A := Matrix.trace (M * A)
  map_add' A B := by
    rw [mul_add, Matrix.trace_add]
  map_smul' r A := by
    rw [Matrix.mul_smul, Matrix.trace_smul, RingHom.id_apply]

theorem liePoisson_covState_eq_trace_comm {N : ℕ} (M dF dH : Mat4N N) :
    liePoisson (covState M) dF dH = Matrix.trace ((dH * M - M * dH) * dF) := by
  dsimp [liePoisson, covState]
  have h1 : M * (dF * dH - dH * dF) = M * dF * dH - M * dH * dF := by noncomm_ring
  rw [h1, Matrix.trace_sub, Matrix.trace_mul_cycle M dF dH, ← Matrix.trace_sub, ← sub_mul]

theorem liePoisson_covState_ham_skew_flow {N : ℕ} (M dF H : Mat4N N) (hH : Hᵀ = -H) :
    liePoisson (covState M) dF H = Matrix.trace (prosenLyapunovRHS H 0 M * dF) := by
  rw [liePoisson_covState_eq_trace_comm]
  dsimp [prosenLyapunovRHS]
  rw [hH, add_zero]
  have hsub : H * M + M * (-H) = H * M - M * H := by noncomm_ring
  rw [hsub]

/-- Frobenius bilinear form `⟪A, B⟫_F = Tr(Aᵀ * B)` on `Mat4N N`. -/
def frobeniusBilinForm (N : ℕ) : LinearMap.BilinForm ℝ (Mat4N N) :=
  LinearMap.mk₂ ℝ (fun A B => Matrix.trace (Aᵀ * B))
    (fun A₁ A₂ B => by
      rw [Matrix.transpose_add, add_mul, Matrix.trace_add])
    (fun r A B => by
      rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul])
    (fun A B₁ B₂ => by
      rw [mul_add, Matrix.trace_add])
    (fun r A B => by
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul])

theorem frobeniusBilinForm_isSymm (N : ℕ) : (frobeniusBilinForm N).IsSymm := by
  refine ⟨fun A B => ?_⟩
  change Matrix.trace (Aᵀ * B) = Matrix.trace (Bᵀ * A)
  rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]

theorem frobeniusBilinForm_nonneg (N : ℕ) (A : Mat4N N) :
    0 ≤ frobeniusBilinForm N A A := by
  change 0 ≤ Matrix.trace (Aᵀ * A)
  dsimp [Matrix.trace, Matrix.diag]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_nonneg fun j _ => ?_
  rw [Matrix.transpose_apply]
  exact mul_self_nonneg (A j i)

/-- Right-adjoint commutator operator `adRight C x = x * C - C * x` on `Mat4N N`. -/
def adRight {N : ℕ} (C : Mat4N N) : Module.End ℝ (Mat4N N) where
  toFun x := x * C - C * x
  map_add' x y := by noncomm_ring
  map_smul' r x := by
    rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, RingHom.id_apply]

/-- Plücker 4-bracket mobility on `Mat4N N` defined by Frobenius inner product of
commutator bivectors `Tr([x, y]ᵀ * [z, w])`. -/
def commPluckerMobility (N : ℕ) : PluckerMobility4 ℝ (Mat4N N) where
  B4 :=
    LinearMap.mk₂ ℝ
      (fun x y =>
        LinearMap.mk₂ ℝ (fun z w => Matrix.trace ((x * y - y * x)ᵀ * (z * w - w * z)))
          (fun z₁ z₂ w => by
            have h : (z₁ + z₂) * w - w * (z₁ + z₂) = (z₁ * w - w * z₁) + (z₂ * w - w * z₂) := by
              noncomm_ring
            rw [h, mul_add, Matrix.trace_add])
          (fun r z w => by
            have h : (r • z) * w - w * (r • z) = r • (z * w - w * z) := by
              rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub]
            rw [h, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul])
          (fun z w₁ w₂ => by
            have h : z * (w₁ + w₂) - (w₁ + w₂) * z = (z * w₁ - w₁ * z) + (z * w₂ - w₂ * z) := by
              noncomm_ring
            rw [h, mul_add, Matrix.trace_add])
          (fun r z w => by
            have h : z * (r • w) - (r • w) * z = r • (z * w - w * z) := by
              rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]
            rw [h, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]))
      (fun x₁ x₂ y => by
        ext z w
        simp only [LinearMap.add_apply, LinearMap.mk₂_apply]
        have h : (x₁ + x₂) * y - y * (x₁ + x₂) = (x₁ * y - y * x₁) + (x₂ * y - y * x₂) := by
          noncomm_ring
        rw [h, Matrix.transpose_add, add_mul, Matrix.trace_add])
      (fun r x y => by
        ext z w
        simp only [LinearMap.smul_apply, LinearMap.mk₂_apply, smul_eq_mul]
        have h : (r • x) * y - y * (r • x) = r • (x * y - y * x) := by
          rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub]
        rw [h, Matrix.transpose_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul])
      (fun x y₁ y₂ => by
        ext z w
        simp only [LinearMap.add_apply, LinearMap.mk₂_apply]
        have h : x * (y₁ + y₂) - (y₁ + y₂) * x = (x * y₁ - y₁ * x) + (x * y₂ - y₂ * x) := by
          noncomm_ring
        rw [h, Matrix.transpose_add, add_mul, Matrix.trace_add])
      (fun r x y => by
        ext z w
        simp only [LinearMap.smul_apply, LinearMap.mk₂_apply, smul_eq_mul]
        have h : x * (r • y) - (r • y) * x = r • (x * y - y * x) := by
          rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]
        rw [h, Matrix.transpose_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul])
  alt_left x z w := by
    dsimp [LinearMap.mk₂_apply]
    rw [sub_self, Matrix.transpose_zero, zero_mul, Matrix.trace_zero]
  symm_pair x y z w := by
    dsimp [LinearMap.mk₂_apply]
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]

theorem commPluckerMobility_isPosSemidef (N : ℕ) :
    (commPluckerMobility N).IsPosSemidef := by
  intro x y
  dsimp [commPluckerMobility, LinearMap.mk₂_apply]
  exact frobeniusBilinForm_nonneg N (x * y - y * x)

theorem commPluckerMobility_eq_gramForm (N : ℕ) (x y C : Mat4N N) :
    (commPluckerMobility N).B4 x C y C =
      gramForm (frobeniusBilinForm N) (fun _ : Unit => adRight C) LinearMap.id 1 x y := by
  rw [gramForm_apply]
  dsimp [commPluckerMobility, LinearMap.mk₂_apply, frobeniusBilinForm, adRight]
  rw [Finset.univ_unique, Finset.sum_singleton, one_mul]

theorem morrison_kaufman_first_and_second_law {N : ℕ} (M dH dS : Mat4N N)
    (hS : dS ∈ stateCentralizer ℝ (Mat4N N) (covState M)) (ν : ℝ) :
    metriplectic2Flow (covState M) (commPluckerMobility N)
        dH dH (dS + ν • (1 : Mat4N N)) dH = 0 ∧
      0 ≤ metriplectic2Flow (covState M) (commPluckerMobility N)
        (dS + ν • (1 : Mat4N N)) dH (dS + ν • (1 : Mat4N N)) dH := by
  refine ⟨isoenergetic_energy_conserved (covState M) (commPluckerMobility N) dH dS ν, ?_⟩
  exact isoenergetic_entropy_nonneg (covState M) (commPluckerMobility N)
    (commPluckerMobility_isPosSemidef N) dH dS hS ν

end MorrisonKaufmanMetriplecticBridge

end InfoGeometry.SuperMetriplectic.MajoranaKreinProsenLyapunovRiccati
