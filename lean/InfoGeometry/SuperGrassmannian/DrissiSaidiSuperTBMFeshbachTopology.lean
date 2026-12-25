/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Nuclear.FeshbachSchurTripotentBridge
import InfoGeometry.Nuclear.FeshbachSchurBruhatHorizon
import InfoGeometry.SuperGrassmannian.OrthosymplecticSupermatrixBerezinian
import InfoGeometry.OperatorAlgebra.KatoBruhatHorizonExactness
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Drissi–Saidi (2023) Trilinear Supercharge, Feshbach Doorway, & Super-TBM Topology

Formalizes Structures 3 and 4 from L.B. Drissi & E.H. Saidi, *"From orthosymplectic structure
to super topological matter"* (Nucl. Phys. B 989, 2023, 116128), connected directly to
`FeshbachSchurTripotentBridge`, `FeshbachSchurBruhatHorizon`,
`OrthosymplecticSupermatrixBerezinian`, `KatoBruhatHorizonExactness`, and Mathlib's
`Nat.Partition` / `Matrix.unitaryGroup`:

1. **Structure 3 — Trilinear Supercharge `Q_k = λ_k q_k ξ_k` & Feshbach Doorway
   (Eqs. 5.55–5.64):**
   - `SuperTBMOscillatorAlgebra N A`: genuine noncommutative CCR+CAR momentum-space oscillator
     algebra with `[ξ_{k,a}, ξ_{-k,b}] = Z_{ab}`, `{λ_{k,c}, λ_{-k,d}} = δ_{cd}`, and
     `[ξ, λ] = 0`.
   - `mixed_biquadratic_cancellation`: exact cancellation of the mixed quartic operator terms
     in `{Q_k, Q_{-k}}`, leaving decoupled fermionic `hF q = q * Z * qᴴ` (`Z = σ_z ⊗ I_N`)
     and bosonic `hB q = qᴴ * q` quadratic blocks.
   - Determinant factorization `hB_det`, `hF_det`, `hTot_det`, and zero-mode horizon theorem
     `superTBM_zero_modes_of_det_q_eq_zero`.
   - Direct Feshbach / Schur-complement doorway realization via `feshbachEffectiveH`,
     `feshbach_fromBlocks_factorization`, `feshbach_det_eq_schur_mul_P`,
     `feshbach_bruhat_det_factorization`, and `feshbach_weinstein_aronszajn_duality`.

2. **Structure 4 — Polar Decomposition, TPC Symmetries, 2D Super-TBM, Kato–Bruhat /
   Berezinian Horizons, & `2 P_{(N)}` Classification (Eqs. 6.1–6.5, 6.18, 6.43–6.49, 7.15):**
   - Polar decomposition `q = V * R` (`Vᴴ V = 1`, `Rᴴ = R`, `R² = D`): `polar_bosonic_trivial`
     (`hB q = D`, phase `V` cancels) vs `polar_fermionic_nontrivial` (`hF q = V (R Z R) Vᴴ`).
   - TPC symmetry protection (`T, P, C`) on `q(k)` lifting to `hF(k)`.
   - 2D PH-symmetric tight-binding supermodel `q2DTBM` with `dx = t_x sin k_x`,
     `dy = t_y sin k_y`, `dz = M - (cos k_x + cos k_y)`, proving `det q = -ε`,
     `hB = ε I₂`, `hF = dx σ_x + dy σ_y + dz σ_z`, and exact TRIM gap-closing condition
     `det q(k_*) = 0 ↔ M = cos k_x^* + cos k_y^* ∈ {2, 0, -2}` at `k_* ∈ {0, π}²`.
   - Berezinian pole/zero tracking via `OrthosymplecticSupermatrixBerezinian.berezinianRatio`
     and Kato–Bruhat band-inversion horizon (`katoUpsilon = 0`) via `KatoBruhatHorizonExactness`.
   - `2 P_{(N)}` partition classification via `Nat.Partition 2 × Nat.Partition N` and block
     unitary subgroup embedding `∏ U(n_i) ⊂ U(2) × U(N)`.
-/

namespace InfoGeometry.SuperGrassmannian.DrissiSaidiSuperTBMFeshbachTopology

open scoped BigOperators ComplexOrder Matrix Kronecker
open Matrix
open InfoGeometry.SuperGrassmannian
open InfoGeometry.SuperGrassmannian.OrthosymplecticSupermatrixBerezinian
open InfoGeometry.Nuclear.FeshbachSchurTripotentBridge
open InfoGeometry.Nuclear.FeshbachSchurBruhatHorizon
open InfoGeometry.OperatorAlgebra.KatoBruhatHorizonExactness

/-! ## Section 1: Decoupled Super-TBM Matrix Blocks & Trilinear Supercharge Cancellation -/

section TrilinearSuperchargeAndFeshbach

/-- `Z = σ_z ⊗ I_N = diag(I_N, -I_N)` on `Fin N ⊕ Fin N`. -/
def ZMat (N : ℕ) : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ :=
  Matrix.fromBlocks 1 0 0 (-1)

/-- Real `Z = σ_z ⊗ I_N = diag(I_N, -I_N)` on `Fin N ⊕ Fin N` for real Berezinian lifting. -/
def ZMatReal (N : ℕ) : NambuMat N :=
  Matrix.fromBlocks 1 0 0 (-1)

theorem ZMat_sq (N : ℕ) : ZMat N * ZMat N = 1 := by
  unfold ZMat
  rw [Matrix.fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, Matrix.neg_mul, Matrix.mul_neg,
    neg_zero, neg_neg, add_zero, zero_add, Matrix.fromBlocks_one]

theorem ZMat_herm (N : ℕ) : (ZMat N)ᴴ = ZMat N := by
  unfold ZMat
  rw [Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero, Matrix.conjTranspose_one,
    Matrix.conjTranspose_neg, Matrix.conjTranspose_one]

theorem ZMat_det (N : ℕ) : (ZMat N).det = (-1 : ℂ) ^ N := by
  unfold ZMat
  rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_neg, Matrix.det_one,
    Fintype.card_fin, one_mul, mul_one]

theorem ZMatReal_sq (N : ℕ) : ZMatReal N * ZMatReal N = 1 := by
  unfold ZMatReal
  rw [Matrix.fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, Matrix.neg_mul, Matrix.mul_neg,
    neg_zero, neg_neg, add_zero, zero_add, Matrix.fromBlocks_one]

theorem ZMatReal_det (N : ℕ) : (ZMatReal N).det = (-1 : ℝ) ^ N := by
  unfold ZMatReal
  rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_neg, Matrix.det_one,
    Fintype.card_fin, one_mul, mul_one]

/-- Fermionic quadratic block Hamiltonian `h_f(k) = q_k * Z * q_kᴴ` (Eq. 5.58). -/
def hF {N : ℕ} (q : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) :
    Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ :=
  q * ZMat N * qᴴ

/-- Bosonic quadratic block Hamiltonian `h_b(k) = q_kᴴ * q_k` (Eq. 5.58). -/
def hB {N : ℕ} (q : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) :
    Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ :=
  qᴴ * q

/-- Combined `(2N | 2N)` block-diagonal Hamiltonian `h_tot = diag(h_b, h_f)` (Eq. 5.63). -/
def hTot {N : ℕ} (q : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) :
    OSpMat N N ℂ :=
  Matrix.fromBlocks (hB q) 0 0 (hF q)

theorem hF_herm {N : ℕ} (q : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) :
    (hF q)ᴴ = hF q := by
  unfold hF
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, ZMat_herm,
    Matrix.mul_assoc]

theorem hB_herm {N : ℕ} (q : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) :
    (hB q)ᴴ = hB q := by
  unfold hB
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

/-- Exact bosonic determinant `det(h_b) = star(det q) * det q` (Eq. 5.64). -/
theorem hB_det {N : ℕ} (q : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) :
    (hB q).det = star q.det * q.det := by
  unfold hB
  rw [Matrix.det_mul, Matrix.det_conjTranspose]

/-- Exact fermionic determinant `det(h_f) = (-1)^N * (det q * star(det q))` (Eq. 5.64). -/
theorem hF_det {N : ℕ} (q : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) :
    (hF q).det = (-1 : ℂ) ^ N * (q.det * star q.det) := by
  unfold hF
  rw [Matrix.det_mul, Matrix.det_mul, ZMat_det, Matrix.det_conjTranspose]
  ring

/-- Exact total block determinant `det(h_tot) = (-1)^N * (det q * star(det q))^2` (Eq. 5.64). -/
theorem hTot_det {N : ℕ} (q : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) :
    (hTot q).det = (-1 : ℂ) ^ N * (q.det * star q.det) ^ 2 := by
  unfold hTot
  rw [Matrix.det_fromBlocks_zero₂₁, hB_det, hF_det]
  ring

/-- **Momentum-Space Oscillator Algebra for Trilinear Supercharges (Eqs. 5.6–5.13, 5.55)**:
Bosonic CCR `[ξ_k^a, ξ_{-k}^b] = Z_{ab} • 1`, fermionic CAR `{λ_{k,c}, λ_{-k,d}} = δ_{cd} • 1`,
and `[ξ, λ] = 0` in an associative `ℂ`-algebra `A`. -/
structure SuperTBMOscillatorAlgebra (N : ℕ) (A : Type*)
    [Ring A] [Algebra ℂ A] where
  xiP : (Fin N ⊕ Fin N) → A
  xiM : (Fin N ⊕ Fin N) → A
  lamP : (Fin N ⊕ Fin N) → A
  lamM : (Fin N ⊕ Fin N) → A
  ccr : ∀ a b, xiP a * xiM b - xiM b * xiP a = (ZMat N a b) • (1 : A)
  car : ∀ c d, lamP c * lamM d + lamM d * lamP c =
    ((1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) c d) • (1 : A)
  bose_fermi_comm_PM : ∀ a d, xiP a * lamM d = lamM d * xiP a
  bose_fermi_comm_MP : ∀ b c, xiM b * lamP c = lamP c * xiM b
  bose_fermi_comm_MM : ∀ b d, xiM b * lamM d = lamM d * xiM b
  bose_fermi_comm_PP : ∀ a c, xiP a * lamP c = lamP c * xiP a

namespace SuperTBMOscillatorAlgebra

variable {N : ℕ} {A : Type*} [Ring A] [Algebra ℂ A] (O : SuperTBMOscillatorAlgebra N A)

/-- Trilinear momentum-space supercharge `Q_k = ∑_{c,a} q_{ca} λ_{k,c} ξ_{k,a}` (Eq. 5.46). -/
def trilinearQ (q : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) : A :=
  ∑ c, ∑ a, (q c a) • (O.lamP c * O.xiP a)

/-- Conjugate momentum-space supercharge `Q_{-k} = ∑_{d,b} q*_{db} ξ_{-k,b} λ_{-k,d}`. -/
def trilinearQConj (q : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) : A :=
  ∑ d, ∑ b, (star (q d b)) • (O.xiM b * O.lamM d)

/-- **Eq. 5.56 Mixed Biquadratic Cancellation Theorem**:
In `{Q_k, Q_{-k}} = Q_k Q_{-k} + Q_{-k} Q_k`, the mixed 4-operator fermion-boson terms
`λ_c λ'_d ξ_a ξ'_b + λ'_d λ_c ξ'_b ξ_a` cancel identically, leaving only the decoupled
fermionic bilinear `h_f(q) = q Z qᴴ` and bosonic bilinear `h_b(q) = qᴴ q` (with exact
scalar trace cancellation). -/
theorem mixed_biquadratic_cancellation
    (q : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) :
    O.trilinearQ q * O.trilinearQConj q + O.trilinearQConj q * O.trilinearQ q =
      ∑ c, ∑ d, (hF q c d) • (O.lamP c * O.lamM d) +
        ∑ b, ∑ a, (hB q b a) • (O.xiM b * O.xiP a) := by
  have hterm : ∀ c a d b,
      (O.lamP c * O.xiP a) * (O.xiM b * O.lamM d) +
        (O.xiM b * O.lamM d) * (O.lamP c * O.xiP a) =
      (ZMat N a b) • (O.lamP c * O.lamM d) +
        ((1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) c d) • (O.xiM b * O.xiP a) := by
    intro c a d b
    have hcar : O.lamP c * O.lamM d =
        ((1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) c d) • (1 : A) -
          O.lamM d * O.lamP c :=
      eq_sub_of_add_eq (O.car c d)
    have hccr : O.xiP a * O.xiM b = (ZMat N a b) • (1 : A) + O.xiM b * O.xiP a :=
      sub_eq_iff_eq_add.mp (O.ccr a b)
    have h1 : (O.lamP c * O.xiP a) * (O.xiM b * O.lamM d) =
        (O.lamP c * O.lamM d) * (O.xiP a * O.xiM b) := by
      calc
        (O.lamP c * O.xiP a) * (O.xiM b * O.lamM d)
            = O.lamP c * (O.xiP a * (O.xiM b * O.lamM d)) := by noncomm_ring
        _ = O.lamP c * (O.xiP a * (O.lamM d * O.xiM b)) := by rw [O.bose_fermi_comm_MM b d]
        _ = O.lamP c * ((O.xiP a * O.lamM d) * O.xiM b) := by noncomm_ring
        _ = O.lamP c * ((O.lamM d * O.xiP a) * O.xiM b) := by rw [O.bose_fermi_comm_PM a d]
        _ = (O.lamP c * O.lamM d) * (O.xiP a * O.xiM b) := by noncomm_ring
    have h2 : (O.xiM b * O.lamM d) * (O.lamP c * O.xiP a) =
        (O.lamM d * O.lamP c) * (O.xiM b * O.xiP a) := by
      calc
        (O.xiM b * O.lamM d) * (O.lamP c * O.xiP a)
            = (O.lamM d * O.xiM b) * (O.lamP c * O.xiP a) := by rw [O.bose_fermi_comm_MM b d]
        _ = O.lamM d * (O.xiM b * O.lamP c) * O.xiP a := by noncomm_ring
        _ = O.lamM d * (O.lamP c * O.xiM b) * O.xiP a := by rw [O.bose_fermi_comm_MP b c]
        _ = (O.lamM d * O.lamP c) * (O.xiM b * O.xiP a) := by noncomm_ring
    rw [h1, h2]
    calc
      (O.lamP c * O.lamM d) * (O.xiP a * O.xiM b) +
          (O.lamM d * O.lamP c) * (O.xiM b * O.xiP a)
          = (O.lamP c * O.lamM d) * ((ZMat N a b) • (1 : A) + O.xiM b * O.xiP a) +
              (O.lamM d * O.lamP c) * (O.xiM b * O.xiP a) := by rw [hccr]
      _ = (O.lamP c * O.lamM d) * ((ZMat N a b) • (1 : A)) +
            ((O.lamP c * O.lamM d + O.lamM d * O.lamP c) * (O.xiM b * O.xiP a)) := by
              noncomm_ring
      _ = (ZMat N a b) • (O.lamP c * O.lamM d) +
            (((1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) c d) • (1 : A)) *
              (O.xiM b * O.xiP a) := by
            rw [O.car c d, Algebra.mul_smul_comm, mul_one]
      _ = (ZMat N a b) • (O.lamP c * O.lamM d) +
            ((1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) c d) • (O.xiM b * O.xiP a) := by
            rw [Algebra.smul_mul_assoc, one_mul]
  have hQ_mul :
      O.trilinearQ q * O.trilinearQConj q =
        ∑ c, ∑ a, ∑ d, ∑ b, (q c a * star (q d b)) •
          ((O.lamP c * O.xiP a) * (O.xiM b * O.lamM d)) := by
    unfold trilinearQ trilinearQConj
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
  have hQ_mul_conj :
      O.trilinearQConj q * O.trilinearQ q =
        ∑ c, ∑ a, ∑ d, ∑ b, (q c a * star (q d b)) •
          ((O.xiM b * O.lamM d) * (O.lamP c * O.xiP a)) := by
    have hswap :
        (∑ d, ∑ b, ∑ c, ∑ a, (q c a * star (q d b)) •
            ((O.xiM b * O.lamM d) * (O.lamP c * O.xiP a))) =
          ∑ c, ∑ a, ∑ d, ∑ b, (q c a * star (q d b)) •
            ((O.xiM b * O.lamM d) * (O.lamP c * O.xiP a)) := by
      have h1 :
          (∑ d, ∑ b, ∑ c, ∑ a, (q c a * star (q d b)) •
              ((O.xiM b * O.lamM d) * (O.lamP c * O.xiP a))) =
            ∑ d, ∑ c, ∑ a, ∑ b, (q c a * star (q d b)) •
              ((O.xiM b * O.lamM d) * (O.lamP c * O.xiP a)) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_comm]
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_comm]
    rw [← hswap]
    unfold trilinearQ trilinearQConj
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, mul_comm (star (q d b)) (q c a)]
  have hexpand :
      O.trilinearQ q * O.trilinearQConj q + O.trilinearQConj q * O.trilinearQ q =
        ∑ c, ∑ a, ∑ d, ∑ b, (q c a * star (q d b)) •
          ((O.lamP c * O.xiP a) * (O.xiM b * O.lamM d) +
            (O.xiM b * O.lamM d) * (O.lamP c * O.xiP a)) := by
    rw [hQ_mul, hQ_mul_conj, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [smul_add]
  rw [hexpand]
  have hsplit :
      (∑ c, ∑ a, ∑ d, ∑ b, (q c a * star (q d b)) •
        ((O.lamP c * O.xiP a) * (O.xiM b * O.lamM d) +
          (O.xiM b * O.lamM d) * (O.lamP c * O.xiP a))) =
      (∑ c, ∑ a, ∑ d, ∑ b, (q c a * ZMat N a b * star (q d b)) • (O.lamP c * O.lamM d)) +
      (∑ c, ∑ a, ∑ d, ∑ b,
        (q c a * star (q d b) * (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) c d) •
          (O.xiM b * O.xiP a)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hterm c a d b, smul_add, smul_smul, smul_smul]
    rw [mul_right_comm (q c a) (star (q d b)) (ZMat N a b)]
  rw [hsplit]
  congr 1
  · calc
      ∑ c, ∑ a, ∑ d, ∑ b, (q c a * ZMat N a b * star (q d b)) • (O.lamP c * O.lamM d)
          = ∑ c, ∑ d, (∑ a, ∑ b, q c a * ZMat N a b * star (q d b)) •
              (O.lamP c * O.lamM d) := by
              refine Finset.sum_congr rfl fun c _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun d _ => ?_
              simp only [Finset.sum_smul]
      _ = ∑ c, ∑ d, (hF q c d) • (O.lamP c * O.lamM d) := by
            refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
            congr 1
            unfold hF
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
            rw [Finset.sum_comm]
  · calc
      ∑ c, ∑ a, ∑ d, ∑ b,
          (q c a * star (q d b) * (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) c d) •
            (O.xiM b * O.xiP a)
          = ∑ c, ∑ a, ∑ b, (q c a * star (q c b)) • (O.xiM b * O.xiP a) := by
              refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.sum_eq_single c]
              · simp [Matrix.one_apply_eq]
              · intro d _ hdc
                simp [Matrix.one_apply_ne (Ne.symm hdc)]
              · intro hc
                exact absurd (Finset.mem_univ c) hc
      _ = ∑ b, ∑ a, (∑ c, q c a * star (q c b)) • (O.xiM b * O.xiP a) := by
              rw [Finset.sum_comm]
              conv_lhs =>
                arg 2; ext a
                rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
              simp only [Finset.sum_smul]
      _ = ∑ b, ∑ a, (hB q b a) • (O.xiM b * O.xiP a) := by
            refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
            congr 1
            unfold hB
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [mul_comm]

end SuperTBMOscillatorAlgebra

/-- Genuine infinite-dimensional Fock-space inhabitant of `SuperTBMOscillatorAlgebra 1`
on `Module.End ℂ (ℕ × ℕ × Bool × Bool → ℂ)`: two bosonic CCR modes (`Z = +1, -1`) on
`ℕ × ℕ` and two Jordan–Wigner fermionic CAR modes on `Bool × Bool`. -/
noncomputable def fockSuperTBMOscillator1 :
    SuperTBMOscillatorAlgebra 1 (Module.End ℂ (ℕ × ℕ × Bool × Bool → ℂ)) where
  xiP := fun a => match a with
    | Sum.inl 0 =>
      { toFun := fun f ⟨n, m, b₁, b₂⟩ => ((n + 1 : ℕ) : ℂ) * f (n + 1, m, b₁, b₂)
        map_add' := fun f g => by ext ⟨n, m, b₁, b₂⟩; simp [mul_add]
        map_smul' := fun c f => by ext ⟨n, m, b₁, b₂⟩; simp; ring }
    | Sum.inr 0 =>
      { toFun := fun f ⟨n, m, b₁, b₂⟩ => match m with | 0 => 0 | m' + 1 => f (n, m', b₁, b₂)
        map_add' := fun f g => by
          ext ⟨n, m, b₁, b₂⟩; cases m <;> simp
        map_smul' := fun c f => by
          ext ⟨n, m, b₁, b₂⟩; cases m <;> simp }
  xiM := fun a => match a with
    | Sum.inl 0 =>
      { toFun := fun f ⟨n, m, b₁, b₂⟩ => match n with | 0 => 0 | n' + 1 => f (n', m, b₁, b₂)
        map_add' := fun f g => by
          ext ⟨n, m, b₁, b₂⟩; cases n <;> simp
        map_smul' := fun c f => by
          ext ⟨n, m, b₁, b₂⟩; cases n <;> simp }
    | Sum.inr 0 =>
      { toFun := fun f ⟨n, m, b₁, b₂⟩ => ((m + 1 : ℕ) : ℂ) * f (n, m + 1, b₁, b₂)
        map_add' := fun f g => by ext ⟨n, m, b₁, b₂⟩; simp [mul_add]
        map_smul' := fun c f => by ext ⟨n, m, b₁, b₂⟩; simp; ring }
  lamP := fun c => match c with
    | Sum.inl 0 =>
      { toFun := fun f ⟨n, m, b₁, b₂⟩ => if b₁ then f (n, m, false, b₂) else 0
        map_add' := fun f g => by ext ⟨n, m, b₁, b₂⟩; cases b₁ <;> simp
        map_smul' := fun r f => by ext ⟨n, m, b₁, b₂⟩; cases b₁ <;> simp }
    | Sum.inr 0 =>
      { toFun := fun f ⟨n, m, b₁, b₂⟩ =>
          (if b₁ then (-1 : ℂ) else 1) * (if b₂ then f (n, m, b₁, false) else 0)
        map_add' := fun f g => by
          ext ⟨n, m, b₁, b₂⟩; cases b₁ <;> cases b₂ <;> simp [mul_add]
        map_smul' := fun r f => by
          ext ⟨n, m, b₁, b₂⟩; cases b₁ <;> cases b₂ <;> simp [mul_left_comm] }
  lamM := fun d => match d with
    | Sum.inl 0 =>
      { toFun := fun f ⟨n, m, b₁, b₂⟩ => if b₁ then 0 else f (n, m, true, b₂)
        map_add' := fun f g => by ext ⟨n, m, b₁, b₂⟩; cases b₁ <;> simp
        map_smul' := fun r f => by ext ⟨n, m, b₁, b₂⟩; cases b₁ <;> simp }
    | Sum.inr 0 =>
      { toFun := fun f ⟨n, m, b₁, b₂⟩ =>
          (if b₁ then (-1 : ℂ) else 1) * (if b₂ then 0 else f (n, m, b₁, true))
        map_add' := fun f g => by
          ext ⟨n, m, b₁, b₂⟩; cases b₁ <;> cases b₂ <;> simp [mul_add]
        map_smul' := fun r f => by
          ext ⟨n, m, b₁, b₂⟩; cases b₁ <;> cases b₂ <;> simp [mul_left_comm] }
  ccr := by
    intro a b
    rcases a with a | a <;> rcases b with b | b <;> fin_cases a <;> fin_cases b
    · ext f ⟨n, m, b₁, b₂⟩
      cases n <;> simp [ZMat, Nat.cast_add]; ring
    · ext f ⟨n, m, b₁, b₂⟩
      simp [ZMat]; ring
    · ext f ⟨n, m, b₁, b₂⟩
      cases n <;> cases m <;> simp [ZMat]
    · ext f ⟨n, m, b₁, b₂⟩
      cases m <;> simp [ZMat, Nat.cast_add]; ring
  car := by
    intro c d
    rcases c with c | c <;> rcases d with d | d <;> fin_cases c <;> fin_cases d
    · ext f ⟨n, m, b₁, b₂⟩
      cases b₁ <;> simp
    · ext f ⟨n, m, b₁, b₂⟩
      cases b₁ <;> cases b₂ <;> simp
    · ext f ⟨n, m, b₁, b₂⟩
      cases b₁ <;> cases b₂ <;> simp
    · ext f ⟨n, m, b₁, b₂⟩
      cases b₁ <;> cases b₂ <;> simp
  bose_fermi_comm_PM := by
    intro a d
    rcases a with a | a <;> rcases d with d | d <;>
      fin_cases a <;> fin_cases d <;>
      ext f ⟨n, m, b₁, b₂⟩ <;>
      cases m <;> cases b₁ <;> cases b₂ <;> simp
  bose_fermi_comm_MP := by
    intro b c
    rcases b with b | b <;> rcases c with c | c <;>
      fin_cases b <;> fin_cases c <;>
      ext f ⟨n, m, b₁, b₂⟩ <;>
      cases n <;> cases b₁ <;> cases b₂ <;> simp
  bose_fermi_comm_MM := by
    intro b d
    rcases b with b | b <;> rcases d with d | d <;>
      fin_cases b <;> fin_cases d <;>
      ext f ⟨n, m, b₁, b₂⟩ <;>
      cases n <;> cases b₁ <;> cases b₂ <;> simp
  bose_fermi_comm_PP := by
    intro a c
    rcases a with a | a <;> rcases c with c | c <;>
      fin_cases a <;> fin_cases c <;>
      ext f ⟨n, m, b₁, b₂⟩ <;>
      cases m <;> cases b₁ <;> cases b₂ <;> simp

/-- Explicit non-commutativity witness for `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem superTBM_complex_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A := by
  refine ⟨!![0, 1; 0, 0], !![1, 0; 0, 0], ?_⟩
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h01

/-- **Zero-Mode Horizon Theorem (`superTBM_zero_modes_of_det_q_eq_zero`)**:
Whenever `det q_k = 0`, both the bosonic sector `h_b(k) = q_kᴴ q_k` and the fermionic
sector `h_f(k) = q_k Z q_kᴴ` acquire nontrivial zero modes; conversely, any zero mode of
`h_b(k)` lies in `ker(q_k)`. -/
theorem superTBM_zero_modes_of_det_q_eq_zero {N : ℕ}
    {q : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ}
    (hdet : q.det = 0) :
    (∃ v : (Fin N ⊕ Fin N) → ℂ, v ≠ 0 ∧ q *ᵥ v = 0 ∧ hB q *ᵥ v = 0) ∧
      (∃ w : (Fin N ⊕ Fin N) → ℂ, w ≠ 0 ∧ qᴴ *ᵥ w = 0 ∧ hF q *ᵥ w = 0) := by
  obtain ⟨v, hv0, hqv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hdet_adj : qᴴ.det = 0 := by rw [Matrix.det_conjTranspose, hdet, star_zero]
  obtain ⟨w, hw0, hqHw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet_adj
  refine ⟨⟨v, hv0, hqv, ?_⟩, ⟨w, hw0, hqHw, ?_⟩⟩
  · unfold hB
    rw [← Matrix.mulVec_mulVec, hqv, Matrix.mulVec_zero]
  · unfold hF
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hqHw,
      Matrix.mulVec_zero, Matrix.mulVec_zero]

theorem superTBM_hB_kernel_iff_q_kernel {N : ℕ}
    (q : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) (v : (Fin N ⊕ Fin N) → ℂ) :
    hB q *ᵥ v = 0 ↔ q *ᵥ v = 0 := by
  constructor
  · intro hb
    have hgram : star (q *ᵥ v) ⬝ᵥ (q *ᵥ v) = 0 := by
      calc
        star (q *ᵥ v) ⬝ᵥ (q *ᵥ v) = (star v ᵥ* qᴴ) ⬝ᵥ (q *ᵥ v) := by rw [Matrix.star_mulVec]
        _ = star v ⬝ᵥ (qᴴ *ᵥ (q *ᵥ v)) := by rw [← Matrix.dotProduct_mulVec]
        _ = star v ⬝ᵥ (hB q *ᵥ v) := by unfold hB; rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hb, dotProduct_zero]
    exact dotProduct_star_self_eq_zero.mp hgram
  · intro hq
    unfold hB
    rw [← Matrix.mulVec_mulVec, hq, Matrix.mulVec_zero]

/-- **Feshbach / Schur-Complement Doorway Bridge (`FeshbachSchurTripotentBridge` &
`FeshbachSchurBruhatHorizon`)**:
Realizing `q_k` as the off-diagonal doorway block `H_QP = q_k` (`H_PQ = q_kᴴ`) coupled to the
involution continuum `D_PP = -Z` (`R_PP = -Z`) recovers `hF q_k` as the Feshbach effective
Hamiltonian `feshbachEffectiveH 0 q (-Z) qᴴ = hF q`, and `feshbach_fromBlocks_factorization` /
`feshbach_det_eq_schur_mul_P` / `feshbach_bruhat_det_factorization` factor the total doorway
determinant as `(-1)^N * det(hF q) = (det q * star(det q))`. -/
theorem feshbach_doorway_recovers_hF_and_hB {N : ℕ}
    (H_QQ : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ)
    (q : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) :
    feshbachEffectiveH H_QQ q (-ZMat N) qᴴ = H_QQ + hF q ∧
      feshbachEffectiveH H_QQ qᴴ (-1) q = H_QQ + hB q := by
  refine ⟨?_, ?_⟩
  · unfold feshbachEffectiveH hF
    rw [Matrix.mul_neg, Matrix.neg_mul, sub_neg_eq_add]
  · unfold feshbachEffectiveH hB
    rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one, sub_neg_eq_add]

theorem feshbach_doorway_det_factorization {N : ℕ}
    (q : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) :
    Matrix.fromBlocks (0 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) q qᴴ (-ZMat N) =
      Matrix.fromBlocks (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) (q * (-ZMat N)) 0 1 *
      Matrix.fromBlocks (hF q) 0 0 (-ZMat N) *
      Matrix.fromBlocks (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) 0 ((-ZMat N) * qᴴ) 1 ∧
    (Matrix.fromBlocks (0 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) q qᴴ (-ZMat N)).det =
      (-1 : ℂ) ^ N * (hF q).det ∧
    (1 + (q * (-ZMat N)) * qᴴ).det = (1 + qᴴ * (q * (-ZMat N))).det := by
  have hL : (-ZMat N) * (-ZMat N) = 1 := by
    rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, ZMat_sq]
  have hfac := feshbach_fromBlocks_factorization
    (0 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) q qᴴ (-ZMat N) (-ZMat N) hL hL
  have hheff : feshbachEffectiveH (0 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) q (-ZMat N) qᴴ =
      hF q := by
    rw [(feshbach_doorway_recovers_hF_and_hB 0 q).1, zero_add]
  rw [hheff] at hfac
  have hdet := feshbach_det_eq_schur_mul_P
    (0 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) q qᴴ (-ZMat N) (-ZMat N) hL hL
  rw [hheff] at hdet
  have hnegZdet : (-ZMat N).det = (-1 : ℂ) ^ N := by
    rw [Matrix.det_neg, Fintype.card_sum, Fintype.card_fin, ZMat_det]
    have hpow : (-1 : ℂ) ^ (N + N) = 1 := by
      rw [← two_mul, pow_mul]
      norm_num
    rw [hpow, one_mul]
  rw [hnegZdet, mul_comm] at hdet
  exact ⟨hfac, hdet, feshbach_weinstein_aronszajn_duality q qᴴ (-ZMat N)⟩

theorem feshbach_bruhat_horizon_doorway_bridge {N : ℕ}
    (q : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) (E : ℂ)
    [Invertible (-ZMat N - E • (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ))] :
    (Matrix.fromBlocks (0 - E • (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ)) q qᴴ
      (-ZMat N - E • (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ))).det =
    (-ZMat N - E • (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ)).det *
      (feshbachHeff 0 q qᴴ ⅟(-ZMat N - E • (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ)) -
        E • (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ)).det :=
  feshbach_bruhat_det_factorization 0 q qᴴ (-ZMat N) E

end TrilinearSuperchargeAndFeshbach

/-! ## Section 2: Polar Decomposition, TPC Symmetries, 2D Super-TBM, & Horizons -/

section PolarTPCAnd2DSuperTBM

/-- **Eq. 6.18 Polar Decomposition & Bose/Fermi Topological Split**:
Under `q_k = V_k * R_k` with `V_k ∈ U(2N)` (`V_kᴴ V_k = 1`) and Hermitian `R_k` (`R_kᴴ = R_k`,
`R_k² = D_k`):
1. `h_b(k) = D_k` (`V_k` cancels completely — topologically trivial bosonic sector);
2. `h_f(k) = V_k * (R_k * Z * R_k) * V_kᴴ` (frame `V_k` survives in the fermionic sector). -/
theorem polar_bosonic_trivial {N : ℕ}
    (V R D : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ)
    (hV : Vᴴ * V = 1) (hR_herm : Rᴴ = R) (hR_sq : R * R = D) :
    hB (V * R) = D := by
  unfold hB
  calc
    (V * R)ᴴ * (V * R) = (Rᴴ * Vᴴ) * (V * R) := by rw [Matrix.conjTranspose_mul]
    _ = R * (Vᴴ * V) * R := by rw [hR_herm]; simp only [Matrix.mul_assoc]
    _ = R * 1 * R := by rw [hV]
    _ = D := by rw [Matrix.mul_one, hR_sq]

theorem polar_fermionic_nontrivial {N : ℕ}
    (V R : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ)
    (hR_herm : Rᴴ = R) :
    hF (V * R) = V * (R * ZMat N * R) * Vᴴ := by
  unfold hF
  rw [Matrix.conjTranspose_mul, hR_herm]
  simp only [Matrix.mul_assoc]

theorem polar_fermionic_comm_Z {N : ℕ}
    (V R D : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ)
    (hR_herm : Rᴴ = R) (hR_sq : R * R = D) (hRZ : R * ZMat N = ZMat N * R) :
    hF (V * R) = V * (D * ZMat N) * Vᴴ := by
  rw [polar_fermionic_nontrivial V R hR_herm]
  have h1 : R * ZMat N * R = D * ZMat N := by
    calc
      R * ZMat N * R = (ZMat N * R) * R := by rw [hRZ]
      _ = ZMat N * D := by rw [Matrix.mul_assoc, hR_sq]
      _ = ZMat N * (R * R) := by rw [← hR_sq]
      _ = (ZMat N * R) * R := by rw [Matrix.mul_assoc]
      _ = (R * ZMat N) * R := by rw [hRZ]
      _ = R * (R * ZMat N) := by rw [Matrix.mul_assoc, hRZ]
      _ = D * ZMat N := by rw [← Matrix.mul_assoc, hR_sq]
  rw [h1]

/-- Sublattice / particle-hole flip operator `X = σ_x ⊗ I_N = [[0, I_N], [I_N, 0]]`. -/
def XMat (N : ℕ) : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ :=
  Matrix.fromBlocks 0 1 1 0

theorem XMat_sq (N : ℕ) : XMat N * XMat N = 1 := by
  unfold XMat
  rw [Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul, add_zero, zero_add,
    Matrix.fromBlocks_one]

theorem XMat_herm (N : ℕ) : (XMat N)ᴴ = XMat N := by
  unfold XMat
  rw [Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero, Matrix.conjTranspose_one]

theorem XMat_anticomm_Z (N : ℕ) : XMat N * ZMat N * XMat N = -ZMat N := by
  unfold XMat ZMat
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_neg]
  simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul, Matrix.mul_neg,
    Matrix.neg_mul, neg_zero, neg_neg, add_zero, zero_add]

theorem superTBM_Z_X_noncomm_witness :
    let z := ZMat 1
    let x := XMat 1
    z * x ≠ x * z := by
  intro z x h
  have h01 := congrFun (congrFun h (Sum.inl 0)) (Sum.inr 0)
  simp [z, x, ZMat, XMat, Matrix.fromBlocks_multiply] at h01
  norm_num at h01

/-- Entrywise complex conjugation `M*` of a complex matrix. -/
def matConj {m n : Type*} (M : Matrix m n ℂ) : Matrix m n ℂ :=
  M.map star

theorem matConj_mul {l m n : Type*} [Fintype m] (A : Matrix l m ℂ) (B : Matrix m n ℂ) :
    matConj (A * B) = matConj A * matConj B := by
  ext i j
  simp [matConj, Matrix.mul_apply]

theorem matConj_conjTranspose {m n : Type*} (A : Matrix m n ℂ) :
    matConj (Aᴴ) = (matConj A)ᴴ := by
  ext i j
  simp [matConj]

theorem ZMat_matConj (N : ℕ) : matConj (ZMat N) = ZMat N := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [matConj, ZMat, Matrix.one_apply]

/-- **Eqs. 6.1–6.5 TPC Symmetry Protection**:
Time-reversal (`T`), particle-hole (`P`), and chiral (`C`) constraints on `q(k)` imply
the exact TPC relations on the fermionic Hamiltonian `hF(q(k))`. -/
theorem tpc_symmetries_on_hF {N : ℕ}
    (q : (ℝ × ℝ) → Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ)
    (hT : ∀ k, matConj (q k) = q (-k))
    (hP : ∀ k, XMat N * matConj (q k) * XMat N = q (-k))
    (hC : ∀ k, XMat N * q k * XMat N = q k) :
    (∀ k, matConj (hF (q k)) = hF (q (-k))) ∧
      (∀ k, XMat N * matConj (hF (q k)) * XMat N = -hF (q (-k))) ∧
      (∀ k, XMat N * hF (q k) * XMat N = -hF (q k)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k
    unfold hF
    rw [matConj_mul, matConj_mul, matConj_conjTranspose, ZMat_matConj, hT k]
  · intro k
    have hP_adj : XMat N * (matConj (q k))ᴴ * XMat N = (q (-k))ᴴ := by
      have hc := congrArg Matrix.conjTranspose (hP k)
      simpa only [Matrix.conjTranspose_mul, XMat_herm, Matrix.mul_assoc] using hc
    unfold hF
    rw [matConj_mul, matConj_mul, matConj_conjTranspose, ZMat_matConj]
    calc
      XMat N * (matConj (q k) * ZMat N * (matConj (q k))ᴴ) * XMat N
          = (XMat N * matConj (q k)) * (XMat N * XMat N) * ZMat N *
              (XMat N * XMat N) * ((matConj (q k))ᴴ * XMat N) := by
                rw [XMat_sq]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = (XMat N * matConj (q k) * XMat N) * (XMat N * ZMat N * XMat N) *
            (XMat N * (matConj (q k))ᴴ * XMat N) := by simp only [Matrix.mul_assoc]
      _ = q (-k) * (-ZMat N) * (q (-k))ᴴ := by rw [hP k, XMat_anticomm_Z, hP_adj]
      _ = -(q (-k) * ZMat N * (q (-k))ᴴ) := by
            simp only [Matrix.mul_neg, Matrix.neg_mul]
  · intro k
    have hC_adj : XMat N * (q k)ᴴ * XMat N = (q k)ᴴ := by
      have hc := congrArg Matrix.conjTranspose (hC k)
      simpa only [Matrix.conjTranspose_mul, XMat_herm, Matrix.mul_assoc] using hc
    unfold hF
    calc
      XMat N * (q k * ZMat N * (q k)ᴴ) * XMat N
          = (XMat N * q k) * (XMat N * XMat N) * ZMat N *
              (XMat N * XMat N) * ((q k)ᴴ * XMat N) := by
                rw [XMat_sq]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = (XMat N * q k * XMat N) * (XMat N * ZMat N * XMat N) *
            (XMat N * (q k)ᴴ * XMat N) := by simp only [Matrix.mul_assoc]
      _ = q k * (-ZMat N) * (q k)ᴴ := by rw [hC k, XMat_anticomm_Z, hC_adj]
      _ = -(q k * ZMat N * (q k)ᴴ) := by
            simp only [Matrix.mul_neg, Matrix.neg_mul]

/-! ### 2D PH-Symmetric Tight-Binding Supermodel (Eqs. 6.43–6.49) -/

noncomputable def tbmDx (tx kx : ℝ) : ℝ := tx * Real.sin kx
noncomputable def tbmDy (ty ky : ℝ) : ℝ := ty * Real.sin ky
noncomputable def tbmDz (M kx ky : ℝ) : ℝ := M - (Real.cos kx + Real.cos ky)
noncomputable def tbmEpsSq (tx ty M kx ky : ℝ) : ℝ :=
  (tbmDx tx kx) ^ 2 + (tbmDy ty ky) ^ 2 + (tbmDz M kx ky) ^ 2
noncomputable def tbmEps (tx ty M kx ky : ℝ) : ℝ :=
  Real.sqrt (tbmEpsSq tx ty M kx ky)

/-- Unit complex phase `e^{iφ} = (d_x + i d_y) / √(d_x² + d_y²)` away from `d_x = d_y = 0`,
and `1` at the TRIM vortex singularity `d_x = d_y = 0`. -/
noncomputable def tbmPhase (dx dy : ℝ) : ℂ :=
  if dx = 0 ∧ dy = 0 then 1
  else ((dx : ℂ) + Complex.I * (dy : ℂ)) / ((Real.sqrt (dx ^ 2 + dy ^ 2) : ℝ) : ℂ)

theorem tbmPhase_unit (dx dy : ℝ) :
    tbmPhase dx dy * star (tbmPhase dx dy) = 1 := by
  unfold tbmPhase
  by_cases h : dx = 0 ∧ dy = 0
  · simp [h]
  · simp only [h, ↓reduceIte]
    have hpos : 0 < dx ^ 2 + dy ^ 2 := by
      rcases not_and_or.mp h with hx | hy
      · positivity
      · positivity
    have hr_ne : Real.sqrt (dx ^ 2 + dy ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have hc_ne : ((Real.sqrt (dx ^ 2 + dy ^ 2) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_ne
    have hsq : ((Real.sqrt (dx ^ 2 + dy ^ 2) : ℝ) : ℂ) ^ 2 = (dx : ℂ) ^ 2 + (dy : ℂ) ^ 2 := by
      norm_cast
      exact Real.sq_sqrt hpos.le
    have hconj : star (((dx : ℂ) + Complex.I * (dy : ℂ)) /
        ((Real.sqrt (dx ^ 2 + dy ^ 2) : ℝ) : ℂ)) =
        ((dx : ℂ) - Complex.I * (dy : ℂ)) / ((Real.sqrt (dx ^ 2 + dy ^ 2) : ℝ) : ℂ) := by
      simp [Complex.conj_ofReal, sub_eq_add_neg, mul_comm]
    rw [hconj, div_mul_div_comm]
    have hnum : ((dx : ℂ) + Complex.I * (dy : ℂ)) * ((dx : ℂ) - Complex.I * (dy : ℂ)) =
        (dx : ℂ) ^ 2 + (dy : ℂ) ^ 2 := by
      calc
        ((dx : ℂ) + Complex.I * (dy : ℂ)) * ((dx : ℂ) - Complex.I * (dy : ℂ))
            = (dx : ℂ) ^ 2 - (Complex.I ^ 2) * (dy : ℂ) ^ 2 := by ring
        _ = (dx : ℂ) ^ 2 + (dy : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
    have hden_ne : (dx : ℂ) ^ 2 + (dy : ℂ) ^ 2 ≠ 0 := by
      have hreal : ((dx ^ 2 + dy ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
      simpa using hreal
    rw [hnum, ← sq, hsq, div_self hden_ne]

theorem tbmPhase_mul_perp (dx dy : ℝ) :
    tbmPhase dx dy * ((Real.sqrt (dx ^ 2 + dy ^ 2) : ℝ) : ℂ) =
      (dx : ℂ) + Complex.I * (dy : ℂ) := by
  unfold tbmPhase
  by_cases h : dx = 0 ∧ dy = 0
  · simp [h]
  · simp only [h, ↓reduceIte]
    have hpos : 0 < dx ^ 2 + dy ^ 2 := by
      rcases not_and_or.mp h with hx | hy
      · positivity
      · positivity
    have hc_ne : ((Real.sqrt (dx ^ 2 + dy ^ 2) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne'
    exact div_mul_cancel₀ _ hc_ne

/-- Exact `2 × 2` coupling matrix `q_k` of the 2D PH-symmetric super-TBM (Eq. 6.46). -/
noncomputable def q2DTBM (tx ty M kx ky : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let dx := tbmDx tx kx
  let dy := tbmDy ty ky
  let dz := tbmDz M kx ky
  let e := tbmEps tx ty M kx ky
  let u := tbmPhase dx dy
  ((1 / Real.sqrt 2 : ℝ) : ℂ) •
    !![star u * ((Real.sqrt (e + dz) : ℝ) : ℂ), ((Real.sqrt (e - dz) : ℝ) : ℂ);
       ((Real.sqrt (e - dz) : ℝ) : ℂ), -u * ((Real.sqrt (e + dz) : ℝ) : ℂ)]

private lemma tbm_eps_bounds (tx ty M kx ky : ℝ) :
    0 ≤ tbmEps tx ty M kx ky + tbmDz M kx ky ∧
      0 ≤ tbmEps tx ty M kx ky - tbmDz M kx ky := by
  have hle : |tbmDz M kx ky| ≤ tbmEps tx ty M kx ky := by
    unfold tbmEps tbmEpsSq
    rw [← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    have h1 : 0 ≤ (tbmDx tx kx) ^ 2 + (tbmDy ty ky) ^ 2 := by positivity
    linarith
  obtain ⟨h1, h2⟩ := abs_le.mp hle
  exact ⟨by linarith, by linarith⟩

private lemma q2DTBM_model_algebra (s a b : ℝ) (u : ℂ) (hu : u * star u = 1) :
    let q : Matrix (Fin 2) (Fin 2) ℂ :=
      (s : ℂ) • !![star u * (a : ℂ), (b : ℂ); (b : ℂ), -u * (a : ℂ)]
    q.det = -(s : ℂ) ^ 2 * ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) ∧
      qᴴ * q = ((s : ℂ) ^ 2 * ((a : ℂ) ^ 2 + (b : ℂ) ^ 2)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      q * !![1, 0; 0, -1] * qᴴ =
        !![(s : ℂ) ^ 2 * ((a : ℂ) ^ 2 - (b : ℂ) ^ 2),
           2 * (s : ℂ) ^ 2 * (star u * ((a : ℂ) * (b : ℂ)));
           2 * (s : ℂ) ^ 2 * (u * ((a : ℂ) * (b : ℂ))),
           -(s : ℂ) ^ 2 * ((a : ℂ) ^ 2 - (b : ℂ) ^ 2)] := by
  intro q
  have hu' : star u * u = 1 := by rw [mul_comm, hu]
  have hss : star (s : ℂ) = (s : ℂ) := Complex.conj_ofReal s
  have hsa : star (a : ℂ) = (a : ℂ) := Complex.conj_ofReal a
  have hsb : star (b : ℂ) = (b : ℂ) := Complex.conj_ofReal b
  have hu_star : u * (starRingEnd ℂ) u = 1 := hu
  refine ⟨?_, ?_, ?_⟩
  · dsimp [q]
    rw [Matrix.det_fin_two]
    simp [Matrix.of_apply, Complex.star_def]
    rw [← sub_eq_zero]
    trans (-(s : ℂ) ^ 2 * (a : ℂ) ^ 2 * (u * (starRingEnd ℂ) u - 1))
    · ring
    · rw [hu_star, sub_self, mul_zero]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [q, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Complex.star_def]
    · rw [← sub_eq_zero]
      trans ((s : ℂ) ^ 2 * (a : ℂ) ^ 2 * (u * (starRingEnd ℂ) u - 1))
      · ring
      · rw [hu_star, sub_self, mul_zero]
    · ring
    · ring
    · rw [← sub_eq_zero]
      trans ((s : ℂ) ^ 2 * (a : ℂ) ^ 2 * (u * (starRingEnd ℂ) u - 1))
      · ring
      · rw [hu_star, sub_self, mul_zero]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [q, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Complex.star_def]
    · rw [← sub_eq_zero]
      trans ((s : ℂ) ^ 2 * (a : ℂ) ^ 2 * (u * (starRingEnd ℂ) u - 1))
      · ring
      · rw [hu_star, sub_self, mul_zero]
    · ring
    · ring
    · rw [← sub_eq_zero]
      trans (-(s : ℂ) ^ 2 * (a : ℂ) ^ 2 * (u * (starRingEnd ℂ) u - 1))
      · ring
      · rw [hu_star, sub_self, mul_zero]

/-- **Eq. 6.47 Determinant Law**: `det(q_k) = -ε(k)` where `ε(k) = √(d_x² + d_y² + d_z²)`. -/
theorem q2DTBM_det_eq_neg_eps (tx ty M kx ky : ℝ) :
    (q2DTBM tx ty M kx ky).det = -((tbmEps tx ty M kx ky : ℝ) : ℂ) := by
  have hb := tbm_eps_bounds tx ty M kx ky
  have hm := q2DTBM_model_algebra (1 / Real.sqrt 2)
    (Real.sqrt (tbmEps tx ty M kx ky + tbmDz M kx ky))
    (Real.sqrt (tbmEps tx ty M kx ky - tbmDz M kx ky))
    (tbmPhase (tbmDx tx kx) (tbmDy ty ky))
    (tbmPhase_unit _ _)
  have hdet_eq : (q2DTBM tx ty M kx ky).det =
      -((1 / Real.sqrt 2 : ℝ) : ℂ) ^ 2 *
        (((Real.sqrt (tbmEps tx ty M kx ky + tbmDz M kx ky) : ℝ) : ℂ) ^ 2 +
          ((Real.sqrt (tbmEps tx ty M kx ky - tbmDz M kx ky) : ℝ) : ℂ) ^ 2) :=
    hm.1
  have hs_sq : ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ 2 = (1 / 2 : ℂ) := by
    have hr : (1 / Real.sqrt 2 : ℝ) ^ 2 = (1 / 2 : ℝ) := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    calc
      ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ 2 = (((1 / Real.sqrt 2 : ℝ) ^ 2 : ℝ) : ℂ) := by
        push_cast; rfl
      _ = ((1 / 2 : ℝ) : ℂ) := by rw [hr]
      _ = (1 / 2 : ℂ) := by push_cast; rfl
  have hp : ((Real.sqrt (tbmEps tx ty M kx ky + tbmDz M kx ky) : ℝ) : ℂ) ^ 2 =
      ((tbmEps tx ty M kx ky + tbmDz M kx ky : ℝ) : ℂ) := by
    norm_cast; exact Real.sq_sqrt hb.1
  have hq : ((Real.sqrt (tbmEps tx ty M kx ky - tbmDz M kx ky) : ℝ) : ℂ) ^ 2 =
      ((tbmEps tx ty M kx ky - tbmDz M kx ky : ℝ) : ℂ) := by
    norm_cast; exact Real.sq_sqrt hb.2
  rw [hdet_eq, hs_sq, hp, hq]
  push_cast
  ring

/-- Exact 2D bosonic and fermionic Hamiltonians `h_b = ε I₂` and `h_f = d_x σ_x + d_y σ_y + d_z σ_z`. -/
theorem q2DTBM_hB_and_hF_eq (tx ty M kx ky : ℝ) :
    let q := q2DTBM tx ty M kx ky
    let dx := tbmDx tx kx
    let dy := tbmDy ty ky
    let dz := tbmDz M kx ky
    let e := tbmEps tx ty M kx ky
    qᴴ * q = (e : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      q * !![1, 0; 0, -1] * qᴴ =
        !![(dz : ℂ), (dx : ℂ) - Complex.I * (dy : ℂ);
           (dx : ℂ) + Complex.I * (dy : ℂ), -(dz : ℂ)] := by
  intro q dx dy dz e
  have hb := tbm_eps_bounds tx ty M kx ky
  have hm := q2DTBM_model_algebra (1 / Real.sqrt 2)
    (Real.sqrt (e + dz)) (Real.sqrt (e - dz)) (tbmPhase dx dy) (tbmPhase_unit dx dy)
  have hs_sq : ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ 2 = (1 / 2 : ℂ) := by
    have hr : (1 / Real.sqrt 2 : ℝ) ^ 2 = (1 / 2 : ℝ) := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    calc
      ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ 2 = (((1 / Real.sqrt 2 : ℝ) ^ 2 : ℝ) : ℂ) := by
        push_cast; rfl
      _ = ((1 / 2 : ℝ) : ℂ) := by rw [hr]
      _ = (1 / 2 : ℂ) := by push_cast; rfl
  have hp : ((Real.sqrt (e + dz) : ℝ) : ℂ) ^ 2 = ((e + dz : ℝ) : ℂ) := by
    norm_cast; exact Real.sq_sqrt hb.1
  have hq : ((Real.sqrt (e - dz) : ℝ) : ℂ) ^ 2 = ((e - dz : ℝ) : ℂ) := by
    norm_cast; exact Real.sq_sqrt hb.2
  have hpm_real : Real.sqrt (e + dz) * Real.sqrt (e - dz) = Real.sqrt (dx ^ 2 + dy ^ 2) := by
    rw [← Real.sqrt_mul hb.1]
    congr 1
    have he2 : e ^ 2 = dx ^ 2 + dy ^ 2 + dz ^ 2 := by
      unfold e tbmEps tbmEpsSq
      exact Real.sq_sqrt (by positivity)
    linarith [he2]
  have hpm : ((Real.sqrt (e + dz) : ℝ) : ℂ) * ((Real.sqrt (e - dz) : ℝ) : ℂ) =
      ((Real.sqrt (dx ^ 2 + dy ^ 2) : ℝ) : ℂ) := by
    norm_cast
  have hup : tbmPhase dx dy * ((Real.sqrt (dx ^ 2 + dy ^ 2) : ℝ) : ℂ) =
      (dx : ℂ) + Complex.I * (dy : ℂ) := tbmPhase_mul_perp dx dy
  have hsup : star (tbmPhase dx dy) * ((Real.sqrt (dx ^ 2 + dy ^ 2) : ℝ) : ℂ) =
      (dx : ℂ) - Complex.I * (dy : ℂ) := by
    have hs := congrArg star hup
    simpa [star_mul, Complex.conj_ofReal, sub_eq_add_neg, mul_comm] using hs
  have hq_unfold :
      q = ((1 / Real.sqrt 2 : ℝ) : ℂ) •
        !![star (tbmPhase dx dy) * ((Real.sqrt (e + dz) : ℝ) : ℂ), ((Real.sqrt (e - dz) : ℝ) : ℂ);
           ((Real.sqrt (e - dz) : ℝ) : ℂ), -tbmPhase dx dy * ((Real.sqrt (e + dz) : ℝ) : ℂ)] :=
    rfl
  refine ⟨?_, ?_⟩
  · have hsc : (1 / 2 : ℂ) * (((e + dz : ℝ) : ℂ) + ((e - dz : ℝ) : ℂ)) = (e : ℂ) := by
      push_cast; simp only [add_add_sub_cancel, ← two_mul, ← mul_assoc]; norm_num
    rw [hq_unfold, hm.2.1, hs_sq, hp, hq, hsc]
  · rw [hq_unfold, hm.2.2, hs_sq, hp, hq, hpm, hup, hsup]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Time-reversal / Particle-hole invariant TRIM momenta `k_* ∈ {0, π}²` (Eq. 6.49). -/
def IsTRIM (kx ky : ℝ) : Prop :=
  (kx = 0 ∨ kx = Real.pi) ∧ (ky = 0 ∨ ky = Real.pi)

theorem tbm_trim_dx_dy_zero {tx ty kx ky : ℝ} (ht : IsTRIM kx ky) :
    tbmDx tx kx = 0 ∧ tbmDy ty ky = 0 := by
  unfold tbmDx tbmDy
  rcases ht with ⟨hx | hx, hy | hy⟩ <;> simp [hx, hy, Real.sin_zero, Real.sin_pi]

theorem tbm_trim_cos_sum_values {kx ky : ℝ} (ht : IsTRIM kx ky) :
    (kx = 0 ∧ ky = 0 → Real.cos kx + Real.cos ky = 2) ∧
    ((kx = 0 ∧ ky = Real.pi) ∨ (kx = Real.pi ∧ ky = 0) → Real.cos kx + Real.cos ky = 0) ∧
    (kx = Real.pi ∧ ky = Real.pi → Real.cos kx + Real.cos ky = -2) ∧
    (Real.cos kx + Real.cos ky = 2 ∨ Real.cos kx + Real.cos ky = 0 ∨
      Real.cos kx + Real.cos ky = -2) := by
  rcases ht with ⟨hx | hx, hy | hy⟩
  · subst hx; subst hy
    refine ⟨fun _ => by norm_num, ?_, ?_, Or.inl (by norm_num)⟩
    · rintro (⟨_, hpi⟩ | ⟨hpi, _⟩) <;> linarith [Real.pi_pos]
    · rintro ⟨hpi, _⟩; linarith [Real.pi_pos]
  · subst hx; subst hy
    refine ⟨?_, fun _ => by simp, ?_, Or.inr (Or.inl (by simp))⟩
    · rintro ⟨_, h0⟩; linarith [Real.pi_pos]
    · rintro ⟨hpi, _⟩; linarith [Real.pi_pos]
  · subst hx; subst hy
    refine ⟨?_, fun _ => by simp, ?_, Or.inr (Or.inl (by simp))⟩
    · rintro ⟨h0, _⟩; linarith [Real.pi_pos]
    · rintro ⟨_, h0⟩; linarith [Real.pi_pos]
  · subst hx; subst hy
    refine ⟨?_, ?_, fun _ => by norm_num, Or.inr (Or.inr (by norm_num))⟩
    · rintro ⟨h0, _⟩; linarith [Real.pi_pos]
    · rintro (⟨h0, _⟩ | ⟨_, h0⟩) <;> linarith [Real.pi_pos]

/-- **Eq. 6.49 TRIM Gap-Closing Characterization**: At every TRIM point `k_* ∈ {0, π}²`,
`det(q(k_*)) = 0` holds if and only if `M = cos k_x^* + cos k_y^*` (`∈ {2, 0, -2}`). -/
theorem tbm_trim_gap_closing_iff {tx ty M kx ky : ℝ} (ht : IsTRIM kx ky) :
    (q2DTBM tx ty M kx ky).det = 0 ↔ M = Real.cos kx + Real.cos ky := by
  rw [q2DTBM_det_eq_neg_eps, neg_eq_zero, Complex.ofReal_eq_zero]
  obtain ⟨hdx, hdy⟩ := tbm_trim_dx_dy_zero (tx := tx) (ty := ty) ht
  have heps : tbmEps tx ty M kx ky = |tbmDz M kx ky| := by
    unfold tbmEps tbmEpsSq
    rw [hdx, hdy]
    simp [Real.sqrt_sq_eq_abs]
  rw [heps, abs_eq_zero]
  unfold tbmDz
  exact sub_eq_zero

end PolarTPCAnd2DSuperTBM

/-! ## Section 3: Berezinian Pole/Zero & Kato–Bruhat Horizon Correspondence -/

section BerezinianAndKatoBruhatHorizons

/-- Real `(2N | 2N)` supermatrix built from real coupling matrix `q : NambuMat N` with
fermionic block `q * ZMatReal N * qᵀ` and bosonic block `qᵀ * q`. -/
def superTBMRealOSp {N : ℕ} (q : NambuMat N) : OSpMat N N ℝ :=
  Matrix.fromBlocks (q * ZMatReal N * qᵀ) 0 0 (qᵀ * q)

theorem superTBMRealOSp_isEven {N : ℕ} (q : NambuMat N) :
    IsEvenSuperMat (superTBMRealOSp q) :=
  ⟨toBlocks_fromBlocks₁₂ _ _ _ _, toBlocks_fromBlocks₂₁ _ _ _ _⟩

/-- **Orthosymplectic Berezinian Horizon Tracking (`OrthosymplecticSupermatrixBerezinian`)**:
Away from the gap-closing horizon (`det q ≠ 0`), `berezinianRatio (superTBMRealOSp q) Dinv = (-1)^N`;
at the horizon (`det q = 0`), both the bosonic denominator `det(qᵀ q)` and the fermionic
numerator `det(q Z qᵀ)` vanish simultaneously. -/
theorem superTBMRealOSp_berezinian_and_horizon {N : ℕ} (q Dinv : NambuMat N) :
    (q.det ≠ 0 → berezinianRatio (superTBMRealOSp q) Dinv = (-1 : ℝ) ^ N) ∧
      (q.det = 0 →
        (superTBMRealOSp q).toBlocks₁₁.det = 0 ∧ (superTBMRealOSp q).toBlocks₂₂.det = 0) := by
  have h11 : (superTBMRealOSp q).toBlocks₁₁.det = (-1 : ℝ) ^ N * (q.det) ^ 2 := by
    unfold superTBMRealOSp
    rw [toBlocks_fromBlocks₁₁, Matrix.det_mul, Matrix.det_mul, ZMatReal_det,
      Matrix.det_transpose]
    ring
  have h22 : (superTBMRealOSp q).toBlocks₂₂.det = (q.det) ^ 2 := by
    unfold superTBMRealOSp
    rw [toBlocks_fromBlocks₂₂, Matrix.det_mul, Matrix.det_transpose]
    ring
  refine ⟨?_, ?_⟩
  · intro hne
    rw [berezinianRatio_body_eq (superTBMRealOSp_isEven q) Dinv, h11, h22]
    have hsq : (q.det) ^ 2 ≠ 0 := pow_ne_zero 2 hne
    field_simp [hsq]
  · intro h0
    rw [h11, h22, h0]
    simp

/-- Occupied 1-band frame vectors for the 2D super-TBM at the TRIM points `(0,0)` and `(π,π)`
in the topological phase `0 < M < 2` (where `d_z(0,0) = M - 2 < 0` and `d_z(π,π) = M + 2 > 0`). -/
def trimFrameMinus : Matrix (Fin 2) (Fin 1) ℂ := !![1; 0]
def trimFramePlus  : Matrix (Fin 2) (Fin 1) ℂ := !![0; 1]

theorem trimFrame_orthonormal :
    trimFrameMinusᴴ * trimFrameMinus = 1 ∧ trimFramePlusᴴ * trimFramePlus = 1 := by
  refine ⟨?_, ?_⟩ <;>
  · ext i j; fin_cases i; fin_cases j
    simp [trimFrameMinus, trimFramePlus, Matrix.mul_apply, Fin.sum_univ_two]

/-- **Kato–Bruhat Band-Inversion Horizon (`KatoBruhatHorizonExactness`)**:
Across the topological regime `0 < M < 2`, the TRIM projectors `R(0,0) = trimFrameMinus * trimFrameMinusᴴ`
and `R(π,π) = trimFramePlus * trimFramePlusᴴ` satisfy `katoUpsilon R(0,0) R(π,π) = 0`
(exact Kato–Bruhat horizon / band inversion `R(π,π) = 1 - R(0,0)` and zero overlap),
whereas in the trivial insulator regime `M > 2` both TRIM projectors equal `R(0,0)` with
`katoUpsilon R(0,0) R(0,0) = 1`. -/
theorem tbm_trim_kato_bruhat_band_inversion (M : ℝ) (hM0 : 0 < M) (hM2 : M < 2) :
    let R00 := trimFrameMinus * trimFrameMinusᴴ
    let Rpipi := trimFramePlus * trimFramePlusᴴ
    tbmDz M 0 0 < 0 ∧ 0 < tbmDz M Real.pi Real.pi ∧
      katoUpsilon R00 Rpipi = 0 ∧
      Rpipi = 1 - R00 ∧
      katoUpsilon R00 Rpipi *ᵥ (trimFrameMinus *ᵥ (1 : Fin 1 → ℂ)) = 0 ∧
      (trimFrameMinusᴴ * trimFramePlus)ᴴ *ᵥ (1 : Fin 1 → ℂ) = 0 := by
  intro R00 Rpipi
  have hdz00 : tbmDz M 0 0 < 0 := by
    unfold tbmDz
    rw [Real.cos_zero]
    linarith [hM0, hM2]
  have hdzpipi : 0 < tbmDz M Real.pi Real.pi := by
    unfold tbmDz
    rw [Real.cos_pi]
    linarith [hM0, hM2]
  have hR00_idem : R00 * R00 = R00 := frameProj_idem trimFrame_orthonormal.1
  have hRpipi_idem : Rpipi * Rpipi = Rpipi := frameProj_idem trimFrame_orthonormal.2
  have hR00_herm : R00ᴴ = R00 := frameProj_hermitian trimFrameMinus
  have hRpipi_herm : Rpipiᴴ = Rpipi := frameProj_hermitian trimFramePlus
  have hcompl : Rpipi = 1 - R00 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [R00, Rpipi, trimFrameMinus, trimFramePlus, Matrix.vecMul, dotProduct]
  have hk0 : katoUpsilon R00 Rpipi = 0 :=
    (katoUpsilon_eq_zero_iff_compl_matrix hR00_idem hRpipi_idem hR00_herm hRpipi_herm).mpr hcompl
  have hker : katoUpsilon R00 Rpipi *ᵥ (trimFrameMinus *ᵥ (1 : Fin 1 → ℂ)) = 0 := by
    rw [hk0, Matrix.zero_mulVec]
  have hov : (trimFrameMinusᴴ * trimFramePlus)ᴴ *ᵥ (1 : Fin 1 → ℂ) = 0 :=
    (frame_katoUpsilon_kernel_iff_overlap_kernel trimFrame_orthonormal.1 1).mp hker
  exact ⟨hdz00, hdzpipi, hk0, hcompl, hker, hov⟩

theorem tbm_trim_trivial_insulator_no_inversion (M : ℝ) (hM : 2 < M) :
    let R00 := trimFrameMinus * trimFrameMinusᴴ
    0 < tbmDz M 0 0 ∧ 0 < tbmDz M Real.pi Real.pi ∧
      katoUpsilon R00 R00 = 1 := by
  intro R00
  have hdz00 : 0 < tbmDz M 0 0 := by
    unfold tbmDz
    rw [Real.cos_zero]
    linarith [hM]
  have hdzpipi : 0 < tbmDz M Real.pi Real.pi := by
    unfold tbmDz
    rw [Real.cos_pi]
    linarith [hM]
  have hR00_idem : R00 * R00 = R00 := frameProj_idem trimFrame_orthonormal.1
  have hk1 : katoUpsilon R00 R00 = 1 := by
    rw [katoUpsilon_eq_one_sub_sq hR00_idem hR00_idem, sub_self, Matrix.zero_mul, sub_zero]
  exact ⟨hdz00, hdzpipi, hk1⟩

end BerezinianAndKatoBruhatHorizons

/-! ## Section 4: `2 P_{(N)}` Partition Classification & Block Unitary Subgroup Embedding (Eq. 7.15) -/

section PartitionClassification

/-- Canonical partition `2 = 2` (`{2}`). -/
def partitionTwoSingle : Nat.Partition 2 where
  parts := {2}
  parts_pos := by intro i hi; simp only [Multiset.mem_singleton] at hi; omega
  parts_sum := by simp

/-- Canonical partition `2 = 1 + 1` (`{1, 1}`). -/
def partitionTwoSplit : Nat.Partition 2 where
  parts := {1, 1}
  parts_pos := by
    intro i hi
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> omega
  parts_sum := by simp

theorem partitionTwoSingle_ne_split : partitionTwoSingle ≠ partitionTwoSplit := by
  intro h
  have hp := congrArg (fun p : Nat.Partition 2 => p.parts.card) h
  simp [partitionTwoSingle, partitionTwoSplit] at hp

theorem partitionTwo_exhaustive (p : Nat.Partition 2) :
    p = partitionTwoSingle ∨ p = partitionTwoSplit := by
  have hne : p.parts ≠ 0 := by
    intro h0
    have hs := p.parts_sum
    rw [h0, Multiset.sum_zero] at hs
    omega
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
  have ha_pos : 0 < a := p.parts_pos ha
  have ha_le : a ≤ 2 := Nat.Partition.le_of_mem_parts ha
  have hsplit : a = 1 ∨ a = 2 := by omega
  rcases hsplit with rfl | rfl
  · right
    have hsum : (p.parts.erase 1).sum = 1 := by
      have hs := congrArg Multiset.sum (Multiset.cons_erase ha)
      rw [Multiset.sum_cons, p.parts_sum] at hs
      omega
    have hne1 : p.parts.erase 1 ≠ 0 := by
      intro h0
      rw [h0, Multiset.sum_zero] at hsum
      omega
    obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero hne1
    have hb_pos : 0 < b := p.parts_pos (Multiset.erase_subset 1 p.parts hb)
    have hb_le : b ≤ 1 := by
      have hle := Multiset.le_sum_of_mem hb
      omega
    have hb_eq : b = 1 := by omega
    subst hb_eq
    have hsum2 : ((p.parts.erase 1).erase 1).sum = 0 := by
      have hs := congrArg Multiset.sum (Multiset.cons_erase hb)
      rw [Multiset.sum_cons, hsum] at hs
      omega
    have hemp : (p.parts.erase 1).erase 1 = 0 := by
      by_contra hne2
      obtain ⟨c, hc⟩ := Multiset.exists_mem_of_ne_zero hne2
      have hc_pos : 0 < c :=
        p.parts_pos (Multiset.erase_subset 1 p.parts (Multiset.erase_subset 1 _ hc))
      have hc_le := Multiset.le_sum_of_mem hc
      omega
    ext1
    calc
      p.parts = 1 ::ₘ (p.parts.erase 1) := (Multiset.cons_erase ha).symm
      _ = 1 ::ₘ (1 ::ₘ ((p.parts.erase 1).erase 1)) := by rw [Multiset.cons_erase hb]
      _ = 1 ::ₘ (1 ::ₘ 0) := by rw [hemp]
      _ = partitionTwoSplit.parts := rfl
  · left
    have hsum : (p.parts.erase 2).sum = 0 := by
      have hs := congrArg Multiset.sum (Multiset.cons_erase ha)
      rw [Multiset.sum_cons, p.parts_sum] at hs
      omega
    have hemp : p.parts.erase 2 = 0 := by
      by_contra hne2
      obtain ⟨c, hc⟩ := Multiset.exists_mem_of_ne_zero hne2
      have hc_pos : 0 < c := p.parts_pos (Multiset.erase_subset 2 p.parts hc)
      have hc_le := Multiset.le_sum_of_mem hc
      omega
    ext1
    calc
      p.parts = 2 ::ₘ (p.parts.erase 2) := (Multiset.cons_erase ha).symm
      _ = 2 ::ₘ 0 := by rw [hemp]
      _ = partitionTwoSingle.parts := rfl

/-- Exact equivalence `Nat.Partition 2 ≃ Fin 2` (`P_{(2)} = 2`). -/
noncomputable def partitionTwoEquiv : Nat.Partition 2 ≃ Fin 2 where
  toFun p := if p = partitionTwoSingle then 0 else 1
  invFun i := if i = 0 then partitionTwoSingle else partitionTwoSplit
  left_inv p := by
    rcases partitionTwo_exhaustive p with rfl | rfl
    · simp
    · simp [partitionTwoSingle_ne_split.symm]
  right_inv i := by
    fin_cases i
    · simp
    · simp [partitionTwoSingle_ne_split.symm]

theorem card_partition_two : Fintype.card (Nat.Partition 2) = 2 := by
  rw [Fintype.card_congr partitionTwoEquiv, Fintype.card_fin]

/-- **Eq. 7.15 Coupling Class Type `Nat.Partition 2 × Nat.Partition N`**:
Labels the `2 P_{(N)}` symmetry-breaking classes of `q_{βJ}^{δ̇L̇}` under `∏ U(n_i) ⊂ U(2) × U(N)`. -/
abbrev SuperTBMPartitionClass (N : ℕ) : Type :=
  Nat.Partition 2 × Nat.Partition N

theorem card_superTBMPartitionClass (N : ℕ) :
    Fintype.card (SuperTBMPartitionClass N) = 2 * Fintype.card (Nat.Partition N) := by
  unfold SuperTBMPartitionClass
  rw [Fintype.card_prod, card_partition_two]

/-- **Block-Diagonal Unitary Subgroup `∏_i U(n_i)`** inside `Matrix (Σ i, Fin (n i)) (Σ i, Fin (n i)) ℂ`,
corresponding to an integer partition `(n : Fin k → ℕ)` of `N = ∑ i, n i`. -/
def blockDiagMat {k : ℕ} {n : Fin k → ℕ}
    (U : ∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) ℂ) :
    Matrix (Σ i : Fin k, Fin (n i)) (Σ i : Fin k, Fin (n i)) ℂ :=
  Matrix.of fun ⟨i, a⟩ ⟨j, b⟩ => if h : i = j then U i a (h ▸ b) else 0

theorem blockDiagMat_conjTranspose {k : ℕ} {n : Fin k → ℕ}
    (U : ∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) ℂ) :
    (blockDiagMat U)ᴴ = blockDiagMat (fun i => (U i)ᴴ) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases h : i = j
  · subst h
    simp [blockDiagMat]
  · simp [blockDiagMat, h, Ne.symm h]

theorem blockDiagMat_mul {k : ℕ} {n : Fin k → ℕ}
    (U V : ∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) ℂ) :
    blockDiagMat U * blockDiagMat V = blockDiagMat (fun i => U i * V i) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [Matrix.mul_apply, Fintype.sum_sigma]
  have hsingle : ∀ l : Fin k, l ≠ i →
      (∑ x : Fin (n l), blockDiagMat U ⟨i, a⟩ ⟨l, x⟩ * blockDiagMat V ⟨l, x⟩ ⟨j, b⟩) = 0 := by
    intro l hli
    refine Finset.sum_eq_zero fun x _ => ?_
    simp [blockDiagMat, Ne.symm hli]
  rw [Finset.sum_eq_single i (fun l _ hli => hsingle l hli) (fun hi => absurd (Finset.mem_univ i) hi)]
  by_cases hij : i = j
  · subst hij
    simp [blockDiagMat, Matrix.mul_apply]
  · simp [blockDiagMat, hij]

theorem blockDiagMat_one {k : ℕ} {n : Fin k → ℕ} :
    blockDiagMat (fun i : Fin k => (1 : Matrix (Fin (n i)) (Fin (n i)) ℂ)) = 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases h : i = j
  · subst h
    simp [blockDiagMat, Matrix.one_apply]
  · simp [blockDiagMat, h, Matrix.one_apply]

theorem blockDiagMat_mem_unitary {k : ℕ} {n : Fin k → ℕ}
    (U : ∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) ℂ)
    (hU : ∀ i : Fin k, U i ∈ unitary (Matrix (Fin (n i)) (Fin (n i)) ℂ)) :
    blockDiagMat U ∈ unitary (Matrix (Σ i : Fin k, Fin (n i)) (Σ i : Fin k, Fin (n i)) ℂ) := by
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, blockDiagMat_conjTranspose,
    blockDiagMat_mul, blockDiagMat_mul]
  have hL : (fun i => (U i)ᴴ * U i) = fun i => 1 := funext fun i => by
    have hi := (Unitary.mem_iff.mp (hU i)).1
    simpa [Matrix.star_eq_conjTranspose] using hi
  have hR : (fun i => U i * (U i)ᴴ) = fun i => 1 := funext fun i => by
    have hi := (Unitary.mem_iff.mp (hU i)).2
    simpa [Matrix.star_eq_conjTranspose] using hi
  rw [hR, hL, blockDiagMat_one]
  exact ⟨rfl, rfl⟩

/-- **Subgroup Embedding `∏_i U(n_i) ⊂ U(2) × U(N) ⊂ U(2N)` (Eq. 7.15)**:
Given any partition sizes `n : Fin k → ℕ` with equivalence `e : (Σ i, Fin (n i)) ≃ Fin N`
(witnessing `∑ i, n i = N`), block-diagonal unitaries `U_i ∈ U(n_i)` embed into `U(N)`, and
their Kronecker product with any `U₂ ∈ U(2)` embeds into `U(Fin 2 × Fin N)`. -/
theorem blockDiag_kronecker_mem_unitary {N k : ℕ} {n : Fin k → ℕ}
    (e : Fin N ≃ (Σ i : Fin k, Fin (n i)))
    (U₂ : Matrix (Fin 2) (Fin 2) ℂ) (hU₂ : U₂ ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ))
    (U : ∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) ℂ)
    (hU : ∀ i : Fin k, U i ∈ unitary (Matrix (Fin (n i)) (Fin (n i)) ℂ)) :
    (U₂ ⊗ₖ ((blockDiagMat U).submatrix e e)) ∈
      unitary (Matrix (Fin 2 × Fin N) (Fin 2 × Fin N) ℂ) := by
  apply Matrix.kronecker_mem_unitary hU₂
  rw [Matrix.submatrix_equiv_mem_unitary]
  exact blockDiagMat_mem_unitary U hU

end PartitionClassification

end InfoGeometry.SuperGrassmannian.DrissiSaidiSuperTBMFeshbachTopology
