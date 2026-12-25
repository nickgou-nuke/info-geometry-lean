/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Algebra.BlockSchurFactorization
import InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare
import InfoGeometry.Canonical.Berezinian
import InfoGeometry.Canonical.BerezinianSuperBarrierBridge
import InfoGeometry.Nuclear.CoreClusterPatchMultiplet
import InfoGeometry.Nuclear.FeshbachSchurTripotentBridge
import InfoGeometry.Nuclear.FiveGradedTransferSumRules
import InfoGeometry.Nuclear.GdrPdrDickeSuperradianceBridge
import InfoGeometry.Nuclear.HauserFeshbachStatisticalDecayBridge
import InfoGeometry.Physics.NuclearFeshbachReduction
import InfoGeometry.Physics.NuclearFeshbachSymmetry
import InfoGeometry.Singular.Drazin
import InfoGeometry.Singular.SchurDrazinMoorePenrose
import InfoGeometry.SuperGrassmannian.OrthosymplecticSupermatrixBerezinian
import InfoGeometry.SuperGrassmannian.TripotentTransferSelectionBridge
import Mathlib.Analysis.Complex.Norm
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Feshbach Unified Theory of Nuclear Structure and Reactions on `TripotentFrame`

Unifies Herman Feshbach's $P + Q = 1$ continuum coupling theory (1958) with the 5-graded
`TripotentFrame` super-Grassmannian algebra, Schur-complement / Berezinian / Drazin Bruhat
threshold horizons, partial decay widths, pair preformation, CRC/CCBA closure, and
Pauli/isospin selection rules by directly composing the repository's canonical owners:

1. **`TripotentFrame` ↔ Feshbach $P + Q = 1$ Bridge**:
   - Doorway partition `Q_F = F.P0`, `P_F = F.Pp + F.Pm` (`H_QP/H_PQ` in `gradeP1 ⊕ gradeM1`,
     `H_PP` holding `gradeP2 + gradeM2`) and core-bound partition `Q_F = F.Pm`,
     `P_F = F.Pp + F.P0` (`H_PQ` in `gradeP1 + gradeP2`), lifted to `NuclearFeshbachReduction`.
   - Split `(Re, Im)` level shift `Δ(E)` + positive-semidefinite escape width
     `Γ(E) = H_PQᵀ Γ_P(E) H_PQ` with open-channel trace additivity.
2. **$\mathcal{H}_{\mathrm{eff}}(E)$ = Schur Complement & Bruhat Horizons (Berezinian / Drazin)**:
   - Block determinant factorization `det M(E) = det(H_eff(E) - E I_Q) * det D_PP(E)` and
     Berezinian square identity `Ber(M(E)) * (det D_PP(E))^2 = det M(E)`.
   - Bruhat threshold horizons `det D_PP(E_thr) = 0`: non-invertibility of `D_PP(E_thr)`,
     threshold kernel mode, sign flip of `det D_PP(E)` and `det(H_eff(E) - E I_Q)` across
     simple thresholds without a sign flip of `Ber(M(E))` (double pole `(E_thr - E)^{-2}`).
   - Index-1 Drazin–Schur regularization: orthogonal projectors `Π_open = D_PP D_PP^D` and
     `Π_thr = 1 - Π_open`, kernel annihilation `D_PP Π_thr = 0`, threshold decoupling in
     `H_eff^Drazin(E_thr)`, and algebraic symmetric principal-value pole cancellation.
3. **Partial Decay Widths, Preformation, CRC/CCBA, & Selection Rules**:
   - Nonnegativity, Wigner single-particle bound, and Macfarlane–French sum rule for
     `Γ_{p/n} = 2 P_ℓ γ_W² S`.
   - `gradeP2` α-cluster preformation `P_pp * P_nn * O_shape² ∈ [0, 1]`.
   - `gradeP1 * gradeP1 = gradeP2` sequential-vs-direct CRC closure, coherent interference,
     `P₁₂ = -1` vanishing of `S(³He, p)` on $T=1$ `⁶⁶As(9⁺₄)`, and Hauser–Feshbach scaling.
4. **Concrete Rational (`ℚ` / `ℝ`) Certificates**:
   - Exact `Fin 2 ⊕ Fin 2` Bruhat–Drazin matrix witness (`E_thr = 2`) with block Schur
     factorization, cross-threshold sign flip vs Berezinian double pole, index-1 Drazin–Schur
     regularization, and symmetric principal-value pole cancellation.
   - Exact `⁶⁵Ge(9/2⁺_{1..4})`, `⁶⁶As(9⁺_{1..4})`, and `⁶⁶Ge(0⁺_{1..4})` spectroscopic/energy
     certificates.

Note on upstream owners: `InfoGeometry.Nuclear.FeshbachSchurBruhatHorizon` and
`InfoGeometry.SuperGrassmannian.FiveGradedSuperGrassmannianMirrorISB` currently fail to build
upstream in this repository (leaving no `.olean`), so this module imports and composes
`InfoGeometry.Nuclear.FeshbachSchurTripotentBridge` directly alongside the other 14 built owners.
-/

set_option autoImplicit false

namespace InfoGeometry.Nuclear.FeshbachTripotentUnifiedTheory

open scoped BigOperators Matrix
open InfoGeometry.Algebra.BlockSchurFactorization
open InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare
open InfoGeometry.SuperGrassmannian.TripotentTransferSelectionBridge
open InfoGeometry.Nuclear.CoreClusterPatchMultiplet
open InfoGeometry.Nuclear.FeshbachSchurTripotentBridge
open InfoGeometry.Nuclear.FiveGradedTransferSumRules
open InfoGeometry.Nuclear.GdrPdrDickeSuperradianceBridge
open InfoGeometry.Nuclear.HauserFeshbachStatisticalDecayBridge
open InfoGeometry.Physics.NuclearFeshbachReduction
open InfoGeometry.Physics.NuclearFeshbachSymmetry
open InfoGeometry.Singular.Drazin
open InfoGeometry.Singular.SchurDrazinMoorePenrose
open InfoGeometry.Canonical.Berezinian
open InfoGeometry.Canonical.BerezinianSuperBarrierBridge
open InfoGeometry.SuperGrassmannian.OrthosymplecticSupermatrixBerezinian

/-! ## Section 1: `TripotentFrame` ↔ Feshbach `P + Q = 1` Bridge -/

section TripotentFeshbachBridge

section RingAlgebra

variable {A : Type*} [Ring A]

/-- Complementary continuum projector `P_doorway = F.Pp + F.Pm` for `Q_F = F.P0`. -/
def doorwayComplement (F : TripotentFrame A) : A := F.Pp + F.Pm

/-- Complementary transfer/continuum projector `P_core = F.Pp + F.P0` for `Q_F = F.Pm`. -/
def coreComplement (F : TripotentFrame A) : A := F.Pp + F.P0

/-- **Doorway `P + Q = 1` Partition (`Q_F = F.P0`, `P_F = F.Pp + F.Pm`)**:
`F.P0` and `F.Pp + F.Pm` form complementary orthogonal idempotents summing to `1`. -/
theorem tripotent_doorway_partition (F : TripotentFrame A) :
    F.P0 + doorwayComplement F = 1 ∧
    1 - F.P0 = doorwayComplement F ∧
    doorwayComplement F * doorwayComplement F = doorwayComplement F ∧
    doorwayComplement F * F.P0 = 0 ∧
    F.P0 * doorwayComplement F = 0 := by
  unfold doorwayComplement TripotentFrame.P0
  refine ⟨by noncomm_ring, by noncomm_ring, ?_, ?_, ?_⟩
  · calc (F.Pp + F.Pm) * (F.Pp + F.Pm)
        = F.Pp * F.Pp + F.Pp * F.Pm + F.Pm * F.Pp + F.Pm * F.Pm := by noncomm_ring
      _ = F.Pp + F.Pm := by rw [F.hpp, F.hpm, F.hmp, F.hmm]; abel
  · calc (F.Pp + F.Pm) * (1 - F.Pp - F.Pm)
        = F.Pp - F.Pp * F.Pp - F.Pp * F.Pm + F.Pm - F.Pm * F.Pp - F.Pm * F.Pm := by
            noncomm_ring
      _ = 0 := by rw [F.hpp, F.hpm, F.hmp, F.hmm]; noncomm_ring
  · calc (1 - F.Pp - F.Pm) * (F.Pp + F.Pm)
        = F.Pp + F.Pm - F.Pp * F.Pp - F.Pp * F.Pm - F.Pm * F.Pp - F.Pm * F.Pm := by
            noncomm_ring
      _ = 0 := by rw [F.hpp, F.hpm, F.hmp, F.hmm]; noncomm_ring

/-- **Doorway Off-Diagonal Coupling (`H_QP + H_PQ ⊆ gradeP1 ⊕ gradeM1`)**:
For `Q_F = F.P0`, the bound-continuum couplings lie strictly in the 1-nucleon grades. -/
theorem tripotent_doorway_coupling_in_gradeP1_M1 (F : TripotentFrame A) (H : A) :
    F.P0 * H * doorwayComplement F + doorwayComplement F * H * F.P0 =
      F.gradeP1 H + F.gradeM1 H := by
  unfold doorwayComplement TripotentFrame.gradeP1 TripotentFrame.gradeM1
  noncomm_ring

/-- **Doorway Continuum Block Decomposition**:
`P_doorway * H * P_doorway` carries the intra-sector diagonal parts plus the 2-nucleon pair
transfer channels `gradeP2 H + gradeM2 H`. -/
theorem tripotent_doorway_P_block_split (F : TripotentFrame A) (H : A) :
    doorwayComplement F * H * doorwayComplement F =
      F.Pp * H * F.Pp + F.Pm * H * F.Pm + F.gradeP2 H + F.gradeM2 H := by
  unfold doorwayComplement TripotentFrame.gradeP2 TripotentFrame.gradeM2
  noncomm_ring

/-- **Doorway Bound Subspace Projection**:
`F.P0 * H * F.P0` sits inside the `grade0` sector of `H`. -/
theorem tripotent_doorway_Q_block_in_grade0 (F : TripotentFrame A) (H : A) :
    F.P0 * H * F.P0 = F.P0 * F.grade0 H * F.P0 := by
  unfold TripotentFrame.grade0
  symm
  calc F.P0 * (F.Pp * H * F.Pp + F.P0 * H * F.P0 + F.Pm * H * F.Pm) * F.P0
      = (F.P0 * F.Pp) * H * (F.Pp * F.P0) + (F.P0 * F.P0) * H * (F.P0 * F.P0) +
          (F.P0 * F.Pm) * H * (F.Pm * F.P0) := by noncomm_ring
    _ = F.P0 * H * F.P0 := by
        rw [F.P0_Pp, F.Pp_P0, F.P0_idem, F.P0_Pm, F.Pm_P0]; noncomm_ring

/-- **Core-Bound (`Q_F = F.Pm`) `P + Q = 1` Partition & 1N + 2N Coupling**:
Composes `FeshbachSchurTripotentBridge` and `TripotentTransferSelectionBridge`:
`P_core * H * F.Pm` splits cleanly into `gradeP2 H + gradeP1 H * F.Pm`. -/
theorem tripotent_core_partition_and_coupling (F : TripotentFrame A) (H : A) :
    F.Pm + coreComplement F = 1 ∧
    coreComplement F * F.Pm = 0 ∧
    F.Pm * coreComplement F = 0 ∧
    coreComplement F * H * F.Pm = F.gradeP2 H + F.gradeP1 H * F.Pm ∧
    F.Pm * H * coreComplement F = F.gradeM2 H + F.Pm * F.gradeM1 H := by
  have horth := tripotent_bound_continuum_orthogonality F
  have hsplit := tripotent_continuum_coupling_split F H
  have h1n := (gradeP1_maps_Pm_to_P0 F H).1
  refine ⟨?_, horth.1, horth.2, ?_, ?_⟩
  · unfold coreComplement TripotentFrame.P0
    noncomm_ring
  · unfold coreComplement
    rw [hsplit, h1n]
  · unfold coreComplement TripotentFrame.gradeM2 TripotentFrame.gradeM1
    simp only [mul_add, ← mul_assoc, F.Pm_P0, F.hmm, zero_mul, zero_add]

end RingAlgebra

section OperatorReduction

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- **Operator Feshbach Reduction on `TripotentFrame` (`Q_F = F.P0` or `F.Pm`)**:
Instantiates `NuclearFeshbachReduction.eigen_equation_iff`, `reconstruct_eigenvector`, and
`NuclearFeshbachSymmetry.commute_effectiveHamiltonian` for any tripotent projector `Q_F`. -/
theorem tripotent_feshbach_operator_bridge
    (F : TripotentFrame (Module.End K V))
    (H R_P S : Module.End K V) (E : K)
    (hQ_idem : F.P0 * F.P0 = F.P0)
    (hQR : (1 - F.P0) * R_P = R_P)
    (hRQ : R_P * (1 - F.P0) = R_P)
    (hDR : denominator F.P0 H E * R_P = 1 - F.P0)
    (hRD : R_P * denominator F.P0 H E = 1 - F.P0)
    (hSP : Commute S F.P0) (hSH : Commute S H) :
    (∀ v : V, F.P0 v = v →
      (H (waveOperator F.P0 H R_P v) = E • waveOperator F.P0 H R_P v ↔
        effectiveHamiltonian F.P0 H R_P v = E • v)) ∧
    (∀ ψ : V, H ψ = E • ψ → waveOperator F.P0 H R_P (F.P0 ψ) = ψ) ∧
    Commute S (effectiveHamiltonian F.P0 H R_P) := by
  have hSR : Commute S R_P :=
    commute_resolvent F.P0 H R_P S E hSP hSH hQR hRQ hRD hDR
  exact ⟨fun v hv => eigen_equation_iff F.P0 H R_P E hQR hDR v hv,
    fun ψ hψ => reconstruct_eigenvector F.P0 H R_P E hQ_idem hRQ hRD ψ hψ,
    commute_effectiveHamiltonian F.P0 H R_P S hSP hSH hSR⟩

/-- Self-adjointness of `effectiveHamiltonian` on `TripotentFrame` when `F.Pp`, `F.Pm`, `H`, `E`
are self-adjoint (via `NuclearFeshbachSymmetry.effectiveHamiltonian_star`). -/
theorem tripotent_feshbach_effective_star
    [StarRing K] [StarRing (Module.End K V)] [StarModule K (Module.End K V)]
    (F : TripotentFrame (Module.End K V))
    (H R_P : Module.End K V) (E : K)
    (hPp : star F.Pp = F.Pp) (hPm : star F.Pm = F.Pm)
    (hH : star H = H) (hE : star E = E)
    (hQR : (1 - F.P0) * R_P = R_P)
    (hDR : denominator F.P0 H E * R_P = 1 - F.P0) :
    star (effectiveHamiltonian F.P0 H R_P) = effectiveHamiltonian F.P0 H R_P := by
  have hP0 : star F.P0 = F.P0 := by
    unfold TripotentFrame.P0
    simp only [star_sub, star_one, hPp, hPm]
  exact effectiveHamiltonian_star F.P0 H R_P E hP0 hH hE hQR hDR

end OperatorReduction

section LevelShiftAndEscapeWidth

/-- Split `(Re, Im)` Feshbach level shift `Δ(E) = H_QP * Δ_P(E) * H_PQ` and
escape width `Γ(E) = H_QP * Γ_P(E) * H_PQ` over `ℝ`. -/
def feshbachLevelShift {q p : Type*} [Fintype p]
    (H_QP : Matrix q p ℝ) (Delta_P : Matrix p p ℝ)
    (H_PQ : Matrix p q ℝ) : Matrix q q ℝ :=
  H_QP * Delta_P * H_PQ

def feshbachEscapeWidth {q p : Type*} [Fintype p]
    (H_QP : Matrix q p ℝ) (Gamma_P : Matrix p p ℝ)
    (H_PQ : Matrix p q ℝ) : Matrix q q ℝ :=
  H_QP * Gamma_P * H_PQ

/-- **Complex Level-Shift + Escape-Width Splitting**:
With `R_P = Δ_P - (i/2) • Γ_P` (equivalently `G_PP = -Δ_P + (i/2) • Γ_P` in
`feshbachEffectiveH`), `H_eff = (H_QQ + H_QP Δ_P H_PQ) - (i/2) • (H_QP Γ_P H_PQ)`,
and both pieces are Hermitian whenever `H_QQ`, `Δ_P`, `Γ_P` are Hermitian and `H_PQ = H_QPᴴ`. -/
theorem feshbach_complex_shift_width_splitting {q p : Type*} [Fintype p]
    (H_QQ : Matrix q q ℂ) (H_QP : Matrix q p ℂ)
    (Delta_P Gamma_P : Matrix p p ℂ)
    (hQQ : H_QQᴴ = H_QQ) (hDelta : Delta_Pᴴ = Delta_P) (hGamma : Gamma_Pᴴ = Gamma_P) :
    feshbachEffectiveH H_QQ H_QP (-Delta_P + (Complex.I / 2) • Gamma_P) H_QPᴴ =
      (H_QQ - H_QP * (-Delta_P) * H_QPᴴ) - (Complex.I / 2) • (H_QP * Gamma_P * H_QPᴴ) ∧
    (H_QQ - H_QP * (-Delta_P) * H_QPᴴ)ᴴ = H_QQ - H_QP * (-Delta_P) * H_QPᴴ ∧
    (H_QP * Gamma_P * H_QPᴴ)ᴴ = H_QP * Gamma_P * H_QPᴴ := by
  have hneg : (-Delta_P)ᴴ = -Delta_P := by simp [hDelta]
  refine ⟨?_, ?_, ?_⟩
  · unfold feshbachEffectiveH
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    abel
  · simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hQQ, hneg, Matrix.mul_assoc]
  · simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hGamma, Matrix.mul_assoc]

/-- **Positive Semidefiniteness of the Feshbach Escape Width**:
For real symmetric coupling `H_QP = H_PQᵀ` and any positive-semidefinite continuum width
matrix `Γ_P ⪰ 0`, `Γ(E) = H_PQᵀ * Γ_P * H_PQ` is positive semidefinite. -/
theorem feshbach_escape_width_psd {q p : Type*} [Fintype q] [Fintype p]
    (H_PQ : Matrix p q ℝ) (Gamma_P : Matrix p p ℝ)
    (hGamma : ∀ y : p → ℝ, 0 ≤ dotProduct y (Gamma_P.mulVec y))
    (x : q → ℝ) :
    0 ≤ dotProduct x ((feshbachEscapeWidth H_PQᵀ Gamma_P H_PQ).mulVec x) := by
  unfold feshbachEscapeWidth
  have hrewrite :
      dotProduct x ((H_PQᵀ * Gamma_P * H_PQ).mulVec x) =
        dotProduct (H_PQ.mulVec x) (Gamma_P.mulVec (H_PQ.mulVec x)) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [hrewrite]
  exact hGamma (H_PQ.mulVec x)

/-- For diagonal continuum channel penetrabilities `D k ≥ 0`, `feshbachEscapeWidth` is positive
semidefinite as a sum of weighted squared amplitudes `∑ k, D k * (H_PQ *ᵥ x) k ^ 2`. -/
theorem feshbach_diagonal_escape_width_psd {q p : Type*} [Fintype q] [Fintype p] [DecidableEq p]
    (H_PQ : Matrix p q ℝ) (D : p → ℝ) (hD : ∀ k, 0 ≤ D k) (x : q → ℝ) :
    0 ≤ dotProduct x ((feshbachEscapeWidth H_PQᵀ (Matrix.diagonal D) H_PQ).mulVec x) := by
  apply feshbach_escape_width_psd H_PQ (Matrix.diagonal D)
  intro y
  simp only [dotProduct, Matrix.mulVec_diagonal]
  exact Finset.sum_nonneg fun k _ => by
    rw [← mul_assoc, mul_comm (y k) (D k), mul_assoc]
    exact mul_nonneg (hD k) (mul_self_nonneg (y k))

/-- **Weinstein–Aronszajn Bound–Continuum Duality**:
Determinant of the `Q`-space doorway resolvent equals the `P`-space channel determinant. -/
theorem feshbach_weinstein_aronszajn_duality {q p R : Type*}
    [Fintype q] [Fintype p] [DecidableEq q] [DecidableEq p] [CommRing R]
    (H_QP : Matrix q p R) (H_PQ : Matrix p q R) (G_PP : Matrix p p R) :
    (1 + (H_QP * G_PP) * H_PQ).det = (1 + H_PQ * (H_QP * G_PP)).det :=
  Matrix.det_one_add_mul_comm (H_QP * G_PP) H_PQ

/-- **Channel Trace Additivity of Escape Width**:
Decomposing `Γ_P(E) = ∑ c, Γ_{P,c}(E)` across open reaction channels yields exact linear
additivity of `Γ(E)` and `Tr Γ(E)`. -/
theorem feshbach_escape_width_channel_trace_add {q p C : Type*}
    [Fintype q] [Fintype p] [Fintype C] (H_QP : Matrix q p ℝ) (H_PQ : Matrix p q ℝ)
    (Gamma_c : C → Matrix p p ℝ) :
    feshbachEscapeWidth H_QP (∑ c : C, Gamma_c c) H_PQ =
      ∑ c : C, feshbachEscapeWidth H_QP (Gamma_c c) H_PQ ∧
    (feshbachEscapeWidth H_QP (∑ c : C, Gamma_c c) H_PQ).trace =
      ∑ c : C, (feshbachEscapeWidth H_QP (Gamma_c c) H_PQ).trace := by
  have hmat :
      feshbachEscapeWidth H_QP (∑ c : C, Gamma_c c) H_PQ =
        ∑ c : C, feshbachEscapeWidth H_QP (Gamma_c c) H_PQ := by
    unfold feshbachEscapeWidth
    rw [Matrix.mul_sum, Matrix.sum_mul]
  refine ⟨hmat, ?_⟩
  rw [hmat, Matrix.trace_sum]

/-- **Dicke Rank-1 Superradiant Doorway Width Bridge**:
Composes `GdrPdrDickeSuperradianceBridge` (`rank1WidthMat`,
`auerbach_zelevinsky_width_trace_conservation`, `auerbach_zelevinsky_superradiant_width`,
`auerbach_zelevinsky_subradiant_zero_width`): for a rank-1 continuum doorway coupling
`H_QP i _ = v i`, `feshbachEscapeWidth H_QP !![γ] H_QPᵀ` equals `Matrix.of (rank1WidthMat γ v)`,
concentrates trace `γ ∑ v_i²` in `v`, and traps all orthogonal states `w ⟂ v` at zero width. -/
theorem feshbach_dicke_rank1_width_superradiance {n : ℕ} (γ : ℝ) (v : Fin n → ℝ) :
    let H_QP : Matrix (Fin n) (Fin 1) ℝ := Matrix.of (fun i _ => v i)
    let W := feshbachEscapeWidth H_QP !![γ] H_QPᵀ
    (∀ i j, W i j = rank1WidthMat γ v i j) ∧
    W.trace = γ * ∑ i : Fin n, v i ^ 2 ∧
    (∀ i : Fin n, W.mulVec v i = (γ * ∑ j : Fin n, v j ^ 2) * v i) ∧
    (∀ w : Fin n → ℝ, (∑ j : Fin n, v j * w j = 0) → ∀ i : Fin n, W.mulVec w i = 0) := by
  intro H_QP W
  have hW : ∀ i j, W i j = rank1WidthMat γ v i j := by
    intro i j
    simp only [W, feshbachEscapeWidth, H_QP, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero, rank1WidthMat]
    ring
  refine ⟨hW, ?_, ?_, ?_⟩
  · calc W.trace = ∑ i : Fin n, W i i := rfl
      _ = ∑ i : Fin n, rank1WidthMat γ v i i := Finset.sum_congr rfl fun i _ => hW i i
      _ = γ * ∑ i : Fin n, v i ^ 2 := auerbach_zelevinsky_width_trace_conservation γ v
  · intro i
    calc W.mulVec v i = ∑ j : Fin n, W i j * v j := rfl
      _ = ∑ j : Fin n, rank1WidthMat γ v i j * v j :=
          Finset.sum_congr rfl fun j _ => by rw [hW i j]
      _ = (γ * ∑ j : Fin n, v j ^ 2) * v i := auerbach_zelevinsky_superradiant_width γ v i
  · intro w hw i
    calc W.mulVec w i = ∑ j : Fin n, W i j * w j := rfl
      _ = ∑ j : Fin n, rank1WidthMat γ v i j * w j :=
          Finset.sum_congr rfl fun j _ => by rw [hW i j]
      _ = 0 := auerbach_zelevinsky_subradiant_zero_width γ v w hw i

end LevelShiftAndEscapeWidth

end TripotentFeshbachBridge

/-! ## Section 2: `H_eff(E)` = Schur Complement & Bruhat Horizons (Berezinian / Drazin) -/

section SchurBruhatBerezinianDrazin

section BlockSchurAndBerezinian

variable {q p R : Type*} [Fintype q] [Fintype p] [DecidableEq q] [DecidableEq p]

/-- Full `(q ⊕ p)` coupled-channel Feshbach pencil `M(E) = fromBlocks (H_QQ - E I) H_QP H_PQ (H_PP - E I)`. -/
def feshbachPencil [CommRing R]
    (H_QQ : Matrix q q R) (H_QP : Matrix q p R)
    (H_PQ : Matrix p q R) (H_PP : Matrix p p R) (E : R) :
    Matrix (q ⊕ p) (q ⊕ p) R :=
  Matrix.fromBlocks (H_QQ - E • (1 : Matrix q q R)) H_QP H_PQ (H_PP - E • (1 : Matrix p p R))

/-- **Feshbach Schur-Complement & Block Determinant Factorization**:
Composes `FeshbachSchurTripotentBridge.feshbach_det_eq_schur_mul_P` (and
`BlockSchurFactorization.det_fromBlocks_eq_schur_mul_det`) for any two-sided inverse `R_PP`
of `D_PP(E) = H_PP - E • 1`. -/
theorem feshbachPencil_det_factor [CommRing R]
    (H_QQ : Matrix q q R) (H_QP : Matrix q p R)
    (H_PQ : Matrix p q R) (H_PP : Matrix p p R) (E : R)
    (R_PP : Matrix p p R)
    (hL : R_PP * (H_PP - E • (1 : Matrix p p R)) = 1)
    (hR : (H_PP - E • (1 : Matrix p p R)) * R_PP = 1) :
    (feshbachPencil H_QQ H_QP H_PQ H_PP E).det =
      (feshbachEffectiveH H_QQ H_QP R_PP H_PQ - E • (1 : Matrix q q R)).det *
        (H_PP - E • (1 : Matrix p p R)).det := by
  have hdet := feshbach_det_eq_schur_mul_P
    (H_QQ - E • (1 : Matrix q q R)) H_QP H_PQ (H_PP - E • (1 : Matrix p p R)) R_PP hL hR
  have hschur :
      feshbachEffectiveH (H_QQ - E • (1 : Matrix q q R)) H_QP R_PP H_PQ =
        feshbachEffectiveH H_QQ H_QP R_PP H_PQ - E • (1 : Matrix q q R) := by
    unfold feshbachEffectiveH
    rw [sub_right_comm]
  simpa only [feshbachPencil, hschur] using hdet

/-- **Ordered Block-Schur Factorization of `feshbachPencil` (`BlockSchurFactorization`)**:
Directly composes `BlockSchurFactorization.fromBlocks_eq_ordered_schur` and
`BlockSchurFactorization.det_fromBlocks_eq_schur_mul_det` for any two-sided inverse `R_PP`. -/
theorem feshbachPencil_eq_ordered_schur_and_det [CommRing R]
    (H_QQ : Matrix q q R) (H_QP : Matrix q p R)
    (H_PQ : Matrix p q R) (H_PP : Matrix p p R) (E : R)
    (R_PP : Matrix p p R)
    (hL : R_PP * (H_PP - E • (1 : Matrix p p R)) = 1)
    (hR : (H_PP - E • (1 : Matrix p p R)) * R_PP = 1) :
    feshbachPencil H_QQ H_QP H_PQ H_PP E =
      Matrix.fromBlocks (1 : Matrix q q R) (H_QP * R_PP) 0 (1 : Matrix p p R) *
        Matrix.fromBlocks (feshbachEffectiveH H_QQ H_QP R_PP H_PQ - E • (1 : Matrix q q R))
          0 0 (H_PP - E • (1 : Matrix p p R)) *
        Matrix.fromBlocks (1 : Matrix q q R) 0 (R_PP * H_PQ) (1 : Matrix p p R) ∧
    (feshbachPencil H_QQ H_QP H_PQ H_PP E).det =
      (feshbachEffectiveH H_QQ H_QP R_PP H_PQ - E • (1 : Matrix q q R)).det *
        (H_PP - E • (1 : Matrix p p R)).det := by
  have hschur :
      (H_QQ - E • (1 : Matrix q q R)) - H_QP * R_PP * H_PQ =
        feshbachEffectiveH H_QQ H_QP R_PP H_PQ - E • (1 : Matrix q q R) := by
    unfold feshbachEffectiveH
    rw [sub_right_comm]
  have hord := fromBlocks_eq_ordered_schur
    (H_QQ - E • (1 : Matrix q q R)) H_QP H_PQ (H_PP - E • (1 : Matrix p p R)) R_PP hL hR
  have hdet := det_fromBlocks_eq_schur_mul_det
    (H_QQ - E • (1 : Matrix q q R)) H_QP H_PQ (H_PP - E • (1 : Matrix p p R)) R_PP hL hR
  rw [hschur] at hord hdet
  exact ⟨hord, hdet⟩

/-- Feshbach Berezinian ratio `Ber(M(E)) = det(H_eff(E) - E I_Q) / det(D_PP(E))` over `ℝ`. -/
noncomputable def feshbachBerezinian
    (H_QQ : Matrix q q ℝ) (H_QP : Matrix q p ℝ)
    (H_PQ : Matrix p q ℝ) (H_PP : Matrix p p ℝ) (E : ℝ)
    (R_PP : Matrix p p ℝ) : ℝ :=
  (feshbachEffectiveH H_QQ H_QP R_PP H_PQ - E • (1 : Matrix q q ℝ)).det /
    (H_PP - E • (1 : Matrix p p ℝ)).det

/-- Compatibility of `feshbachBerezinian` with `InfoGeometry.Canonical.Berezinian.ber`. -/
theorem feshbachBerezinian_eq_ber
    (H_QQ : Matrix q q ℝ) (H_QP : Matrix q p ℝ)
    (H_PQ : Matrix p q ℝ) (H_PP : Matrix p p ℝ) (E : ℝ)
    (R_PP : Matrix p p ℝ) (hD : (H_PP - E • (1 : Matrix p p ℝ)).det ≠ 0) :
    feshbachBerezinian H_QQ H_QP H_PQ H_PP E R_PP =
      ber (feshbachEffectiveH H_QQ H_QP R_PP H_PQ - E • (1 : Matrix q q ℝ)).det
        (H_PP - E • (1 : Matrix p p ℝ)).det hD :=
  rfl

/-- Compatibility of `feshbachBerezinian` with `BerezinianSuperBarrierBridge.canonicalBerezinian`
when `Q` and `P` share the same index type. -/
theorem feshbachBerezinian_eq_canonical
    (H_QQ : Matrix q q ℝ) (H_QP : Matrix q q ℝ)
    (H_PQ : Matrix q q ℝ) (H_PP : Matrix q q ℝ) (E : ℝ)
    (R_PP : Matrix q q ℝ) :
    feshbachBerezinian H_QQ H_QP H_PQ H_PP E R_PP =
      canonicalBerezinian (feshbachEffectiveH H_QQ H_QP R_PP H_PQ - E • (1 : Matrix q q ℝ))
        (H_PP - E • (1 : Matrix q q ℝ)) :=
  rfl

/-- Compatibility of `feshbachBerezinian` with `OrthosymplecticSupermatrixBerezinian.berezinianRatio`
on `(Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1)` (`OSpMat 1 1 ℝ`). -/
theorem feshbachBerezinian_eq_osp_ratio
    (H_QQ H_QP H_PQ H_PP : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) (E : ℝ)
    (R_PP : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) :
    feshbachBerezinian H_QQ H_QP H_PQ H_PP E R_PP =
      berezinianRatio (feshbachPencil H_QQ H_QP H_PQ H_PP E) R_PP := by
  unfold feshbachBerezinian berezinianRatio schurCompl feshbachEffectiveH feshbachPencil
  simp only [Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₁₂,
    Matrix.toBlocks_fromBlocks₂₁, Matrix.toBlocks_fromBlocks₂₂, sub_right_comm]

/-- **Berezinian–Determinant Square Identity**:
`Ber(M(E)) * (det D_PP(E))^2 = det M(E)` and `Ber(M(E)) = det M(E) / (det D_PP(E))^2`. -/
theorem feshbachBerezinian_mul_det_sq
    (H_QQ : Matrix q q ℝ) (H_QP : Matrix q p ℝ)
    (H_PQ : Matrix p q ℝ) (H_PP : Matrix p p ℝ) (E : ℝ)
    (R_PP : Matrix p p ℝ)
    (hL : R_PP * (H_PP - E • (1 : Matrix p p ℝ)) = 1)
    (hR : (H_PP - E • (1 : Matrix p p ℝ)) * R_PP = 1)
    (hD : (H_PP - E • (1 : Matrix p p ℝ)).det ≠ 0) :
    feshbachBerezinian H_QQ H_QP H_PQ H_PP E R_PP *
        (H_PP - E • (1 : Matrix p p ℝ)).det ^ 2 =
      (feshbachPencil H_QQ H_QP H_PQ H_PP E).det ∧
    feshbachBerezinian H_QQ H_QP H_PQ H_PP E R_PP =
      (feshbachPencil H_QQ H_QP H_PQ H_PP E).det /
        (H_PP - E • (1 : Matrix p p ℝ)).det ^ 2 := by
  have hdet := feshbachPencil_det_factor H_QQ H_QP H_PQ H_PP E R_PP hL hR
  unfold feshbachBerezinian
  have hprod :
      ((feshbachEffectiveH H_QQ H_QP R_PP H_PQ - E • (1 : Matrix q q ℝ)).det /
          (H_PP - E • (1 : Matrix p p ℝ)).det) *
        (H_PP - E • (1 : Matrix p p ℝ)).det ^ 2 =
      (feshbachPencil H_QQ H_QP H_PQ H_PP E).det := by
    rw [hdet]
    field_simp [hD]
  refine ⟨hprod, ?_⟩
  have hD2 : (H_PP - E • (1 : Matrix p p ℝ)).det ^ 2 ≠ 0 := pow_ne_zero 2 hD
  exact (eq_div_iff hD2).mpr hprod

end BlockSchurAndBerezinian

section BruhatThresholdHorizons

variable {q p : Type*} [Fintype q] [Fintype p] [DecidableEq q] [DecidableEq p]

/-- A Feshbach–Bruhat scattering threshold horizon occurs at `E_thr` when `det(H_PP - E_thr I) = 0`. -/
def IsBruhatThresholdHorizon {R : Type*} [CommRing R]
    (H_PP : Matrix p p R) (E_thr : R) : Prop :=
  (H_PP - E_thr • (1 : Matrix p p R)).det = 0

/-- **Bruhat Horizon Non-Invertibility & Threshold Mode**:
At a Bruhat horizon `det(D_PP(E_thr)) = 0`, `D_PP(E_thr)` has no two-sided (or left) inverse,
and over a field `K` admits a nonzero threshold state `v ≠ 0` in `ker(H_PP - E_thr I)`. -/
theorem bruhat_horizon_noninvertible {R : Type*} [CommRing R] [Nontrivial R]
    (H_PP : Matrix p p R) (E_thr : R)
    (h_thr : IsBruhatThresholdHorizon H_PP E_thr) :
    ¬ ∃ R_PP : Matrix p p R, R_PP * (H_PP - E_thr • (1 : Matrix p p R)) = 1 := by
  rintro ⟨R_PP, hL⟩
  have h1 := congrArg Matrix.det hL
  rw [Matrix.det_mul, h_thr, mul_zero, Matrix.det_one] at h1
  exact zero_ne_one h1

theorem bruhat_horizon_exists_kernel_mode {K : Type*} [Field K]
    (H_PP : Matrix p p K) (E_thr : K) :
    IsBruhatThresholdHorizon H_PP E_thr ↔
      ∃ v : p → K, v ≠ 0 ∧ (H_PP - E_thr • (1 : Matrix p p K)).mulVec v = 0 :=
  Matrix.exists_mulVec_eq_zero_iff.symm

/-- **Simple-Threshold Sign Flip vs. Berezinian Double-Pole Invariance**:
Across any threshold where `det M(E₁)` and `det M(E₂)` keep the same strict sign (`det M₁ * det M₂ > 0`)
while `det D_PP` flips sign (`det D₁ * det D₂ < 0`), `det(H_eff(E) - E I_Q)` flips sign whereas
`feshbachBerezinian` keeps constant sign (`> 0` product) and scales as `(det D_PP(E))⁻¹²`. -/
theorem bruhat_threshold_sign_flip_vs_berezinian_double_pole
    (H_QQ : Matrix q q ℝ) (H_QP : Matrix q p ℝ)
    (H_PQ : Matrix p q ℝ) (H_PP : Matrix p p ℝ)
    (E₁ E₂ : ℝ) (R₁ R₂ : Matrix p p ℝ)
    (hL₁ : R₁ * (H_PP - E₁ • (1 : Matrix p p ℝ)) = 1)
    (hR₁ : (H_PP - E₁ • (1 : Matrix p p ℝ)) * R₁ = 1)
    (hL₂ : R₂ * (H_PP - E₂ • (1 : Matrix p p ℝ)) = 1)
    (hR₂ : (H_PP - E₂ • (1 : Matrix p p ℝ)) * R₂ = 1)
    (hD_flip : (H_PP - E₁ • (1 : Matrix p p ℝ)).det *
      (H_PP - E₂ • (1 : Matrix p p ℝ)).det < 0)
    (hM_same : 0 < (feshbachPencil H_QQ H_QP H_PQ H_PP E₁).det *
      (feshbachPencil H_QQ H_QP H_PQ H_PP E₂).det) :
    (feshbachEffectiveH H_QQ H_QP R₁ H_PQ - E₁ • (1 : Matrix q q ℝ)).det *
        (feshbachEffectiveH H_QQ H_QP R₂ H_PQ - E₂ • (1 : Matrix q q ℝ)).det < 0 ∧
      0 < feshbachBerezinian H_QQ H_QP H_PQ H_PP E₁ R₁ *
        feshbachBerezinian H_QQ H_QP H_PQ H_PP E₂ R₂ := by
  have hD₁ : (H_PP - E₁ • (1 : Matrix p p ℝ)).det ≠ 0 := fun h => by
    rw [h, zero_mul] at hD_flip; exact lt_irrefl 0 hD_flip
  have hD₂ : (H_PP - E₂ • (1 : Matrix p p ℝ)).det ≠ 0 := fun h => by
    rw [h, mul_zero] at hD_flip; exact lt_irrefl 0 hD_flip
  have hf₁ := feshbachPencil_det_factor H_QQ H_QP H_PQ H_PP E₁ R₁ hL₁ hR₁
  have hf₂ := feshbachPencil_det_factor H_QQ H_QP H_PQ H_PP E₂ R₂ hL₂ hR₂
  have hber₁ := (feshbachBerezinian_mul_det_sq H_QQ H_QP H_PQ H_PP E₁ R₁ hL₁ hR₁ hD₁).2
  have hber₂ := (feshbachBerezinian_mul_det_sq H_QQ H_QP H_PQ H_PP E₂ R₂ hL₂ hR₂ hD₂).2
  set s₁ := (feshbachEffectiveH H_QQ H_QP R₁ H_PQ - E₁ • (1 : Matrix q q ℝ)).det
  set s₂ := (feshbachEffectiveH H_QQ H_QP R₂ H_PQ - E₂ • (1 : Matrix q q ℝ)).det
  set d₁ := (H_PP - E₁ • (1 : Matrix p p ℝ)).det
  set d₂ := (H_PP - E₂ • (1 : Matrix p p ℝ)).det
  set m₁ := (feshbachPencil H_QQ H_QP H_PQ H_PP E₁).det
  set m₂ := (feshbachPencil H_QQ H_QP H_PQ H_PP E₂).det
  constructor
  · have hm : m₁ * m₂ = (s₁ * s₂) * (d₁ * d₂) := by
      rw [hf₁, hf₂]
      ring
    have hprod_pos : 0 < (s₁ * s₂) * (d₁ * d₂) := hm ▸ hM_same
    by_contra hnonneg
    push Not at hnonneg
    have : (s₁ * s₂) * (d₁ * d₂) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hnonneg hD_flip.le
    linarith
  · rw [hber₁, hber₂, div_mul_div_comm]
    have hden_pos : 0 < d₁ ^ 2 * d₂ ^ 2 := mul_pos (sq_pos_of_ne_zero hD₁) (sq_pos_of_ne_zero hD₂)
    exact div_pos hM_same hden_pos

end BruhatThresholdHorizons

section DrazinSchurRegularization

section AbstractRing

variable {A : Type*} [Ring A]

/-- Open-channel Drazin projector `Π_open = D_PP * D_PP^D`. -/
def openChannelProj (D_PP D_PP_D : A) : A := D_PP * D_PP_D

/-- Bruhat threshold-horizon kernel projector `Π_thr = 1 - D_PP * D_PP^D`. -/
def thresholdHorizonProj (D_PP D_PP_D : A) : A := 1 - D_PP * D_PP_D

/-- **Index-1 Drazin–Schur Projector Decomposition**:
For any index-1 Drazin pair `(D_PP, D_PP^D)`, `Π_open` and `Π_thr` are complementary
orthogonal idempotents, `D_PP` and `D_PP^D` vanish identically on `Π_thr`, and the
Drazin–Schur residue `drazinResidueBlock D_PP D_PP_D` vanishes identically. -/
theorem drazin_index1_projector_split (D_PP D_PP_D : A)
    (hD : IsDrazinInverse D_PP D_PP_D 1) :
    openChannelProj D_PP D_PP_D * openChannelProj D_PP D_PP_D = openChannelProj D_PP D_PP_D ∧
    thresholdHorizonProj D_PP D_PP_D * thresholdHorizonProj D_PP D_PP_D =
      thresholdHorizonProj D_PP D_PP_D ∧
    openChannelProj D_PP D_PP_D * thresholdHorizonProj D_PP D_PP_D = 0 ∧
    thresholdHorizonProj D_PP D_PP_D * openChannelProj D_PP D_PP_D = 0 ∧
    D_PP * thresholdHorizonProj D_PP D_PP_D = 0 ∧
    thresholdHorizonProj D_PP D_PP_D * D_PP = 0 ∧
    D_PP_D * thresholdHorizonProj D_PP D_PP_D = 0 ∧
    thresholdHorizonProj D_PP D_PP_D * D_PP_D = 0 ∧
    drazinResidueBlock D_PP D_PP_D = 0 := by
  have h1 : D_PP * D_PP_D * D_PP = D_PP := by
    have hp := hD.pow_eq_pow_succ_mul
    rw [pow_one, show (1 + 1 : ℕ) = 2 from rfl, pow_two] at hp
    calc D_PP * D_PP_D * D_PP = D_PP * (D_PP_D * D_PP) := by noncomm_ring
      _ = D_PP * (D_PP * D_PP_D) := by rw [hD.comm]
      _ = (D_PP * D_PP) * D_PP_D := by noncomm_ring
      _ = D_PP := hp.symm
  have hP_idem : openChannelProj D_PP D_PP_D * openChannelProj D_PP D_PP_D =
      openChannelProj D_PP D_PP_D := by
    unfold openChannelProj
    exact drazin_projector_idempotent' hD
  have hP_idem' : (D_PP * D_PP_D) * (D_PP * D_PP_D) = D_PP * D_PP_D := hP_idem
  have hQ_idem : thresholdHorizonProj D_PP D_PP_D * thresholdHorizonProj D_PP D_PP_D =
      thresholdHorizonProj D_PP D_PP_D := by
    unfold thresholdHorizonProj
    calc (1 - D_PP * D_PP_D) * (1 - D_PP * D_PP_D)
        = 1 - 2 * (D_PP * D_PP_D) + (D_PP * D_PP_D) * (D_PP * D_PP_D) := by noncomm_ring
      _ = 1 - D_PP * D_PP_D := by rw [hP_idem']; noncomm_ring
  have hPQ : openChannelProj D_PP D_PP_D * thresholdHorizonProj D_PP D_PP_D = 0 := by
    unfold openChannelProj thresholdHorizonProj
    calc (D_PP * D_PP_D) * (1 - D_PP * D_PP_D)
        = D_PP * D_PP_D - (D_PP * D_PP_D) * (D_PP * D_PP_D) := by noncomm_ring
      _ = 0 := by rw [hP_idem', sub_self]
  have hQP : thresholdHorizonProj D_PP D_PP_D * openChannelProj D_PP D_PP_D = 0 := by
    unfold openChannelProj thresholdHorizonProj
    calc (1 - D_PP * D_PP_D) * (D_PP * D_PP_D)
        = D_PP * D_PP_D - (D_PP * D_PP_D) * (D_PP * D_PP_D) := by noncomm_ring
      _ = 0 := by rw [hP_idem', sub_self]
  have hAQ : D_PP * thresholdHorizonProj D_PP D_PP_D = 0 := by
    unfold thresholdHorizonProj
    calc D_PP * (1 - D_PP * D_PP_D) = D_PP - D_PP * (D_PP * D_PP_D) := by noncomm_ring
      _ = D_PP - D_PP * (D_PP_D * D_PP) := by rw [hD.comm]
      _ = D_PP - D_PP * D_PP_D * D_PP := by noncomm_ring
      _ = 0 := by rw [h1, sub_self]
  have hQA : thresholdHorizonProj D_PP D_PP_D * D_PP = 0 := by
    unfold thresholdHorizonProj
    calc (1 - D_PP * D_PP_D) * D_PP = D_PP - D_PP * D_PP_D * D_PP := by noncomm_ring
      _ = 0 := by rw [h1, sub_self]
  have hDQ : D_PP_D * thresholdHorizonProj D_PP D_PP_D = 0 := by
    unfold thresholdHorizonProj
    calc D_PP_D * (1 - D_PP * D_PP_D) = D_PP_D - D_PP_D * (D_PP * D_PP_D) := by noncomm_ring
      _ = D_PP_D - D_PP_D * D_PP * D_PP_D := by noncomm_ring
      _ = 0 := by rw [hD.dad_eq_d, sub_self]
  have hQD : thresholdHorizonProj D_PP D_PP_D * D_PP_D = 0 := by
    unfold thresholdHorizonProj
    calc (1 - D_PP * D_PP_D) * D_PP_D = D_PP_D - (D_PP * D_PP_D) * D_PP_D := by noncomm_ring
      _ = D_PP_D - (D_PP_D * D_PP) * D_PP_D := by rw [hD.comm]
      _ = D_PP_D - D_PP_D * D_PP * D_PP_D := by noncomm_ring
      _ = 0 := by rw [hD.dad_eq_d, sub_self]
  have hres : drazinResidueBlock D_PP D_PP_D = 0 := by
    unfold drazinResidueBlock drazinRegularBlock
    rw [h1, sub_self]
  exact ⟨hP_idem, hQ_idem, hPQ, hQP, hAQ, hQA, hDQ, hQD, hres⟩

/-- Self-adjointness of `Π_open` and `Π_thr` when `star D_PP = D_PP`. -/
theorem drazin_projectors_star [StarRing A] (D_PP D_PP_D : A)
    (hD : IsDrazinInverse D_PP D_PP_D 1) (hSA : star D_PP = D_PP) :
    star (openChannelProj D_PP D_PP_D) = openChannelProj D_PP D_PP_D ∧
    star (thresholdHorizonProj D_PP D_PP_D) = thresholdHorizonProj D_PP D_PP_D := by
  have hDs := Drazin_star_eq_self_of_selfAdjoint hD hSA
  have hopen : star (openChannelProj D_PP D_PP_D) = openChannelProj D_PP D_PP_D := by
    unfold openChannelProj
    rw [star_mul, hDs, hSA, ← hD.comm]
  refine ⟨hopen, ?_⟩
  unfold thresholdHorizonProj
  rw [star_sub, star_one]
  exact congrArg (1 - ·) hopen

end AbstractRing

section MatrixDrazinRegularization

/-- Drazin–Schur regularized effective Hamiltonian at a Bruhat threshold horizon:
`H_eff^Drazin(E_thr) = H_QQ - H_QP * D_PP(E_thr)^D * H_PQ`. -/
def feshbachHeffDrazin {q p R : Type*} [Fintype p] [CommRing R]
    (H_QQ : Matrix q q R) (H_QP : Matrix q p R)
    (H_PQ : Matrix p q R) (D_PP_D : Matrix p p R) : Matrix q q R :=
  feshbachEffectiveH H_QQ H_QP D_PP_D H_PQ

/-- **Drazin–Schur Threshold Kernel Decoupling**:
Any threshold-kernel coupling `H_PQ` supported on `Π_thr` (`Π_thr * H_PQ = H_PQ`, or
equivalently `D_PP * H_PQ = 0`) decouples identically from `H_eff^Drazin`, leaving `H_QQ`. -/
theorem feshbachHeffDrazin_decouples_threshold_kernel {q p R : Type*}
    [Fintype p] [DecidableEq p] [CommRing R]
    (H_QQ : Matrix q q R) (H_QP : Matrix q p R)
    (H_PQ : Matrix p q R) (D_PP D_PP_D : Matrix p p R)
    (hD : IsDrazinInverse D_PP D_PP_D 1)
    (h_supp : thresholdHorizonProj D_PP D_PP_D * H_PQ = H_PQ) :
    feshbachHeffDrazin H_QQ H_QP H_PQ D_PP_D = H_QQ := by
  rcases drazin_index1_projector_split D_PP D_PP_D hD with ⟨_, _, _, _, _, _, hDQ, _, _⟩
  have hzero : D_PP_D * H_PQ = 0 := by
    calc D_PP_D * H_PQ = D_PP_D * (thresholdHorizonProj D_PP D_PP_D * H_PQ) := by rw [h_supp]
      _ = (D_PP_D * thresholdHorizonProj D_PP D_PP_D) * H_PQ := by rw [Matrix.mul_assoc]
      _ = 0 := by rw [hDQ, Matrix.zero_mul]
  unfold feshbachHeffDrazin feshbachEffectiveH
  rw [Matrix.mul_assoc, hzero, Matrix.mul_zero, sub_zero]

/-- **Block-Diagonal Index-1 Drazin Witness**:
A threshold block `0` paired with an invertible open block `D₁` (`D₁ * D₁_inv = 1 = D₁_inv * D₁`)
admits `fromBlocks 0 0 0 D₁_inv` as its exact index-1 Drazin inverse. -/
theorem block_threshold_isDrazinInverse_one
    {R p₀ p₁ : Type*} [Fintype p₀] [Fintype p₁] [DecidableEq p₀] [DecidableEq p₁]
    [CommRing R] (D₁ D₁_inv : Matrix p₁ p₁ R)
    (hL : D₁_inv * D₁ = 1) (hR : D₁ * D₁_inv = 1) :
    IsDrazinInverse
      (Matrix.fromBlocks (0 : Matrix p₀ p₀ R) 0 0 D₁)
      (Matrix.fromBlocks (0 : Matrix p₀ p₀ R) 0 0 D₁_inv) 1 := by
  refine IsDrazinInverse.mk ?_ ?_ ?_
  · rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp [hL]
  · rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp [hL, hR]
  · rw [pow_one, show (1 + 1 : ℕ) = 2 from rfl, pow_two,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
    rw [Matrix.mul_assoc, hR, Matrix.mul_one]

/-- **Algebraic Symmetric Principal-Value Pole Cancellation**:
Across `E_thr ± δ` (`δ ≠ 0`), the threshold-block resolvent poles `∓ δ⁻¹ • 1` cancel identically
in the symmetric average `½ (R(E_thr + δ) + R(E_thr - δ))`, leaving a purely open-sector
operator matching `D_PP(E_thr)^D` up to the open-channel `O(δ²)` shift. -/
theorem feshbach_symmetric_pv_pole_cancellation
    {q p₀ p₁ K : Type*} [Fintype p₀] [Fintype p₁] [DecidableEq p₀] [DecidableEq p₁]
    [Field K] [CharZero K]
    (H_QQ : Matrix q q K) (H_QP : Matrix q (p₀ ⊕ p₁) K)
    (H_PQ : Matrix (p₀ ⊕ p₁) q K)
    (D₁_inv R₁_plus R₁_minus : Matrix p₁ p₁ K) (δ : K) :
    let R_plus := Matrix.fromBlocks ((-δ)⁻¹ • (1 : Matrix p₀ p₀ K)) 0 0 R₁_plus
    let R_minus := Matrix.fromBlocks (δ⁻¹ • (1 : Matrix p₀ p₀ K)) 0 0 R₁_minus
    let D_D := Matrix.fromBlocks (0 : Matrix p₀ p₀ K) 0 0 D₁_inv
    (2⁻¹ : K) • (R_plus + R_minus) - D_D =
      Matrix.fromBlocks (0 : Matrix p₀ p₀ K) 0 0 ((2⁻¹ : K) • (R₁_plus + R₁_minus) - D₁_inv) ∧
    (2⁻¹ : K) • (feshbachEffectiveH H_QQ H_QP R_plus H_PQ +
        feshbachEffectiveH H_QQ H_QP R_minus H_PQ) -
      feshbachHeffDrazin H_QQ H_QP H_PQ D_D =
      -(H_QP * Matrix.fromBlocks (0 : Matrix p₀ p₀ K) 0 0
        ((2⁻¹ : K) • (R₁_plus + R₁_minus) - D₁_inv) * H_PQ) := by
  intro R_plus R_minus D_D
  have hR_diff : (2⁻¹ : K) • (R_plus + R_minus) - D_D =
      Matrix.fromBlocks (0 : Matrix p₀ p₀ K) 0 0 ((2⁻¹ : K) • (R₁_plus + R₁_minus) - D₁_inv) := by
    ext (i | i) (j | j) <;> simp [R_plus, R_minus, D_D]
  refine ⟨hR_diff, ?_⟩
  have h2 : (2⁻¹ : K) + (2⁻¹ : K) = (1 : K) := by norm_num
  calc (2⁻¹ : K) • (feshbachEffectiveH H_QQ H_QP R_plus H_PQ +
          feshbachEffectiveH H_QQ H_QP R_minus H_PQ) -
        feshbachHeffDrazin H_QQ H_QP H_PQ D_D
      = ((2⁻¹ : K) + (2⁻¹ : K)) • H_QQ -
          H_QP * ((2⁻¹ : K) • (R_plus + R_minus)) * H_PQ - (H_QQ - H_QP * D_D * H_PQ) := by
          unfold feshbachHeffDrazin feshbachEffectiveH
          simp only [smul_sub, smul_add, add_smul, Matrix.mul_add, Matrix.add_mul,
            Matrix.mul_smul, Matrix.smul_mul]
          abel
    _ = -(H_QP * ((2⁻¹ : K) • (R_plus + R_minus) - D_D) * H_PQ) := by
          rw [h2, one_smul]
          simp only [Matrix.mul_sub, Matrix.sub_mul]
          abel
    _ = -(H_QP * Matrix.fromBlocks (0 : Matrix p₀ p₀ K) 0 0
          ((2⁻¹ : K) • (R₁_plus + R₁_minus) - D₁_inv) * H_PQ) := by
          rw [hR_diff]

end MatrixDrazinRegularization

end DrazinSchurRegularization

end SchurBruhatBerezinianDrazin

/-! ## Section 3: Partial Decay Widths, Preformation, CRC/CCBA, & Selection Rules -/

section WidthsPreformationCRCSelection

/-- Proton/neutron partial decay width `Γ_{p/n} = 2 P_ℓ γ_W² S_{gradeP1}`. -/
def partialDecayWidth (P_ell gammaW_sq S : ℝ) : ℝ :=
  2 * P_ell * gammaW_sq * S

/-- Wigner single-particle reduced width squared `γ_W² = 3 ħ² / (2 μ R_c²)`. -/
noncomputable def wignerReducedWidthSq (hbar2Over2mu R_c : ℝ) : ℝ :=
  3 * hbar2Over2mu / R_c ^ 2

theorem wignerReducedWidthSq_nonneg {hbar2Over2mu R_c : ℝ} (h1 : 0 ≤ hbar2Over2mu) :
    0 ≤ wignerReducedWidthSq hbar2Over2mu R_c := by
  unfold wignerReducedWidthSq
  exact div_nonneg (mul_nonneg (by norm_num) h1) (sq_nonneg R_c)

theorem partialDecayWidth_nonneg {P_ell gammaW_sq S : ℝ}
    (hP : 0 ≤ P_ell) (hg : 0 ≤ gammaW_sq) (hS : 0 ≤ S) :
    0 ≤ partialDecayWidth P_ell gammaW_sq S := by
  unfold partialDecayWidth
  exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hP) hg) hS

/-- **Wigner Single-Particle Width Bound**:
For `0 ≤ P_ℓ`, `0 ≤ γ_W²`, and `S ≤ 1`, `Γ_{p/n} ≤ 2 P_ℓ γ_W²`. -/
theorem partialDecayWidth_le_wigner_limit {P_ell gammaW_sq S : ℝ}
    (hP : 0 ≤ P_ell) (hg : 0 ≤ gammaW_sq) (hS : S ≤ 1) :
    partialDecayWidth P_ell gammaW_sq S ≤ 2 * P_ell * gammaW_sq := by
  unfold partialDecayWidth
  have hpre : 0 ≤ 2 * P_ell * gammaW_sq :=
    mul_nonneg (mul_nonneg (by norm_num) hP) hg
  calc 2 * P_ell * gammaW_sq * S ≤ 2 * P_ell * gammaW_sq * 1 :=
        mul_le_mul_of_nonneg_left hS hpre
    _ = 2 * P_ell * gammaW_sq := mul_one _

/-- **Macfarlane–French Partial-Width Sum Rule**:
Composing `FiveGradedTransferSumRules.french_macfarlane_sum_rule`, summing `Γ_n` over a
complete orthonormal eigenbasis `U * Uᵀ = 1` recovers the full Wigner width
`2 P_ℓ γ_W² ∑ v_i²` (`= 2 P_ℓ γ_W²` for normalized single-particle strength). -/
theorem macfarlane_french_width_sum_rule {m : ℕ}
    (P_ell gammaW_sq : ℝ) (U : Matrix (Fin m) (Fin m) ℝ)
    (hU : U * Uᵀ = 1) (v : Fin m → ℝ) :
    (∑ n : Fin m, partialDecayWidth P_ell gammaW_sq ((∑ i : Fin m, U i n * v i) ^ 2)) =
      2 * P_ell * gammaW_sq * ∑ i : Fin m, v i ^ 2 := by
  unfold partialDecayWidth
  rw [← Finset.mul_sum, french_macfarlane_sum_rule U hU v]

/-- `gradeP2` α-cluster preformation probability `P_α = P_pp * P_nn * O_shape²`. -/
def alphaPreformation (P_pp P_nn O_shape : ℝ) : ℝ :=
  P_pp * P_nn * O_shape ^ 2

/-- **`gradeP2` Preformation Bounds in `[0, 1]`**:
Whenever `P_pp, P_nn ∈ [0, 1]` and `|O_shape| ≤ 1`, `0 ≤ P_α ≤ 1`. -/
theorem alphaPreformation_mem_Icc {P_pp P_nn O_shape : ℝ}
    (hpp0 : 0 ≤ P_pp) (hpp1 : P_pp ≤ 1)
    (hnn0 : 0 ≤ P_nn) (hnn1 : P_nn ≤ 1)
    (hO : |O_shape| ≤ 1) :
    0 ≤ alphaPreformation P_pp P_nn O_shape ∧
      alphaPreformation P_pp P_nn O_shape ≤ 1 := by
  unfold alphaPreformation
  have hO2_nonneg : 0 ≤ O_shape ^ 2 := sq_nonneg O_shape
  have hO2_le : O_shape ^ 2 ≤ 1 := by
    have hsq : |O_shape| ^ 2 ≤ 1 ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg O_shape) hO 2
    simpa [sq_abs] using hsq
  have hppnn_nonneg : 0 ≤ P_pp * P_nn := mul_nonneg hpp0 hnn0
  have hppnn_le : P_pp * P_nn ≤ 1 := by
    calc P_pp * P_nn ≤ 1 * P_nn := mul_le_mul_of_nonneg_right hpp1 hnn0
      _ = P_nn := one_mul P_nn
      _ ≤ 1 := hnn1
  have hprod_le : (P_pp * P_nn) * O_shape ^ 2 ≤ 1 := by
    calc (P_pp * P_nn) * O_shape ^ 2 ≤ 1 * O_shape ^ 2 := mul_le_mul_of_nonneg_right hppnn_le hO2_nonneg
      _ = O_shape ^ 2 := one_mul _
      _ ≤ 1 := hO2_le
  exact ⟨mul_nonneg hppnn_nonneg hO2_nonneg, hprod_le⟩

/-- **CRC / CCBA Sequential-vs-Direct Closure & Coherent Interference**:
Composes `FiveGradedTransferSumRules.gradeP1_mul_gradeP1_eq_gradeP2_closure` and
`Complex.normSq_add` for coherent two-step + direct transfer amplitudes. -/
private lemma complex_normSq_add_split (A_dir A_seq : ℂ) :
    Complex.normSq (A_dir + A_seq) =
      Complex.normSq A_dir + Complex.normSq A_seq + 2 * (A_dir * star A_seq).re := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.star_def,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem crc_closure_and_interference
    {m0 m1 m2 : ℕ}
    (U1 : Matrix (Fin m1) (Fin m1) ℝ) (hU1 : U1 * U1ᵀ = 1)
    (U2 : Matrix (Fin m2) (Fin m2) ℝ)
    (T1 : Matrix (Fin m1) (Fin m0) ℝ) (T2 : Matrix (Fin m2) (Fin m1) ℝ)
    (A_dir A_seq : ℂ) :
    (U2ᵀ * T2 * U1) * (U1ᵀ * T1) = U2ᵀ * (T2 * T1) ∧
    Complex.normSq (A_dir + A_seq) =
      Complex.normSq A_dir + Complex.normSq A_seq + 2 * (A_dir * star A_seq).re :=
  ⟨gradeP1_mul_gradeP1_eq_gradeP2_closure U1 hU1 U2 T1 T2,
    complex_normSq_add_split A_dir A_seq⟩

/-- **`P₁₂ = -1` Symmetry Selection Vanishing of `S(³He, p)` and `Γ`**:
Composes `FiveGradedTransferSumRules.pauli_t0_t1_orthogonality`: an exchange-antisymmetric
`T=1` state (`P₁₂ ψ = -ψ`) has strictly zero `T=0` `(³He, p)` spectroscopic factor and zero
partial width. -/
theorem pauli_p12_forces_he3p_zero {m : ℕ}
    (P12 : Matrix (Fin m) (Fin m) ℝ) (hP_sym : P12ᵀ = P12)
    (ψ w_he3p : Fin m → ℝ)
    (hψ_T1 : P12.mulVec ψ = -ψ)
    (hw_T0 : P12.mulVec w_he3p = w_he3p)
    (P_ell gammaW_sq : ℝ) :
    (dotProduct ψ w_he3p) ^ 2 = 0 ∧
      partialDecayWidth P_ell gammaW_sq ((dotProduct ψ w_he3p) ^ 2) = 0 := by
  have hdot := pauli_t0_t1_orthogonality P12 hP_sym ψ w_he3p hψ_T1 hw_T0
  refine ⟨by rw [hdot]; norm_num, ?_⟩
  unfold partialDecayWidth
  rw [hdot]
  ring

/-- **Hauser–Feshbach Width-Branching Compatibility**:
Composes `HauserFeshbachStatisticalDecayBridge`: when exit-channel transmissions `T c` are
proportional to Feshbach partial widths (`T c = α * Γ c`, `α ≠ 0`), branching fractions
depend only on `Γ` and obey detailed-balance reciprocity. -/
theorem hf_width_branching_and_reciprocity {m : ℕ}
    (k g Γ : Fin m → ℝ) {α : ℝ} (hα : α ≠ 0)
    (hk : ∀ c, k c ≠ 0) (a b : Fin m) :
    hfBranching (fun c => α * Γ c) b = hfBranching Γ b ∧
    k a ^ 2 * g b * hfCrossSection k g (fun c => α * Γ c) a b =
      k b ^ 2 * g a * hfCrossSection k g (fun c => α * Γ c) b a :=
  ⟨hfBranching_scale_invariant Γ hα b,
    hfCrossSection_reciprocity hk g (fun c => α * Γ c) a b⟩

/-- **Core–Cluster Patch & `gradeP2` α-Preformation Bridge (`CoreClusterPatchMultiplet`)**:
Connects `ClusterTuple.deuteron + ClusterTuple.deuteron = ClusterTuple.alpha` (`patchGrade = 2`,
Hodge-dual to `ClusterTuple.core` at `patchGrade = -2`) and `patchEnergy` interaction extraction
with the `[0, 1]` bounds on `alphaPreformation P_pp P_nn O_shape`. -/
theorem cluster_patch_alpha_preformation_bridge
    (E_core E_alpha V_int P_pp P_nn O_shape : ℝ)
    (hpp0 : 0 ≤ P_pp) (hpp1 : P_pp ≤ 1)
    (hnn0 : 0 ≤ P_nn) (hnn1 : P_nn ≤ 1)
    (hO : |O_shape| ≤ 1) :
    ClusterTuple.deuteron + ClusterTuple.deuteron = ClusterTuple.alpha ∧
    patchGrade ClusterTuple.alpha = 2 ∧
    patchGrade (hodgeDualCluster ClusterTuple.alpha) = -2 ∧
    patchEnergy E_core E_alpha V_int - (E_core + E_alpha) = V_int ∧
    0 ≤ alphaPreformation P_pp P_nn O_shape ∧
    alphaPreformation P_pp P_nn O_shape ≤ 1 := by
  have hbounds := alphaPreformation_mem_Icc hpp0 hpp1 hnn0 hnn1 hO
  refine ⟨two_deuterons_eq_alpha, rfl, ?_,
    patch_interaction_energy_extraction E_core E_alpha V_int, hbounds.1, hbounds.2⟩
  rw [hodgeDual_grade_neg ClusterTuple.alpha (by decide) (by decide)]
  rfl

end WidthsPreformationCRCSelection

/-! ## Section 4: Concrete Rational (`ℚ` / `ℝ`) Certificates -/

section ConcreteCertificates

/-- Concrete `2 × 2` bound Hamiltonian `H_QQ` (`Fin 2` eigenvalues `1, 3`). -/
def witnessH_QQ : Matrix (Fin 2) (Fin 2) ℚ := !![1, 0; 0, 3]

/-- Concrete `2 × 2` coupling `H_QP`. -/
def witnessH_QP : Matrix (Fin 2) (Fin 2) ℚ := !![1, 0; 0, 1 / 2]

/-- Concrete `2 × 2` coupling `H_PQ = H_QPᵀ`. -/
def witnessH_PQ : Matrix (Fin 2) (Fin 2) ℚ := !![1, 0; 0, 1 / 2]

/-- Concrete `2 × 2` continuum Hamiltonian `H_PP` with thresholds `E_thr = 2, 5`. -/
def witnessH_PP : Matrix (Fin 2) (Fin 2) ℚ := !![2, 0; 0, 5]

/-- Exact rational resolvent `R_PP(E) = (H_PP - E I)⁻¹` away from thresholds `E = 2, 5`. -/
def witnessR_PP (E : ℚ) : Matrix (Fin 2) (Fin 2) ℚ :=
  !![(2 - E)⁻¹, 0; 0, (5 - E)⁻¹]

/-- Exact index-1 Drazin inverse of `D_PP(2) = !![0, 0; 0, 3]`. -/
def witnessD_PP_D_at_2 : Matrix (Fin 2) (Fin 2) ℚ := !![0, 0; 0, 1 / 3]

private lemma witnessD_PP_eq (E : ℚ) :
    witnessH_PP - E • (1 : Matrix (Fin 2) (Fin 2) ℚ) = !![2 - E, 0; 0, 5 - E] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [witnessH_PP]

private lemma witness_det_fin2 (a b c d : ℚ) :
    (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℚ).det = a * d - b * c :=
  Matrix.det_fin_two _

private lemma witnessD_PP_det (E : ℚ) :
    (witnessH_PP - E • (1 : Matrix (Fin 2) (Fin 2) ℚ)).det = (2 - E) * (5 - E) := by
  rw [witnessD_PP_eq, witness_det_fin2]
  ring

private lemma witnessR_PP_inverses (E : ℚ) (h2 : E ≠ 2) (h5 : E ≠ 5) :
    witnessR_PP E * (witnessH_PP - E • (1 : Matrix (Fin 2) (Fin 2) ℚ)) = 1 ∧
    (witnessH_PP - E • (1 : Matrix (Fin 2) (Fin 2) ℚ)) * witnessR_PP E = 1 := by
  have hd2 : 2 - E ≠ 0 := sub_ne_zero.mpr h2.symm
  have hd5 : 5 - E ≠ 0 := sub_ne_zero.mpr h5.symm
  rw [witnessD_PP_eq]
  constructor <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
    simp [witnessR_PP, Matrix.mul_apply, Fin.sum_univ_two, hd2, hd5]

private lemma witnessHeff_shifted_eq (E : ℚ) :
    feshbachEffectiveH witnessH_QQ witnessH_QP (witnessR_PP E) witnessH_PQ -
        E • (1 : Matrix (Fin 2) (Fin 2) ℚ) =
      !![1 - E - (2 - E)⁻¹, 0; 0, 3 - E - (1 / 4 : ℚ) * (5 - E)⁻¹] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [feshbachEffectiveH, witnessH_QQ, witnessH_QP, witnessH_PQ, witnessR_PP] <;> ring

/-- **Witness Block Schur Determinant Certificate (`ℚ`)**:
For all `E ≠ 2, 5`, `det M(E) = det(H_eff(E) - E I_Q) * det D_PP(E)` with explicit closed form. -/
theorem witness_schur_det_certificate (E : ℚ) (h2 : E ≠ 2) (h5 : E ≠ 5) :
    let M := feshbachPencil witnessH_QQ witnessH_QP witnessH_PQ witnessH_PP E
    M.det =
      (feshbachEffectiveH witnessH_QQ witnessH_QP (witnessR_PP E) witnessH_PQ -
        E • (1 : Matrix (Fin 2) (Fin 2) ℚ)).det *
      (witnessH_PP - E • (1 : Matrix (Fin 2) (Fin 2) ℚ)).det ∧
    M.det = ((1 - E) * (2 - E) - 1) * ((3 - E) * (5 - E) - 1 / 4) := by
  intro M
  have ⟨hL, hR⟩ := witnessR_PP_inverses E h2 h5
  have hfac := feshbachPencil_det_factor
    witnessH_QQ witnessH_QP witnessH_PQ witnessH_PP E (witnessR_PP E) hL hR
  refine ⟨hfac, ?_⟩
  have hd2 : 2 - E ≠ 0 := sub_ne_zero.mpr h2.symm
  have hd5 : 5 - E ≠ 0 := sub_ne_zero.mpr h5.symm
  rw [hfac, witnessHeff_shifted_eq, witnessD_PP_det, witness_det_fin2]
  field_simp [hd2, hd5]
  ring

/-- **Witness Bruhat Threshold Horizon & Index-1 Drazin–Schur Certificate at `E_thr = 2`**:
At `E = 2`, `D_PP(2)` sits on the Bruhat horizon (`det D_PP(2) = 0`), `det M(2) = -11/4 ≠ 0`,
`witnessD_PP_D_at_2` is its exact index-1 Drazin inverse, `Π_open` & `Π_thr` split orthogonally,
and `H_eff^Drazin(2) = !![1, 0; 0, 35/12]`. -/
theorem witness_bruhat_drazin_at_two :
    IsBruhatThresholdHorizon witnessH_PP 2 ∧
    (feshbachPencil witnessH_QQ witnessH_QP witnessH_PQ witnessH_PP 2).det = -11 / 4 ∧
    IsDrazinInverse (witnessH_PP - (2 : ℚ) • 1) witnessD_PP_D_at_2 1 ∧
    openChannelProj (witnessH_PP - (2 : ℚ) • 1) witnessD_PP_D_at_2 = !![0, 0; 0, 1] ∧
    thresholdHorizonProj (witnessH_PP - (2 : ℚ) • 1) witnessD_PP_D_at_2 = !![1, 0; 0, 0] ∧
    feshbachHeffDrazin witnessH_QQ witnessH_QP witnessH_PQ witnessD_PP_D_at_2 =
      !![1, 0; 0, 35 / 12] := by
  have hthr : IsBruhatThresholdHorizon witnessH_PP 2 := by
    unfold IsBruhatThresholdHorizon
    rw [witnessD_PP_det]
    norm_num
  have hD : IsDrazinInverse (witnessH_PP - (2 : ℚ) • 1) witnessD_PP_D_at_2 1 := by
    rw [witnessD_PP_eq 2]
    have h20 : (2 : ℚ) - 2 = 0 := by norm_num
    have h52 : (5 : ℚ) - 2 = 3 := by norm_num
    rw [h20, h52]
    refine IsDrazinInverse.mk ?_ ?_ ?_
    · ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [witnessD_PP_D_at_2, Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [witnessD_PP_D_at_2, Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [witnessD_PP_D_at_2, pow_two, Matrix.mul_apply, Fin.sum_univ_two]
  have hM2 : (feshbachPencil witnessH_QQ witnessH_QP witnessH_PQ witnessH_PP 2).det = -11 / 4 := by
    let A : Matrix (Fin 2) (Fin 2) ℚ := !![-1, 0; 0, 1]
    let S : Matrix (Fin 2) (Fin 2) ℚ := !![1, 0; 0, 11 / 4]
    have hfac : feshbachPencil witnessH_QQ witnessH_QP witnessH_PQ witnessH_PP 2 =
        Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℚ) 0 (witnessH_PQ * A) 1 *
        Matrix.fromBlocks A 0 0 S *
        Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℚ) (A * witnessH_QP) 0 1 := by
      rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
        norm_num [feshbachPencil, witnessH_QQ, witnessH_QP, witnessH_PQ, witnessH_PP,
          A, S, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hfac, Matrix.det_mul, Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₂₁]
    norm_num [A, S, witness_det_fin2]
  have hopen : openChannelProj (witnessH_PP - (2 : ℚ) • 1) witnessD_PP_D_at_2 = !![0, 0; 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [openChannelProj, witnessH_PP, witnessD_PP_D_at_2,
        Matrix.mul_apply, Fin.sum_univ_two]
  have hthr_proj : thresholdHorizonProj (witnessH_PP - (2 : ℚ) • 1) witnessD_PP_D_at_2 =
      !![1, 0; 0, 0] := by
    unfold thresholdHorizonProj
    change 1 - openChannelProj (witnessH_PP - (2 : ℚ) • 1) witnessD_PP_D_at_2 = !![1, 0; 0, 0]
    rw [hopen]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num
  have hheff : feshbachHeffDrazin witnessH_QQ witnessH_QP witnessH_PQ witnessD_PP_D_at_2 =
      !![1, 0; 0, 35 / 12] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [feshbachHeffDrazin, feshbachEffectiveH, witnessH_QQ, witnessH_QP, witnessH_PQ,
        witnessD_PP_D_at_2, Matrix.mul_apply, Fin.sum_univ_two]
  exact ⟨hthr, hM2, hD, hopen, hthr_proj, hheff⟩

/-- Real lift of the rational matrix witness for `feshbachBerezinian` verification. -/
def witnessH_QQR : Matrix (Fin 2) (Fin 2) ℝ := witnessH_QQ.map ((↑) : ℚ → ℝ)
def witnessH_QPR : Matrix (Fin 2) (Fin 2) ℝ := witnessH_QP.map ((↑) : ℚ → ℝ)
def witnessH_PQR : Matrix (Fin 2) (Fin 2) ℝ := witnessH_PQ.map ((↑) : ℚ → ℝ)
def witnessH_PPR : Matrix (Fin 2) (Fin 2) ℝ := witnessH_PP.map ((↑) : ℚ → ℝ)

noncomputable def witnessR_PPR (E : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(2 - E)⁻¹, 0; 0, (5 - E)⁻¹]

private lemma witnessD_PPR_eq (E : ℝ) :
    witnessH_PPR - E • (1 : Matrix (Fin 2) (Fin 2) ℝ) = !![2 - E, 0; 0, 5 - E] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [witnessH_PPR, witnessH_PP]

private lemma witnessD_PPR_det (E : ℝ) :
    (witnessH_PPR - E • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = (2 - E) * (5 - E) := by
  rw [witnessD_PPR_eq, Matrix.det_fin_two]
  simp

private lemma witnessR_PPR_inverses (E : ℝ) (h2 : E ≠ 2) (h5 : E ≠ 5) :
    witnessR_PPR E * (witnessH_PPR - E • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 1 ∧
    (witnessH_PPR - E • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * witnessR_PPR E = 1 := by
  have hd2 : 2 - E ≠ 0 := sub_ne_zero.mpr h2.symm
  have hd5 : 5 - E ≠ 0 := sub_ne_zero.mpr h5.symm
  rw [witnessD_PPR_eq]
  constructor <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
    simp [witnessR_PPR, Matrix.mul_apply, Fin.sum_univ_two, hd2, hd5]

private lemma witnessHeffR_shifted_eq (E : ℝ) :
    feshbachEffectiveH witnessH_QQR witnessH_QPR (witnessR_PPR E) witnessH_PQR -
        E • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      !![1 - E - (2 - E)⁻¹, 0; 0, 3 - E - (1 / 4 : ℝ) * (5 - E)⁻¹] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [feshbachEffectiveH, witnessH_QQR, witnessH_QPR, witnessH_PQR,
      witnessH_QQ, witnessH_QP, witnessH_PQ, witnessR_PPR, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring

private lemma witnessPencilR_det (E : ℝ) (h2 : E ≠ 2) (h5 : E ≠ 5) :
    (feshbachPencil witnessH_QQR witnessH_QPR witnessH_PQR witnessH_PPR E).det =
      ((1 - E) * (2 - E) - 1) * ((3 - E) * (5 - E) - 1 / 4) := by
  have ⟨hL, hR⟩ := witnessR_PPR_inverses E h2 h5
  rw [feshbachPencil_det_factor witnessH_QQR witnessH_QPR witnessH_PQR witnessH_PPR E
    (witnessR_PPR E) hL hR, witnessHeffR_shifted_eq, witnessD_PPR_det, Matrix.det_fin_two]
  have hd2 : 2 - E ≠ 0 := sub_ne_zero.mpr h2.symm
  have hd5 : 5 - E ≠ 0 := sub_ne_zero.mpr h5.symm
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_zero, sub_zero]
  field_simp [hd2, hd5]

/-- **Cross-Threshold Sign-Flip vs. Berezinian Double-Pole Certificate (`ℝ`)**:
Across `E_thr = 2` (`E₁ = 3/2` vs `E₂ = 5/2`):
- `det D_PP(3/2) = 7/4 > 0` and `det D_PP(5/2) = -5/4 < 0` (sign flip);
- `det(H_eff(3/2) - (3/2)I) = -25/7 < 0` and `det(H_eff(5/2) - (5/2)I) = 1/5 > 0` (sign flip);
- `Ber(M(3/2)) = -100/49 < 0` and `Ber(M(5/2)) = -4/25 < 0` (no sign flip);
- For every `δ ≠ 0, ±3`, `Ber(M(2 ± δ)) * (2 - (2 ± δ))² = det M(2 ± δ) / (3 ∓ δ)²`. -/
theorem witness_cross_threshold_sign_flip_and_berezinian :
    let E₁ : ℝ := 3 / 2
    let E₂ : ℝ := 5 / 2
    (witnessH_PPR - E₁ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 7 / 4 ∧
    (witnessH_PPR - E₂ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = -5 / 4 ∧
    (feshbachPencil witnessH_QQR witnessH_QPR witnessH_PQR witnessH_PPR E₁).det = -25 / 4 ∧
    (feshbachPencil witnessH_QQR witnessH_QPR witnessH_PQR witnessH_PPR E₂).det = -1 / 4 ∧
    (feshbachEffectiveH witnessH_QQR witnessH_QPR (witnessR_PPR E₁) witnessH_PQR -
      E₁ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = -25 / 7 ∧
    (feshbachEffectiveH witnessH_QQR witnessH_QPR (witnessR_PPR E₂) witnessH_PQR -
      E₂ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 1 / 5 ∧
    feshbachBerezinian witnessH_QQR witnessH_QPR witnessH_PQR witnessH_PPR E₁ (witnessR_PPR E₁) =
      -100 / 49 ∧
    feshbachBerezinian witnessH_QQR witnessH_QPR witnessH_PQR witnessH_PPR E₂ (witnessR_PPR E₂) =
      -4 / 25 ∧
    (∀ δ : ℝ, δ ≠ 0 → δ ≠ 3 → δ ≠ -3 →
      feshbachBerezinian witnessH_QQR witnessH_QPR witnessH_PQR witnessH_PPR (2 + δ)
          (witnessR_PPR (2 + δ)) * δ ^ 2 =
        (feshbachPencil witnessH_QQR witnessH_QPR witnessH_PQR witnessH_PPR (2 + δ)).det /
          (3 - δ) ^ 2) := by
  intro E₁ E₂
  have hd1 : (witnessH_PPR - E₁ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 7 / 4 := by
    rw [witnessD_PPR_det]; norm_num [E₁]
  have hd2 : (witnessH_PPR - E₂ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = -5 / 4 := by
    rw [witnessD_PPR_det]; norm_num [E₂]
  have hm1 : (feshbachPencil witnessH_QQR witnessH_QPR witnessH_PQR witnessH_PPR E₁).det =
      -25 / 4 := by
    rw [witnessPencilR_det E₁ (by norm_num [E₁]) (by norm_num [E₁])]; norm_num [E₁]
  have hm2 : (feshbachPencil witnessH_QQR witnessH_QPR witnessH_PQR witnessH_PPR E₂).det =
      -1 / 4 := by
    rw [witnessPencilR_det E₂ (by norm_num [E₂]) (by norm_num [E₂])]; norm_num [E₂]
  have hs1 : (feshbachEffectiveH witnessH_QQR witnessH_QPR (witnessR_PPR E₁) witnessH_PQR -
      E₁ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = -25 / 7 := by
    rw [witnessHeffR_shifted_eq, Matrix.det_fin_two]
    norm_num [E₁]
  have hs2 : (feshbachEffectiveH witnessH_QQR witnessH_QPR (witnessR_PPR E₂) witnessH_PQR -
      E₂ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 1 / 5 := by
    rw [witnessHeffR_shifted_eq, Matrix.det_fin_two]
    norm_num [E₂]
  have hb1 : feshbachBerezinian witnessH_QQR witnessH_QPR witnessH_PQR witnessH_PPR
      E₁ (witnessR_PPR E₁) = -100 / 49 := by
    unfold feshbachBerezinian
    rw [hs1, hd1]
    norm_num
  have hb2 : feshbachBerezinian witnessH_QQR witnessH_QPR witnessH_PQR witnessH_PPR
      E₂ (witnessR_PPR E₂) = -4 / 25 := by
    unfold feshbachBerezinian
    rw [hs2, hd2]
    norm_num
  refine ⟨hd1, hd2, hm1, hm2, hs1, hs2, hb1, hb2, ?_⟩
  intro δ hδ0 hδ3 hδn3
  have h2 : 2 + δ ≠ 2 := by intro h; apply hδ0; linarith
  have h5 : 2 + δ ≠ 5 := by intro h; apply hδ3; linarith
  have ⟨hL, hR⟩ := witnessR_PPR_inverses (2 + δ) h2 h5
  have hDne : (witnessH_PPR - (2 + δ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0 := by
    rw [witnessD_PPR_det]
    have ha : 2 - (2 + δ) ≠ 0 := fun h => h2 (sub_eq_zero.mp h).symm
    have hb : 5 - (2 + δ) ≠ 0 := fun h => h5 (sub_eq_zero.mp h).symm
    exact mul_ne_zero ha hb
  have hber := (feshbachBerezinian_mul_det_sq witnessH_QQR witnessH_QPR witnessH_PQR witnessH_PPR
    (2 + δ) (witnessR_PPR (2 + δ)) hL hR hDne).2
  rw [hber, witnessD_PPR_det]
  have h3d : 3 - δ ≠ 0 := fun h => hδ3 (sub_eq_zero.mp h).symm
  have hnum : (2 - (2 + δ)) * (5 - (2 + δ)) = -δ * (3 - δ) := by ring
  rw [hnum]
  field_simp [hδ0, h3d]

/-- **Witness Symmetric Principal-Value Pole Cancellation at `E_thr = 2`**:
Averaging `H_eff(2 + δ)` and `H_eff(2 - δ)` cancels the `±1/δ` threshold pole identically on the
`0`-channel and leaves only a smooth `O(δ²)` remainder `-δ² / (12 (9 - δ²))` on the `1`-channel. -/
theorem witness_pv_cancellation_at_two (δ : ℚ) (hδ0 : δ ≠ 0) (hδ3 : δ ≠ 3) (hδn3 : δ ≠ -3) :
    let H_avg := (2⁻¹ : ℚ) • (feshbachEffectiveH witnessH_QQ witnessH_QP (witnessR_PP (2 + δ))
        witnessH_PQ +
      feshbachEffectiveH witnessH_QQ witnessH_QP (witnessR_PP (2 - δ)) witnessH_PQ)
    let H_drazin := feshbachHeffDrazin witnessH_QQ witnessH_QP witnessH_PQ witnessD_PP_D_at_2
    H_avg 0 0 = H_drazin 0 0 ∧
    H_avg 1 1 - H_drazin 1 1 = -(δ ^ 2 / (12 * (9 - δ ^ 2))) := by
  intro H_avg H_drazin
  have h9 : 9 - δ ^ 2 ≠ 0 := by
    intro h
    have hfac : (3 - δ) * (3 + δ) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with ha | hb
    · exact hδ3 (by linarith)
    · exact hδn3 (by linarith)
  have hp : 3 - δ ≠ 0 := by intro h; exact hδ3 (by linarith)
  have hm : 3 + δ ≠ 0 := by intro h; exact hδn3 (by linarith)
  have h00 : H_avg 0 0 = H_drazin 0 0 := by
    simp only [H_avg, H_drazin, feshbachHeffDrazin, feshbachEffectiveH, witnessH_QQ, witnessH_QP,
      witnessH_PQ, witnessR_PP, witnessD_PP_D_at_2, Matrix.smul_apply, Matrix.add_apply,
      Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul]
    have hc : (2 - (2 + δ))⁻¹ + (2 - (2 - δ))⁻¹ = 0 := by
      field_simp [hδ0]
      ring
    linarith
  have h11 : H_avg 1 1 - H_drazin 1 1 = -(δ ^ 2 / (12 * (9 - δ ^ 2))) := by
    simp only [H_avg, H_drazin, feshbachHeffDrazin, feshbachEffectiveH, witnessH_QQ, witnessH_QP,
      witnessH_PQ, witnessR_PP, witnessD_PP_D_at_2, Matrix.smul_apply, Matrix.add_apply,
      Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul]
    have h5p : 5 - (2 + δ) = 3 - δ := by ring
    have h5m : 5 - (2 - δ) = 3 + δ := by ring
    rw [h5p, h5m]
    field_simp [hp, hm, h9]
    ring
  exact ⟨h00, h11⟩

/-- **General Spectroscopic Partition & Partial-Width Bound (`Fin n → ℝ`)**:
For any sub-normalized spectroscopic strength distribution `S : Fin n → ℝ`
(`0 ≤ S i` and `∑ i, S i ≤ 1`) and `0 ≤ P_ℓ, γ_W²`, every partial decay width
satisfies `0 ≤ Γ_i ≤ 2 P_ℓ γ_W²` and the summed partial width satisfies
`∑ i, Γ_i ≤ 2 P_ℓ γ_W²`. -/
theorem spectroscopic_partition_width_sum_and_bounds {n : ℕ}
    (S : Fin n → ℝ) (hS_nonneg : ∀ i, 0 ≤ S i) (hS_sum : (∑ i, S i) ≤ 1)
    (P_ell gammaW_sq : ℝ) (hP : 0 ≤ P_ell) (hg : 0 ≤ gammaW_sq) :
    (∀ i, 0 ≤ partialDecayWidth P_ell gammaW_sq (S i) ∧
      partialDecayWidth P_ell gammaW_sq (S i) ≤ 2 * P_ell * gammaW_sq) ∧
    (∑ i, partialDecayWidth P_ell gammaW_sq (S i)) ≤ 2 * P_ell * gammaW_sq := by
  have hS_le_one : ∀ i, S i ≤ 1 := fun i =>
    le_trans (Finset.single_le_sum (fun j _ => hS_nonneg j) (Finset.mem_univ i)) hS_sum
  refine ⟨fun i => ⟨partialDecayWidth_nonneg hP hg (hS_nonneg i),
    partialDecayWidth_le_wigner_limit hP hg (hS_le_one i)⟩, ?_⟩
  have hpre : 0 ≤ 2 * P_ell * gammaW_sq := mul_nonneg (mul_nonneg (by norm_num) hP) hg
  calc (∑ i, partialDecayWidth P_ell gammaW_sq (S i))
      = ∑ i, (2 * P_ell * gammaW_sq) * S i := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          unfold partialDecayWidth
          ring
    _ = (2 * P_ell * gammaW_sq) * (∑ i, S i) := by rw [← Finset.mul_sum]
    _ ≤ (2 * P_ell * gammaW_sq) * 1 := mul_le_mul_of_nonneg_left hS_sum hpre
    _ = 2 * P_ell * gammaW_sq := mul_one _

/-- **Exchange-Parity Selection Vanishing Across a State Family**:
For any symmetric exchange operator `P₁₂ᵀ = P₁₂` and exchange-even `T=0` transfer
vector `P₁₂ w_T0 = w_T0`, every exchange-odd (`T=1`) state `P₁₂ (ψ i) = -(ψ i)` in a
multiplet has strictly zero spectroscopic factor `(ψ i ⬝ᵥ w_T0)² = 0` and zero partial
width `Γ_i = 0`, so the total spectroscopic sum equals the sum over non-antisymmetric states. -/
theorem pauli_exchange_selection_vanishing_family {m n : ℕ}
    (P12 : Matrix (Fin m) (Fin m) ℝ) (hP_sym : P12ᵀ = P12)
    (w_T0 : Fin m → ℝ) (hw_T0 : P12.mulVec w_T0 = w_T0)
    (ψ : Fin n → (Fin m → ℝ)) (P_ell gammaW_sq : ℝ) :
    ∀ i, P12.mulVec (ψ i) = -(ψ i) →
      (dotProduct (ψ i) w_T0) ^ 2 = 0 ∧
      partialDecayWidth P_ell gammaW_sq ((dotProduct (ψ i) w_T0) ^ 2) = 0 := by
  intro i hψ_odd
  exact pauli_p12_forces_he3p_zero P12 hP_sym (ψ i) w_T0 hψ_odd hw_T0 P_ell gammaW_sq

/-- **Orthonormal Basis Sub-Sum Bound for Pair-Transfer Strengths**:
For any orthonormal eigenbasis `U` (`U * Uᵀ = 1`), any normalized parent pair vector `v`
(`∑ i, v i ^ 2 = 1`), and any subset `s : Finset (Fin n)` of daughter states, the
sub-summed spectroscopic strength satisfies `0 ≤ ∑ i ∈ s, (Uᵀ.mulVec v i) ^ 2 ≤ 1`. -/
theorem orthonormal_pair_transfer_subsum_bound {n : ℕ}
    (U : Matrix (Fin n) (Fin n) ℝ) (hU : U * Uᵀ = 1)
    (v : Fin n → ℝ) (hv : (∑ i, v i ^ 2) = 1)
    (s : Finset (Fin n)) :
    0 ≤ (∑ i ∈ s, (Uᵀ.mulVec v i) ^ 2) ∧ (∑ i ∈ s, (Uᵀ.mulVec v i) ^ 2) ≤ 1 := by
  have htot : (∑ i : Fin n, (Uᵀ.mulVec v i) ^ 2) = 1 := by
    have hdot : (∑ i : Fin n, (Uᵀ.mulVec v i) ^ 2) =
        dotProduct (Uᵀ.mulVec v) (Uᵀ.mulVec v) := by
      unfold dotProduct
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [sq]
    have hvdot : dotProduct v v = ∑ i : Fin n, v i ^ 2 := by
      unfold dotProduct
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [sq]
    rw [hdot, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
      Matrix.mulVec_mulVec, hU, Matrix.one_mulVec, hvdot, hv]
  refine ⟨Finset.sum_nonneg (fun i _ => sq_nonneg _), ?_⟩
  calc (∑ i ∈ s, (Uᵀ.mulVec v i) ^ 2)
      ≤ ∑ i ∈ Finset.univ, (Uᵀ.mulVec v i) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) (fun i _ _ => sq_nonneg _)
    _ = 1 := htot

/-- Exact `⁶⁵Ge(9/2⁺_{1..4})` excitation energies (MeV) from `FiveGradedBMTransfer`. -/
def ge65Energies : Fin 4 → ℚ := ![0, 2601 / 1000, 3239 / 1000, 5471 / 1000]

/-- Exact `⁶⁵Ge(9/2⁺_{1..4})` `(d, p)` spectroscopic factors `S_gradeP1`. -/
def ge65SpectroscopicDP : Fin 4 → ℚ := ![4531 / 10000, 4 / 10000, 3525 / 10000, 208 / 10000]

/-- **Certificate: `⁶⁵Ge(9/2⁺_{1..4})` Triaxial Fragmentation & Partial-Width Bounds**:
Certifies exact excitation energies `(0, 2601/1000, 3239/1000, 5471/1000)` MeV, spectroscopic
factors `(4531/10000, 4/10000, 3525/10000, 208/10000)` summing to `8268/10000 ≤ 1`, and
partial decay width `Γ = 2 P_ℓ γ_W² S` nonnegativity, Wigner bound, and summed width bound. -/
theorem ge65_9half_plus_certificate (P_ell gammaW_sq : ℝ) (hP : 0 ≤ P_ell) (hg : 0 ≤ gammaW_sq) :
    ge65Energies 0 = 0 ∧
    ge65Energies 1 = 2601 / 1000 ∧
    ge65Energies 2 = 3239 / 1000 ∧
    ge65Energies 3 = 5471 / 1000 ∧
    (∑ i : Fin 4, ge65SpectroscopicDP i) = 8268 / 10000 ∧
    (∑ i : Fin 4, ge65SpectroscopicDP i) ≤ 1 ∧
    (∀ i : Fin 4, 0 ≤ ge65SpectroscopicDP i ∧ ge65SpectroscopicDP i ≤ 1) ∧
    (∀ i : Fin 4,
      0 ≤ partialDecayWidth P_ell gammaW_sq (ge65SpectroscopicDP i : ℝ) ∧
      partialDecayWidth P_ell gammaW_sq (ge65SpectroscopicDP i : ℝ) ≤ 2 * P_ell * gammaW_sq) ∧
    (∑ i : Fin 4, partialDecayWidth P_ell gammaW_sq (ge65SpectroscopicDP i : ℝ)) ≤
      2 * P_ell * gammaW_sq := by
  have hsum : (∑ i : Fin 4, ge65SpectroscopicDP i) = 8268 / 10000 := by
    simp [Fin.sum_univ_four, ge65SpectroscopicDP]
    norm_num
  have hsum_le : (∑ i : Fin 4, ge65SpectroscopicDP i) ≤ 1 := by
    rw [hsum]
    norm_num
  have hbounds : ∀ i : Fin 4, 0 ≤ ge65SpectroscopicDP i ∧ ge65SpectroscopicDP i ≤ 1 := by
    intro i
    fin_cases i <;> norm_num [ge65SpectroscopicDP]
  have hnonnegR : ∀ i : Fin 4, (0 : ℝ) ≤ (ge65SpectroscopicDP i : ℝ) := fun i => by
    exact_mod_cast (hbounds i).1
  have hsumR : (∑ i : Fin 4, (ge65SpectroscopicDP i : ℝ)) ≤ 1 := by
    have hcast : (∑ i : Fin 4, (ge65SpectroscopicDP i : ℝ)) =
        ((∑ i : Fin 4, ge65SpectroscopicDP i : ℚ) : ℝ) := by
      push_cast
      rfl
    rw [hcast]
    exact_mod_cast hsum_le
  have hpart := spectroscopic_partition_width_sum_and_bounds
    (fun i => (ge65SpectroscopicDP i : ℝ)) hnonnegR hsumR P_ell gammaW_sq hP hg
  exact ⟨rfl, rfl, rfl, rfl, hsum, hsum_le, hbounds, hpart.1, hpart.2⟩

/-- Exact `⁶⁶As(9⁺_{1..4})` excitation energies (MeV). -/
def as66Energies : Fin 4 → ℚ := ![0, 3865 / 1000, 4577 / 1000, 5669 / 1000]

/-- Exact `⁶⁶As(9⁺_{1..4})` `(³He, p)` spectroscopic factors (`S = 0` at `9⁺₄` by `P₁₂ = -1`). -/
def as66SpectroscopicHe3p : Fin 4 → ℚ := ![3111 / 10000, 117 / 10000, 3405 / 10000, 0]

/-- Exact `⁶⁶As(9⁺_{1..4})` nucleon-exchange parity `P₁₂`. -/
def as66ExchangeParityP12 : Fin 4 → ℚ := ![1, 1, 1, -1]

/-- **Certificate: `⁶⁶As(9⁺_{1..4})` & `P₁₂ = -1` Selection Rule on `5.669 MeV` `9⁺₄`**:
Certifies energies `(0, 3865/1000, 4577/1000, 5669/1000)` MeV, `S(³He, p)` factors
`(3111/10000, 117/10000, 3405/10000, 0)` summing to `6633/10000 ≤ 1`, `P₁₂ = (1, 1, 1, -1)`,
and explicit `P₁₂ = !![0, 1; 1, 0]` vanishing (`S = 0`, `Γ = 0`) on `T=1` `ψ_T1 = ![1, -1]`
via `pauli_p12_forces_he3p_zero`. -/
theorem as66_9_plus_pauli_certificate (P_ell gammaW_sq : ℝ) :
    as66Energies 0 = 0 ∧
    as66Energies 1 = 3865 / 1000 ∧
    as66Energies 2 = 4577 / 1000 ∧
    as66Energies 3 = 5669 / 1000 ∧
    as66ExchangeParityP12 0 = 1 ∧
    as66ExchangeParityP12 1 = 1 ∧
    as66ExchangeParityP12 2 = 1 ∧
    as66ExchangeParityP12 3 = -1 ∧
    as66SpectroscopicHe3p 3 = 0 ∧
    (∑ i : Fin 4, as66SpectroscopicHe3p i) = 6633 / 10000 ∧
    (∑ i : Fin 4, as66SpectroscopicHe3p i) ≤ 1 ∧
    (∀ i : Fin 4, 0 ≤ as66SpectroscopicHe3p i ∧ as66SpectroscopicHe3p i ≤ 1) ∧
    (let P12 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
     let ψ_T1 : Fin 2 → ℝ := ![1, -1]
     let w_T0 : Fin 2 → ℝ := ![1, 1]
     P12ᵀ = P12 ∧
     P12.mulVec ψ_T1 = -ψ_T1 ∧
     P12.mulVec w_T0 = w_T0 ∧
     (dotProduct ψ_T1 w_T0) ^ 2 = 0 ∧
     partialDecayWidth P_ell gammaW_sq ((dotProduct ψ_T1 w_T0) ^ 2) = 0) := by
  have hsum : (∑ i : Fin 4, as66SpectroscopicHe3p i) = 6633 / 10000 := by
    simp [Fin.sum_univ_four, as66SpectroscopicHe3p]
    norm_num
  have hsum_le : (∑ i : Fin 4, as66SpectroscopicHe3p i) ≤ 1 := by
    rw [hsum]
    norm_num
  have hbounds : ∀ i : Fin 4, 0 ≤ as66SpectroscopicHe3p i ∧ as66SpectroscopicHe3p i ≤ 1 := by
    intro i
    fin_cases i <;> norm_num [as66SpectroscopicHe3p]
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsum, hsum_le, hbounds, ?_⟩
  let P12 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
  let ψ_T1 : Fin 2 → ℝ := ![1, -1]
  let w_T0 : Fin 2 → ℝ := ![1, 1]
  have hsym : P12ᵀ = P12 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P12]
  have hψ : P12.mulVec ψ_T1 = -ψ_T1 := by
    ext i; fin_cases i <;> simp [P12, ψ_T1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hw : P12.mulVec w_T0 = w_T0 := by
    ext i; fin_cases i <;> simp [P12, w_T0, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hz := pauli_p12_forces_he3p_zero P12 hsym ψ_T1 w_T0 hψ hw P_ell gammaW_sq
  exact ⟨hsym, hψ, hw, hz.1, hz.2⟩

/-- Exact `⁶⁶Ge(0⁺_{1..4})` `(t, p)` `T=1` Cooper-pair spectroscopic factors. -/
def ge66SpectroscopicTP : Fin 4 → ℚ := ![4614 / 10000, 3142 / 10000, 3 / 10000, 1241 / 10000]

/-- **Certificate: `⁶⁶Ge(0⁺_{1..4})` `(t, p)` `T=1` Cooper-Pair Strength (`P_2N = 9/10`)**:
All four `(t, p)` spectroscopic factors lie in `[0, 1]` and sum identically to `9 / 10 ≤ 1`. -/
theorem ge66_0_plus_tp_certificate :
    (∑ i : Fin 4, ge66SpectroscopicTP i) = 9 / 10 ∧
    (∑ i : Fin 4, ge66SpectroscopicTP i) ≤ 1 ∧
    (∀ i : Fin 4, 0 ≤ ge66SpectroscopicTP i ∧ ge66SpectroscopicTP i ≤ 1) := by
  have hsum : (∑ i : Fin 4, ge66SpectroscopicTP i) = 9 / 10 := by
    simp [Fin.sum_univ_four, ge66SpectroscopicTP]
    norm_num
  have hsum_le : (∑ i : Fin 4, ge66SpectroscopicTP i) ≤ 1 := by
    rw [hsum]
    norm_num
  refine ⟨hsum, hsum_le, fun i => ?_⟩
  fin_cases i <;> norm_num [ge66SpectroscopicTP]

end ConcreteCertificates

end InfoGeometry.Nuclear.FeshbachTripotentUnifiedTheory
