/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Analysis.SpectralErlangenResolventBerezinian
import InfoGeometry.Canonical.FiveGeneralizationsSynthesis
import InfoGeometry.Canonical.LivsicWignerSmithGramBridge
import InfoGeometry.Spectral.RelativeBirmanKreinSchurBerezinian
import InfoGeometry.Arithmetic.GradedSpectralGaloisRiemannBridge
import InfoGeometry.Canonical.GaloisInvariantSpectralMetric
import InfoGeometry.Canonical.RelativeBerezinianSchur
import InfoGeometry.Canonical.RelativeDistributionalSpectralShift
import InfoGeometry.Canonical.CliffordPinGradedAnomaly
import InfoGeometry.Physics.LivsicScatteringAndMultiPrimeCavity
import InfoGeometry.Physics.BlockCoherenceBKMEntropyBarrier
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Spectral–Birman–Krein–Livšic–Erlangen Cross-Module Bridge & Lane Extensions

Unifies and extends the spectral, scattering, Berezinian, and Galois–Clifford modules:

1. **Constructive Clifford & Non-Commutativity Witnesses (T16/T17)**:
   Explicit non-commuting witnesses in `Mat₂(ℝ)` and `Mat₂(ℂ)`, constructive
   inhabitants `witnessCliffordModular2`, `witnessCliffordModular4` (with non-scalar
   symmetric `H`), and `witnessCliffordPQ_1_1_2` via `cliffordModularToPQ`.
2. **M1 ↔ M2 ↔ M6 Bridges**:
   - `relativeBerezinian` as a quotient of `M1.berezinian` on coupled vs decoupled
     Peirce pencils, and `logDeriv_relativeBerezinian` via `M1.superTrace`.
   - Peirce `det₂` invariance via `Matrix.reindex finSumFinEquiv finSumFinEquiv`
     and `M6.peirce_moment_laws` (`Tr(H - H₀) = 0`).
   - Local Frobenius operator `M1.localFrobeniusOp` realized as a Peirce cavity via
     `M6.galois_artin_eulerFactor_as_relativeDet`.
   - Weyl–Galois metric contraction (`p^{-2 Re s}`) and ramp convexity combined
     with Weil–Gram positivity and Hermitian critical-axis localization.
3. **M5 ↔ M6 ↔ M1 Bridges**:
   - Exact `P ↔ Q` matrix adjoint dictionary between `M5` and `M6`.
   - Two-sided unitarity, Wigner–Smith Gram factorization, and Birman–Krein ratio.
   - Fixed-`E₀` Peirce realization `M6.relativeDet = det(S(E₀))`, exact
     log-derivative identity `deriv (det ∘ S) E₀ / det (S E₀) = Tr(R_- - R_+) = i Tr(Q_WS)`,
     and explicit `+ Tr(R_eff - 1)` pencil offset relative to `M6.logDeriv_relativeDet_eq_trace_shift`.
   - Hermitian (`ε = 0`) and dark-mode (`Wᴴ u = 0`) specialization of open-cavity poles
     to `M1.hermitian_eigenvalue_im_zero` and `M1.hilbertPolya_conditional_RH`.
4. **Repository Lane Extensions (Lanes 1, 4, 5)**:
   - Lane 1 (`GradedSpectralGaloisRiemannBridge`): `cyclotomic_dirichlet_1d_rep` Peirce
     Euler realization and positive-metric Weil–Gram conditional RH mirror collapse.
   - Lane 4 (`RelativeBerezinianSchur`, `RelativeDistributionalSpectralShift`,
     `CliffordPinGradedAnomaly`): `relativeBer` identification over `ℝ`, `Spectrum`
     mapping `δw` with `=ᵐ[volume]` and interval-integral Lifshitz–Krein identity,
     and `gradedAnomaly = 0 ↔ pinAnomalyClass = 0`.
   - Lane 5 (`LivsicScatteringAndMultiPrimeCavity`, `BlockCoherenceBKMEntropyBarrier`):
     `M5` ↔ `LivsicScatteringAndMultiPrimeCavity` alignment, `multiPrime_relativeDet`
     as a product of `M6.galois_artin_eulerFactor_as_relativeDet` factors, and
     `blockSignU` chiral `Γ`-action on `M6.coupledPeirceH`.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Canonical.SpectralBirmanKreinLivsicErlangenBridge

open Matrix
open scoped BigOperators Matrix ComplexOrder

abbrev M1_CliffordModularData := SpectralErlangenResolventBerezinian.CliffordModularData
abbrev M2_CliffordPQ := InfoGeometry.Canonical.FiveGeneralizationsSynthesis.CliffordPQ

/-! ## Section 1: T16 Non-Commutativity & Constructive T17 Clifford Witnesses -/

section CliffordAndNonCommutativityWitnesses

/-- Concrete non-commuting matrix pair in `Mat₂(ℂ)` (OpenGauss T16). -/
def bridgeWitnessMatC1 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]

/-- Concrete non-commuting matrix pair in `Mat₂(ℂ)` (OpenGauss T16). -/
def bridgeWitnessMatC2 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]

theorem bridge_noncomm_complex :
    bridgeWitnessMatC1 * bridgeWitnessMatC2 ≠ bridgeWitnessMatC2 * bridgeWitnessMatC1 := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [bridgeWitnessMatC1, bridgeWitnessMatC2, Matrix.mul_apply, Fin.sum_univ_two] at h01

/-- Concrete non-commuting matrix pair in `Mat₂(ℝ)` (OpenGauss T16). -/
def bridgeWitnessMatR1 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]

/-- Concrete non-commuting matrix pair in `Mat₂(ℝ)` (OpenGauss T16). -/
def bridgeWitnessMatR2 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]

theorem bridge_noncomm_real :
    bridgeWitnessMatR1 * bridgeWitnessMatR2 ≠ bridgeWitnessMatR2 * bridgeWitnessMatR1 := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [bridgeWitnessMatR1, bridgeWitnessMatR2, Matrix.mul_apply, Fin.sum_univ_two] at h01

private def cliffordJ2 : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]
private def cliffordEps2 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]

private lemma cliffordJ2_sq : cliffordJ2 * cliffordJ2 = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cliffordJ2, Matrix.mul_apply, Fin.sum_univ_two]

private lemma cliffordEps2_sq : cliffordEps2 * cliffordEps2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cliffordEps2, Matrix.mul_apply, Fin.sum_univ_two]

private lemma cliffordJ2_eps2_anticomm :
    cliffordJ2 * cliffordEps2 = -(cliffordEps2 * cliffordJ2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cliffordJ2, cliffordEps2, Matrix.mul_apply, Fin.sum_univ_two]

private lemma cliffordJ2_skew : cliffordJ2ᵀ = -cliffordJ2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cliffordJ2]

/-- Constructive 2-dimensional witness for `CliffordModularData 2`. -/
def witnessCliffordModular2 : SpectralErlangenResolventBerezinian.CliffordModularData 2 where
  J := cliffordJ2
  ε := cliffordEps2
  H := (1 : Matrix (Fin 2) (Fin 2) ℝ)
  J_sq := cliffordJ2_sq
  ε_sq := cliffordEps2_sq
  J_ε_anticomm := cliffordJ2_eps2_anticomm
  H_symm := Matrix.transpose_one
  J_skew := cliffordJ2_skew
  J_H_comm := by simp

private def blockJ4 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  Matrix.fromBlocks cliffordJ2 0 0 cliffordJ2

private def blockEps4 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  Matrix.fromBlocks cliffordEps2 0 0 cliffordEps2

private def blockH4 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)
    (1 : Matrix (Fin 2) (Fin 2) ℝ) ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))

/-- Constructive 4-dimensional witness for `CliffordModularData 4` with non-scalar
symmetric Hamiltonian `H` commuting with `J`. -/
def witnessCliffordModular4 : SpectralErlangenResolventBerezinian.CliffordModularData 4 where
  J := Matrix.reindexAlgEquiv ℝ ℝ (finSumFinEquiv (m := 2) (n := 2)) blockJ4
  ε := Matrix.reindexAlgEquiv ℝ ℝ (finSumFinEquiv (m := 2) (n := 2)) blockEps4
  H := Matrix.reindexAlgEquiv ℝ ℝ (finSumFinEquiv (m := 2) (n := 2)) blockH4
  J_sq := by
    have hblk : blockJ4 * blockJ4 = -1 := by
      unfold blockJ4
      rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
      ext (i | i) (j | j) <;> simp [cliffordJ2_sq, Matrix.one_apply]
    rw [← map_mul, show (-1 : Matrix (Fin 4) (Fin 4) ℝ) =
      Matrix.reindexAlgEquiv ℝ ℝ (finSumFinEquiv (m := 2) (n := 2)) (-1) by simp only [map_neg, map_one]]
    exact congrArg (Matrix.reindexAlgEquiv ℝ ℝ (finSumFinEquiv (m := 2) (n := 2))) hblk
  ε_sq := by
    have hblk : blockEps4 * blockEps4 = 1 := by
      unfold blockEps4
      rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
      ext (i | i) (j | j) <;> simp [cliffordEps2_sq, Matrix.one_apply]
    rw [← map_mul, ← map_one (Matrix.reindexAlgEquiv ℝ ℝ (finSumFinEquiv (m := 2) (n := 2)))]
    exact congrArg (Matrix.reindexAlgEquiv ℝ ℝ (finSumFinEquiv (m := 2) (n := 2))) hblk
  J_ε_anticomm := by
    have hblk : blockJ4 * blockEps4 = -(blockEps4 * blockJ4) := by
      unfold blockJ4 blockEps4
      rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      ext (i | i) (j | j) <;> simp [cliffordJ2_eps2_anticomm]
    rw [← map_mul, ← map_mul, ← map_neg]
    exact congrArg (Matrix.reindexAlgEquiv ℝ ℝ (finSumFinEquiv (m := 2) (n := 2))) hblk
  H_symm := by
    change (Matrix.reindex (finSumFinEquiv (m := 2) (n := 2))
      (finSumFinEquiv (m := 2) (n := 2)) blockH4)ᵀ =
      Matrix.reindex (finSumFinEquiv (m := 2) (n := 2))
        (finSumFinEquiv (m := 2) (n := 2)) blockH4
    rw [Matrix.transpose_reindex]
    congr 1
    unfold blockH4
    rw [Matrix.fromBlocks_transpose]
    simp [Matrix.transpose_smul, Matrix.transpose_one]
  J_skew := by
    have hblk : blockJ4ᵀ = -blockJ4 := by
      unfold blockJ4
      rw [Matrix.fromBlocks_transpose]
      ext (i | i) (j | j) <;> simp [cliffordJ2_skew]
    change (Matrix.reindex (finSumFinEquiv (m := 2) (n := 2))
      (finSumFinEquiv (m := 2) (n := 2)) blockJ4)ᵀ =
      -(Matrix.reindexAlgEquiv ℝ ℝ (finSumFinEquiv (m := 2) (n := 2)) blockJ4)
    rw [Matrix.transpose_reindex, ← map_neg]
    exact congrArg (Matrix.reindex (finSumFinEquiv (m := 2) (n := 2))
      (finSumFinEquiv (m := 2) (n := 2))) hblk
  J_H_comm := by
    rw [← map_mul, ← map_mul]
    congr 1
    unfold blockJ4 blockH4
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp

/-- The 4-dimensional witness Hamiltonian `witnessCliffordModular4.H` is genuinely non-scalar. -/
theorem witnessCliffordModular4_H_nonscalar :
    ∀ c : ℝ, witnessCliffordModular4.H ≠ c • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  intro c hc
  have h02 := congrFun (congrFun hc ⟨0, by decide⟩) ⟨2, by decide⟩
  have hL : witnessCliffordModular4.H ⟨0, by decide⟩ ⟨2, by decide⟩ = 1 := by
    change blockH4 ((finSumFinEquiv (m := 2) (n := 2)).symm ⟨0, by decide⟩)
      ((finSumFinEquiv (m := 2) (n := 2)).symm ⟨2, by decide⟩) = 1
    have h0 : (finSumFinEquiv (m := 2) (n := 2)).symm ⟨0, by decide⟩ = Sum.inl 0 := by decide
    have h2 : (finSumFinEquiv (m := 2) (n := 2)).symm ⟨2, by decide⟩ = Sum.inr 0 := by decide
    rw [h0, h2]
    simp [blockH4]
  have hR : (c • (1 : Matrix (Fin 4) (Fin 4) ℝ)) ⟨0, by decide⟩ ⟨2, by decide⟩ = 0 := by
    simp
  rw [hL, hR] at h02
  exact one_ne_zero h02

/-- Canonical embedding of any `CliffordModularData n` into `CliffordPQ 1 1 n` via `(ε, J)`. -/
def cliffordModularToPQ {n : ℕ}
    (D : SpectralErlangenResolventBerezinian.CliffordModularData n) :
    InfoGeometry.Canonical.FiveGeneralizationsSynthesis.CliffordPQ 1 1 n where
  γ i := if (i : ℕ) = 0 then D.ε else D.J
  sq_pos i hi := by
    have h0 : (i : ℕ) = 0 := Nat.lt_one_iff.mp hi
    simp [h0, D.ε_sq]
  sq_neg i hi := by
    have h0 : (i : ℕ) ≠ 0 := Nat.ne_of_gt hi
    simp [h0, D.J_sq]
  anticomm i j hij := by
    have hi2 : (i : ℕ) < 2 := i.isLt
    have hj2 : (j : ℕ) < 2 := j.isLt
    by_cases hi0 : (i : ℕ) = 0
    · have hj0 : (j : ℕ) ≠ 0 := fun hj0 => hij (Fin.ext (hi0.trans hj0.symm))
      simp only [hi0, ↓reduceIte, hj0]
      rw [D.J_ε_anticomm, neg_neg]
    · have hi1 : (i : ℕ) = 1 := by omega
      have hj0 : (j : ℕ) = 0 := by
        have hne : (j : ℕ) ≠ 1 := fun hj1 => hij (Fin.ext (hi1.trans hj1.symm))
        omega
      simp only [hi0, ↓reduceIte, hj0]
      exact D.J_ε_anticomm

/-- Constructive inhabitant for `CliffordPQ 1 1 2` from `witnessCliffordModular2`. -/
def witnessCliffordPQ_1_1_2 :
    InfoGeometry.Canonical.FiveGeneralizationsSynthesis.CliffordPQ 1 1 2 :=
  cliffordModularToPQ witnessCliffordModular2

theorem witnessCliffordPQ_1_1_2_noncomm :
    witnessCliffordPQ_1_1_2.γ 0 * witnessCliffordPQ_1_1_2.γ 1 ≠
      witnessCliffordPQ_1_1_2.γ 1 * witnessCliffordPQ_1_1_2.γ 0 := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [witnessCliffordPQ_1_1_2, cliffordModularToPQ, witnessCliffordModular2,
    cliffordJ2, cliffordEps2, Matrix.mul_apply, Fin.sum_univ_two] at h01
  linarith

end CliffordAndNonCommutativityWitnesses

/-! ## Section 2: M1 ↔ M2 ↔ M6 Bridges (Berezinian, `det₂`, Galois–Euler, Weyl Metric) -/

section M1_M2_M6_Bridges

private lemma trace_reindex_self {𝕜 α β : Type*} [AddCommMonoid 𝕜]
    [Fintype α] [Fintype β] (e : α ≃ β) (M : Matrix α α 𝕜) :
    (Matrix.reindex e e M).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e.symm (fun a => M a a)

private lemma z_smul_one_sub_reindex {𝕜 α β : Type*} [CommRing 𝕜]
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (z : 𝕜) (M : Matrix α α 𝕜) :
    z • (1 : Matrix β β 𝕜) - Matrix.reindex e e M =
      Matrix.reindex e e (z • (1 : Matrix α α 𝕜) - M) := by
  change z • (1 : Matrix β β 𝕜) - Matrix.reindexAlgEquiv 𝕜 𝕜 e M =
    Matrix.reindexAlgEquiv 𝕜 𝕜 e (z • (1 : Matrix α α 𝕜) - M)
  rw [map_sub, map_smul, map_one]

/-- **M6 ↔ M1 Berezinian Unification**:
Express `M6.relativeBerezinian` over `ℂ` as a quotient of `M1.berezinian` on
reindexed coupled vs decoupled Peirce pencils over `Fin (p₀ + q₀)` and `Fin (p₁ + q₁)`. -/
theorem relativeBerezinian_eq_M1_berezinian_quotient
    {p0 q0 p1 q1 : ℕ}
    (A0 : Matrix (Fin p0) (Fin p0) ℂ) (B0 : Matrix (Fin p0) (Fin q0) ℂ)
    (C0 : Matrix (Fin q0) (Fin p0) ℂ) (D0 : Matrix (Fin q0) (Fin q0) ℂ)
    (A1 : Matrix (Fin p1) (Fin p1) ℂ) (B1 : Matrix (Fin p1) (Fin q1) ℂ)
    (C1 : Matrix (Fin q1) (Fin p1) ℂ) (D1 : Matrix (Fin q1) (Fin q1) ℂ)
    (z : ℂ) :
    let e0 := finSumFinEquiv (m := p0) (n := q0)
    let e1 := finSumFinEquiv (m := p1) (n := q1)
    let H0 := Matrix.reindex e0 e0 (InfoGeometry.Spectral.RelativeBirmanKrein.coupledPeirceH A0 B0 C0 D0)
    let H0_dec := Matrix.reindex e0 e0 (InfoGeometry.Spectral.RelativeBirmanKrein.decoupledPeirceH A0 D0)
    let H1 := Matrix.reindex e1 e1 (InfoGeometry.Spectral.RelativeBirmanKrein.coupledPeirceH A1 B1 C1 D1)
    let H1_dec := Matrix.reindex e1 e1 (InfoGeometry.Spectral.RelativeBirmanKrein.decoupledPeirceH A1 D1)
    InfoGeometry.Spectral.RelativeBirmanKrein.relativeBerezinian A0 B0 C0 D0 A1 B1 C1 D1 z =
      SpectralErlangenResolventBerezinian.berezinian (z • 1 - H0) (z • 1 - H0_dec) /
        SpectralErlangenResolventBerezinian.berezinian (z • 1 - H1) (z • 1 - H1_dec) := by
  intro e0 e1 H0 H0_dec H1 H1_dec
  have hre : ∀ {p q : ℕ} (M : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ),
      (z • (1 : Matrix (Fin (p + q)) (Fin (p + q)) ℂ) -
        Matrix.reindex (finSumFinEquiv (m := p) (n := q)) (finSumFinEquiv (m := p) (n := q)) M).det =
      (z • (1 : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) - M).det := by
    intro p q M
    rw [z_smul_one_sub_reindex, Matrix.det_reindex_self]
  unfold InfoGeometry.Spectral.RelativeBirmanKrein.relativeBerezinian
    InfoGeometry.Spectral.RelativeBirmanKrein.relativeDet
    SpectralErlangenResolventBerezinian.berezinian
  dsimp only [H0, H0_dec, H1, H1_dec]
  rw [hre, hre, hre, hre]

/-- **M6 ↔ M1 Supertrace Log-Derivative Unification**:
Rewrites `M6.logDeriv_relativeBerezinian_eq_supertrace_shift` in terms of `M1.superTrace`
both on the `P`-sectors (`Fin p₀`, `Fin p₁`) and on the full reindexed block resolvents. -/
theorem logDeriv_relativeBerezinian_eq_M1_superTrace_shift
    {p0 q0 p1 q1 : ℕ}
    (A0 RP0_0 Reff0 : Matrix (Fin p0) (Fin p0) ℂ) (B0 : Matrix (Fin p0) (Fin q0) ℂ)
    (C0 : Matrix (Fin q0) (Fin p0) ℂ) (D0 RQ0_0 : Matrix (Fin q0) (Fin q0) ℂ)
    (A1 RP0_1 Reff1 : Matrix (Fin p1) (Fin p1) ℂ) (B1 : Matrix (Fin p1) (Fin q1) ℂ)
    (C1 : Matrix (Fin q1) (Fin p1) ℂ) (D1 RQ0_1 : Matrix (Fin q1) (Fin q1) ℂ) (z₀ : ℂ)
    (hRP0 : (z₀ • 1 - A0) * RP0_0 = 1) (hRQ0 : (z₀ • 1 - D0) * RQ0_0 = 1)
    (hReff0 : ((z₀ • 1 - A0) - InfoGeometry.Spectral.RelativeBirmanKrein.selfEnergyP B0 RQ0_0 C0) * Reff0 = 1)
    (hRP1 : (z₀ • 1 - A1) * RP0_1 = 1) (hRQ1 : (z₀ • 1 - D1) * RQ0_1 = 1)
    (hReff1 : ((z₀ • 1 - A1) - InfoGeometry.Spectral.RelativeBirmanKrein.selfEnergyP B1 RQ0_1 C1) * Reff1 = 1) :
    let e0 := finSumFinEquiv (m := p0) (n := q0)
    let e1 := finSumFinEquiv (m := p1) (n := q1)
    let R0_cpl := Matrix.reindex e0 e0
      (InfoGeometry.Spectral.RelativeBirmanKrein.coupledBlockResolvent B0 C0 RQ0_0 Reff0)
    let R0_dec := Matrix.reindex e0 e0
      (InfoGeometry.Spectral.RelativeBirmanKrein.decoupledBlockResolvent RP0_0 RQ0_0)
    let R1_cpl := Matrix.reindex e1 e1
      (InfoGeometry.Spectral.RelativeBirmanKrein.coupledBlockResolvent B1 C1 RQ0_1 Reff1)
    let R1_dec := Matrix.reindex e1 e1
      (InfoGeometry.Spectral.RelativeBirmanKrein.decoupledBlockResolvent RP0_1 RQ0_1)
    deriv (InfoGeometry.Spectral.RelativeBirmanKrein.relativeBerezinian A0 B0 C0 D0 A1 B1 C1 D1) z₀ /
        InfoGeometry.Spectral.RelativeBirmanKrein.relativeBerezinian A0 B0 C0 D0 A1 B1 C1 D1 z₀ =
      SpectralErlangenResolventBerezinian.superTrace
        (Reff0 * (1 + B0 * (RQ0_0 * RQ0_0) * C0) - RP0_0)
        (Reff1 * (1 + B1 * (RQ0_1 * RQ0_1) * C1) - RP0_1) ∧
      SpectralErlangenResolventBerezinian.superTrace
        (Reff0 * (1 + B0 * (RQ0_0 * RQ0_0) * C0) - RP0_0)
        (Reff1 * (1 + B1 * (RQ0_1 * RQ0_1) * C1) - RP0_1) =
        SpectralErlangenResolventBerezinian.superTrace R0_cpl R1_cpl -
          SpectralErlangenResolventBerezinian.superTrace R0_dec R1_dec := by
  intro e0 e1 R0_cpl R0_dec R1_cpl R1_dec
  have hlog := InfoGeometry.Spectral.RelativeBirmanKrein.logDeriv_relativeBerezinian_eq_supertrace_shift
    A0 RP0_0 Reff0 B0 C0 D0 RQ0_0 A1 RP0_1 Reff1 B1 C1 D1 RQ0_1 z₀
    hRP0 hRQ0 hReff0 hRP1 hRQ1 hReff1
  refine ⟨hlog, ?_⟩
  have h0 := InfoGeometry.Spectral.RelativeBirmanKrein.feshbach_trace_shift_eq_polarized
    B0 C0 RP0_0 Reff0 RQ0_0
  have h1 := InfoGeometry.Spectral.RelativeBirmanKrein.feshbach_trace_shift_eq_polarized
    B1 C1 RP0_1 Reff1 RQ0_1
  have htr0 :
      R0_cpl.trace - R0_dec.trace =
        (InfoGeometry.Spectral.RelativeBirmanKrein.coupledBlockResolvent B0 C0 RQ0_0 Reff0 -
          InfoGeometry.Spectral.RelativeBirmanKrein.decoupledBlockResolvent RP0_0 RQ0_0).trace := by
    dsimp only [R0_cpl, R0_dec]
    rw [trace_reindex_self, trace_reindex_self, Matrix.trace_sub]
  have htr1 :
      R1_cpl.trace - R1_dec.trace =
        (InfoGeometry.Spectral.RelativeBirmanKrein.coupledBlockResolvent B1 C1 RQ0_1 Reff1 -
          InfoGeometry.Spectral.RelativeBirmanKrein.decoupledBlockResolvent RP0_1 RQ0_1).trace := by
    dsimp only [R1_cpl, R1_dec]
    rw [trace_reindex_self, trace_reindex_self, Matrix.trace_sub]
  unfold SpectralErlangenResolventBerezinian.superTrace
  rw [← h0, ← h1, ← htr0, ← htr1]
  abel

/-- **M2 ↔ M6 Peirce `det₂` Invariance**:
Because `Tr(H - H₀) = 0` (`M6.peirce_moment_laws`), the exponential trace-counterterm
in Carleman's regularized Fredholm determinant `M2.det2` cancels identically between
coupled and decoupled Peirce pencils, recovering `M6.relativeDet` unconditionally. -/
theorem peirce_det2_ratio_eq_relativeDet {p q : ℕ}
    (A : Matrix (Fin p) (Fin p) ℂ) (B : Matrix (Fin p) (Fin q) ℂ)
    (C : Matrix (Fin q) (Fin p) ℂ) (D : Matrix (Fin q) (Fin q) ℂ) (z : ℂ) :
    let e := finSumFinEquiv (m := p) (n := q)
    let H := InfoGeometry.Spectral.RelativeBirmanKrein.coupledPeirceH A B C D
    let H0 := InfoGeometry.Spectral.RelativeBirmanKrein.decoupledPeirceH A D
    InfoGeometry.Canonical.FiveGeneralizationsSynthesis.det2
        (Matrix.reindex e e (z • 1 - H) - 1) /
      InfoGeometry.Canonical.FiveGeneralizationsSynthesis.det2
        (Matrix.reindex e e (z • 1 - H0) - 1) =
      InfoGeometry.Spectral.RelativeBirmanKrein.relativeDet A B C D z := by
  intro e H H0
  have htr_diff : (Matrix.reindex e e (z • 1 - H) - 1).trace =
      (Matrix.reindex e e (z • 1 - H0) - 1).trace := by
    rw [Matrix.trace_sub, Matrix.trace_sub, trace_reindex_self, trace_reindex_self]
    have hzero : (z • (1 : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) - H).trace -
        (z • (1 : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) - H0).trace = 0 := by
      rw [← Matrix.trace_sub]
      have hsub : (z • (1 : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) - H) -
          (z • (1 : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) - H0) = -(H - H0) := by
        abel
      rw [hsub, Matrix.trace_neg, (InfoGeometry.Spectral.RelativeBirmanKrein.peirce_moment_laws A B C D).2.1,
        neg_zero]
    have heq : (z • (1 : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) - H).trace =
        (z • (1 : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) - H0).trace := sub_eq_zero.mp hzero
    rw [heq]
  have h1H : (1 + (Matrix.reindex e e (z • 1 - H) - 1)).det = (z • 1 - H).det := by
    rw [add_sub_cancel, Matrix.det_reindex_self]
  have h1H0 : (1 + (Matrix.reindex e e (z • 1 - H0) - 1)).det = (z • 1 - H0).det := by
    rw [add_sub_cancel, Matrix.det_reindex_self]
  unfold InfoGeometry.Canonical.FiveGeneralizationsSynthesis.det2
    InfoGeometry.Spectral.RelativeBirmanKrein.relativeDet
  rw [h1H, h1H0, htr_diff]
  have hexp_ne : Complex.exp (-((Matrix.reindex e e (z • 1 - H0) - 1).trace)) ≠ 0 :=
    Complex.exp_ne_zero _
  field_simp [hexp_ne]
  rfl

/-- **M1 ↔ M6 Local Frobenius Operator as Peirce Cavity**:
Realizes `det(I - localFrobeniusOp ρ p s σ)` as a `2d × 2d` Peirce relative determinant
via `M6.galois_artin_eulerFactor_as_relativeDet`. -/
theorem localFrobeniusOp_eulerFactor_as_relativeDet
    {G : Type*} [Group G] {d : ℕ}
    (ρ : G →* (Matrix (Fin d) (Fin d) ℂ)ˣ) (p : ℕ) (s : ℂ) (σ : G) (z : ℂ) :
    let α := Complex.exp (-((Real.log (p : ℝ) : ℂ) * s))
    let ρM : G →* Matrix (Fin d) (Fin d) ℂ :=
      (Units.coeHom (Matrix (Fin d) (Fin d) ℂ)).comp ρ
    (1 - SpectralErlangenResolventBerezinian.localFrobeniusOp ρ p s σ).det =
      InfoGeometry.Spectral.RelativeBirmanKrein.relativeDet
        ((z - 1) • (1 : Matrix (Fin d) (Fin d) ℂ))
        (1 : Matrix (Fin d) (Fin d) ℂ)
        (ρM σ)
        ((z - α⁻¹) • (1 : Matrix (Fin d) (Fin d) ℂ)) z := by
  intro α ρM
  have hα : α ≠ 0 := Complex.exp_ne_zero _
  rw [InfoGeometry.Spectral.RelativeBirmanKrein.galois_artin_eulerFactor_as_relativeDet
    ρM σ α z hα]
  rfl

/-- **M1 ↔ Weyl–Galois Metric Contraction**:
`M1.localFrobeniusOp` acts as a `p^{-2 Re s}` scaled isometry in `weylGaloisMetric ρ`,
together with the Frobenius power-trace law `M1.localFrobeniusOp_pow_trace`. -/
theorem localFrobeniusOp_weyl_metric_contraction
    {G : Type*} [Group G] [Fintype G] {d : ℕ}
    (ρ : G →* (Matrix (Fin d) (Fin d) ℂ)ˣ) {p : ℕ} (hp : 1 ≤ p)
    (s : ℂ) (σ : G) (m : ℕ) :
    let T := SpectralErlangenResolventBerezinian.localFrobeniusOp ρ p s σ
    (Tᴴ * InfoGeometry.Canonical.GaloisInvariantSpectralMetric.weylGaloisMetric ρ * T =
      (((p : ℝ) ^ (-2 * s.re) : ℝ) : ℂ) •
        InfoGeometry.Canonical.GaloisInvariantSpectralMetric.weylGaloisMetric ρ) ∧
    ((T ^ m).trace =
      Complex.exp (-((m : ℂ) * ((Real.log (p : ℝ) : ℂ) * s))) *
        ((ρ (σ ^ m) : Matrix (Fin d) (Fin d) ℂ)).trace) := by
  intro T
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (Nat.ne_of_gt hp)
  have htransfer : T = InfoGeometry.Canonical.GaloisSpectralTraceResolvent.transfer ρ p s σ := rfl
  have hscale := InfoGeometry.Canonical.GaloisInvariantSpectralMetric.transfer_metric_scale ρ p s σ
  rw [← htransfer] at hscale
  have hnorm2 : ‖PrimeDrumScatteringAndConvexGenerator.primeRoundTripAmp p s‖ ^ 2 =
      (p : ℝ) ^ (-2 * s.re) := by
    unfold PrimeDrumScatteringAndConvexGenerator.primeRoundTripAmp
    rw [Complex.norm_exp]
    have hre : (-((Real.log (p : ℝ) : ℂ) * s)).re = -(Real.log (p : ℝ) * s.re) := by
      rw [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hre, ← Real.exp_nat_mul, Nat.cast_ofNat, Real.rpow_def_of_pos hp_pos]
    congr 1
    ring
  rw [hnorm2] at hscale
  exact ⟨hscale, SpectralErlangenResolventBerezinian.localFrobeniusOp_pow_trace ρ p s σ m⟩

/-- **M1 ↔ M2 Convexity, Weil–Gram Positivity, & Conditional Critical-Axis Theorem**:
Combines `M2.convexOn_galoisProjectedPrimitive`, `M2.weil_gram_convolution_nonneg`
on `weylGaloisMetric ρ`, and `M1.hilbertPolya_conditional_RH`. -/
theorem galoisProjectedPrimitive_weil_and_conditional_RH
    {G : Type*} [Group G] [Fintype G] {d N : ℕ}
    (ρ : G →* (Matrix (Fin d) (Fin d) ℂ)ˣ)
    (u : Fin d → ℂ) (w : Fin N → ℝ) (hw : ∀ k, 0 ≤ w k) (loc : Fin N → ℝ)
    (f : Fin d → ℂ)
    {n : ℕ} (Ξ : ℂ → ℂ) (H : Matrix (Fin n) (Fin n) ℂ) (hH : H.IsHermitian)
    (C : ℂ) (hC : C ≠ 0)
    (hspec : ∀ s : ℂ, Ξ s = C * (s • (1 : Matrix (Fin n) (Fin n) ℂ) - H).det) :
    ConvexOn ℝ Set.univ (InfoGeometry.Canonical.FiveGeneralizationsSynthesis.galoisProjectedPrimitive ρ u w loc) ∧
    0 ≤ (star f ⬝ᵥ (InfoGeometry.Canonical.GaloisInvariantSpectralMetric.weylGaloisMetric ρ *ᵥ f)).re ∧
    (∀ {s : ℂ}, Ξ s = 0 → s.im = 0) := by
  have hposdef :=
    (InfoGeometry.Canonical.GaloisInvariantSpectralMetric.weylGaloisMetric_posDef_and_invariant ρ).1
  refine ⟨InfoGeometry.Canonical.FiveGeneralizationsSynthesis.convexOn_galoisProjectedPrimitive
      ρ u w hw loc,
    InfoGeometry.Canonical.FiveGeneralizationsSynthesis.weil_gram_convolution_nonneg
      _ hposdef.posSemidef f,
    fun {s} hs => SpectralErlangenResolventBerezinian.hilbertPolya_conditional_RH
      Ξ H hH C hC hspec hs⟩

end M1_M2_M6_Bridges

/-! ## Section 3: M5 ↔ M6 ↔ M1 Bridges (Livšic Adjoint Dictionary, Peirce Realization, Open Cavities) -/

section M5_M6_M1_Bridges

/-- **M5 ↔ M6 `P ↔ Q` Propagator Adjoint Dictionary**:
`M5.livsicEffPlus HQ W ε E` equals `M6.livsicPropagator HQ Wᴴ E ε`. -/
theorem livsicEffPlus_eq_M6_livsicPropagator
    {nP nQ : Type*} [Fintype nP] [Fintype nQ] [DecidableEq nQ]
    (HQ : Matrix nQ nQ ℂ) (W : Matrix nQ nP ℂ) (ε E : ℝ) :
    InfoGeometry.Canonical.LivsicWignerSmithGramBridge.livsicEffPlus HQ W ε E =
      InfoGeometry.Spectral.RelativeBirmanKrein.livsicPropagator HQ Wᴴ E ε := by
  unfold InfoGeometry.Canonical.LivsicWignerSmithGramBridge.livsicEffPlus
    InfoGeometry.Spectral.RelativeBirmanKrein.livsicPropagator
  rw [Matrix.conjTranspose_conjTranspose]

/-- **M5 ↔ M6 `P ↔ Q` Scattering Matrix Adjoint Dictionary**:
`M5.livsicSMatrix W R ε` equals `M6.livsicSMatrix Wᴴ R ε`. -/
theorem livsicSMatrix_eq_M6_livsicSMatrix
    {nP nQ : Type*} [Fintype nP] [DecidableEq nP] [Fintype nQ]
    (W : Matrix nQ nP ℂ) (R : Matrix nQ nQ ℂ) (ε : ℝ) :
    InfoGeometry.Canonical.LivsicWignerSmithGramBridge.livsicSMatrix W R ε =
      InfoGeometry.Spectral.RelativeBirmanKrein.livsicSMatrix Wᴴ R ε := by
  unfold InfoGeometry.Canonical.LivsicWignerSmithGramBridge.livsicSMatrix
    InfoGeometry.Spectral.RelativeBirmanKrein.livsicSMatrix
  rw [Matrix.conjTranspose_conjTranspose]

/-- **Two-Sided Unitarity Lift (M6 → M5)**:
Lifts `M6.livsicSMatrix_unitary` (`Sᴴ S = 1 ∧ S Sᴴ = 1`) to `M5.livsicSMatrix`. -/
theorem m5_livsicSMatrix_unitary
    {nP nQ : Type*} [Fintype nP] [DecidableEq nP] [Fintype nQ] [DecidableEq nQ]
    {HQ Rplus : Matrix nQ nQ ℂ} (hHQ : HQ.IsHermitian)
    (W : Matrix nQ nP ℂ) (ε E : ℝ)
    (hRL : Rplus * InfoGeometry.Canonical.LivsicWignerSmithGramBridge.livsicEffPlus HQ W ε E = 1)
    (hRR : InfoGeometry.Canonical.LivsicWignerSmithGramBridge.livsicEffPlus HQ W ε E * Rplus = 1) :
    let S := InfoGeometry.Canonical.LivsicWignerSmithGramBridge.livsicSMatrix W Rplus ε
    Sᴴ * S = 1 ∧ S * Sᴴ = 1 := by
  intro S
  have hRL' : Rplus * InfoGeometry.Spectral.RelativeBirmanKrein.livsicPropagator HQ Wᴴ E ε = 1 := by
    rw [← livsicEffPlus_eq_M6_livsicPropagator]
    exact hRL
  have hRR' : InfoGeometry.Spectral.RelativeBirmanKrein.livsicPropagator HQ Wᴴ E ε * Rplus = 1 := by
    rw [← livsicEffPlus_eq_M6_livsicPropagator]
    exact hRR
  simpa [S, livsicSMatrix_eq_M6_livsicSMatrix] using
    InfoGeometry.Spectral.RelativeBirmanKrein.livsicSMatrix_unitary HQ Rplus Wᴴ E ε hHQ hRL' hRR'

/-- **Wigner–Smith Gram & Birman–Krein Bridge (M5)**:
Unifies Gram factorization, quadratic passivity (`hε : 0 ≤ ε`), and Birman–Krein determinant ratio. -/
theorem wignerSmith_birmanKrein_bridge
    {nP nQ : Type*} [Fintype nP] [DecidableEq nP] [Fintype nQ] [DecidableEq nQ]
    {HQ Rplus : Matrix nQ nQ ℂ} (hHQ : HQ.IsHermitian)
    (W : Matrix nQ nP ℂ) {ε : ℝ} (hε : 0 ≤ ε) (E : ℝ)
    (hR_right : InfoGeometry.Canonical.LivsicWignerSmithGramBridge.livsicEffPlus HQ W ε E * Rplus = 1)
    (v : nP → ℂ) :
    let S := InfoGeometry.Canonical.LivsicWignerSmithGramBridge.livsicSMatrix W Rplus ε
    let Q := InfoGeometry.Canonical.LivsicWignerSmithGramBridge.wignerSmithMatrix W Rplus ε
    Q = ((2 * ε : ℝ) : ℂ) • ((Rplus * W)ᴴ * (Rplus * W)) ∧
    (0 ≤ (∑ a : nP, star (v a) * (Q.mulVec v) a).re ∧
      (∑ a : nP, star (v a) * (Q.mulVec v) a).im = 0) ∧
    S.det =
      (InfoGeometry.Canonical.LivsicWignerSmithGramBridge.livsicEffMinus HQ W ε E).det /
        (InfoGeometry.Canonical.LivsicWignerSmithGramBridge.livsicEffPlus HQ W ε E).det :=
  ⟨InfoGeometry.Canonical.LivsicWignerSmithGramBridge.wignerSmithMatrix_eq_gram hHQ W ε E hR_right,
   InfoGeometry.Canonical.LivsicWignerSmithGramBridge.wignerSmithMatrix_quadratic_nonneg
     hHQ W hε E hR_right v,
   InfoGeometry.Canonical.LivsicWignerSmithGramBridge.det_livsicSMatrix_eq_birmanKrein_ratio
     HQ Rplus W ε E hR_right⟩

/-- **Fixed-`E₀` Peirce Realization of `det(S(E₀))`**:
At fixed evaluation energy `z = (E₀ : ℂ)`, `M6.relativeDet A B C D E₀ = det(M5.livsicSMatrix W Rplus ε)`
for `A = (E₀ - 1) • 1`, `B = Wᴴ`, `C = (2 i ε) • W`, `D = HQ - (i ε) • (W * Wᴴ)`. -/
theorem livsicSMatrix_det_eq_peirce_relativeDet
    {nP nQ : Type*} [Fintype nP] [DecidableEq nP] [Fintype nQ] [DecidableEq nQ]
    (HQ Rplus : Matrix nQ nQ ℂ) (W : Matrix nQ nP ℂ) (ε E₀ : ℝ)
    (hR_right : InfoGeometry.Canonical.LivsicWignerSmithGramBridge.livsicEffPlus HQ W ε E₀ * Rplus = 1) :
    let A : Matrix nP nP ℂ := ((E₀ : ℂ) - 1) • 1
    let B : Matrix nP nQ ℂ := Wᴴ
    let C : Matrix nQ nP ℂ := (2 * Complex.I * (ε : ℂ)) • W
    let D : Matrix nQ nQ ℂ := HQ - (Complex.I * (ε : ℂ)) • (W * Wᴴ)
    InfoGeometry.Spectral.RelativeBirmanKrein.relativeDet A B C D (E₀ : ℂ) =
      Matrix.det (InfoGeometry.Canonical.LivsicWignerSmithGramBridge.livsicSMatrix W Rplus ε) := by
  intro A B C D
  have hRP : ((E₀ : ℂ) • (1 : Matrix nP nP ℂ) - A) * (1 : Matrix nP nP ℂ) = 1 := by
    dsimp only [A]
    rw [← sub_smul]
    simp
  have hRQ : ((E₀ : ℂ) • (1 : Matrix nQ nQ ℂ) - D) * Rplus = 1 := by
    have hD : (E₀ : ℂ) • (1 : Matrix nQ nQ ℂ) - D =
        InfoGeometry.Canonical.LivsicWignerSmithGramBridge.livsicEffPlus HQ W ε E₀ := by
      dsimp only [D]
      unfold InfoGeometry.Canonical.LivsicWignerSmithGramBridge.livsicEffPlus
      abel
    rw [hD]
    exact hR_right
  rw [(InfoGeometry.Spectral.RelativeBirmanKrein.relativeDet_eq_schur_and_duality
    A 1 B C D Rplus (E₀ : ℂ) hRP hRQ).1]
  unfold InfoGeometry.Spectral.RelativeBirmanKrein.selfEnergyP
    InfoGeometry.Canonical.LivsicWignerSmithGramBridge.livsicSMatrix
  dsimp only [B, C]
  rw [Matrix.one_mul, Matrix.mul_smul, Matrix.mul_assoc]

/-- **Exact Log-Derivative of `det(S(E))` & `+ Tr(R_eff - 1)` Peirce Pencil Comparison**:
Proves:
1) `deriv (fun E => det (S(E))) E₀ / det (S(E₀)) = Tr(R_+ᴴ - R_+) = i Tr(Q_WS)`,
   equivalently `-i Tr(R_+ᴴ - R_+) = Tr(Q_WS)`;
2) Comparing with `M6.logDeriv_relativeDet_eq_trace_shift` at `z₀ = E₀` yields the exact
   `+ Tr(R_eff - 1)` offset from `z`-dependence in the `P`-block pencil `z • 1 - A`. -/
theorem livsicSMatrix_logDeriv_and_peirce_pencil_offset
    {p q : ℕ}
    {HQ : Matrix (Fin q) (Fin q) ℂ} (hHQ : HQ.IsHermitian)
    (W : Matrix (Fin q) (Fin p) ℂ) (ε E₀ : ℝ)
    (R : ℝ → Matrix (Fin q) (Fin q) ℂ)
    (hcert : ∀ E : ℝ,
      InfoGeometry.Canonical.LivsicWignerSmithGramBridge.livsicEffPlus HQ W ε E * R E = 1) :
    let S := fun E : ℝ =>
      InfoGeometry.Canonical.LivsicWignerSmithGramBridge.livsicSMatrix W (R E) ε
    let R0 := R E₀
    let Qws := InfoGeometry.Canonical.LivsicWignerSmithGramBridge.wignerSmithMatrix W R0 ε
    let A : Matrix (Fin p) (Fin p) ℂ := ((E₀ : ℂ) - 1) • 1
    let B : Matrix (Fin p) (Fin q) ℂ := Wᴴ
    let C : Matrix (Fin q) (Fin p) ℂ := (2 * Complex.I * (ε : ℂ)) • W
    let D : Matrix (Fin q) (Fin q) ℂ := HQ - (Complex.I * (ε : ℂ)) • (W * Wᴴ)
    let Reff := (S E₀)ᴴ
    (deriv (fun E : ℝ => Matrix.det (S E)) E₀ / Matrix.det (S E₀) = (R0ᴴ - R0).trace ∧
      (R0ᴴ - R0).trace = Complex.I * Qws.trace ∧
      -Complex.I * (R0ᴴ - R0).trace = Qws.trace) ∧
    (deriv (InfoGeometry.Spectral.RelativeBirmanKrein.relativeDet A B C D) (E₀ : ℂ) /
        InfoGeometry.Spectral.RelativeBirmanKrein.relativeDet A B C D (E₀ : ℂ) =
      (deriv (fun E : ℝ => Matrix.det (S E)) E₀ / Matrix.det (S E₀)) + (Reff - 1).trace) := by
  intro S R0 Qws A B C D Reff
  let Hplus : Matrix (Fin q) (Fin q) ℂ := HQ - (Complex.I * (ε : ℂ)) • (W * Wᴴ)
  let Hminus : Matrix (Fin q) (Fin q) ℂ := HQ + (Complex.I * (ε : ℂ)) • (W * Wᴴ)
  have hplus_eq : ∀ E : ℝ,
      InfoGeometry.Canonical.LivsicWignerSmithGramBridge.livsicEffPlus HQ W ε E =
        (E : ℂ) • 1 - Hplus := by
    intro E
    unfold InfoGeometry.Canonical.LivsicWignerSmithGramBridge.livsicEffPlus
    dsimp only [Hplus]
    abel
  have hminus_eq : ∀ E : ℝ,
      InfoGeometry.Canonical.LivsicWignerSmithGramBridge.livsicEffMinus HQ W ε E =
        (E : ℂ) • 1 - Hminus := by
    intro E
    unfold InfoGeometry.Canonical.LivsicWignerSmithGramBridge.livsicEffMinus
    dsimp only [Hminus]
    abel
  have hR0_left : R0 * InfoGeometry.Canonical.LivsicWignerSmithGramBridge.livsicEffPlus HQ W ε E₀ = 1 := by
    have hdet : ((E₀ : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ) - Hplus).det ≠ 0 := by
      intro h0
      have h1 := congrArg Matrix.det (hcert E₀)
      rw [hplus_eq E₀, Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
      exact zero_ne_one h1
    have hinv : ((E₀ : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ) - Hplus)⁻¹ = R0 := by
      apply Matrix.inv_eq_right_inv
      rw [← hplus_eq E₀]
      exact hcert E₀
    rw [hplus_eq E₀, ← hinv]
    exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)
  have hdetPlus_ne : ((E₀ : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ) - Hplus).det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det (hcert E₀)
    rw [hplus_eq E₀, Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  have hdetMinus_eq :
      ((E₀ : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ) - Hminus) * R0ᴴ = 1 := by
    rw [← hminus_eq E₀,
      ← InfoGeometry.Canonical.LivsicWignerSmithGramBridge.livsicEffPlus_conjTranspose hHQ W ε E₀,
      ← Matrix.conjTranspose_mul, hR0_left, Matrix.conjTranspose_one]
  have hdetMinus_ne : ((E₀ : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ) - Hminus).det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det hdetMinus_eq
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  have hinvPlus : ((E₀ : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ) - Hplus)⁻¹ = R0 :=
    Matrix.inv_eq_right_inv (by rw [← hplus_eq E₀]; exact hcert E₀)
  have hinvMinus : ((E₀ : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ) - Hminus)⁻¹ = R0ᴴ :=
    Matrix.inv_eq_right_inv hdetMinus_eq
  have hdPlus :
      HasDerivAt (fun E : ℝ => ((E : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ) - Hplus).det)
        (((E₀ : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ) - Hplus).det * R0.trace) E₀ := by
    have hc := (SpectralErlangenResolventBerezinian.hasDerivAt_resolvent_det Hplus (E₀ : ℂ) hdetPlus_ne).comp_ofReal
    rwa [hinvPlus] at hc
  have hdMinus :
      HasDerivAt (fun E : ℝ => ((E : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ) - Hminus).det)
        (((E₀ : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ) - Hminus).det * R0ᴴ.trace) E₀ := by
    have hc := (SpectralErlangenResolventBerezinian.hasDerivAt_resolvent_det Hminus (E₀ : ℂ) hdetMinus_ne).comp_ofReal
    rwa [hinvMinus] at hc
  have hS_ratio : (fun E : ℝ => Matrix.det (S E)) =
      fun E : ℝ => ((E : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ) - Hminus).det /
        ((E : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ) - Hplus).det := by
    ext E
    change Matrix.det (InfoGeometry.Canonical.LivsicWignerSmithGramBridge.livsicSMatrix W (R E) ε) = _
    rw [InfoGeometry.Canonical.LivsicWignerSmithGramBridge.det_livsicSMatrix_eq_birmanKrein_ratio
      HQ (R E) W ε E (hcert E), hminus_eq E, hplus_eq E]
  have hS_ne : Matrix.det (S E₀) ≠ 0 := by
    have h1 := congrFun hS_ratio E₀
    rw [h1]
    exact div_ne_zero hdetMinus_ne hdetPlus_ne
  have hdS : HasDerivAt (fun E : ℝ => Matrix.det (S E))
      (Matrix.det (S E₀) * (R0ᴴ - R0).trace) E₀ := by
    rw [hS_ratio]
    convert hdMinus.div hdPlus hdetPlus_ne using 1
    have h1 := congrFun hS_ratio E₀
    rw [h1, Matrix.trace_sub]
    field_simp [hdetPlus_ne]
  have hlogS : deriv (fun E : ℝ => Matrix.det (S E)) E₀ / Matrix.det (S E₀) = (R0ᴴ - R0).trace := by
    rw [hdS.deriv, mul_div_cancel_left₀ _ hS_ne]
  have hdiff_alt :
      R0ᴴ - R0 = (2 * Complex.I * (ε : ℂ)) • (R0 * (W * Wᴴ) * R0ᴴ) := by
    have hMeq : InfoGeometry.Canonical.LivsicWignerSmithGramBridge.livsicEffPlus HQ W ε E₀ -
        InfoGeometry.Canonical.LivsicWignerSmithGramBridge.livsicEffMinus HQ W ε E₀ =
        (2 * Complex.I * (ε : ℂ)) • (W * Wᴴ) := by
      unfold InfoGeometry.Canonical.LivsicWignerSmithGramBridge.livsicEffPlus
        InfoGeometry.Canonical.LivsicWignerSmithGramBridge.livsicEffMinus
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have hRM_conj : InfoGeometry.Canonical.LivsicWignerSmithGramBridge.livsicEffMinus HQ W ε E₀ * R0ᴴ = 1 := by
      rw [hminus_eq E₀]
      exact hdetMinus_eq
    calc
      R0ᴴ - R0
          = (R0 * InfoGeometry.Canonical.LivsicWignerSmithGramBridge.livsicEffPlus HQ W ε E₀) * R0ᴴ -
              R0 * (InfoGeometry.Canonical.LivsicWignerSmithGramBridge.livsicEffMinus HQ W ε E₀ * R0ᴴ) := by
                rw [hR0_left, hRM_conj, Matrix.one_mul, Matrix.mul_one]
      _ = R0 * (InfoGeometry.Canonical.LivsicWignerSmithGramBridge.livsicEffPlus HQ W ε E₀ -
              InfoGeometry.Canonical.LivsicWignerSmithGramBridge.livsicEffMinus HQ W ε E₀) * R0ᴴ := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      _ = (2 * Complex.I * (ε : ℂ)) • (R0 * (W * Wᴴ) * R0ᴴ) := by
            rw [hMeq, Matrix.mul_smul, Matrix.smul_mul]
  have htr_Q : (R0ᴴ - R0).trace = Complex.I * Qws.trace := by
    have hgram := InfoGeometry.Canonical.LivsicWignerSmithGramBridge.wignerSmithMatrix_eq_gram
      hHQ W ε E₀ (hcert E₀)
    change (R0ᴴ - R0).trace =
      Complex.I * (InfoGeometry.Canonical.LivsicWignerSmithGramBridge.wignerSmithMatrix W R0 ε).trace
    rw [hgram, Matrix.trace_smul, smul_eq_mul, hdiff_alt, Matrix.trace_smul, smul_eq_mul]
    have hcyc : (R0 * (W * Wᴴ) * R0ᴴ).trace = ((R0 * W)ᴴ * (R0 * W)).trace := by
      have hassoc : R0 * (W * Wᴴ) * R0ᴴ = (R0 * W) * (Wᴴ * R0ᴴ) := by
        simp only [Matrix.mul_assoc]
      rw [hassoc, Matrix.trace_mul_comm (R0 * W) (Wᴴ * R0ᴴ), Matrix.conjTranspose_mul]
    rw [hcyc]
    push_cast
    ring
  have htr_Q' : -Complex.I * (R0ᴴ - R0).trace = Qws.trace := by
    rw [htr_Q, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  have hRP : ((E₀ : ℂ) • (1 : Matrix (Fin p) (Fin p) ℂ) - A) * (1 : Matrix (Fin p) (Fin p) ℂ) = 1 := by
    dsimp only [A]
    rw [← sub_smul]
    simp
  have hRQ : ((E₀ : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ) - D) * R0 = 1 := by
    have hD : (E₀ : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ) - D =
        InfoGeometry.Canonical.LivsicWignerSmithGramBridge.livsicEffPlus HQ W ε E₀ := by
      dsimp only [D]
      exact (hplus_eq E₀).symm
    rw [hD]
    exact hcert E₀
  have hReff : (((E₀ : ℂ) • (1 : Matrix (Fin p) (Fin p) ℂ) - A) -
      InfoGeometry.Spectral.RelativeBirmanKrein.selfEnergyP B R0 C) * Reff = 1 := by
    have hS_eq : ((E₀ : ℂ) • (1 : Matrix (Fin p) (Fin p) ℂ) - A) -
        InfoGeometry.Spectral.RelativeBirmanKrein.selfEnergyP B R0 C = S E₀ := by
      dsimp only [A, B, C, S]
      unfold InfoGeometry.Spectral.RelativeBirmanKrein.selfEnergyP
        InfoGeometry.Canonical.LivsicWignerSmithGramBridge.livsicSMatrix
      rw [← sub_smul, sub_sub_cancel, one_smul, Matrix.mul_smul, Matrix.mul_assoc]
    rw [hS_eq]
    have hunit := m5_livsicSMatrix_unitary hHQ W ε E₀ hR0_left (hcert E₀)
    exact hunit.2
  have hlogD := InfoGeometry.Spectral.RelativeBirmanKrein.logDeriv_relativeDet_eq_trace_shift
    A 1 Reff B C D R0 (E₀ : ℂ) hRP hRQ hReff
  refine ⟨⟨hlogS, htr_Q, htr_Q'⟩, ?_⟩
  rw [hlogD.1, hlogD.2, hlogS, htr_Q]
  have hIQ : Complex.I • Qws =
      Reff * (B * (R0 * R0) * C) := by
    change Complex.I • InfoGeometry.Canonical.LivsicWignerSmithGramBridge.wignerSmithMatrix W R0 ε =
      (S E₀)ᴴ * (Wᴴ * (R0 * R0) * ((2 * Complex.I * (ε : ℂ)) • W))
    unfold InfoGeometry.Canonical.LivsicWignerSmithGramBridge.wignerSmithMatrix
      InfoGeometry.Canonical.LivsicWignerSmithGramBridge.livsicSMatrixDeriv
    rw [smul_smul, show Complex.I * -Complex.I = (1 : ℂ) from by
      calc Complex.I * -Complex.I = -(Complex.I * Complex.I) := by ring
        _ = 1 := by rw [Complex.I_mul_I]; norm_num,
      one_smul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul]
  have hmat_eq : Reff * (1 + B * (R0 * R0) * C) - 1 =
      Complex.I • Qws + (Reff - 1) := by
    rw [Matrix.mul_add, Matrix.mul_one, ← hIQ]
    abel
  rw [hmat_eq, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]

private lemma hermitian_eigenvalue_im_zero_fintype
    {nQ : Type*} [Fintype nQ] [DecidableEq nQ]
    (HQ : Matrix nQ nQ ℂ) (hHQ : HQ.IsHermitian)
    {z : ℂ} {u : nQ → ℂ} (hu : u ≠ 0) (heig : HQ.mulVec u = z • u) :
    z.im = 0 := by
  let e := Fintype.equivFin nQ
  let HQ' : Matrix (Fin (Fintype.card nQ)) (Fin (Fintype.card nQ)) ℂ := Matrix.reindex e e HQ
  let u' : Fin (Fintype.card nQ) → ℂ := u ∘ e.symm
  have hHQ' : HQ'.IsHermitian := by
    ext i j
    simp only [HQ', Matrix.conjTranspose_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    have hij := congrFun (congrFun hHQ.eq (e.symm i)) (e.symm j)
    simpa [Matrix.conjTranspose_apply] using hij
  have hu' : u' ≠ 0 := by
    intro h0
    apply hu
    ext q
    have hq := congrFun h0 (e q)
    simpa [u'] using hq
  have heig' : HQ' *ᵥ u' = z • u' := by
    ext i
    have hi := congrFun heig (e.symm i)
    have hmul : (HQ' *ᵥ u') i = (HQ *ᵥ u) (e.symm i) := by
      simp only [HQ', u', Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
        Function.comp_apply]
      exact Equiv.sum_comp e.symm (fun q => HQ (e.symm i) q * u q)
    rw [hmul, hi]
    rfl
  exact SpectralErlangenResolventBerezinian.hermitian_eigenvalue_im_zero HQ' hHQ' hu' heig'

/-- **M5 ↔ M1 Hermitian & Dark-Mode Specialization**:
At `ε = 0` or on dark modes `Wᴴ *ᵥ u = 0` (`ε ≥ 0`), open-cavity eigenvalues of
`H_Q - i ε W Wᴴ` specialize to `M1.hermitian_eigenvalue_im_zero` (`z.im = 0`). -/
theorem dissipative_cavity_real_eigenvalue_of_decoupled_or_dark
    {nP nQ : Type*} [Fintype nP] [DecidableEq nP] [Fintype nQ] [DecidableEq nQ]
    {HQ : Matrix nQ nQ ℂ} (hHQ : HQ.IsHermitian)
    (W : Matrix nQ nP ℂ) {ε : ℝ} (hε : 0 ≤ ε)
    {z : ℂ} {u : nQ → ℂ} (hu : u ≠ 0)
    (heig : (HQ - (Complex.I * (ε : ℂ)) • (W * Wᴴ)).mulVec u = z • u)
    (hdark : ε = 0 ∨ Wᴴ.mulVec u = 0) :
    z.im = 0 ∧ HQ.mulVec u = z • u := by
  have hHQ_eig : HQ.mulVec u = z • u := by
    rcases hdark with rfl | hw
    · simpa using heig
    · have hWW : (W * Wᴴ).mulVec u = 0 := by
        rw [← Matrix.mulVec_mulVec, hw, Matrix.mulVec_zero]
      have hsub : ((HQ - (Complex.I * (ε : ℂ)) • (W * Wᴴ)).mulVec u) = HQ.mulVec u := by
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, hWW, smul_zero, sub_zero]
      rwa [← hsub]
  have him : z.im = 0 := by
    rcases hdark with h0 | hw
    · have h_eig0 : HQ.mulVec u = z • u := by
        rw [h0] at heig
        simpa using heig
      exact hermitian_eigenvalue_im_zero_fintype HQ hHQ hu h_eig0
    · rcases eq_or_lt_of_le hε with h0 | hpos
      · have h_eig0 : HQ.mulVec u = z • u := by
          rw [← h0] at heig
          simpa using heig
        exact hermitian_eigenvalue_im_zero_fintype HQ hHQ hu h_eig0
      · exact ((InfoGeometry.Canonical.LivsicWignerSmithGramBridge.dissipative_cavity_eigenvalue_im_nonpos
          hHQ W hε hu heig).2 hpos).mpr hw
  exact ⟨him, hHQ_eig⟩

/-- **M5 ↔ M1 Open-Cavity Extension of `hilbertPolya_conditional_RH`**:
Every zero `s` of `Ξ s = C * det(s I - (H_Q - i ε W Wᴴ))` (`ε ≥ 0`, `H_Q` Hermitian)
lies in the closed lower half-plane `s.im ≤ 0`, and lies on `s.im = 0` whenever `ε = 0`
(specializing to `M1.hilbertPolya_conditional_RH`) or the eigenvector is a dark mode. -/
theorem open_cavity_conditional_RH
    {nP nQ : Type*} [Fintype nP] [DecidableEq nP] [Fintype nQ] [DecidableEq nQ]
    (Ξ : ℂ → ℂ) (HQ : Matrix nQ nQ ℂ) (hHQ : HQ.IsHermitian)
    (W : Matrix nQ nP ℂ) {ε : ℝ} (hε : 0 ≤ ε) (C : ℂ) (hC : C ≠ 0)
    (hspec : ∀ s : ℂ, Ξ s = C *
      (s • (1 : Matrix nQ nQ ℂ) - (HQ - (Complex.I * (ε : ℂ)) • (W * Wᴴ))).det)
    {s : ℂ} (hzero : Ξ s = 0) :
    s.im ≤ 0 ∧
      (ε = 0 → s.im = 0) ∧
      (∃ u : nQ → ℂ, u ≠ 0 ∧
        (HQ - (Complex.I * (ε : ℂ)) • (W * Wᴴ)).mulVec u = s • u ∧
        (Wᴴ.mulVec u = 0 → s.im = 0)) := by
  rw [hspec s] at hzero
  have hdet : (s • (1 : Matrix nQ nQ ℂ) -
      (HQ - (Complex.I * (ε : ℂ)) • (W * Wᴴ))).det = 0 :=
    (mul_eq_zero.mp hzero).resolve_left hC
  obtain ⟨u, hu, hmv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have heig : (HQ - (Complex.I * (ε : ℂ)) • (W * Wᴴ)).mulVec u = s • u := by
    have hsub : (s • (1 : Matrix nQ nQ ℂ)) *ᵥ u -
        (HQ - (Complex.I * (ε : ℂ)) • (W * Wᴴ)) *ᵥ u = 0 := by
      rwa [← Matrix.sub_mulVec]
    rw [Matrix.smul_mulVec, Matrix.one_mulVec] at hsub
    exact (sub_eq_zero.mp hsub).symm
  have him_le := (InfoGeometry.Canonical.LivsicWignerSmithGramBridge.dissipative_cavity_eigenvalue_im_nonpos
    hHQ W hε hu heig).1
  refine ⟨him_le, fun h0 => ?_, ⟨u, hu, heig, fun hdark => ?_⟩⟩
  · exact (dissipative_cavity_real_eigenvalue_of_decoupled_or_dark
      hHQ W hε hu heig (Or.inl h0)).1
  · exact (dissipative_cavity_real_eigenvalue_of_decoupled_or_dark
      hHQ W hε hu heig (Or.inr hdark)).1

end M5_M6_M1_Bridges

/-! ## Section 4: Repository Lane Extensions (Lanes 1, 4, 5) -/

section Lane1_ArithmeticGaloisRH

/-- **Lane 1 Bridge (`M1` ↔ `GradedSpectralGaloisRiemannBridge`)**:
Identifies `M1.localFrobeniusOp` with `localPrimeCavityOp` and realizes the cyclotomic
Dirichlet `1 × 1` local inverse Euler factor as a `2 × 2` Peirce relative determinant. -/
theorem lane1_cyclotomic_dirichlet_localFrobenius_relativeDet
    (q : ℕ) [NeZero q] (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {q} ℚ K]
    (χ : DirichletCharacter ℂ q) (hχ1 : χ 1 = 1)
    (p : ℕ) (s z : ℂ) (σ : K ≃ₐ[ℚ] K) :
    let ρ := InfoGeometry.Arithmetic.GradedSpectralGaloisRiemannBridge.cyclotomic_dirichlet_1d_rep
      q K χ hχ1
    let α := Complex.exp (-((Real.log (p : ℝ) : ℂ) * s))
    let ρM : (K ≃ₐ[ℚ] K) →* Matrix (Fin 1) (Fin 1) ℂ :=
      (Units.coeHom (Matrix (Fin 1) (Fin 1) ℂ)).comp ρ
    SpectralErlangenResolventBerezinian.localFrobeniusOp ρ p s σ =
        InfoGeometry.Arithmetic.SpectralErlangenBerezinian.localPrimeCavityOp ρ p s σ ∧
      InfoGeometry.Spectral.RelativeBirmanKrein.relativeDet
          ((z - 1) • (1 : Matrix (Fin 1) (Fin 1) ℂ))
          (1 : Matrix (Fin 1) (Fin 1) ℂ)
          (ρM σ)
          ((z - α⁻¹) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) z =
        InfoGeometry.Arithmetic.GaloisGroupsAndRiemannHypotheses.artinLocalInvEuler ρ p s σ := by
  intro ρ α ρM
  refine ⟨rfl, ?_⟩
  rw [← localFrobeniusOp_eulerFactor_as_relativeDet ρ p s σ z]
  rfl

/-- **Lane 1 Conditional RH + Weil–Gram Synthesis (`M2` ↔ `GradedSpectralGaloisRiemannBridge`)**:
Pairs Weil–Gram positivity (`M2.weil_gram_convolution_nonneg`) on a `PosDef` invariant
metric `H` with `positive_metric_spectral_realization_implies_RH_and_mirror_collapse`. -/
theorem lane1_weil_gram_positive_metric_implies_RH_and_mirror_collapse
    {d : ℕ} {q : ℝ} (hq : 1 < q)
    (H F : Matrix (Fin d) (Fin d) ℂ) (hH : H.PosDef)
    (hF : Fᴴ * H * F = (q : ℂ) • H)
    (f : Fin d → ℂ)
    (realization : ∀ s : ℂ, riemannZeta s = 0 →
      ((¬ ∃ n : ℕ, s = -2 * ((n : ℂ) + 1)) ∧ s ≠ 1) →
      ∃ v : Fin d → ℂ, v ≠ 0 ∧ F *ᵥ v = Complex.exp ((Real.log q : ℂ) * s) • v) :
    0 ≤ (star f ⬝ᵥ (H *ᵥ f)).re ∧
    _root_.RiemannHypothesis ∧
    (∀ ρ : ℂ, riemannZeta ρ = 0 →
      (¬ ∃ n : ℕ, ρ = -2 * ((n : ℂ) + 1)) → ρ ≠ 1 →
      ρ.re = 1 / 2 ∧
        InfoGeometry.Arithmetic.GaloisGroupsAndRiemannHypotheses.criticalMirror ρ = ρ ∧
        (∀ k : ℝ, (2 * ρ.re - 1) / ((1 / 2 - ρ.re) ^ 2 + (k - ρ.im) ^ 2) = 0) ∧
        (∀ x : ℝ, 1 < x →
          max (x ^ ρ.re)
            (x ^ (InfoGeometry.Arithmetic.GaloisGroupsAndRiemannHypotheses.criticalMirror ρ).re) =
            Real.sqrt x)) := by
  have hRH :=
    InfoGeometry.Arithmetic.GradedSpectralGaloisRiemannBridge.positive_metric_spectral_realization_implies_RH_and_mirror_collapse
      hq H F hH hF realization
  exact ⟨InfoGeometry.Canonical.FiveGeneralizationsSynthesis.weil_gram_convolution_nonneg
      H hH.posSemidef f, hRH.1, hRH.2⟩

end Lane1_ArithmeticGaloisRH

section Lane4_RelativeBerezinianAndKleinPinDescent

/-- **Lane 4 Relative Berezinian Identification (`M6` ↔ `RelativeBerezinianSchur`)**:
Over `ℝ`, `RelativeBerezinianSchur.relativeBer` on coupled vs decoupled Peirce blocks
equals `M6.relativeBerezinian`. -/
theorem lane4_relativeBer_eq_M6_relativeBerezinian
    {nP0 nQ0 nP1 nQ1 : Type*}
    [Fintype nP0] [DecidableEq nP0] [Fintype nQ0] [DecidableEq nQ0]
    [Fintype nP1] [DecidableEq nP1] [Fintype nQ1] [DecidableEq nQ1]
    (A0 : Matrix nP0 nP0 ℝ) (B0 : Matrix nP0 nQ0 ℝ)
    (C0 : Matrix nQ0 nP0 ℝ) (D0 : Matrix nQ0 nQ0 ℝ)
    (A1 : Matrix nP1 nP1 ℝ) (B1 : Matrix nP1 nQ1 ℝ)
    (C1 : Matrix nQ1 nP1 ℝ) (D1 : Matrix nQ1 nQ1 ℝ) (z : ℝ) :
    InfoGeometry.Canonical.RelativeBerezinianSchur.relativeBer
        (InfoGeometry.Spectral.RelativeBirmanKrein.coupledPeirceH A0 B0 C0 D0)
        (InfoGeometry.Spectral.RelativeBirmanKrein.decoupledPeirceH A0 D0)
        (InfoGeometry.Spectral.RelativeBirmanKrein.coupledPeirceH A1 B1 C1 D1)
        (InfoGeometry.Spectral.RelativeBirmanKrein.decoupledPeirceH A1 D1) z =
      InfoGeometry.Spectral.RelativeBirmanKrein.relativeBerezinian
        A0 B0 C0 D0 A1 B1 C1 D1 z := by
  unfold InfoGeometry.Canonical.RelativeBerezinianSchur.relativeBer
    InfoGeometry.Canonical.GradedSpectralResolvent.spectralBerezinian
    InfoGeometry.Canonical.GradedSpectralResolvent.spectralDet
    InfoGeometry.Canonical.GradedSpectralResolvent.pencil
    InfoGeometry.Spectral.RelativeBirmanKrein.relativeBerezinian
    InfoGeometry.Spectral.RelativeBirmanKrein.relativeDet
  exact div_div_div_comm _ _ _ _

/-- Canonical coercion of an integer-valued `Spectrum` (`ℝ →₀ ℤ`) to a real-valued
signed spectral shift measure `ℝ →₀ ℝ`. -/
def spectrumToReal (w : InfoGeometry.Canonical.VirtualSpectralMeasure.Spectrum) : ℝ →₀ ℝ :=
  Finsupp.mapRange Int.cast Int.cast_zero w

lemma spectrumToReal_support (w : InfoGeometry.Canonical.VirtualSpectralMeasure.Spectrum) :
    (spectrumToReal w).support = w.support :=
  Finsupp.support_mapRange_of_injective Int.cast_zero w Int.cast_injective

theorem lane4_totalVirtualCharge_eq_virtualRank
    (w : InfoGeometry.Canonical.VirtualSpectralMeasure.Spectrum) :
    InfoGeometry.Spectral.RelativeBirmanKrein.totalVirtualCharge (spectrumToReal w) =
      (InfoGeometry.Canonical.KleinVirtualSpectrumDescent.virtualRank w : ℝ) := by
  unfold InfoGeometry.Spectral.RelativeBirmanKrein.totalVirtualCharge
  rw [spectrumToReal_support, ← InfoGeometry.Canonical.RelativeDistributionalSpectralShift.rank_pairing,
    InfoGeometry.Canonical.VirtualSpectralMeasure.pairing_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  simp [spectrumToReal]

/-- **Lane 4 Spectral Shift Alignment (`M6.kreinShift` ↔ `RelativeDistributionalSpectralShift.shift`)**:
`M6.kreinShift (spectrumToReal w)` and `RelativeDistributionalSpectralShift.shift w` agree
off the finite support `w.support`, hence `=ᵐ[volume]`, and induce the exact same
Lifshitz–Krein interval integral pairing. -/
theorem lane4_kreinShift_ae_and_lifshitz_trace
    (w : InfoGeometry.Canonical.VirtualSpectralMeasure.Spectrum) :
    (∀ lam : ℝ, lam ∉ w.support →
      InfoGeometry.Spectral.RelativeBirmanKrein.kreinShift (spectrumToReal w) lam =
        InfoGeometry.Canonical.RelativeDistributionalSpectralShift.shift w lam) ∧
    (InfoGeometry.Spectral.RelativeBirmanKrein.kreinShift (spectrumToReal w) =ᵐ[MeasureTheory.volume]
      InfoGeometry.Canonical.RelativeDistributionalSpectralShift.shift w) := by
  have hpt : ∀ lam : ℝ, lam ∉ w.support →
      InfoGeometry.Spectral.RelativeBirmanKrein.kreinShift (spectrumToReal w) lam =
        InfoGeometry.Canonical.RelativeDistributionalSpectralShift.shift w lam := by
    intro lam hlam
    unfold InfoGeometry.Spectral.RelativeBirmanKrein.kreinShift
      InfoGeometry.Canonical.RelativeDistributionalSpectralShift.shift
    rw [spectrumToReal_support, InfoGeometry.Canonical.VirtualSpectralMeasure.pairing_sum]
    congr 1
    refine Finset.sum_congr rfl fun μ hμ => ?_
    have hne : μ ≠ lam := fun h => hlam (h ▸ hμ)
    by_cases hlt : μ < lam
    · have hle : μ ≤ lam := hlt.le
      simp [hlt, hle, spectrumToReal]
    · have hnotle : ¬μ ≤ lam := fun hle => hlt (lt_of_le_of_ne hle hne)
      simp [hlt, hnotle]
  have hae :
      InfoGeometry.Spectral.RelativeBirmanKrein.kreinShift (spectrumToReal w) =ᵐ[MeasureTheory.volume]
        InfoGeometry.Canonical.RelativeDistributionalSpectralShift.shift w := by
    have hne : ∀ᵐ lam : ℝ ∂MeasureTheory.volume, ∀ μ ∈ w.support, lam ≠ μ := by
      rw [Filter.eventually_all_finset]
      intro μ _
      rw [MeasureTheory.ae_iff]
      simp
    filter_upwards [hne] with lam hlam
    exact hpt lam fun hmem => hlam lam hmem rfl
  exact ⟨hpt, hae⟩

theorem lane4_lifshitz_krein_eq_cumulative_shift_trace
    (w : InfoGeometry.Canonical.VirtualSpectralMeasure.Spectrum)
    (L U : ℝ) (hLU : L ≤ U) (hsupp : ∀ μ ∈ w.support, L ≤ μ ∧ μ ≤ U)
    (hrank : InfoGeometry.Canonical.KleinVirtualSpectrumDescent.virtualRank w = 0)
    (f f' : ℝ → ℝ) (hf : ∀ x, HasDerivAt f (f' x) x) (hf'_cont : Continuous f') :
    (∫ lam in L..U,
        f' lam * InfoGeometry.Spectral.RelativeBirmanKrein.kreinShift (spectrumToReal w) lam) =
      ∫ x in L..U,
        InfoGeometry.Canonical.RelativeDistributionalSpectralShift.shift w x * f' x ∧
    (∫ x in L..U,
        InfoGeometry.Canonical.RelativeDistributionalSpectralShift.shift w x * f' x) =
      InfoGeometry.Canonical.VirtualSpectralMeasure.pairing f w := by
  have hcharge : InfoGeometry.Spectral.RelativeBirmanKrein.totalVirtualCharge (spectrumToReal w) = 0 := by
    rw [lane4_totalVirtualCharge_eq_virtualRank, hrank, Int.cast_zero]
  have hsupp' : ∀ μ ∈ (spectrumToReal w).support, L ≤ μ ∧ μ ≤ U := by
    rw [spectrumToReal_support]
    exact hsupp
  have hM6 := InfoGeometry.Spectral.RelativeBirmanKrein.lifshitz_krein_trace_formula
    hcharge hsupp' hf hf'_cont
  have hLane4 := InfoGeometry.Canonical.RelativeDistributionalSpectralShift.cumulative_shift_trace
    w L U hLU (fun a ha => hsupp a ha) f f' hf hf'_cont
  rw [hrank, Int.cast_zero, zero_mul, sub_zero] at hLane4
  have hsum_eq :
      (∑ μ ∈ (spectrumToReal w).support, (spectrumToReal w) μ * f μ) =
        InfoGeometry.Canonical.VirtualSpectralMeasure.pairing f w := by
    rw [spectrumToReal_support, InfoGeometry.Canonical.VirtualSpectralMeasure.pairing_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    simp [spectrumToReal]
  rw [hsum_eq] at hM6
  exact ⟨hM6.symm.trans hLane4.symm, hLane4⟩

/-- **Lane 4 Pin-Anomaly Equivalence (`M2` ↔ `CliffordPinGradedAnomaly`)**:
Vanishing of the group-cohomological `H2` anomaly class `gradedAnomaly` is equivalent
to vanishing of `M2.pinAnomalyClass`. -/
theorem lane4_gradedAnomaly_iff_pinAnomalyClass
    (nPlus nMinus : ℕ) (cPlus cMinus : ZMod 2) :
    InfoGeometry.Canonical.CliffordPinGradedAnomaly.gradedAnomaly nPlus nMinus cPlus cMinus = 0 ↔
      InfoGeometry.Canonical.FiveGeneralizationsSynthesis.pinAnomalyClass
        nPlus nMinus cPlus cMinus = 0 := by
  rw [InfoGeometry.Canonical.CliffordPinGradedAnomaly.graded_anomaly_iff]
  rfl

end Lane4_RelativeBerezinianAndKleinPinDescent

section Lane5_MultiPrimeAndBlockCoherenceChirality

/-- **Lane 5 ↔ M5 Alignment (`LivsicScatteringAndMultiPrimeCavity` ↔ `M5`)**:
Exact equality of pencils, scattering matrices, and Wigner–Smith time-delay operators
across the `P ↔ Q` transpose convention `W' = Wᴴ`. -/
theorem lane5_livsic_alignment_with_M5
    {nP nQ : Type*} [Fintype nP] [Fintype nQ] [DecidableEq nP] [DecidableEq nQ]
    (D R : Matrix nQ nQ ℂ) (W : Matrix nQ nP ℂ) (E ε : ℝ) :
    InfoGeometry.Physics.LivsicScatteringAndMultiPrimeCavity.livsicPencil D Wᴴ E ε =
        InfoGeometry.Canonical.LivsicWignerSmithGramBridge.livsicEffPlus D W ε E ∧
      InfoGeometry.Physics.LivsicScatteringAndMultiPrimeCavity.livsicSMatrix Wᴴ R ε =
        InfoGeometry.Canonical.LivsicWignerSmithGramBridge.livsicSMatrix W R ε ∧
      InfoGeometry.Physics.LivsicScatteringAndMultiPrimeCavity.livsicWignerSmithDelay Wᴴ R ε =
        InfoGeometry.Canonical.LivsicWignerSmithGramBridge.wignerSmithMatrix W R ε := by
  refine ⟨?_, ?_, ?_⟩
  · unfold InfoGeometry.Physics.LivsicScatteringAndMultiPrimeCavity.livsicPencil
      InfoGeometry.Canonical.LivsicWignerSmithGramBridge.livsicEffPlus
    rw [Matrix.conjTranspose_conjTranspose]
  · unfold InfoGeometry.Physics.LivsicScatteringAndMultiPrimeCavity.livsicSMatrix
      InfoGeometry.Canonical.LivsicWignerSmithGramBridge.livsicSMatrix
    rw [Matrix.conjTranspose_conjTranspose]
  · unfold InfoGeometry.Physics.LivsicScatteringAndMultiPrimeCavity.livsicWignerSmithDelay
      InfoGeometry.Canonical.LivsicWignerSmithGramBridge.wignerSmithMatrix
    have hS :
        InfoGeometry.Physics.LivsicScatteringAndMultiPrimeCavity.livsicSMatrix Wᴴ R ε =
          InfoGeometry.Canonical.LivsicWignerSmithGramBridge.livsicSMatrix W R ε := by
      unfold InfoGeometry.Physics.LivsicScatteringAndMultiPrimeCavity.livsicSMatrix
        InfoGeometry.Canonical.LivsicWignerSmithGramBridge.livsicSMatrix
      rw [Matrix.conjTranspose_conjTranspose]
    rw [hS]
    unfold InfoGeometry.Canonical.LivsicWignerSmithGramBridge.livsicSMatrixDeriv
    rw [Matrix.conjTranspose_conjTranspose]

/-- **Lane 5 ↔ M6 Multi-Prime Euler Product as Peirce Relative Determinants**:
Expresses `multiPrime_relativeDet_eq_euler_product` as a product of individual prime
`M6.galois_artin_eulerFactor_as_relativeDet` cavities. -/
theorem lane5_multiPrime_relativeDet_eq_prod_M6_relativeDet
    {G 𝕜 d : Type*} [Monoid G] [Field 𝕜] [Fintype d] [DecidableEq d]
    (P : Finset ℕ) (ρ : G →* Matrix d d 𝕜) (frob : ℕ → G) (α : ℕ → 𝕜)
    (hα : ∀ p ∈ P, α p ≠ 0) (z : 𝕜) :
    Matrix.det (z • (1 : Matrix ((d × P) ⊕ (d × P)) ((d × P) ⊕ (d × P)) 𝕜) -
        InfoGeometry.Physics.LivsicScatteringAndMultiPrimeCavity.multiPrimeCoupledH
          P ρ frob α z) /
      Matrix.det (z • (1 : Matrix ((d × P) ⊕ (d × P)) ((d × P) ⊕ (d × P)) 𝕜) -
        InfoGeometry.Physics.LivsicScatteringAndMultiPrimeCavity.multiPrimeDecoupledH
          P α z) =
      ∏ p ∈ P,
        InfoGeometry.Spectral.RelativeBirmanKrein.relativeDet
          ((z - 1) • (1 : Matrix d d 𝕜))
          (1 : Matrix d d 𝕜)
          (ρ (frob p))
          ((z - (α p)⁻¹) • (1 : Matrix d d 𝕜)) z := by
  rw [InfoGeometry.Physics.LivsicScatteringAndMultiPrimeCavity.multiPrime_relativeDet_eq_euler_product
    P ρ frob α hα z]
  refine Finset.prod_congr rfl fun p hp => ?_
  exact (InfoGeometry.Spectral.RelativeBirmanKrein.galois_artin_eulerFactor_as_relativeDet
    ρ (frob p) (α p) z (hα p hp)).symm

/-- **Lane 5 ↔ M6 Chiral Block-Sign Involution on Peirce Blocks**:
Proves that `blockSignU dP dQ` acts as the chiral grading `Γ` on `M6.coupledPeirceH`:
`decoupledPeirceH A D` is `Γ`-even, `coupledPeirceH 0 B C 0` is `Γ`-odd, and
conjugating `coupledPeirceH A B C D` flips the off-diagonal Peirce couplings `(B, C) ↦ (-B, -C)`. -/
theorem lane5_blockSignU_chiral_peirce_action {dP dQ : ℕ}
    (A : Matrix (Fin dP) (Fin dP) ℂ) (B : Matrix (Fin dP) (Fin dQ) ℂ)
    (C : Matrix (Fin dQ) (Fin dP) ℂ) (D : Matrix (Fin dQ) (Fin dQ) ℂ) :
    let U := InfoGeometry.Physics.BlockCoherenceBKMEntropyBarrier.blockSignU dP dQ
    let H := InfoGeometry.Spectral.RelativeBirmanKrein.coupledPeirceH A B C D
    let H0 := InfoGeometry.Spectral.RelativeBirmanKrein.decoupledPeirceH A D
    let V := InfoGeometry.Spectral.RelativeBirmanKrein.coupledPeirceH (0 : Matrix (Fin dP) (Fin dP) ℂ) B C 0
    (InfoGeometry.Physics.BlockCoherenceBKMEntropyBarrier.blockPinch H = H0 ∧
      InfoGeometry.Physics.BlockCoherenceBKMEntropyBarrier.offBlockPart H = V) ∧
    (U * H0 * Uᴴ = H0 ∧
      U * V * Uᴴ = -V ∧
      U * H * Uᴴ = InfoGeometry.Spectral.RelativeBirmanKrein.coupledPeirceH A (-B) (-C) D) := by
  intro U H H0 V
  have hpinch : InfoGeometry.Physics.BlockCoherenceBKMEntropyBarrier.blockPinch H = H0 := by
    ext (i | i) (j | j) <;>
      simp [H, H0, InfoGeometry.Physics.BlockCoherenceBKMEntropyBarrier.blockPinch,
        InfoGeometry.Spectral.RelativeBirmanKrein.coupledPeirceH,
        InfoGeometry.Spectral.RelativeBirmanKrein.decoupledPeirceH]
  have hoff : InfoGeometry.Physics.BlockCoherenceBKMEntropyBarrier.offBlockPart H = V := by
    ext (i | i) (j | j) <;>
      simp [H, V, InfoGeometry.Physics.BlockCoherenceBKMEntropyBarrier.offBlockPart,
        InfoGeometry.Spectral.RelativeBirmanKrein.coupledPeirceH]
  have hU_H0 : U * H0 * Uᴴ = H0 := by
    rw [← hpinch]
    exact InfoGeometry.Physics.BlockCoherenceBKMEntropyBarrier.blockSignU_conj_pinch H
  have hU_V : U * V * Uᴴ = -V := by
    rw [← hoff]
    exact InfoGeometry.Physics.BlockCoherenceBKMEntropyBarrier.blockSignU_conj_offBlock H
  have hH_split : H = H0 + V := by
    rw [← hpinch, ← hoff]
    exact (InfoGeometry.Physics.BlockCoherenceBKMEntropyBarrier.blockPinch_add_offBlockPart H).symm
  have hU_H : U * H * Uᴴ =
      InfoGeometry.Spectral.RelativeBirmanKrein.coupledPeirceH A (-B) (-C) D := by
    rw [hH_split, Matrix.mul_add, Matrix.add_mul, hU_H0, hU_V]
    ext (i | i) (j | j) <;>
      simp [H0, V, InfoGeometry.Spectral.RelativeBirmanKrein.coupledPeirceH,
        InfoGeometry.Spectral.RelativeBirmanKrein.decoupledPeirceH]
  exact ⟨⟨hpinch, hoff⟩, ⟨hU_H0, hU_V, hU_H⟩⟩

end Lane5_MultiPrimeAndBlockCoherenceChirality

end InfoGeometry.Canonical.SpectralBirmanKreinLivsicErlangenBridge
