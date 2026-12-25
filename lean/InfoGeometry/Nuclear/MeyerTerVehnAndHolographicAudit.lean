/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Nuclear.TriaxialPRMRealD2Bridge
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Meyer–ter–Vehn Hodge Isospectrality & Holographic / Modular / TMR UV Audit

Critical formal audit of Manifestation 1 (Audit Item 5) and Manifestation 4 (Audit Item 6)
from the nuclear T-duality specification:

1. **Audit Item 5 — Exact Hypotheses for Meyer–ter–Vehn Hodge Isospectrality**:
   Reuses `TriaxialPRMRealD2Bridge.nilssonPotentialReal` and `hodge_duality_real_isospectral`,
   and proves:
   - `nilssonPotentialReal_trace_zero`: single-`j` Nilsson quadrupole potential is traceless.
   - `nilssonPotentialReal_fixedKappa_hodge_neg`: holding `κ` fixed under `γ ↦ π/3 - γ`
     negates the spectrum (`ε_h = -ε_p`), whereas flipping `κ ↦ -κ` keeps `+ε_p`.
   - `bcsQuasiparticleEnergy_neg_eps_neg_lam` & `bcs_unflipped_lam_counterexample`:
     under `(γ, +κ) ↔ (π/3 - γ, -κ)`, `λ` must remain unchanged; negating `λ ↦ -λ`
     breaks BCS quasiparticle isospectrality whenever `ε ≠ 0` and `λ ≠ 0`.
   - `multiJ_trace_splitting_obstruction`: multi-`j` spin-orbit splitting (`ε_a ≠ ε_b`)
     and unequal shell degeneracies (`d_a ≠ d_b`), as well as inter-shell quadrupole mixing,
     break both fixed-`κ` and flipped-`κ` particle–hole isospectrality.

2. **Audit Item 6 — Elliott `SU(3)` / Bayman–Bohr, Modular Non-Invariance & TMR UV**:
   - `su3Casimir`, `elliottQQ`, `baymanBohrIrrep` (`⁸Be, ¹²C, ¹⁶O, ²⁰Ne`) with bounded
     band cutoff `L ≤ λ + μ → 0 ≤ elliottQQ λ μ L` (finite-dim identity, not AdS/CFT).
   - `finitePartitionZ_not_modular_S_invariant`: any finite-dimensional discrete spectrum
     with non-zero gap fails `Z(iy) = y^w Z(i/y)` for EVERY modular weight `w : ℝ`.
   - `contactIntegrand` vs `tmrIntegrand`: zero-range contact pairing is bounded below by
     `1 / (2 √2)` at large `k` (linear 3D UV divergence), whereas finite-range Gaussian TMR
     decays as `(1 / 2) exp(-a² k² / 2)` and admits no `a ↔ a₀² / a` T-duality (`tmr_no_t_duality`).
-/

noncomputable section

namespace InfoGeometry.Nuclear.MeyerTerVehnAndHolographicAudit

open Matrix
open InfoGeometry.Nuclear.TriaxialPRMRealD2Bridge

/-! ### 1. Audit Item 5: Single-`j` Trace, Sign Conventions, BCS `λ`, & Multi-`j` Obstructions -/

private lemma sum_range_nat_real (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (k : ℝ) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring

private lemma sum_range_nat_sq_real (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (k : ℝ) ^ 2 =
      (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) / 6 := by
  induction n with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring

private lemma realSpinZ_sq_trace (twoJ : ℕ) :
    Matrix.trace (realSpinZ twoJ * realSpinZ twoJ) =
      (((twoJ : ℝ) * ((twoJ : ℝ) + 2)) / 12) * ((twoJ + 1 : ℕ) : ℝ) := by
  have hdiag : ∀ i : Fin (twoJ + 1),
      (realSpinZ twoJ * realSpinZ twoJ) i i = spinM twoJ i ^ 2 := by
    intro i
    unfold realSpinZ
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, sq]
  have hsum : Matrix.trace (realSpinZ twoJ * realSpinZ twoJ) =
      ∑ k ∈ Finset.range (twoJ + 1), ((k : ℝ) - (twoJ : ℝ) / 2) ^ 2 := by
    unfold Matrix.trace Matrix.diag
    simp_rw [hdiag, spinM]
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => ((k : ℝ) - (twoJ : ℝ) / 2) ^ 2) (twoJ + 1)]
  rw [hsum]
  have hexp : ∑ k ∈ Finset.range (twoJ + 1), ((k : ℝ) - (twoJ : ℝ) / 2) ^ 2 =
      ∑ k ∈ Finset.range (twoJ + 1),
        ((k : ℝ) ^ 2 - (twoJ : ℝ) * (k : ℝ) + ((twoJ : ℝ) / 2) ^ 2) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, sum_range_nat_sq_real, sum_range_nat_real]
  push_cast
  ring

private lemma realSpinPlus_sq_diag_zero (twoJ : ℕ) (i : Fin (twoJ + 1)) :
    (realSpinPlus twoJ * realSpinPlus twoJ) i i = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [realSpinPlus_apply, realSpinPlus_apply]
  split_ifs with h1 h2
  · exfalso; omega
  · simp
  · simp
  · simp

private lemma realSpinMinus_sq_diag_zero (twoJ : ℕ) (i : Fin (twoJ + 1)) :
    (realSpinMinus twoJ * realSpinMinus twoJ) i i = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [realSpinMinus_apply, realSpinMinus_apply]
  split_ifs with h1 h2
  · exfalso; omega
  · simp
  · simp
  · simp

/-- Single-`j` Nilsson quadrupole potential `h_def(γ, κ)` is identically traceless. -/
theorem nilssonPotentialReal_trace_zero (twoJ : ℕ) (gamma kappa : ℝ) :
    Matrix.trace (nilssonPotentialReal twoJ gamma kappa) = 0 := by
  unfold nilssonPotentialReal
  rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sub,
    Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    realSpinZ_sq_trace]
  have hp2 : Matrix.trace (realSpinPlus twoJ * realSpinPlus twoJ) = 0 := by
    unfold Matrix.trace Matrix.diag
    exact Finset.sum_eq_zero fun i _ => realSpinPlus_sq_diag_zero twoJ i
  have hm2 : Matrix.trace (realSpinMinus twoJ * realSpinMinus twoJ) = 0 := by
    unfold Matrix.trace Matrix.diag
    exact Finset.sum_eq_zero fun i _ => realSpinMinus_sq_diag_zero twoJ i
  rw [Matrix.trace_smul, Matrix.trace_add, hp2, hm2]
  simp only [smul_eq_mul, Nat.cast_add, Nat.cast_one]
  ring

/-- **Fixed-`κ` Nilsson Hodge Sign Flip**:
Without flipping `κ ↦ -κ`, the axis `2 ↔ 3` unitary swap maps `h_def(π/3 - γ, +κ)` to
`-h_def(γ, +κ)`, negating the single-particle spectrum (`ε_h = -ε_p`). -/
theorem nilssonPotentialReal_fixedKappa_hodge_neg
    (twoJ : ℕ) (U : SpinMatC twoJ) (hU1 : U * Uᴴ = 1) (hU2 : Uᴴ * U = 1)
    (hJ1 : U * complexOfReal (realSpinX twoJ) * Uᴴ = complexOfReal (realSpinX twoJ))
    (hJ2 : U * particleJy (realSpinYIm twoJ) * Uᴴ = complexOfReal (realSpinZ twoJ))
    (hJ3 : U * complexOfReal (realSpinZ twoJ) * Uᴴ = -particleJy (realSpinYIm twoJ))
    (gamma kappa lam : ℝ) :
    U * complexOfReal (nilssonPotentialReal twoJ (Real.pi / 3 - gamma) kappa) * Uᴴ =
      complexOfReal (-nilssonPotentialReal twoJ gamma kappa) ∧
    Matrix.det (lam • (1 : SpinMatR twoJ) -
        nilssonPotentialReal twoJ (Real.pi / 3 - gamma) kappa) =
      Matrix.det (lam • (1 : SpinMatR twoJ) + nilssonPotentialReal twoJ gamma kappa) := by
  have hunit := unitary_swap_nilssonPotential twoJ U hU2 hJ1 hJ2 hJ3 gamma (-kappa)
  rw [neg_neg, nilssonPotentialReal_neg_kappa] at hunit
  refine ⟨hunit, ?_⟩
  have hconjC :
      U * complexOfReal (lam • (1 : SpinMatR twoJ) -
          nilssonPotentialReal twoJ (Real.pi / 3 - gamma) kappa) * Uᴴ =
        complexOfReal (lam • (1 : SpinMatR twoJ) + nilssonPotentialReal twoJ gamma kappa) := by
    rw [complexOfReal_sub, complexOfReal_smul, complexOfReal_one, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU1, hunit, complexOfReal_neg,
      complexOfReal_add, complexOfReal_smul, complexOfReal_one, sub_neg_eq_add]
  have hdetC :
      Matrix.det (complexOfReal (lam • (1 : SpinMatR twoJ) -
          nilssonPotentialReal twoJ (Real.pi / 3 - gamma) kappa)) =
        Matrix.det (complexOfReal (lam • (1 : SpinMatR twoJ) +
          nilssonPotentialReal twoJ gamma kappa)) := by
    have hdetU : Matrix.det U * Matrix.det (Uᴴ) = 1 := by
      rw [← Matrix.det_mul, hU1, Matrix.det_one]
    calc
      Matrix.det (complexOfReal (lam • (1 : SpinMatR twoJ) -
          nilssonPotentialReal twoJ (Real.pi / 3 - gamma) kappa))
          = (Matrix.det U * Matrix.det (Uᴴ)) *
              Matrix.det (complexOfReal (lam • (1 : SpinMatR twoJ) -
                nilssonPotentialReal twoJ (Real.pi / 3 - gamma) kappa)) := by
              rw [hdetU, one_mul]
      _ = (Matrix.det U *
              Matrix.det (complexOfReal (lam • (1 : SpinMatR twoJ) -
                nilssonPotentialReal twoJ (Real.pi / 3 - gamma) kappa))) *
              Matrix.det (Uᴴ) := by ring
      _ = Matrix.det (U * complexOfReal (lam • (1 : SpinMatR twoJ) -
              nilssonPotentialReal twoJ (Real.pi / 3 - gamma) kappa) * Uᴴ) := by
            rw [← Matrix.det_mul, ← Matrix.det_mul]
      _ = Matrix.det (complexOfReal (lam • (1 : SpinMatR twoJ) +
              nilssonPotentialReal twoJ gamma kappa)) := by rw [hconjC]
  have hmap : ∀ M : SpinMatR twoJ, Matrix.det (complexOfReal M) = Complex.ofReal (Matrix.det M) :=
    fun M => (Complex.ofRealHom.map_det M).symm
  rw [hmap, hmap] at hdetC
  exact Complex.ofReal_inj.mp hdetC

/-- Single-`j` PRM Hodge isospectrality at `(I = 1, j = 1/2)` reused directly from
`TriaxialPRMRealD2Bridge` alongside the traceless single-`j` potential audit. -/
theorem singleJ_prm_hodge_audit_reused (J0_inv gamma kappa lam : ℝ) :
    Matrix.trace (nilssonPotentialReal 1 gamma kappa) = 0 ∧
    Matrix.det (lam • (1 : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℝ) -
      prmHamiltonian1pReal 2 1
        (hydroRotParam J0_inv (Real.pi / 3 - gamma) 1)
        (hydroRotParam J0_inv (Real.pi / 3 - gamma) 2)
        (hydroRotParam J0_inv (Real.pi / 3 - gamma) 3)
        (Real.pi / 3 - gamma) (-kappa)) =
    Matrix.det (lam • (1 : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℝ) -
      prmHamiltonian1pReal 2 1
        (hydroRotParam J0_inv gamma 1)
        (hydroRotParam J0_inv gamma 2)
        (hydroRotParam J0_inv gamma 3)
        gamma kappa) :=
  ⟨nilssonPotentialReal_trace_zero 1 gamma kappa,
   hodge_duality_real_isospectral_I1_jHalf J0_inv gamma kappa lam⟩

/-- BCS one-quasiparticle energy `E_q = √((ε - λ)² + Δ²)`. -/
def bcsQuasiparticleEnergy (eps lam delta : ℝ) : ℝ :=
  Real.sqrt ((eps - lam) ^ 2 + delta ^ 2)

/-- Fixed-`κ` particle–hole symmetry negates BOTH `ε` and `λ`, preserving `E_q`. -/
theorem bcsQuasiparticleEnergy_neg_eps_neg_lam (eps lam delta : ℝ) :
    bcsQuasiparticleEnergy (-eps) (-lam) delta = bcsQuasiparticleEnergy eps lam delta := by
  unfold bcsQuasiparticleEnergy
  have hsq : (-eps - -lam) ^ 2 = (eps - lam) ^ 2 := by ring
  rw [hsq]

/-- **BCS Unflipped-`λ` Counterexample under `(γ, +κ) ↔ (π/3 - γ, -κ)`**:
Because `(γ, +κ) ↔ (π/3 - γ, -κ)` preserves the sign of single-particle eigenvalues `+ε`,
negating the Fermi energy `λ ↦ -λ` breaks quasiparticle isospectrality whenever `ε ≠ 0` and
`λ ≠ 0`. Includes the explicit witness `(ε, λ, Δ) = (1, 1, 1)` where `1 ≠ √5`. -/
theorem bcs_unflipped_lam_counterexample :
    (∀ eps lam delta : ℝ, eps ≠ 0 → lam ≠ 0 →
      bcsQuasiparticleEnergy eps (-lam) delta ≠ bcsQuasiparticleEnergy eps lam delta) ∧
    (bcsQuasiparticleEnergy 1 1 1 = 1 ∧
     bcsQuasiparticleEnergy 1 (-1) 1 = Real.sqrt 5 ∧
     bcsQuasiparticleEnergy 1 (-1) 1 ≠ bcsQuasiparticleEnergy 1 1 1) := by
  refine ⟨?_, ?_⟩
  · intro eps lam delta heps hlam h
    unfold bcsQuasiparticleEnergy at h
    have h1 : 0 ≤ (eps - -lam) ^ 2 + delta ^ 2 := by positivity
    have h2 : 0 ≤ (eps - lam) ^ 2 + delta ^ 2 := by positivity
    have hsq1 : Real.sqrt ((eps - -lam) ^ 2 + delta ^ 2) ^ 2 = (eps - -lam) ^ 2 + delta ^ 2 :=
      Real.sq_sqrt h1
    have hsq2 : Real.sqrt ((eps - lam) ^ 2 + delta ^ 2) ^ 2 = (eps - lam) ^ 2 + delta ^ 2 :=
      Real.sq_sqrt h2
    have hpow := congrArg (fun x => x ^ 2) h
    rw [hsq1, hsq2] at hpow
    have hmul : eps * lam = 0 := by linarith
    rcases mul_eq_zero.mp hmul with rfl | rfl
    · exact heps rfl
    · exact hlam rfl
  · refine ⟨?_, ?_, ?_⟩
    · unfold bcsQuasiparticleEnergy
      norm_num
    · unfold bcsQuasiparticleEnergy
      norm_num
    · unfold bcsQuasiparticleEnergy
      intro h
      have hsq := congrArg (fun x => x ^ 2) h
      norm_num [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)] at hsq

/-- Two-shell coupled Hamiltonian `H(ε_a, ε_b, d, v)` modeling spin-orbit splitting `(ε_a, ε_b)`
with intra-shell quadrupole shifts `(d, -d)` and inter-shell mixing `v`. -/
def twoShellCoupledMatrix (ea eb d v : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![ea + d, v; v, eb - d]

private def m2A : Matrix (Fin 2) (Fin 2) ℝ := twoShellCoupledMatrix 0 1 0 1
private def m2B : Matrix (Fin 2) (Fin 2) ℝ := twoShellCoupledMatrix 1 0 0 0

/-- Explicit Trap T16 non-commutativity witness on `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem realSpinMat2_noncomm_witness : m2A * m2B ≠ m2B * m2A := by
  intro h
  have h01 := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℝ => m 0 1) h
  norm_num [m2A, m2B, twoShellCoupledMatrix, Matrix.mul_apply, Fin.sum_univ_two] at h01

/-- **Multi-`j` Spin-Orbit Splitting & Quadrupole Mixing Obstruction**:
1. For two spherical shells of unequal degeneracies `da ≠ db` and distinct spin-orbit energies
   `ea ≠ eb`, NO uniform Fermi shift `λ : ℝ` can simultaneously cancel the mean energy
   `da (ea - λ) + db (eb - λ) = 0` and enforce particle–hole reflection `ea - λ = -(eb - λ)`.
2. For two coupled shells with fixed spin-orbit splitting `eb - ea ≠ 0` and nonzero intra-shell
   quadrupole shift `d ≠ 0`, negating the quadrupole potential `(d, v) ↦ (-d, -v)` changes
   the determinant by `2 d (eb - ea) ≠ 0`, breaking isospectrality. -/
theorem multiJ_trace_splitting_obstruction :
    (∀ (da db : ℕ) (ea eb lam : ℝ), da ≠ db → ea ≠ eb →
      ¬ ((da : ℝ) * (ea - lam) + (db : ℝ) * (eb - lam) = 0 ∧ ea - lam = -(eb - lam))) ∧
    (∀ (ea eb d v : ℝ), ea ≠ eb → d ≠ 0 →
      Matrix.det (twoShellCoupledMatrix ea eb d v) ≠
        Matrix.det (twoShellCoupledMatrix ea eb (-d) (-v))) := by
  refine ⟨?_, ?_⟩
  · intro da db ea eb lam hdeg hsplit ⟨htr, hsym⟩
    have hdiff : ((da : ℝ) - (db : ℝ)) * (ea - lam) = 0 := by
      calc
        ((da : ℝ) - (db : ℝ)) * (ea - lam)
            = (da : ℝ) * (ea - lam) + (db : ℝ) * (-(ea - lam)) := by ring
        _ = (da : ℝ) * (ea - lam) + (db : ℝ) * (eb - lam) := by rw [hsym]; ring
        _ = 0 := htr
    rcases mul_eq_zero.mp hdiff with h1 | h2
    · apply hdeg
      exact_mod_cast (sub_eq_zero.mp h1)
    · apply hsplit
      linarith
  · intro ea eb d v hsplit hd hdet
    have hdet1 : Matrix.det (twoShellCoupledMatrix ea eb d v) =
        (ea + d) * (eb - d) - v ^ 2 := by
      simp [twoShellCoupledMatrix, Matrix.det_fin_two]
      ring
    have hdet2 : Matrix.det (twoShellCoupledMatrix ea eb (-d) (-v)) =
        (ea - d) * (eb + d) - v ^ 2 := by
      simp [twoShellCoupledMatrix, Matrix.det_fin_two]
      ring
    rw [hdet1, hdet2] at hdet
    have hmul : d * (eb - ea) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with rfl | h2
    · exact hd rfl
    · exact hsplit (by linarith)

/-! ### 2. Audit Item 6: Elliott `SU(3)` / Bayman–Bohr, Modular Non-Invariance & TMR UV -/

/-- Quadratic `SU(3)` Casimir invariant `C₂(λ, μ) = λ² + λμ + μ² + 3(λ + μ)`. -/
def su3Casimir (lam mu : ℕ) : ℕ :=
  lam ^ 2 + lam * mu + mu ^ 2 + 3 * (lam + mu)

theorem su3Casimir_symm (lam mu : ℕ) :
    su3Casimir lam mu = su3Casimir mu lam := by
  unfold su3Casimir
  ring

/-- Elliott quadrupole–quadrupole operator eigenvalue `Q · Q = 4 C₂(λ, μ) - 3 L(L + 1)`. -/
def elliottQQ (lam mu L : ℕ) : ℤ :=
  4 * (su3Casimir lam mu : ℤ) - 3 * ((L * (L + 1) : ℕ) : ℤ)

/-- **Finite-Dimensional Elliott Band Cutoff (`L ≤ λ + μ`)**:
Within a fixed `SU(3)` irrep `(λ, μ)`, `elliottQQ lam mu L` is bounded below by
`(λ - μ)² + 9(λ + μ) ≥ 0` for all `L ≤ λ + μ` (finite truncated rotational band, not an
unbounded continuum Kaluza–Klein / Sakai–Sugimoto tower). -/
theorem elliottQQ_band_cutoff (lam mu L : ℕ) (hL : L ≤ lam + mu) :
    ((lam : ℤ) - (mu : ℤ)) ^ 2 + 9 * ((lam : ℤ) + (mu : ℤ)) ≤ elliottQQ lam mu L ∧
      0 ≤ elliottQQ lam mu L := by
  have hL_le : (L : ℤ) ≤ (lam : ℤ) + (mu : ℤ) := by exact_mod_cast hL
  have hL_nn : (0 : ℤ) ≤ (L : ℤ) := Int.natCast_nonneg L
  have hLsq : (L : ℤ) * ((L : ℤ) + 1) ≤ ((lam : ℤ) + (mu : ℤ)) * ((lam : ℤ) + (mu : ℤ) + 1) := by
    nlinarith
  have hlow : ((lam : ℤ) - (mu : ℤ)) ^ 2 + 9 * ((lam : ℤ) + (mu : ℤ)) ≤ elliottQQ lam mu L := by
    unfold elliottQQ su3Casimir
    push_cast
    linarith
  refine ⟨hlow, ?_⟩
  have hlam_nn : (0 : ℤ) ≤ (lam : ℤ) := Int.natCast_nonneg lam
  have hmu_nn : (0 : ℤ) ≤ (mu : ℤ) := Int.natCast_nonneg mu
  nlinarith

/-- Ground-state `α`-cluster nuclei covered by the Bayman–Bohr theorem. -/
inductive BaymanBohrClusterNucleus : Type
  | be8
  | c12
  | o16
  | ne20
  deriving DecidableEq, Repr

/-- Leading Elliott `SU(3)` irrep `(λ, μ)` matching the zero-separation `α`-cluster state. -/
def baymanBohrIrrep : BaymanBohrClusterNucleus → ℕ × ℕ
  | .be8  => (4, 0)
  | .c12  => (0, 4)
  | .o16  => (0, 0)
  | .ne20 => (8, 0)

/-- Exact Casimir invariants for `⁸Be`, `¹²C`, `¹⁶O`, `²⁰Ne` and `⁸Be ↔ ¹²C` prolate–oblate
conjugate degeneracy `C₂(4, 0) = C₂(0, 4) = 28`. -/
theorem baymanBohrIrrep_casimir :
    su3Casimir (baymanBohrIrrep .be8).1 (baymanBohrIrrep .be8).2 = 28 ∧
    su3Casimir (baymanBohrIrrep .c12).1 (baymanBohrIrrep .c12).2 = 28 ∧
    su3Casimir (baymanBohrIrrep .o16).1 (baymanBohrIrrep .o16).2 = 0 ∧
    su3Casimir (baymanBohrIrrep .ne20).1 (baymanBohrIrrep .ne20).2 = 88 := by
  decide

/-- Finite-dimensional Euclidean partition function `Z(iy) = ∑_{j} exp(-2π y E_j)`. -/
def finitePartitionZ (D : ℕ) (E : Fin D → ℝ) (y : ℝ) : ℝ :=
  ∑ j : Fin D, Real.exp (-2 * Real.pi * y * E j)

theorem finitePartitionZ_pos {D : ℕ} (hD : 0 < D) (E : Fin D → ℝ) (y : ℝ) :
    0 < finitePartitionZ D E y := by
  unfold finitePartitionZ
  have : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
  exact Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty

private lemma finitePartitionZ_ge_one {D : ℕ} (E : Fin D → ℝ)
    (h0 : ∃ j0 : Fin D, E j0 = 0) (y : ℝ) :
    1 ≤ finitePartitionZ D E y := by
  rcases h0 with ⟨j0, hj0⟩
  unfold finitePartitionZ
  have hterm : Real.exp (-2 * Real.pi * y * E j0) = 1 := by
    rw [hj0, mul_zero, Real.exp_zero]
  calc
    (1 : ℝ) = Real.exp (-2 * Real.pi * y * E j0) := hterm.symm
    _ ≤ ∑ j : Fin D, Real.exp (-2 * Real.pi * y * E j) :=
        Finset.single_le_sum (fun j _ => (Real.exp_pos _).le) (Finset.mem_univ j0)

private lemma finitePartitionZ_le_card {D : ℕ} (E : Fin D → ℝ)
    (hnn : ∀ j : Fin D, 0 ≤ E j) {y : ℝ} (hy : 0 ≤ y) :
    finitePartitionZ D E y ≤ (D : ℝ) := by
  unfold finitePartitionZ
  have hle : ∀ j ∈ (Finset.univ : Finset (Fin D)),
      Real.exp (-2 * Real.pi * y * E j) ≤ 1 := by
    intro j _
    rw [Real.exp_le_one_iff]
    have hnonneg : 0 ≤ 2 * Real.pi * y * E j := by
      have hpi : 0 ≤ Real.pi := Real.pi_pos.le
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hpi) hy) (hnn j)
    linarith
  calc
    ∑ j : Fin D, Real.exp (-2 * Real.pi * y * E j)
        ≤ ∑ _j : Fin D, (1 : ℝ) := Finset.sum_le_sum hle
    _ = (D : ℝ) := by simp

/-- **Modular `S`-Invariance Obstruction for Any Finite-Dimensional Nuclear Spectrum**:
For ANY finite-dimensional spectrum `E : Fin D → ℝ` with normalized ground state (`∃ j₀, E j₀ = 0`),
non-negative energies (`∀ j, 0 ≤ E j`), and at least one excited state (`∃ j₁, 0 < E j₁`),
and for ANY modular weight `w : ℝ`, there exists `y > 0` such that
`finitePartitionZ D E y ≠ y ^ w * finitePartitionZ D E (1 / y)`. -/
theorem finitePartitionZ_not_modular_S_invariant
    (D : ℕ) (E : Fin D → ℝ)
    (h0 : ∃ j0 : Fin D, E j0 = 0)
    (hnn : ∀ j : Fin D, 0 ≤ E j)
    (hgap : ∃ j1 : Fin D, 0 < E j1)
    (w : ℝ) :
    ∃ y : ℝ, 0 < y ∧ finitePartitionZ D E y ≠ y ^ w * finitePartitionZ D E (1 / y) := by
  rcases hgap with ⟨j1, hj1⟩
  have hD_pos : 0 < D := Fin.pos j1
  have hD_real : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD_pos
  rcases lt_trichotomy w 0 with hw_neg | rfl | hw_pos
  · -- w < 0: take y = exp t with (-w) * t > D, so y^w * Z(1/y) < 1 ≤ Z(y)
    let t : ℝ := (D : ℝ) / (-w)
    have ht_pos : 0 < t := div_pos hD_real (neg_pos.mpr hw_neg)
    let y : ℝ := Real.exp t
    have hy_pos : 0 < y := Real.exp_pos t
    have hy_inv_pos : 0 ≤ 1 / y := (div_pos one_pos hy_pos).le
    have hZ_lo : 1 ≤ finitePartitionZ D E y := finitePartitionZ_ge_one E h0 y
    have hZinv_hi : finitePartitionZ D E (1 / y) ≤ (D : ℝ) :=
      finitePartitionZ_le_card E hnn hy_inv_pos
    have hy_pow : y ^ w = Real.exp (t * w) := by
      dsimp [y]
      rw [← Real.exp_mul]
    have hneg_wt : (D : ℝ) < Real.exp (-(t * w)) := by
      have hmt : -(t * w) = (D : ℝ) := by
        dsimp [t]
        have hw0 : w ≠ 0 := ne_of_lt hw_neg
        field_simp [hw0]
      rw [hmt]
      linarith [Real.add_one_le_exp (D : ℝ)]
    have hy_pow_lt : y ^ w * (D : ℝ) < 1 := by
      rw [hy_pow, ← neg_neg (t * w), Real.exp_neg]
      have hpos : 0 < Real.exp (-(t * w)) := Real.exp_pos _
      rw [inv_mul_lt_iff₀ hpos]
      linarith
    have hZinv_nonneg : 0 ≤ finitePartitionZ D E (1 / y) :=
      (finitePartitionZ_pos hD_pos E (1 / y)).le
    have hy_pow_nonneg : 0 ≤ y ^ w := (Real.rpow_pos_of_pos hy_pos w).le
    refine ⟨y, hy_pos, ?_⟩
    have hrhs : y ^ w * finitePartitionZ D E (1 / y) < 1 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left hZinv_hi hy_pow_nonneg) hy_pow_lt
    linarith
  · -- w = 0: Z(y) ≤ D - 1/2 for large y while Z(1/y) > D - 1/2
    let M : ℝ := ∑ j : Fin D, E j
    have hM_pos : 0 < M := by
      dsimp [M]
      exact lt_of_lt_of_le hj1
        (Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ j1))
    let y1 : ℝ := (Real.log 2) / (2 * Real.pi * E j1) + 1
    let y2 : ℝ := 4 * Real.pi * M + 1
    let y : ℝ := max y1 y2
    have hpi : 0 < Real.pi := Real.pi_pos
    have hy1_pos : 0 < y1 := by
      dsimp [y1]
      have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      positivity
    have hy2_pos : 0 < y2 := by
      dsimp [y2]
      positivity
    have hy_pos : 0 < y := lt_of_lt_of_le hy1_pos (le_max_left _ _)
    have hy1_le : y1 ≤ y := le_max_left _ _
    have hy2_le : y2 ≤ y := le_max_right _ _
    -- Upper bound Z(y) ≤ D - 1/2
    have hj1_lt : Real.exp (-2 * Real.pi * y * E j1) < 1 / 2 := by
      have hden : 0 < 2 * Real.pi * E j1 := by positivity
      have hy_gt : Real.log 2 / (2 * Real.pi * E j1) < y := by linarith
      have hexp_lt : Real.log 2 < 2 * Real.pi * y * E j1 := by
        have := (div_lt_iff₀ hden).mp hy_gt
        linarith
      rw [show -2 * Real.pi * y * E j1 = -(2 * Real.pi * y * E j1) by ring, Real.exp_neg]
      have hexp2 : (2 : ℝ) < Real.exp (2 * Real.pi * y * E j1) := by
        calc
          (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
          _ < Real.exp (2 * Real.pi * y * E j1) := Real.exp_lt_exp.mpr hexp_lt
      rw [inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith
    have hZ_upper : finitePartitionZ D E y < (D : ℝ) - 1 / 2 := by
      unfold finitePartitionZ
      have hrest : ∀ j ∈ (Finset.univ : Finset (Fin D)),
          Real.exp (-2 * Real.pi * y * E j) ≤
            (if j = j1 then Real.exp (-2 * Real.pi * y * E j1) else 1) := by
        intro j _
        split_ifs with hj
        · subst hj; exact le_rfl
        · rw [Real.exp_le_one_iff]
          have hnonneg : 0 ≤ 2 * Real.pi * y * E j :=
            mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) hy_pos.le) (hnn j)
          linarith
      have hsum_le : ∑ j : Fin D, Real.exp (-2 * Real.pi * y * E j) ≤
          ∑ j : Fin D, (if j = j1 then Real.exp (-2 * Real.pi * y * E j1) else 1) :=
        Finset.sum_le_sum hrest
      have hsum_eval : ∑ j : Fin D, (if j = j1 then Real.exp (-2 * Real.pi * y * E j1) else 1) =
          ((D : ℝ) - 1) + Real.exp (-2 * Real.pi * y * E j1) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j1)]
        simp only [↓reduceIte]
        have hrest_one : ∑ j ∈ (Finset.univ : Finset (Fin D)).erase j1,
            (if j = j1 then Real.exp (-2 * Real.pi * y * E j1) else 1) = (D : ℝ) - 1 := by
          have hcongr : ∑ j ∈ (Finset.univ : Finset (Fin D)).erase j1,
              (if j = j1 then Real.exp (-2 * Real.pi * y * E j1) else 1) =
              ∑ _j ∈ (Finset.univ : Finset (Fin D)).erase j1, (1 : ℝ) :=
            Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
          rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j1),
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sub hD_pos]
          push_cast
          ring
        rw [hrest_one]
        ring
      linarith
    -- Lower bound Z(1/y) > D - 1/2 using exp(-x) ≥ 1 - x
    have hZinv_lower : (D : ℝ) - 1 / 2 < finitePartitionZ D E (1 / y) := by
      unfold finitePartitionZ
      have hterm : ∀ j ∈ (Finset.univ : Finset (Fin D)),
          1 - 2 * Real.pi * (1 / y) * E j ≤ Real.exp (-2 * Real.pi * (1 / y) * E j) := by
        intro j _
        have := Real.add_one_le_exp (-2 * Real.pi * (1 / y) * E j)
        linarith
      have hsum_ge := Finset.sum_le_sum hterm
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one] at hsum_ge
      have hM_sum : ∑ j : Fin D, 2 * Real.pi * (1 / y) * E j = 2 * Real.pi * (1 / y) * M := by
        rw [← Finset.mul_sum]
      rw [hM_sum] at hsum_ge
      have hsmall : 2 * Real.pi * (1 / y) * M < 1 / 2 := by
        have hy_gt : 4 * Real.pi * M < y := by linarith
        rw [show 2 * Real.pi * (1 / y) * M = (2 * Real.pi * M) / y by ring, div_lt_iff₀ hy_pos]
        linarith
      linarith
    refine ⟨y, hy_pos, ?_⟩
    rw [Real.rpow_zero, one_mul]
    linarith
  · -- w > 0: take y = exp t with w * t > D, so y^w * Z(1/y) > D ≥ Z(y)
    let t : ℝ := (D : ℝ) / w
    have ht_pos : 0 < t := div_pos hD_real hw_pos
    let y : ℝ := Real.exp t
    have hy_pos : 0 < y := Real.exp_pos t
    have hZ_hi : finitePartitionZ D E y ≤ (D : ℝ) := finitePartitionZ_le_card E hnn hy_pos.le
    have hZinv_lo : 1 ≤ finitePartitionZ D E (1 / y) := finitePartitionZ_ge_one E h0 (1 / y)
    have hy_pow : y ^ w = Real.exp (t * w) := by
      dsimp [y]
      rw [← Real.exp_mul]
    have hpow_gt : (D : ℝ) < y ^ w := by
      rw [hy_pow]
      have htw : t * w = (D : ℝ) := by
        dsimp [t]
        have hw0 : w ≠ 0 := ne_of_gt hw_pos
        field_simp [hw0]
      rw [htw]
      linarith [Real.add_one_le_exp (D : ℝ)]
    have hprod_gt : (D : ℝ) < y ^ w * finitePartitionZ D E (1 / y) := by
      have hy_pow_pos : 0 < y ^ w := Real.rpow_pos_of_pos hy_pos w
      calc
        (D : ℝ) < y ^ w := hpow_gt
        _ = y ^ w * 1 := (mul_one _).symm
        _ ≤ y ^ w * finitePartitionZ D E (1 / y) :=
            mul_le_mul_of_nonneg_left hZinv_lo hy_pow_pos.le
    refine ⟨y, hy_pos, ?_⟩
    linarith

/-- 3D zero-range contact gap integrand `k² / (2 √(k⁴ + Δ²))` (diverges linearly `~ Λ`). -/
def contactIntegrand (k delta : ℝ) : ℝ :=
  k ^ 2 / (2 * Real.sqrt (k ^ 4 + delta ^ 2))

/-- 3D finite-range Gaussian TMR gap integrand `k² exp(-a² k² / 2) / (2 √(k⁴ + Δ²))`. -/
def tmrIntegrand (a k delta : ℝ) : ℝ :=
  k ^ 2 * Real.exp (-a ^ 2 * k ^ 2 / 2) / (2 * Real.sqrt (k ^ 4 + delta ^ 2))

/-- Zero-range contact gap integrand stays bounded away from `0` (`≥ 1 / (2 √2)`) for all
`k² ≥ Δ > 0`, explaining the linear UV divergence of the 3D contact pairing integral. -/
theorem contactIntegrand_asymptotic_lower_bound {k delta : ℝ}
    (hdelta : 0 < delta) (hk : delta ≤ k ^ 2) :
    1 / (2 * Real.sqrt 2) ≤ contactIntegrand k delta := by
  have hk2_pos : 0 < k ^ 2 := lt_of_lt_of_le hdelta hk
  have hrad_pos : 0 < k ^ 4 + delta ^ 2 := by positivity
  have hrad_le : k ^ 4 + delta ^ 2 ≤ 2 * (k ^ 2) ^ 2 := by
    have hd_sq : delta ^ 2 ≤ (k ^ 2) ^ 2 := by nlinarith
    linarith [show k ^ 4 = (k ^ 2) ^ 2 by ring]
  have hsqrt_le : Real.sqrt (k ^ 4 + delta ^ 2) ≤ Real.sqrt 2 * k ^ 2 := by
    have h1 := Real.sqrt_le_sqrt hrad_le
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hk2_pos.le] at h1
    exact h1
  unfold contactIntegrand
  have hden_pos : 0 < 2 * Real.sqrt (k ^ 4 + delta ^ 2) := by positivity
  have hden2_pos : 0 < 2 * Real.sqrt 2 := by positivity
  rw [div_le_div_iff₀ hden2_pos hden_pos]
  linarith

/-- Finite-range TMR integrand is non-negative and exponentially damped by `(1/2) exp(-a² k² / 2)`. -/
theorem tmrIntegrand_exp_decay (a k delta : ℝ) :
    0 ≤ tmrIntegrand a k delta ∧
      tmrIntegrand a k delta ≤ (1 / 2 : ℝ) * Real.exp (-a ^ 2 * k ^ 2 / 2) := by
  unfold tmrIntegrand
  have hexp_pos : 0 < Real.exp (-a ^ 2 * k ^ 2 / 2) := Real.exp_pos _
  have hk4_le : k ^ 4 ≤ k ^ 4 + delta ^ 2 := le_add_of_nonneg_right (sq_nonneg delta)
  have hsqrt_ge : k ^ 2 ≤ Real.sqrt (k ^ 4 + delta ^ 2) := by
    calc
      k ^ 2 = Real.sqrt ((k ^ 2) ^ 2) := (Real.sqrt_sq (sq_nonneg k)).symm
      _ = Real.sqrt (k ^ 4) := by ring_nf
      _ ≤ Real.sqrt (k ^ 4 + delta ^ 2) := Real.sqrt_le_sqrt hk4_le
  refine ⟨by positivity, ?_⟩
  by_cases hzero : Real.sqrt (k ^ 4 + delta ^ 2) = 0
  · have hsum_zero : k ^ 4 + delta ^ 2 = 0 := by
      have := Real.sqrt_eq_zero (by positivity : 0 ≤ k ^ 4 + delta ^ 2)
      exact this.mp hzero
    have hk_zero : k ^ 2 = 0 := by nlinarith [sq_nonneg (k ^ 2), sq_nonneg delta]
    rw [hk_zero, zero_mul, zero_div]
    positivity
  · have hsqrt_pos : 0 < Real.sqrt (k ^ 4 + delta ^ 2) :=
      lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hzero)
    have hfrac : k ^ 2 / (2 * Real.sqrt (k ^ 4 + delta ^ 2)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    calc
      k ^ 2 * Real.exp (-a ^ 2 * k ^ 2 / 2) / (2 * Real.sqrt (k ^ 4 + delta ^ 2))
          = (k ^ 2 / (2 * Real.sqrt (k ^ 4 + delta ^ 2))) * Real.exp (-a ^ 2 * k ^ 2 / 2) := by ring
      _ ≤ (1 / 2 : ℝ) * Real.exp (-a ^ 2 * k ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right hfrac hexp_pos.le

/-- **TMR No-T-Duality Theorem**:
Because `tmrIntegrand` is strictly decreasing in `a > 0` for `k > 0`, the Gaussian range
parameter `a` cannot satisfy a T-duality `tmrIntegrand (a₀² / a) k Δ = tmrIntegrand a k Δ`
whenever `a ≠ a₀`. -/
theorem tmr_no_t_duality {a a0 k delta : ℝ}
    (ha : 0 < a) (ha0 : 0 < a0) (hne : a ≠ a0) (hk : 0 < k) :
    tmrIntegrand (a0 ^ 2 / a) k delta ≠ tmrIntegrand a k delta := by
  unfold tmrIntegrand
  have hk2 : 0 < k ^ 2 := sq_pos_of_pos hk
  have hden_pos : 0 < 2 * Real.sqrt (k ^ 4 + delta ^ 2) := by
    have h1 : 0 < k ^ 4 := by positivity
    positivity
  intro h
  have hmul : k ^ 2 * Real.exp (-(a0 ^ 2 / a) ^ 2 * k ^ 2 / 2) =
      k ^ 2 * Real.exp (-a ^ 2 * k ^ 2 / 2) := by
    have := congrArg (fun x => x * (2 * Real.sqrt (k ^ 4 + delta ^ 2))) h
    simpa [div_mul_cancel_of_imp, hden_pos.ne'] using this
  have hexp_eq : Real.exp (-(a0 ^ 2 / a) ^ 2 * k ^ 2 / 2) = Real.exp (-a ^ 2 * k ^ 2 / 2) :=
    mul_left_cancel₀ hk2.ne' hmul
  have harg := Real.exp_injective hexp_eq
  have hsq : (a0 ^ 2 / a) ^ 2 = a ^ 2 := by
    have hk2_ne : k ^ 2 ≠ 0 := hk2.ne'
    have h1 : (-(a0 ^ 2 / a) ^ 2) * (k ^ 2 / 2) = (-a ^ 2) * (k ^ 2 / 2) := by linarith
    have hk22 : k ^ 2 / 2 ≠ 0 := by positivity
    linarith [mul_right_cancel₀ hk22 h1]
  have hpos_left : 0 < a0 ^ 2 / a := by positivity
  have h_eq : a0 ^ 2 / a = a := by
    nlinarith [hsq, hpos_left, ha]
  have ha0_sq : a0 ^ 2 = a ^ 2 := by
    rw [div_eq_iff ha.ne'] at h_eq
    linarith
  have hdiff : (a - a0) * (a + a0) = 0 := by linarith
  rcases mul_eq_zero.mp hdiff with hsub | hadd
  · exact hne (sub_eq_zero.mp hsub)
  · linarith [ha, ha0]

end InfoGeometry.Nuclear.MeyerTerVehnAndHolographicAudit
