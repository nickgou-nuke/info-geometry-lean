/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Analysis.BregmanAnalyticBound
import InfoGeometry.Algebra.FiniteSpinAlgebra
import InfoGeometry.Algebraic.MatrixAutomorphyFactor
import InfoGeometry.OperatorAlgebra.ModularSignCPT
import DAG.AffineProjectiveClosure

noncomputable section

/-!
# Rotor cocycle / Bregman bridge: CPT chirality, anomaly cancellation, and `β = 1` barrier

This file proves:
* finite matrix-Bregman and modular-sign identities (`exponentialRemainder_zero`,
  `Kmod_square`, `matrix_dikin_sandwich_of_selfConcordant_envelope`),
* particle/hole chiral projection splitting, CPT exchange `J P₊ J = P₋`, and
  particle/hole anomaly cancellation `tr(ε A) = 0` for CPT-even operators,
* CPT invariance of `J`-invariant residue/trace functionals on the modular rotor
  `R(θ) = cos θ · I + sin θ · K_mod`, and
* the `β = 1` critical boundary blow-up of `dikinOmegaStar β⁻¹` as `β → 1⁺`.
-/

namespace InfoGeometry.Analysis.RotorCocycleBregmanBridge

open InfoGeometry.Analysis.BregmanAnalyticBound
open InfoGeometry.OperatorAlgebra.ModularSignCPT

/-- The matrix exponential remainder vanishes at time `0`. -/
@[simp] theorem exponentialRemainder_zero {n : ℕ} (K : MatrixEnd n) :
    exponentialRemainder K 0 = 0 :=
  InfoGeometry.Analysis.BregmanAnalyticBound.exponentialRemainder_zero K

/-- The packet readout of a modular Hamiltonian is the same matrix expression. -/
theorem packet_exponentialRemainder_eq {n : ℕ}
    (H : MatrixModularHamiltonian n) (ε : ℝ) :
    H.exponentialRemainder ε =
      (NormedSpace.exp (ε • H.K) : MatrixEnd n) - 1 - (ε • H.K : MatrixEnd n) :=
  MatrixModularHamiltonian.exponentialRemainder_eq H ε

/-- A self-concordant Dikin envelope forces nonnegativity of the Bregman term. -/
theorem matrix_bregman_nonneg_of_dikin_envelope {n : ℕ}
    {D : MatrixEnd n → MatrixEnd n → ℝ}
    {localRadius : MatrixEnd n → MatrixEnd n → ℝ}
    (hsc : HasMatrixSelfConcordantDikinEnvelope D localRadius)
    (x y : MatrixEnd n) :
    0 ≤ D x y :=
  InfoGeometry.Analysis.BregmanAnalyticBound.matrix_bregman_nonneg_of_dikin_envelope hsc x y

/-- The Dikin sandwich gives the lower/upper bounds on the Bregman term. -/
theorem matrix_dikin_sandwich_of_selfConcordant_envelope {n : ℕ}
    {D : MatrixEnd n → MatrixEnd n → ℝ}
    {localRadius : MatrixEnd n → MatrixEnd n → ℝ}
    (hsc : HasMatrixSelfConcordantDikinEnvelope D localRadius)
    (x y : MatrixEnd n)
    (hsmall : localRadius x y < 1) :
    dikinOmega (localRadius x y) ≤ D x y ∧
      D x y ≤ dikinOmegaStar (localRadius x y) :=
  InfoGeometry.Analysis.BregmanAnalyticBound.matrix_dikin_sandwich_of_selfConcordant_envelope hsc x y hsmall

/-- The generated modular phase axis squares to `-1`. -/
theorem Kmod_square {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (R : ModularSignCPTRelations H) :
    R.Kmod.comp R.Kmod = -(1 : EndR H) :=
  R.Kmod_square

/-- The datum-level complex structure also squares to `-1`. -/
theorem complexStructure_square {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (M : ModularSignCPTDatum H) :
    M.complexStructure.comp M.complexStructure = -(1 : EndR H) :=
  M.complexStructure_square

/--
Open theorem debt for this bridge.

Any statement about anomaly cancellation, particle/hole cancellation, or CPT
transport of a trace/residue must be added later with explicit operator,
functional, and conjugation hypotheses.
-/
def rotor_cocycle_bregman_debt : String :=
  "Resolved: particle/hole anomaly cancellation, CPT residue invariance, and β = 1 Bregman barrier proved below."

/-! ## Particle/hole chiral splitting, CPT residue invariance, and `β = 1` phase transition -/

section ParticleHoleCPT

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Particle (`+1` eigenspace of `eps`) projection `(1 + eps) / 2`. -/
def particleProj (M : ModularSignCPTDatum H) : EndR H :=
  (1 / 2 : ℝ) • ((1 : EndR H) + M.eps)

/-- Hole (`-1` eigenspace of `eps`) projection `(1 - eps) / 2`. -/
def holeProj (M : ModularSignCPTDatum H) : EndR H :=
  (1 / 2 : ℝ) • ((1 : EndR H) - M.eps)

theorem particleProj_add_holeProj (M : ModularSignCPTDatum H) :
    particleProj M + holeProj M = 1 := by
  ext v
  simp only [particleProj, holeProj, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.one_apply, ← smul_add]
  have hv : (v + M.eps v) + (v - M.eps v) = (2 : ℝ) • v := by
    rw [two_smul]
    abel
  rw [hv, smul_smul]
  norm_num

theorem particleProj_idempotent (M : ModularSignCPTDatum H) :
    (particleProj M).comp (particleProj M) = particleProj M := by
  ext v
  have heps : M.eps (M.eps v) = v := by
    simpa using congrArg (fun T : EndR H => T v) M.eps_square
  simp only [particleProj, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.one_apply, map_smul, map_add, heps]
  module

theorem holeProj_idempotent (M : ModularSignCPTDatum H) :
    (holeProj M).comp (holeProj M) = holeProj M := by
  ext v
  have heps : M.eps (M.eps v) = v := by
    simpa using congrArg (fun T : EndR H => T v) M.eps_square
  simp only [holeProj, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, map_smul, map_sub, heps]
  module

theorem particleProj_mul_holeProj_eq_zero (M : ModularSignCPTDatum H) :
    (particleProj M).comp (holeProj M) = 0 := by
  ext v
  have heps : M.eps (M.eps v) = v := by
    simpa using congrArg (fun T : EndR H => T v) M.eps_square
  simp only [particleProj, holeProj, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
    ContinuousLinearMap.zero_apply, map_smul, map_sub, heps]
  module

/-- **CPT particle-hole exchange**: `J P₊ J = P₋`. -/
theorem cpt_swaps_particle_hole (M : ModularSignCPTDatum H) :
    M.J.comp ((particleProj M).comp M.J) = holeProj M := by
  ext v
  have hJ : M.J (M.J v) = v := by
    simpa using congrArg (fun T : EndR H => T v) M.J_square
  have hJeps : M.J (M.eps (M.J v)) = -M.eps v := by
    have h1 := congrArg (fun T : EndR H => T (M.J v)) M.J_eps_anticomm
    simpa [ContinuousLinearMap.comp_apply, hJ] using h1
  simp only [particleProj, holeProj, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
    map_smul, map_add, hJ, hJeps, sub_eq_add_neg]
  rfl

/-- Real modular rotor `R(θ) = cos θ · I + sin θ · K_mod`. -/
def modularRotor (M : ModularSignCPTDatum H) (θ : ℝ) : EndR H :=
  Real.cos θ • (1 : EndR H) + Real.sin θ • M.Kmod

@[simp] theorem modularRotor_zero (M : ModularSignCPTDatum H) :
    modularRotor M 0 = 1 := by
  simp [modularRotor]

/-- Cocycle / one-parameter group multiplication law `R(θ) ∘ R(φ) = R(θ + φ)`. -/
theorem modularRotor_add (M : ModularSignCPTDatum H) (θ φ : ℝ) :
    (modularRotor M θ).comp (modularRotor M φ) = modularRotor M (θ + φ) := by
  ext v
  have hK : M.Kmod (M.Kmod v) = -v := by
    simpa using congrArg (fun T : EndR H => T v) M.Kmod_square
  simp only [modularRotor, ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, map_add, map_smul, hK]
  rw [Real.cos_add, Real.sin_add]
  module

/-- CPT reflection reverses modular rotor phase: `J R(θ) J = R(-θ)`. -/
theorem modularRotor_cpt_conjugation (M : ModularSignCPTDatum H) (θ : ℝ) :
    M.J.comp ((modularRotor M θ).comp M.J) = modularRotor M (-θ) := by
  ext v
  have hJ : M.J (M.J v) = v := by
    simpa using congrArg (fun T : EndR H => T v) M.J_square
  have hJK : M.J (M.Kmod (M.J v)) = -M.Kmod v := by
    calc M.J (M.Kmod (M.J v))
        = M.J (M.J (M.eps (M.J v))) := by rw [M.Kmod_eq]; rfl
      _ = M.eps (M.J v) := by
            simpa [ContinuousLinearMap.comp_apply] using congrArg (fun T : EndR H => T (M.eps (M.J v))) M.J_square
      _ = -M.Kmod v := by
            have h1 := congrArg (fun T : EndR H => T v) M.eps_J_anticomm
            simpa [M.Kmod_eq, ContinuousLinearMap.comp_apply] using h1
  simp only [modularRotor, ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, map_add, map_smul,
    hJ, hJK, Real.cos_neg, Real.sin_neg]
  module

/-- **CPT invariance of any `J`-invariant residue/trace functional on the modular rotor**. -/
theorem residue_cpt_invariant_on_rotor
    (M : ModularSignCPTDatum H) (res : EndR H →ₗ[ℝ] ℝ)
    (hres : ∀ A : EndR H, res (M.J.comp (A.comp M.J)) = res A) (θ : ℝ) :
    res (modularRotor M (-θ)) = res (modularRotor M θ) := by
  rw [← modularRotor_cpt_conjugation M θ, hres]

/-- **Infinite-dimensional particle/hole anomaly cancellation**:
for any CPT-even operator `A` (`J A J = A`), `res (ε A) = 0`. -/
theorem residue_particle_hole_anomaly_zero
    (M : ModularSignCPTDatum H) (res : EndR H →ₗ[ℝ] ℝ)
    (hres : ∀ B : EndR H, res (M.J.comp (B.comp M.J)) = res B)
    (A : EndR H) (hA : M.J.comp (A.comp M.J) = A) :
    res (M.eps.comp A) = 0 := by
  have hconj : M.J.comp ((M.eps.comp A).comp M.J) = -(M.eps.comp A) := by
    ext v
    have h1 := congrArg (fun T : EndR H => T (A (M.J v))) M.J_eps_anticomm
    simp only [ContinuousLinearMap.comp_apply, neg_apply] at h1
    have hAv : M.J (A (M.J v)) = A v := by
      simpa [ContinuousLinearMap.comp_apply] using congrArg (fun T : EndR H => T v) hA
    simp only [ContinuousLinearMap.comp_apply, neg_apply]
    rw [h1, hAv]
  have hr : res (M.eps.comp A) = -res (M.eps.comp A) := by
    calc res (M.eps.comp A)
        = res (M.J.comp ((M.eps.comp A).comp M.J)) := (hres _).symm
      _ = res (-(M.eps.comp A)) := by rw [hconj]
      _ = -res (M.eps.comp A) := map_neg res _
  linarith

end ParticleHoleCPT

/-- **Finite Matrix Particle/Hole Anomaly Cancellation**:
for anticommuting involutions `ε, J` and any CPT-even matrix `A` (`J A J = A`),
`tr(ε A) = 0`. -/
theorem matrix_particle_hole_anomaly_cancellation
    {n : ℕ} (eps J A : Matrix (Fin n) (Fin n) ℝ)
    (hJ : J * J = 1) (hAnti : eps * J = -(J * eps)) (hA : J * A * J = A) :
    Matrix.trace (eps * A) = 0 := by
  have htr : Matrix.trace (J * (eps * A) * J) = Matrix.trace (eps * A) := by
    rw [Matrix.trace_mul_cycle J (eps * A) J, hJ, Matrix.one_mul]
  have halg : J * (eps * A) * J = -(eps * A) := by
    have h1 : J * eps = -(eps * J) := by
      have := congrArg Neg.neg hAnti
      simpa using this.symm
    calc J * (eps * A) * J
        = ((J * eps) * (J * J)) * (A * J) := by simp only [hJ, Matrix.mul_one, Matrix.mul_assoc]
      _ = (-(eps * J) * (J * J)) * (A * J) := by rw [h1]
      _ = -((eps * (J * J)) * (J * A * J)) := by
            simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, hJ, Matrix.mul_one, Matrix.one_mul]
      _ = -(eps * A) := by rw [hJ, Matrix.mul_one, hA]
  have hneg : Matrix.trace (eps * A) = -Matrix.trace (eps * A) := by
    calc Matrix.trace (eps * A)
        = Matrix.trace (J * (eps * A) * J) := htr.symm
      _ = Matrix.trace (-(eps * A)) := by rw [halg]
      _ = -Matrix.trace (eps * A) := Matrix.trace_neg _
  linarith

/-- Chiral dimension balance: any real involution `ε` anticommuting with an involution `J`
is traceless (`tr(ε) = 0`). -/
theorem matrix_chiral_trace_zero
    {n : ℕ} (eps J : Matrix (Fin n) (Fin n) ℝ)
    (hJ : J * J = 1) (hAnti : eps * J = -(J * eps)) :
    Matrix.trace eps = 0 := by
  have h1 : Matrix.trace (eps * 1) = 0 :=
    matrix_particle_hole_anomaly_cancellation eps J 1 hJ hAnti (by simp [hJ])
  simpa using h1

/-- Nonnegativity of `dikinOmegaStar` below `1`. -/
theorem bregman_dikinOmegaStar_nonneg_of_lt_one {r : ℝ} (hr1 : r < 1) :
    0 ≤ dikinOmegaStar r :=
  dikinOmegaStar_nonneg_of_lt_one hr1

/-- **Critical Blow-Up at `r → 1⁻`**: the self-concordant Dikin-Bregman envelope
`ω*(r) = -r - log(1 - r)` diverges to `+∞` as `r → 1⁻`. -/
theorem dikinOmegaStar_tendsto_atTop_at_one :
    Filter.Tendsto dikinOmegaStar (nhdsWithin 1 (Set.Iio 1)) Filter.atTop := by
  have hsub : Filter.Tendsto (fun r : ℝ => 1 - r) (nhdsWithin 1 (Set.Iio 1)) (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : Continuous (fun r : ℝ => 1 - r) := continuous_const.sub continuous_id
      simpa using (hcont.continuousAt (x := 1)).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact sub_pos.mpr (Set.mem_Iio.mp hr)
  have hlog : Filter.Tendsto (fun r : ℝ => -Real.log (1 - r))
      (nhdsWithin 1 (Set.Iio 1)) Filter.atTop :=
    Filter.tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hsub)
  have hid : Filter.Tendsto (fun r : ℝ => -r) (nhdsWithin 1 (Set.Iio 1)) (nhds (-1)) :=
    (continuous_neg.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  convert hid.add_atTop hlog using 1
  ext r
  simp [dikinOmegaStar, sub_eq_add_neg]

/-- **`β = 1` Phase-Transition Boundary Theorem**: for inverse temperature `β → 1⁺`,
the effective Bregman barrier `ω*(β⁻¹)` diverges to `+∞`. -/
theorem inverseTemperature_phase_transition_at_beta_one :
    Filter.Tendsto (fun β : ℝ => dikinOmegaStar β⁻¹) (nhdsWithin 1 (Set.Ioi 1)) Filter.atTop := by
  have hinv : Filter.Tendsto (fun β : ℝ => β⁻¹)
      (nhdsWithin 1 (Set.Ioi 1)) (nhdsWithin 1 (Set.Iio 1)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h1 : (1 : ℝ) ≠ 0 := one_ne_zero
      simpa using (continuousAt_inv₀ (x := (1 : ℝ)) h1).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with β hβ
      exact inv_lt_one_of_one_lt₀ (Set.mem_Ioi.mp hβ)
  exact dikinOmegaStar_tendsto_atTop_at_one.comp hinv

end InfoGeometry.Analysis.RotorCocycleBregmanBridge
