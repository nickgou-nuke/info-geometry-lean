/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Erlangen.ThompsonSymmetricConeMetric
import InfoGeometry.Convex.NemirovskiConicDualityDikin
import InfoGeometry.Nuclear.ATDHFAdiabaticNeumannBridge
import InfoGeometry.Thermodynamics.LandauerArrheniusMarkov
import InfoGeometry.Synthesis.BirkhoffDikinLandauerCarnotBridge
import InfoGeometry.Algebraic.GoldstoneThoulessValatinDrazin
import InfoGeometry.Analysis.LogDetSelfConcordantBarrier
import InfoGeometry.Erlangen.BirkhoffHilbertConeMetric
import InfoGeometry.Projective.GeneralHilbertConeMetric
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic

/-!
# Four-Stroke Coupled Symplectic–Conic–Markov Dynamical Cycle

Formalizes a genuine coupled four-stroke mathematical state-transition operator
`fourStrokeStep : CycleState n → CycleState n` unifying four mathematical archetypes
across Milestones M1–M4 and `BirkhoffDikinLandauerCarnotBridge`:

1. **Stroke 1 (Symplectic / Parabolic Nilpotent Flow):**
   Advances `(uVec, vVec)` via `Φ(τ) = I + τ N_rad` on `SymplecticIndex2Drazin ℝ (Fin n → ℝ)`,
   preserving the skew-bilinear form `ω`, the quadratic radical pairing `ω(N_rad ·, ·)`, and the
   bilinear stability form `stab`, with additive flow composition across `k` cycles.
2. **Stroke 2 (Conic / Dikin Trust-Region Corrector & Central-Path Decay):**
   Executes a constructive damped Dikin step `B ↦ B + η • (X - B)` inside the Dikin ellipsoid
   of radius `r < 1` on `PosDefCone n`, certifying positive-definite interior preservation via
   `dikin_loewner_sandwich`, Fisher–Rao Hessian stability via `dikin_hessianQuad_sandwich`,
   log-homogeneity `ϑ = n`, and exponential `2 n / t` central-path optimality gap decay.
3. **Stroke 3 (Symmetric-Cone Contraction):**
   Applies an interior-mapping positive linear operator `coneOp : SymmMatrix n →ₗ[ℝ] SymmMatrix n`
   on `symmPSDCone n` (with canonical constructive realization `traceShiftOp n : X ↦ X + Tr(X) I`
   contracting by `1 / 3`), proving `thompsonMetric` nonexpansiveness and `birkhoffHilbertMetric`
   contraction by `Real.tanh (Δ₁ / 4) = Real.tanh ((Δ₁ / 2) / 2) < 1`.
4. **Stroke 4 (Two-State Markov Relaxation & Entropy-Drop Work Extraction):**
   Evolves the probability vector `twoStatePop : Fin 2 → ℝ` along the exact Arrhenius master
   equation solution `relaxationTrajectory` (conserving unit sum and positivity, satisfying
   `HasDerivAt`, and contracting toward `boltzmannEq` by `exp (-dt / τ) < 1`) while extracting
   positive net Carnot–Landauer work `netWork > 0` linked to the Fig. 5 3-bit entropy drop
   `(3 / 4) * kB * log 3`.

No `sorry`, `admit`, `native_decide`, or custom axioms are used.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Synthesis.FourStrokePredictorCorrectorCarnot

open Matrix Set
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator
open InfoGeometry.Projective.GeneralHilbertConeMetric
open InfoGeometry.Erlangen.BirkhoffHilbertConeMetric
open InfoGeometry.Erlangen.ThompsonSymmetricConeMetric
open InfoGeometry.Analysis.SelfConcordant
open InfoGeometry.Convex.NemirovskiConicDualityDikin
open InfoGeometry.Algebraic.GoldstoneThoulessValatinDrazin
open InfoGeometry.Nuclear.ATDHFAdiabaticNeumannBridge
open InfoGeometry.Thermodynamics.LandauerArrheniusMarkov
open InfoGeometry.Canonical.LandauerCramerRaoBoundBridge
open InfoGeometry.Synthesis.BirkhoffDikinLandauerCarnotBridge

/-! ## Section 1: Pure Scalar & Noncommutativity Helpers -/

private lemma scalar_dikin_step_norm_le {r w : ℝ} (hr : 0 ≤ r) (hw : 0 ≤ w) :
    (r / (w + 1)) * w ≤ r := by
  have hden : 0 < w + 1 := by linarith [hw]
  have hdiv : w / (w + 1) ≤ 1 := (div_le_one hden).mpr (by linarith)
  calc
    (r / (w + 1)) * w = r * (w / (w + 1)) := by ring
    _ ≤ r * 1 := mul_le_mul_of_nonneg_left hdiv hr
    _ = r := mul_one r

private lemma scalar_tanh_quarter_lt_one (Δ : ℝ) : Real.tanh (Δ / 4) < 1 := by
  rw [Real.tanh_eq]
  have hp : 0 < Real.exp (Δ / 4) := Real.exp_pos _
  have hm : 0 < Real.exp (-(Δ / 4)) := Real.exp_pos _
  have hden : 0 < Real.exp (Δ / 4) + Real.exp (-(Δ / 4)) := add_pos hp hm
  rw [div_lt_one hden]
  linarith

private lemma scalar_tanh_quarter_nonneg {Δ : ℝ} (hΔ : 0 ≤ Δ) : 0 ≤ Real.tanh (Δ / 4) := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_nonneg (Real.sinh_nonneg_iff.mpr (by linarith [hΔ])) (Real.cosh_pos _).le

private lemma scalar_exp_neg_div_lt_one {dt τ : ℝ} (hdt : 0 < dt) (hτ : 0 < τ) :
    Real.exp (-dt / τ) < 1 := by
  rw [Real.exp_lt_one_iff]
  exact div_neg_of_neg_of_pos (neg_neg_iff_pos.mpr hdt) hτ

private lemma scalar_convex_comb_nonneg {α a b : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ a + α * (b - a) := by
  have hrew : a + α * (b - a) = (1 - α) * a + α * b := by ring
  rw [hrew]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hα1) ha) (mul_nonneg hα0 hb)

private lemma scalar_affine_step_compose (e0 p0 α : ℝ) :
    e0 + α * ((e0 + α * (p0 - e0)) - e0) = e0 + (α * α) * (p0 - e0) := by
  ring

private lemma scalar_affine_pow_compose (e0 p0 α : ℝ) (k : ℕ) :
    e0 + α * ((e0 + α ^ k * (p0 - e0)) - e0) = e0 + α ^ (k + 1) * (p0 - e0) := by
  rw [pow_succ']
  ring

private lemma scalar_exp_nat_mul (dt τ : ℝ) (k : ℕ) :
    (Real.exp (-dt / τ)) ^ k = Real.exp (-((k : ℝ) * dt) / τ) := by
  rw [← Real.exp_nat_mul]
  congr 1
  ring

private lemma scalar_div_mul_pow_inv {n t g : ℝ} (ht : 0 < t) (hg : 1 < g) (k : ℕ) :
    n / (g ^ k * t) = (n / t) * g⁻¹ ^ k := by
  have hg0 : g ≠ 0 := (zero_lt_one.trans hg).ne'
  have ht0 : t ≠ 0 := ht.ne'
  rw [inv_pow]
  field_simp [hg0, ht0]

private lemma scalar_div_le_two_div {a b t : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (ht : 0 < t) :
    a / t ≤ 2 * b / t := by
  exact div_le_div_of_nonneg_right (by linarith [ha, hab]) ht.le

private lemma scalar_abs_mul_pow {a b : ℝ} (ha : 0 ≤ a) :
    |a * b| = a * |b| := by
  rw [abs_mul, abs_of_nonneg ha]

/-- Noncommutativity witness for real symmetric `2 × 2` matrices under matrix multiplication. -/
theorem symm_twoByTwo_noncomm_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, 0]
    let B : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 1]
    A.IsSymm ∧ B.IsSymm ∧ A * B ≠ B * A := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · intro h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h
    norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h01

/-- Noncommutativity witness on `Matrix (Fin n) (Fin n) ℝ` for every `2 ≤ n`. -/
theorem matrix_fin_noncomm_witness {n : ℕ} (hn : 2 ≤ n) :
    ∃ A B : Matrix (Fin n) (Fin n) ℝ, A * B ≠ B * A := by
  let i0 : Fin n := ⟨0, lt_of_lt_of_le (by norm_num) hn⟩
  let i1 : Fin n := ⟨1, lt_of_lt_of_le (by norm_num) hn⟩
  have hne : i0 ≠ i1 := by
    intro h
    have := congrArg Fin.val h
    norm_num [i0, i1] at this
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => if i = i0 ∧ j = i1 then 1 else 0
  let B : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => if i = i1 ∧ j = i0 then 1 else 0
  refine ⟨A, B, ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i0 i0) h
  have hAB : (A * B) i0 i0 = 1 := by
    simp [A, B, Matrix.mul_apply]
  have hBA : (B * A) i0 i0 = 0 := by
    simp [A, B, Matrix.mul_apply, hne]
  rw [hAB, hBA] at h00
  norm_num at h00

/-! ## Section 2: Constructive Symmetric-Cone Contraction Operator (`traceShiftOp`) -/

section TraceShiftConeOperator

private lemma posSemidef_trace_eq_sum_eigenvalues {n : ℕ}
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosSemidef) :
    Matrix.trace X = ∑ i : Fin n, hX.isHermitian.eigenvalues i := by
  conv_lhs => rw [hX.isHermitian.spectral_theorem]
  simp only [Unitary.conjStarAlgAut_apply]
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.one_mul,
    Matrix.trace_diagonal]
  simp

theorem trace_pos_of_posSemidef_ne_zero {n : ℕ}
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosSemidef) (hX_ne : X ≠ 0) :
    0 < Matrix.trace X := by
  rw [posSemidef_trace_eq_sum_eigenvalues hX]
  have hnn : ∀ i : Fin n, 0 ≤ hX.isHermitian.eigenvalues i := hX.eigenvalues_nonneg
  have hsum_nn : 0 ≤ ∑ i : Fin n, hX.isHermitian.eigenvalues i :=
    Finset.sum_nonneg fun i _ => hnn i
  refine lt_of_le_of_ne hsum_nn ?_
  intro hzero
  have heig0 : ∀ i ∈ (Finset.univ : Finset (Fin n)), hX.isHermitian.eigenvalues i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hnn i)).mp hzero.symm
  apply hX_ne
  conv_lhs => rw [hX.isHermitian.spectral_theorem]
  have hdiag0 : Matrix.diagonal (RCLike.ofReal ∘ hX.isHermitian.eigenvalues) =
      (0 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [heig0 i (Finset.mem_univ i)]
    · simp [Matrix.diagonal, hij]
  rw [hdiag0, map_zero]

theorem posSemidef_le_trace_smul_one {n : ℕ}
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosSemidef) :
    (Matrix.trace X • (1 : Matrix (Fin n) (Fin n) ℝ) - X).PosSemidef := by
  have htr : Matrix.trace X = ∑ i : Fin n, hX.isHermitian.eigenvalues i :=
    posSemidef_trace_eq_sum_eigenvalues hX
  have hnn : ∀ i : Fin n, 0 ≤ hX.isHermitian.eigenvalues i := hX.eigenvalues_nonneg
  have heig_le : ∀ i : Fin n, hX.isHermitian.eigenvalues i ≤ Matrix.trace X := by
    intro i
    rw [htr]
    exact Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)
  let U := hX.isHermitian.eigenvectorUnitary
  have h1 : Matrix.trace X • (1 : Matrix (Fin n) (Fin n) ℝ) =
      Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) U
        (Matrix.diagonal (fun _ => Matrix.trace X)) := by
    have hdiag1 : Matrix.trace X • (1 : Matrix (Fin n) (Fin n) ℝ) =
        Matrix.diagonal (fun _ => Matrix.trace X) := by
      ext i j
      by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
    rw [hdiag1]
    have h1' : (1 : Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal (fun _ => (1 : ℝ)) := by
      ext i j; simp [Matrix.one_apply, Matrix.diagonal]
    have hsm : Matrix.diagonal (fun _ => Matrix.trace X) =
        Matrix.trace X • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
    rw [hsm, map_smul, map_one]
  have hsub :
      Matrix.trace X • (1 : Matrix (Fin n) (Fin n) ℝ) - X =
        Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) U
          (Matrix.diagonal (fun i => Matrix.trace X - hX.isHermitian.eigenvalues i)) := by
    have hdiag_sub :
        Matrix.diagonal (fun _ => Matrix.trace X) -
          Matrix.diagonal (RCLike.ofReal ∘ hX.isHermitian.eigenvalues) =
          Matrix.diagonal (fun i => Matrix.trace X - hX.isHermitian.eigenvalues i) := by
      ext i j
      by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
    conv_lhs =>
      rw [h1]
      arg 2
      rw [hX.isHermitian.spectral_theorem]
    rw [← map_sub, hdiag_sub]
  rw [hsub, Unitary.conjStarAlgAut_apply,
    (Unitary.isUnit_coe (U := U)).posSemidef_star_right_conjugate_iff]
  exact Matrix.PosSemidef.diagonal fun i => sub_nonneg.mpr (heig_le i)

/-- The canonical interior-contraction linear operator on `SymmMatrix n`:
`T(X) = X + Tr(X) • I`. Works in arbitrary dimension `n > 0`, maps every nonzero
PSD matrix into `PosDef`, and contracts `birkhoffHilbertMetric` by `1 / 3`. -/
def traceShiftOp (n : ℕ) : SymmMatrix n →ₗ[ℝ] SymmMatrix n where
  toFun X :=
    ⟨X.1 + Matrix.trace X.1 • (1 : Matrix (Fin n) (Fin n) ℝ),
      X.2.add (Matrix.isSymm_one.smul (Matrix.trace X.1))⟩
  map_add' X Y := by
    apply Subtype.ext
    change (X.1 + Y.1) + Matrix.trace (X.1 + Y.1) • (1 : Matrix (Fin n) (Fin n) ℝ) =
      (X.1 + Matrix.trace X.1 • 1) + (Y.1 + Matrix.trace Y.1 • 1)
    rw [Matrix.trace_add, add_smul]
    abel
  map_smul' c X := by
    apply Subtype.ext
    change c • X.1 + Matrix.trace (c • X.1) • (1 : Matrix (Fin n) (Fin n) ℝ) =
      c • (X.1 + Matrix.trace X.1 • 1)
    rw [Matrix.trace_smul, smul_eq_mul, smul_add, smul_smul]

theorem traceShiftOp_posDef {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.PosSemidef) (hX_ne : X ≠ 0) :
    (X + Matrix.trace X • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := by
  have htr_pos : 0 < Matrix.trace X := trace_pos_of_posSemidef_ne_zero hX hX_ne
  have h1_pd : (Matrix.trace X • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef :=
    Matrix.PosDef.one.smul htr_pos
  rw [add_comm]
  exact h1_pd.add_posSemidef hX

theorem traceShiftOp_mem_interior {n : ℕ} (w : SymmMatrix n)
    (hw : w ∈ symmPSDCone n) (hw_ne : w ≠ 0) :
    traceShiftOp n w ∈ interior (symmPSDCone n : Set (SymmMatrix n)) := by
  have hne_mat : w.1 ≠ 0 := fun h => hw_ne (Subtype.ext h)
  have hpd := traceShiftOp_posDef hw hne_mat
  exact (posDef_iff_mem_interior_symmPSDCone (traceShiftOp n w).2).mp hpd

theorem traceShiftOp_upperGauge_le {n : ℕ}
    (u v : SymmMatrix n) (hu : u ∈ symmPSDCone n) (hv : v ∈ symmPSDCone n) (hv_ne : v ≠ 0) :
    upperGauge (symmPSDCone n) (traceShiftOp n u) (traceShiftOp n v) ≤
      2 * Matrix.trace u.1 / Matrix.trace v.1 := by
  have htr_u : 0 ≤ Matrix.trace u.1 := hu.trace_nonneg
  have htr_v : 0 < Matrix.trace v.1 :=
    trace_pos_of_posSemidef_ne_zero hv (fun h => hv_ne (Subtype.ext h))
  let r : ℝ := 2 * Matrix.trace u.1 / Matrix.trace v.1
  have hr_nn : 0 ≤ r := div_nonneg (mul_nonneg (by norm_num) htr_u) htr_v.le
  apply upperGauge_le_of_feasible (symmPSDCone n) (traceShiftOp n u) (traceShiftOp n v)
  refine ⟨hr_nn, ?_⟩
  change (r • (v.1 + Matrix.trace v.1 • (1 : Matrix (Fin n) (Fin n) ℝ)) -
    (u.1 + Matrix.trace u.1 • (1 : Matrix (Fin n) (Fin n) ℝ))).PosSemidef
  have h1 : (Matrix.trace u.1 • (1 : Matrix (Fin n) (Fin n) ℝ) - u.1).PosSemidef :=
    posSemidef_le_trace_smul_one hu
  have h2 : (r • v.1).PosSemidef := hv.smul hr_nn
  have hscale : r * Matrix.trace v.1 = 2 * Matrix.trace u.1 := by
    dsimp [r]
    exact div_mul_cancel₀ _ htr_v.ne'
  have hrew :
      r • (v.1 + Matrix.trace v.1 • (1 : Matrix (Fin n) (Fin n) ℝ)) -
          (u.1 + Matrix.trace u.1 • (1 : Matrix (Fin n) (Fin n) ℝ)) =
        r • v.1 + (Matrix.trace u.1 • (1 : Matrix (Fin n) (Fin n) ℝ) - u.1) := by
    rw [smul_add, smul_smul, hscale, two_mul, add_smul]
    abel
  rw [hrew]
  exact h2.add h1

/-- Exact projective Hilbert diameter bound `Δ_H^(1) ≤ 2 * log 2` for `traceShiftOp n`. -/
theorem traceShiftOp_hilbert_diam {n : ℕ} (hn : 0 < n)
    (u v : SymmMatrix n) (hu : u ∈ symmPSDCone n) (hu_ne : u ≠ 0)
    (hv : v ∈ symmPSDCone n) (hv_ne : v ≠ 0) :
    hilbertOrderDistance (symmPSDCone n) (traceShiftOp n u) (traceShiftOp n v) ≤
      2 * Real.log 2 := by
  have : Nontrivial (SymmMatrix n) := symmMatrix_nontrivial hn
  have hTu_int := traceShiftOp_mem_interior u hu hu_ne
  have hTv_int := traceShiftOp_mem_interior v hv hv_ne
  have hMuv_pos : 0 < upperGauge (symmPSDCone n) (traceShiftOp n u) (traceShiftOp n v) :=
    upperGauge_pos_of_mem_interior (symmPSDCone n) (symmPSDCone_salient n) hTu_int hTv_int
  have hMvu_pos : 0 < upperGauge (symmPSDCone n) (traceShiftOp n v) (traceShiftOp n u) :=
    upperGauge_pos_of_mem_interior (symmPSDCone n) (symmPSDCone_salient n) hTv_int hTu_int
  have hMuv_le := traceShiftOp_upperGauge_le u v hu hv hv_ne
  have hMvu_le := traceShiftOp_upperGauge_le v u hv hu hu_ne
  have htru_pos : 0 < Matrix.trace u.1 :=
    trace_pos_of_posSemidef_ne_zero hu (fun h => hu_ne (Subtype.ext h))
  have htrv_pos : 0 < Matrix.trace v.1 :=
    trace_pos_of_posSemidef_ne_zero hv (fun h => hv_ne (Subtype.ext h))
  have hprod_bound :
      (2 * Matrix.trace u.1 / Matrix.trace v.1) * (2 * Matrix.trace v.1 / Matrix.trace u.1) = 4 := by
    field_simp [htru_pos.ne', htrv_pos.ne']
    norm_num
  have hprod_le :
      upperGauge (symmPSDCone n) (traceShiftOp n u) (traceShiftOp n v) *
        upperGauge (symmPSDCone n) (traceShiftOp n v) (traceShiftOp n u) ≤ 4 := by
    calc
      upperGauge (symmPSDCone n) (traceShiftOp n u) (traceShiftOp n v) *
          upperGauge (symmPSDCone n) (traceShiftOp n v) (traceShiftOp n u)
          ≤ (2 * Matrix.trace u.1 / Matrix.trace v.1) * (2 * Matrix.trace v.1 / Matrix.trace u.1) :=
            mul_le_mul hMuv_le hMvu_le hMvu_pos.le
              (div_nonneg (mul_nonneg (by norm_num) htru_pos.le) htrv_pos.le)
      _ = 4 := hprod_bound
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow]
    norm_num
  unfold hilbertOrderDistance
  exact (Real.log_le_log (mul_pos hMuv_pos hMvu_pos) hprod_le).trans_eq hlog4

/-- `traceShiftOp n` contracts `birkhoffHilbertMetric` and `hilbertOrderDistance` by `1 / 3`
and is nonexpansive for `thompsonMetric` on `symmPSDCone n`. -/
theorem traceShiftOp_contraction {n : ℕ} (hn : 0 < n)
    {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    let X : SymmMatrix n := ⟨A, hA.posSemidef.isHermitian⟩
    let Y : SymmMatrix n := ⟨B, hB.posSemidef.isHermitian⟩
    birkhoffHilbertMetric (symmPSDCone n) (traceShiftOp n X) (traceShiftOp n Y) ≤
        (1 / 3 : ℝ) * birkhoffHilbertMetric (symmPSDCone n) X Y ∧
      thompsonMetric (symmPSDCone n) (traceShiftOp n X) (traceShiftOp n Y) ≤
        thompsonMetric (symmPSDCone n) X Y := by
  intro X Y
  have : Nontrivial (SymmMatrix n) := symmMatrix_nontrivial hn
  have hX_int : X ∈ interior (symmPSDCone n : Set (SymmMatrix n)) :=
    (posDef_iff_mem_interior_symmPSDCone X.2).mp hA
  have hY_int : Y ∈ interior (symmPSDCone n : Set (SymmMatrix n)) :=
    (posDef_iff_mem_interior_symmPSDCone Y.2).mp hB
  have hX_ne : X ≠ 0 :=
    interior_mem_ne_zero_of_salient (symmPSDCone n) (symmPSDCone_salient n) hX_int
  have hY_ne : Y ≠ 0 :=
    interior_mem_ne_zero_of_salient (symmPSDCone n) (symmPSDCone_salient n) hY_int
  have hΔ : 0 ≤ 2 * Real.log 2 := mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
  have hcontr := (birkhoff_contraction_unified (symmPSDCone n) (symmPSDCone n)
    (symmPSDCone_salient n) (symmPSDCone_salient n) (traceShiftOp n)
    (fun w hw hwne => traceShiftOp_mem_interior w hw hwne)
    hΔ (traceShiftOp_hilbert_diam hn) hX_int hY_int).1
  have htanh : Real.tanh ((2 * Real.log 2) / 4) = 1 / 3 := by
    have harg : (2 * Real.log 2) / 4 = Real.log 2 / 2 := by ring
    rw [harg, tanh_half_eq_exp_ratio, Real.exp_log (by norm_num)]
    norm_num
  rw [htanh] at hcontr
  have hTX_ne : traceShiftOp n X ≠ 0 :=
    interior_mem_ne_zero_of_salient (symmPSDCone n) (symmPSDCone_salient n)
      (traceShiftOp_mem_interior X hA.posSemidef hX_ne)
  have hTY_ne : traceShiftOp n Y ≠ 0 :=
    interior_mem_ne_zero_of_salient (symmPSDCone n) (symmPSDCone_salient n)
      (traceShiftOp_mem_interior Y hB.posSemidef hY_ne)
  have hnonexp := thompsonMetric_homog_one_nonexpansive (symmPSDCone n) (symmPSDCone n)
    (symmPSDCone_salient n) (symmPSDCone_salient n) (traceShiftOp n)
    (fun w hw => by
      by_cases hw0 : w = 0
      · subst hw0; simp [symmPSDCone]
      · exact interior_subset (traceShiftOp_mem_interior w hw hw0))
    (fun u v _ _ huv => by
      change (traceShiftOp n v - traceShiftOp n u) ∈ symmPSDCone n
      have heq : traceShiftOp n v - traceShiftOp n u = traceShiftOp n (v - u) :=
        (map_sub (traceShiftOp n) v u).symm
      rw [heq]
      change ((v - u).1 + Matrix.trace (v - u).1 • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef
      have htr : 0 ≤ Matrix.trace (v - u).1 := huv.trace_nonneg
      exact huv.add (Matrix.PosSemidef.one.smul htr))
    (fun c _ x _ => map_smul (traceShiftOp n) c x)
    hX_int hY_int hTX_ne hTY_ne
  exact ⟨hcontr, hnonexp⟩

end TraceShiftConeOperator

/-! ## Section 3: Constructive Dikin Corrector & SDP Central-Path Family -/

section DikinCorrectorAndCentralPath

/-- Constructive step size keeping a symmetric perturbation `H` inside the Dikin ball of radius `r`:
`η(r, B, H) := r / (‖B⁻¹/² H B⁻¹/²‖ + 1)`. -/
def dikinStepScale {n : ℕ} (r : ℝ) (B : PosDefCone n) (H : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  r / (‖realInvSqrt B.mat * H * realInvSqrt B.mat‖ + 1)

/-- Constructive Dikin trust-region step `B + η(r, B, H) • H`. -/
def dikinCorrectorMat {n : ℕ} (r : ℝ) (B : PosDefCone n) (H : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  B.mat + dikinStepScale r B H • H

theorem dikinCorrectorMat_isSymm {n : ℕ} (r : ℝ) (B : PosDefCone n)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm) :
    (dikinCorrectorMat r B H).IsSymm :=
  B.symm.add (hH.smul (dikinStepScale r B H))

theorem dikinCorrectorMat_norm_le {n : ℕ} {r : ℝ} (hr : 0 ≤ r) (B : PosDefCone n)
    (H : Matrix (Fin n) (Fin n) ℝ) :
    ‖realInvSqrt B.mat * (dikinCorrectorMat r B H - B.mat) * realInvSqrt B.mat‖ ≤ r := by
  have hdiff : dikinCorrectorMat r B H - B.mat = dikinStepScale r B H • H := by
    unfold dikinCorrectorMat
    abel
  rw [hdiff, Matrix.mul_smul, Matrix.smul_mul, norm_smul, Real.norm_eq_abs]
  have hden : 0 < ‖realInvSqrt B.mat * H * realInvSqrt B.mat‖ + 1 := by positivity
  have hη : 0 ≤ dikinStepScale r B H := div_nonneg hr hden.le
  rw [abs_of_nonneg hη]
  exact scalar_dikin_step_norm_le hr (norm_nonneg _)

/-- Constructive Dikin corrector producing a certified `PosDefCone n` iterate via
`dikin_loewner_sandwich`. -/
def dikinCorrectorPosDef {n : ℕ} (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (B : PosDefCone n) {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm) : PosDefCone n :=
  let A := dikinCorrectorMat r B H
  let hA_symm := dikinCorrectorMat_isSymm r B hH
  let hA_pd := (dikin_loewner_sandwich B.posDef hA_symm
    (dikinCorrectorMat_norm_le hr0 B H) hr1).2.2
  { mat := A
    symm := hA_symm
    posDef := hA_pd
    det_pos := hA_pd.det_pos }

/-- Exact Dikin Loewner bounds, Fisher–Rao Hessian stability (`dikin_hessianQuad_sandwich`),
and Nesterov–Todd 1D geodesic inequality for `dikinCorrectorPosDef`. -/
theorem dikinCorrectorPosDef_stability {n : ℕ} (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (B : PosDefCone n) {H K : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm) (hK : K.IsSymm) :
    let B' := dikinCorrectorPosDef r hr0 hr1 B hH
    (1 - r) • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ realInvSqrt B.mat * B'.mat * realInvSqrt B.mat ∧
      realInvSqrt B.mat * B'.mat * realInvSqrt B.mat ≤ (1 + r) • (1 : Matrix (Fin n) (Fin n) ℝ) ∧
      (1 - r) ^ 2 * hessianQuad B.mat⁻¹ K ≤ hessianQuad B'.mat⁻¹ K ∧
      hessianQuad B'.mat⁻¹ K ≤ (1 - r)⁻¹ ^ 2 * hessianQuad B.mat⁻¹ K ∧
      r - r ^ 2 ≤ -Real.log (1 - r) := by
  intro B'
  have hnorm : ‖realInvSqrt B.mat * (B'.mat - B.mat) * realInvSqrt B.mat‖ ≤ r :=
    dikinCorrectorMat_norm_le hr0 B H
  have hloew := dikin_loewner_sandwich B.posDef B'.symm hnorm hr1
  have hsnd := dikin_hessianQuad_sandwich B.posDef B'.symm hK hnorm hr1
  have hnt := (nesterov_todd_one_dim hr0 hr1).1
  exact ⟨hloew.1, hloew.2.1, hsnd.1, hsnd.2, hnt⟩

/-- Canonical 1-parameter central-path SDP anchored at a positive-definite operator `B₀`:
`min n * x` subject to `x • B₀ - B₀ ⪰ 0`. -/
def centralPathSDP {n : ℕ} (B₀ : PosDefCone n) : PrimalSDP 1 n where
  c := ![((n : ℝ))]
  F := fun _ => B₀.mat
  B := B₀.mat
  F_symm _ := B₀.symm
  B_symm := B₀.symm

/-- Central-path primal point `x(t) = ![1 + t⁻¹]` for barrier parameter `t > 0`. -/
def centralPathPrimal (t : ℝ) : Fin 1 → ℝ := ![1 + t⁻¹]

/-- Central-path dual matrix `Λ₀ = B₀⁻¹` as a `PosDefCone n`. -/
def centralPathDual {n : ℕ} (B₀ : PosDefCone n) : PosDefCone n where
  mat := B₀.mat⁻¹
  symm := Matrix.isHermitian_iff_isSymm.mp B₀.posDef.inv.isHermitian
  posDef := B₀.posDef.inv
  det_pos := B₀.posDef.inv.det_pos

theorem centralPathSDP_primal_slack {n : ℕ} (B₀ : PosDefCone n) {t : ℝ} (ht : 0 < t) :
    (centralPathSDP B₀).slack (centralPathPrimal t) = (scalePosDef t⁻¹ (inv_pos.mpr ht) B₀).mat := by
  unfold PrimalSDP.slack centralPathSDP centralPathPrimal scalePosDef
  simp only [Fin.sum_univ_one, Matrix.cons_val_zero]
  rw [add_smul, one_smul, add_sub_cancel_left]

theorem centralPathSDP_dual_feasible {n : ℕ} (B₀ : PosDefCone n) :
    (centralPathSDP B₀).IsDualFeasible (centralPathDual B₀).mat := by
  refine ⟨B₀.posDef.inv.posSemidef, fun k => ?_⟩
  fin_cases k
  change Matrix.trace (B₀.mat * B₀.mat⁻¹) = (n : ℝ)
  have hmul : B₀.mat * B₀.mat⁻¹ = 1 :=
    Matrix.mul_nonsing_inv B₀.mat (isUnit_iff_ne_zero.mpr B₀.det_ne_zero)
  rw [hmul, Matrix.trace_one, Fintype.card_fin]

theorem centralPathSDP_gap_decay {n : ℕ} (B₀ : PosDefCone n) {t : ℝ} (ht : 0 < t) :
    (centralPathSDP B₀).c ⬝ᵥ centralPathPrimal t -
        Matrix.trace ((centralPathSDP B₀).B * (centralPathDual B₀).mat) = (n : ℝ) / t ∧
      (centralPathSDP B₀).c ⬝ᵥ centralPathPrimal t -
        Matrix.trace ((centralPathSDP B₀).B * (centralPathDual B₀).mat) ≤ 2 * (n : ℝ) / t := by
  let S := scalePosDef t⁻¹ (inv_pos.mpr ht) B₀
  let Λ := centralPathDual B₀
  have hS_eq : S.mat = (centralPathSDP B₀).slack (centralPathPrimal t) :=
    (centralPathSDP_primal_slack B₀ ht).symm
  have hΛ := centralPathSDP_dual_feasible B₀
  have hmat_zero : t • (S.mat * Λ.mat * S.mat) - S.mat = 0 := by
    have hinv : B₀.mat * B₀.mat⁻¹ = 1 :=
      Matrix.mul_nonsing_inv B₀.mat (isUnit_iff_ne_zero.mpr B₀.det_ne_zero)
    have h1 : S.mat * Λ.mat * S.mat = (t⁻¹ * t⁻¹) • B₀.mat := by
      dsimp [S, Λ, scalePosDef, centralPathDual]
      simp only [Matrix.smul_mul, Matrix.mul_smul, hinv, Matrix.one_mul, smul_smul]
    rw [h1, smul_smul]
    have hcoeff : t * (t⁻¹ * t⁻¹) = t⁻¹ := by
      have ht0 : t ≠ 0 := ht.ne'
      field_simp [ht0]
    rw [hcoeff]
    exact sub_self (t⁻¹ • B₀.mat)
  have hcenter : hessianQuad S.mat⁻¹ (t • (S.mat * Λ.mat * S.mat) - S.mat) ≤ (n : ℝ) := by
    rw [hmat_zero]
    simp [hessianQuad, Nat.cast_nonneg]
  have hgap_le := sdp_central_path_optimality_gap (centralPathSDP B₀) S Λ ht hS_eq hΛ hcenter
  have hgap_eq : (centralPathSDP B₀).c ⬝ᵥ centralPathPrimal t -
      Matrix.trace ((centralPathSDP B₀).B * Λ.mat) = (n : ℝ) / t := by
    have hinv : B₀.mat * B₀.mat⁻¹ = 1 :=
      Matrix.mul_nonsing_inv B₀.mat (isUnit_iff_ne_zero.mpr B₀.det_ne_zero)
    have hc : (centralPathSDP B₀).c ⬝ᵥ centralPathPrimal t = (n : ℝ) * (1 + t⁻¹) := by
      simp [centralPathSDP, centralPathPrimal, dotProduct]
    have htr : Matrix.trace ((centralPathSDP B₀).B * Λ.mat) = (n : ℝ) := by
      change Matrix.trace (B₀.mat * B₀.mat⁻¹) = (n : ℝ)
      rw [hinv, Matrix.trace_one, Fintype.card_fin]
    rw [hc, htr]
    have hscalar : (n : ℝ) * (1 + t⁻¹) - (n : ℝ) = (n : ℝ) / t := by
      rw [div_eq_mul_inv]
      ring
    exact hscalar
  exact ⟨hgap_eq, hgap_le⟩

end DikinCorrectorAndCentralPath

/-! ## Section 4: Coupled `CycleState n` and Transition Operator `fourStrokeStep` -/

/-- Coupled state of the 4-stroke symplectic–conic–contraction–Markov cycle in dimension `n`. -/
structure CycleState (n : ℕ) where
  hn : 0 < n
  -- Stroke 1: Symplectic index-2 Drazin carrier and evolving vector pair
  sympCarrier : SymplecticIndex2Drazin ℝ (Fin n → ℝ)
  uVec : Fin n → ℝ
  vVec : Fin n → ℝ
  tauStep : ℝ
  -- Stroke 2: Dikin trust-region & central-path barrier state
  barrierPosDef : PosDefCone n
  dikinRadius : ℝ
  hdikin0 : 0 ≤ dikinRadius
  hdikin1 : dikinRadius < 1
  pathParam : ℝ
  hpathPos : 0 < pathParam
  pathGrowth : ℝ
  hpathGrowth : 1 < pathGrowth
  sdpAnchor : PosDefCone n
  -- Stroke 3: Symmetric-cone positive contraction operator and evolving interior pair
  coneOp : SymmMatrix n →ₗ[ℝ] SymmMatrix n
  coneDiam : ℝ
  hconeDiam_nn : 0 ≤ coneDiam
  hconeOp_int : ∀ w : SymmMatrix n, w ∈ symmPSDCone n → w ≠ 0 →
    coneOp w ∈ interior (symmPSDCone n : Set (SymmMatrix n))
  hconeOp_diam : ∀ u v : SymmMatrix n, u ∈ symmPSDCone n → u ≠ 0 →
    v ∈ symmPSDCone n → v ≠ 0 →
    hilbertOrderDistance (symmPSDCone n) (coneOp u) (coneOp v) ≤ coneDiam
  coneX : PosDefCone n
  coneY : PosDefCone n
  -- Stroke 4: Two-state Arrhenius Markov kinetics & Carnot–Landauer cycle ledger
  nuRate : ℝ
  hnu : 0 < nuRate
  Ubarrier : ℝ
  U_A : ℝ
  U_B : ℝ
  dtMarkov : ℝ
  hdt_pos : 0 < dtMarkov
  twoStatePop : Fin 2 → ℝ
  hpop_nonneg : ∀ i : Fin 2, 0 ≤ twoStatePop i
  hpop_sum : twoStatePop 0 + twoStatePop 1 = 1
  carnotCycle : InformationCarnotCycle
  cumWork : ℝ

namespace CycleState

/-- Symmetric-matrix embedding of `coneX`. -/
def coneXSymm {n : ℕ} (s : CycleState n) : SymmMatrix n := ⟨s.coneX.mat, s.coneX.symm⟩

/-- Symmetric-matrix embedding of `coneY`. -/
def coneYSymm {n : ℕ} (s : CycleState n) : SymmMatrix n := ⟨s.coneY.mat, s.coneY.symm⟩

/-- Symmetric-matrix embedding of `barrierPosDef`. -/
def barrierSymm {n : ℕ} (s : CycleState n) : SymmMatrix n :=
  ⟨s.barrierPosDef.mat, s.barrierPosDef.symm⟩

/-- Equilibrium Boltzmann distribution associated with the cold bath of `carnotCycle`. -/
def eqPop {n : ℕ} (s : CycleState n) : Fin 2 → ℝ :=
  boltzmannEq s.U_A s.U_B s.carnotCycle.kB s.carnotCycle.T_cold

/-- Arrhenius relaxation time constant `τ` associated with the cold bath of `carnotCycle`. -/
def markovTau {n : ℕ} (s : CycleState n) : ℝ :=
  relaxationTime s.nuRate s.Ubarrier s.U_A s.U_B s.carnotCycle.kB s.carnotCycle.T_cold

theorem markovTau_pos {n : ℕ} (s : CycleState n) : 0 < s.markovTau :=
  relaxationTime_pos s.hnu s.Ubarrier s.U_A s.U_B s.carnotCycle.kB s.carnotCycle.T_cold

/-- Exact Markov contraction factor `exp (-dtMarkov / τ) ∈ (0, 1)`. -/
def markovContractionFactor {n : ℕ} (s : CycleState n) : ℝ :=
  Real.exp (-s.dtMarkov / s.markovTau)

theorem markovContractionFactor_pos {n : ℕ} (s : CycleState n) : 0 < s.markovContractionFactor :=
  Real.exp_pos _

theorem markovContractionFactor_lt_one {n : ℕ} (s : CycleState n) :
    s.markovContractionFactor < 1 :=
  scalar_exp_neg_div_lt_one s.hdt_pos s.markovTau_pos

/-- Unified Birkhoff contraction factor `tanh (coneDiam / 4) = tanh ((coneDiam / 2) / 2) < 1`. -/
def coneContractionFactor {n : ℕ} (s : CycleState n) : ℝ :=
  Real.tanh (s.coneDiam / 4)

theorem coneContractionFactor_nonneg {n : ℕ} (s : CycleState n) :
    0 ≤ s.coneContractionFactor :=
  scalar_tanh_quarter_nonneg s.hconeDiam_nn

theorem coneContractionFactor_lt_one {n : ℕ} (s : CycleState n) :
    s.coneContractionFactor < 1 :=
  scalar_tanh_quarter_lt_one s.coneDiam

/-- Helper lifting `coneOp` applied to any `PosDefCone n` back into `PosDefCone n`. -/
def applyConeOpPosDef {n : ℕ} (s : CycleState n) (P : PosDefCone n) : PosDefCone n :=
  let X : SymmMatrix n := ⟨P.mat, P.symm⟩
  let hX_int : X ∈ interior (symmPSDCone n : Set (SymmMatrix n)) :=
    (posDef_iff_mem_interior_symmPSDCone P.symm).mp P.posDef
  have : Nontrivial (SymmMatrix n) := symmMatrix_nontrivial s.hn
  let hX_ne : X ≠ 0 :=
    interior_mem_ne_zero_of_salient (symmPSDCone n) (symmPSDCone_salient n) hX_int
  let hTX_int : s.coneOp X ∈ interior (symmPSDCone n : Set (SymmMatrix n)) :=
    s.hconeOp_int X P.posDef.posSemidef hX_ne
  let hTX_pd : (s.coneOp X).1.PosDef :=
    (posDef_iff_mem_interior_symmPSDCone (s.coneOp X).2).mpr hTX_int
  { mat := (s.coneOp X).1
    symm := (s.coneOp X).2
    posDef := hTX_pd
    det_pos := hTX_pd.det_pos }

end CycleState

/-- **Coupled Four-Stroke Predictor-Corrector-Contraction-Carnot Transition Operator**:
1. **Stroke 1:** `Φ(τ) = I + τ N_rad` updates `(uVec, vVec)`.
2. **Stroke 2:** Damped Dikin corrector updates `barrierPosDef` toward `coneX` and scales `pathParam ↦ pathGrowth * pathParam`.
3. **Stroke 3:** Symmetric-cone operator `coneOp` maps `(coneX, coneY)` into interior `PosDefCone n`.
4. **Stroke 4:** Arrhenius relaxation updates `twoStatePop` over `dtMarkov` and adds `carnotCycle.netWork` to `cumWork`. -/
def fourStrokeStep {n : ℕ} (s : CycleState n) : CycleState n :=
  let u1 := ParabolicSouriauFlow.parabolicFlow s.sympCarrier s.tauStep s.uVec
  let v1 := ParabolicSouriauFlow.parabolicFlow s.sympCarrier s.tauStep s.vVec
  let B2 := dikinCorrectorPosDef s.dikinRadius s.hdikin0 s.hdikin1 s.barrierPosDef
    (s.coneX.symm.sub s.barrierPosDef.symm)
  let t2 := s.pathGrowth * s.pathParam
  let X3 := s.applyConeOpPosDef s.coneX
  let Y3 := s.applyConeOpPosDef s.coneY
  let n4 := relaxationTrajectory s.eqPop s.twoStatePop s.markovTau s.dtMarkov
  let w4 := s.cumWork + s.carnotCycle.netWork
  { hn := s.hn
    sympCarrier := s.sympCarrier
    uVec := u1
    vVec := v1
    tauStep := s.tauStep
    barrierPosDef := B2
    dikinRadius := s.dikinRadius
    hdikin0 := s.hdikin0
    hdikin1 := s.hdikin1
    pathParam := t2
    hpathPos := mul_pos (zero_lt_one.trans s.hpathGrowth) s.hpathPos
    pathGrowth := s.pathGrowth
    hpathGrowth := s.hpathGrowth
    sdpAnchor := s.sdpAnchor
    coneOp := s.coneOp
    coneDiam := s.coneDiam
    hconeDiam_nn := s.hconeDiam_nn
    hconeOp_int := s.hconeOp_int
    hconeOp_diam := s.hconeOp_diam
    coneX := X3
    coneY := Y3
    nuRate := s.nuRate
    hnu := s.hnu
    Ubarrier := s.Ubarrier
    U_A := s.U_A
    U_B := s.U_B
    dtMarkov := s.dtMarkov
    hdt_pos := s.hdt_pos
    twoStatePop := n4
    hpop_nonneg := fun i => by
      dsimp [n4, relaxationTrajectory]
      exact scalar_convex_comb_nonneg s.markovContractionFactor_pos.le
        s.markovContractionFactor_lt_one.le (boltzmannEq_pos _ _ _ _ i).le (s.hpop_nonneg i)
    hpop_sum := by
      dsimp [n4]
      rw [← projectedRelaxationTrajectory_eq_relaxationTrajectory_of_sum_one
        s.eqPop s.twoStatePop s.markovTau s.dtMarkov s.hpop_sum]
      unfold CycleState.eqPop
      rw [projectedRelaxationTrajectory_conserves_sum, s.hpop_sum]
    carnotCycle := s.carnotCycle
    cumWork := w4 }

/-! ## Section 5: Constructive Witness (`canonicalCycleState`) & Fig. 5 Carnot Cycle -/

private def canonicalPosMatX : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 0, 1]

private def canonicalPosMatY : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 2]

private lemma canonicalPosMatX_posDef : canonicalPosMatX.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v hv => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [canonicalPosMatX]
  · have hv01 : v 0 ^ 2 + v 1 ^ 2 > 0 := by
      by_contra hle
      have h0 : v 0 ^ 2 + v 1 ^ 2 ≤ 0 := not_lt.mp hle
      have hsq0 : 0 ≤ v 0 ^ 2 := sq_nonneg _
      have hsq1 : 0 ≤ v 1 ^ 2 := sq_nonneg _
      have hv0 : v 0 = 0 := sq_eq_zero_iff.mp (by linarith)
      have hv1 : v 1 = 0 := sq_eq_zero_iff.mp (by linarith)
      apply hv
      ext i
      fin_cases i <;> assumption
    have hval : star v ⬝ᵥ canonicalPosMatX *ᵥ v = 2 * v 0 ^ 2 + v 1 ^ 2 := by
      simp [canonicalPosMatX, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
    rw [hval]
    linarith [sq_nonneg (v 0)]

private lemma canonicalPosMatY_posDef : canonicalPosMatY.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v hv => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [canonicalPosMatY]
  · have hv01 : v 0 ^ 2 + v 1 ^ 2 > 0 := by
      by_contra hle
      have h0 : v 0 ^ 2 + v 1 ^ 2 ≤ 0 := not_lt.mp hle
      have hsq0 : 0 ≤ v 0 ^ 2 := sq_nonneg _
      have hsq1 : 0 ≤ v 1 ^ 2 := sq_nonneg _
      have hv0 : v 0 = 0 := sq_eq_zero_iff.mp (by linarith)
      have hv1 : v 1 = 0 := sq_eq_zero_iff.mp (by linarith)
      apply hv
      ext i
      fin_cases i <;> assumption
    have hval : star v ⬝ᵥ canonicalPosMatY *ᵥ v = v 0 ^ 2 + 2 * v 1 ^ 2 := by
      simp [canonicalPosMatY, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
    rw [hval]
    linarith [sq_nonneg (v 1)]

/-- Constructive 3-bit Fig. 5 Carnot–Landauer cycle (`deltaS = (3 / 4) * (log 3 / log 2)`). -/
def fig5CarnotCycle : InformationCarnotCycle where
  kB := 1
  T_hot := 2
  T_cold := 1
  deltaS := (3 / 4 : ℝ) * (Real.log 3 / Real.log 2)
  hkB := by norm_num
  hT_cold := by norm_num
  hT_order := by norm_num
  hdeltaS := by
    have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity

theorem fig5CarnotCycle_heatRejected_eq_threeBit_drop :
    fig5CarnotCycle.heatRejected =
      fig5CarnotCycle.T_cold *
        (discreteGibbsEntropy fig5CarnotCycle.kB uniformThreeBitDist -
          discreteGibbsEntropy fig5CarnotCycle.kB mergedFig5Dist) := by
  rw [threeBit_fig5_min_dissipation_eq_landauerMinWork]
  rfl

/-- Constructive non-degenerate inhabitant of `CycleState 2` coupling `rotorGeneratorSymplecticDrazin`,
`PosDefCone 2`, `traceShiftOp 2`, and `fig5CarnotCycle`. -/
def canonicalCycleState : CycleState 2 where
  hn := by norm_num
  sympCarrier := rotorGeneratorSymplecticDrazin 1
  uVec := ![0, 1]
  vVec := ![0, 1]
  tauStep := 1
  barrierPosDef :=
    { mat := 1
      symm := Matrix.isSymm_one
      posDef := Matrix.PosDef.one
      det_pos := by simp }
  dikinRadius := 1 / 2
  hdikin0 := by norm_num
  hdikin1 := by norm_num
  pathParam := 1
  hpathPos := by norm_num
  pathGrowth := 2
  hpathGrowth := by norm_num
  sdpAnchor :=
    { mat := 1
      symm := Matrix.isSymm_one
      posDef := Matrix.PosDef.one
      det_pos := by simp }
  coneOp := traceShiftOp 2
  coneDiam := 2 * Real.log 2
  hconeDiam_nn := mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
  hconeOp_int := fun w hw hw_ne => traceShiftOp_mem_interior w hw hw_ne
  hconeOp_diam := fun u v hu hu_ne hv hv_ne =>
    traceShiftOp_hilbert_diam (by norm_num) u v hu hu_ne hv hv_ne
  coneX :=
    { mat := canonicalPosMatX
      symm := canonicalPosMatX_posDef.posSemidef.isHermitian
      posDef := canonicalPosMatX_posDef
      det_pos := canonicalPosMatX_posDef.det_pos }
  coneY :=
    { mat := canonicalPosMatY
      symm := canonicalPosMatY_posDef.posSemidef.isHermitian
      posDef := canonicalPosMatY_posDef
      det_pos := canonicalPosMatY_posDef.det_pos }
  nuRate := 1
  hnu := by norm_num
  Ubarrier := 2
  U_A := 1
  U_B := 0
  dtMarkov := 1
  hdt_pos := by norm_num
  twoStatePop := ![1, 0]
  hpop_nonneg := fun i => by fin_cases i <;> norm_num
  hpop_sum := by norm_num
  carnotCycle := fig5CarnotCycle
  cumWork := 0

instance : Inhabited (CycleState 2) := ⟨canonicalCycleState⟩

/-! ## Section 6: Single-Cycle Closure Theorems on `fourStrokeStep` -/

/-- **Stroke 1 Theorem (Parabolic Symplectic Prediction):**
`fourStrokeStep` preserves the symplectic form `ω`, the radical operator `N_rad`,
the quadratic pairing `ω(N_rad ·, ·)`, and the stability Hessian `stab`. -/
theorem fourStrokeStep_stroke1_symplectic_invariance {n : ℕ} (s : CycleState n) :
    let s' := fourStrokeStep s
    s'.sympCarrier.ω s'.uVec s'.vVec = s.sympCarrier.ω s.uVec s.vVec ∧
      s'.sympCarrier.Nrad s'.uVec = s.sympCarrier.Nrad s.uVec ∧
      s'.sympCarrier.ω (s'.sympCarrier.Nrad s'.uVec) s'.vVec =
        s.sympCarrier.ω (s.sympCarrier.Nrad s.uVec) s.vVec ∧
      s'.sympCarrier.stab s'.uVec s'.vVec = s.sympCarrier.stab s.uVec s.vVec := by
  dsimp only [fourStrokeStep]
  exact ⟨ParabolicSouriauFlow.parabolicFlow_preserves_symp s.sympCarrier s.tauStep s.uVec s.vVec,
    ParabolicSouriauFlow.parabolicFlow_Nrad_invariant s.sympCarrier s.tauStep s.uVec,
    ParabolicSouriauFlow.parabolicFlow_preserves_inertia s.sympCarrier s.tauStep s.uVec s.vVec,
    ParabolicSouriauFlow.parabolicFlow_preserves_stab s.sympCarrier s.tauStep s.uVec s.vVec⟩

/-- **Stroke 2 Theorem (Dikin Corrector & Central-Path Gap Decay):**
`fourStrokeStep` keeps `barrierPosDef` inside the Dikin ball of radius `r < 1`, preserves
Loewner and Fisher–Rao Hessian stability (`dikin_hessianQuad_sandwich`), satisfies `ϑ = n`
log-homogeneity, and contracts the `centralPathSDP` duality gap by `pathGrowth⁻¹ < 1`. -/
theorem fourStrokeStep_stroke2_dikin_and_gap {n : ℕ} (s : CycleState n)
    {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.IsSymm) :
    let s' := fourStrokeStep s
    let r := s.dikinRadius
    (1 - r) • (1 : Matrix (Fin n) (Fin n) ℝ) ≤
        realInvSqrt s.barrierPosDef.mat * s'.barrierPosDef.mat * realInvSqrt s.barrierPosDef.mat ∧
      realInvSqrt s.barrierPosDef.mat * s'.barrierPosDef.mat * realInvSqrt s.barrierPosDef.mat ≤
        (1 + r) • (1 : Matrix (Fin n) (Fin n) ℝ) ∧
      (1 - r) ^ 2 * hessianQuad s.barrierPosDef.mat⁻¹ K ≤
        hessianQuad s'.barrierPosDef.mat⁻¹ K ∧
      hessianQuad s'.barrierPosDef.mat⁻¹ K ≤
        (1 - r)⁻¹ ^ 2 * hessianQuad s.barrierPosDef.mat⁻¹ K ∧
      r - r ^ 2 ≤ -Real.log (1 - r) ∧
      phi (scalePosDef s'.pathParam s'.hpathPos s'.barrierPosDef) =
        phi s'.barrierPosDef - (n : ℝ) * Real.log s'.pathParam ∧
      (centralPathSDP s.sdpAnchor).c ⬝ᵥ centralPathPrimal s'.pathParam -
          Matrix.trace ((centralPathSDP s.sdpAnchor).B * (centralPathDual s.sdpAnchor).mat) =
        s.pathGrowth⁻¹ * ((n : ℝ) / s.pathParam) ∧
      (centralPathSDP s.sdpAnchor).c ⬝ᵥ centralPathPrimal s'.pathParam -
          Matrix.trace ((centralPathSDP s.sdpAnchor).B * (centralPathDual s.sdpAnchor).mat) ≤
        2 * (n : ℝ) / s'.pathParam := by
  intro s' r
  have hstab := dikinCorrectorPosDef_stability s.dikinRadius s.hdikin0 s.hdikin1
    s.barrierPosDef (s.coneX.symm.sub s.barrierPosDef.symm) hK
  have hphi := phi_log_homogeneous s'.pathParam s'.hpathPos s'.barrierPosDef
  have hgap := centralPathSDP_gap_decay s.sdpAnchor s'.hpathPos
  have hgap_scale :
      (n : ℝ) / s'.pathParam = s.pathGrowth⁻¹ * ((n : ℝ) / s.pathParam) := by
    change (n : ℝ) / (s.pathGrowth * s.pathParam) = s.pathGrowth⁻¹ * ((n : ℝ) / s.pathParam)
    have hg : s.pathGrowth ≠ 0 := (zero_lt_one.trans s.hpathGrowth).ne'
    have ht : s.pathParam ≠ 0 := s.hpathPos.ne'
    field_simp [hg, ht]
  refine ⟨hstab.1, hstab.2.1, hstab.2.2.1, hstab.2.2.2.1, hstab.2.2.2.2,
    hphi, hgap.1.trans hgap_scale, hgap.2⟩

/-- **Stroke 3 Theorem (Symmetric-Cone Contraction & Thompson Nonexpansiveness):**
`fourStrokeStep` contracts `birkhoffHilbertMetric (symmPSDCone n)` by
`tanh (Δ_H^(1) / 4) = tanh ((Δ_H^(1) / 2) / 2) < 1`, is nonexpansive for `thompsonMetric`,
and matches Koufany's symmetric-cone spectral ratio. -/
theorem fourStrokeStep_stroke3_cone_contraction {n : ℕ} (s : CycleState n) :
    let s' := fourStrokeStep s
    birkhoffHilbertMetric (symmPSDCone n) s'.coneXSymm s'.coneYSymm ≤
        Real.tanh (s.coneDiam / 4) * birkhoffHilbertMetric (symmPSDCone n) s.coneXSymm s.coneYSymm ∧
      Real.tanh (s.coneDiam / 4) = Real.tanh (((1 / 2 : ℝ) * s.coneDiam) / 2) ∧
      Real.tanh (s.coneDiam / 4) < 1 ∧
      thompsonMetric (symmPSDCone n) s'.coneXSymm s'.coneYSymm ≤
        thompsonMetric (symmPSDCone n) s.coneXSymm s.coneYSymm ∧
      birkhoffHilbertMetric (symmPSDCone n) s'.coneXSymm s'.coneYSymm =
        (1 / 2 : ℝ) * Real.log
          (maxEigenvalue s.hn (normalizedSymmMat_isHermitian (B := s'.coneY.mat) s'.coneX.posDef.isHermitian) /
           minEigenvalue s.hn (normalizedSymmMat_isHermitian (B := s'.coneY.mat) s'.coneX.posDef.isHermitian)) := by
  intro s'
  have : Nontrivial (SymmMatrix n) := symmMatrix_nontrivial s.hn
  have hX_int : s.coneXSymm ∈ interior (symmPSDCone n : Set (SymmMatrix n)) :=
    (posDef_iff_mem_interior_symmPSDCone s.coneX.symm).mp s.coneX.posDef
  have hY_int : s.coneYSymm ∈ interior (symmPSDCone n : Set (SymmMatrix n)) :=
    (posDef_iff_mem_interior_symmPSDCone s.coneY.symm).mp s.coneY.posDef
  have hX'_int : s'.coneXSymm ∈ interior (symmPSDCone n : Set (SymmMatrix n)) :=
    (posDef_iff_mem_interior_symmPSDCone s'.coneX.symm).mp s'.coneX.posDef
  have hY'_int : s'.coneYSymm ∈ interior (symmPSDCone n : Set (SymmMatrix n)) :=
    (posDef_iff_mem_interior_symmPSDCone s'.coneY.symm).mp s'.coneY.posDef
  have hX'_ne : s'.coneXSymm ≠ 0 :=
    interior_mem_ne_zero_of_salient (symmPSDCone n) (symmPSDCone_salient n) hX'_int
  have hY'_ne : s'.coneYSymm ≠ 0 :=
    interior_mem_ne_zero_of_salient (symmPSDCone n) (symmPSDCone_salient n) hY'_int
  have hcontr := (birkhoff_contraction_unified (symmPSDCone n) (symmPSDCone n)
    (symmPSDCone_salient n) (symmPSDCone_salient n) s.coneOp s.hconeOp_int
    s.hconeDiam_nn s.hconeOp_diam hX_int hY_int).1
  have hnonexp := thompsonMetric_homog_one_nonexpansive (symmPSDCone n) (symmPSDCone n)
    (symmPSDCone_salient n) (symmPSDCone_salient n) s.coneOp
    (fun w hw => by
      by_cases hw0 : w = 0
      · subst hw0
        rw [map_zero]
        exact (symmPSDCone n).zero_mem
      · exact interior_subset (s.hconeOp_int w hw hw0))
    (fun u v _ _ huv => by
      change s.coneOp v - s.coneOp u ∈ symmPSDCone n
      have heq : s.coneOp v - s.coneOp u = s.coneOp (v - u) := (map_sub s.coneOp v u).symm
      rw [heq]
      by_cases huv0 : v - u = 0
      · rw [huv0, map_zero]
        exact (symmPSDCone n).zero_mem
      · exact interior_subset (s.hconeOp_int (v - u) huv huv0))
    (fun c _ w _ => map_smul s.coneOp c w)
    hX_int hY_int hX'_ne hY'_ne
  have hkouf := (koufany_symmetric_cone_metrics s.hn s'.coneX.posDef s'.coneY.posDef).2.1
  refine ⟨hcontr, tanh_quarter_eq_tanh_half_of_half s.coneDiam,
    scalar_tanh_quarter_lt_one s.coneDiam, hnonexp, hkouf⟩

/-- **Stroke 4 Theorem (Two-State Markov Relaxation & Carnot–Landauer Net Work):**
`fourStrokeStep` conserves `twoStatePop 0 + twoStatePop 1 = 1`, contracts deviation from
`boltzmannEq` by `exp (-dt / τ) < 1` along a `HasDerivAt` solution of the Arrhenius master
equation, extracts strictly positive net work `netWork > 0`, and accounts for the Fig. 5
3-bit entropy drop `(3 / 4) * kB * log 3 > 0`. -/
theorem fourStrokeStep_stroke4_markov_and_work {n : ℕ} (s : CycleState n) :
    let s' := fourStrokeStep s
    s'.twoStatePop 0 + s'.twoStatePop 1 = 1 ∧
      (∀ i : Fin 2, |s'.twoStatePop i - s.eqPop i| =
        s.markovContractionFactor * |s.twoStatePop i - s.eqPop i|) ∧
      s.markovContractionFactor < 1 ∧
      (∀ t : ℝ, ∀ i : Fin 2, HasDerivAt
        (fun u => relaxationTrajectory s.eqPop s.twoStatePop s.markovTau u i)
        ((markovGenerator s.nuRate s.Ubarrier s.U_A s.U_B s.carnotCycle.kB s.carnotCycle.T_cold *ᵥ
          relaxationTrajectory s.eqPop s.twoStatePop s.markovTau t) i) t) ∧
      0 < s.carnotCycle.netWork ∧
      s.cumWork < s'.cumWork ∧
      discreteGibbsEntropy s.carnotCycle.kB uniformThreeBitDist -
        discreteGibbsEntropy s.carnotCycle.kB mergedFig5Dist =
        (3 / 4 : ℝ) * s.carnotCycle.kB * Real.log 3 := by
  intro s'
  have hkB_ne : s.carnotCycle.kB ≠ 0 := s.carnotCycle.hkB.ne'
  have hT_ne : s.carnotCycle.T_cold ≠ 0 := s.carnotCycle.hT_cold.ne'
  have hdev : ∀ i : Fin 2, |s'.twoStatePop i - s.eqPop i| =
      s.markovContractionFactor * |s.twoStatePop i - s.eqPop i| := by
    intro i
    change |s.eqPop i + s.markovContractionFactor * (s.twoStatePop i - s.eqPop i) - s.eqPop i| =
      s.markovContractionFactor * |s.twoStatePop i - s.eqPop i|
    rw [add_sub_cancel_left, scalar_abs_mul_pow s.markovContractionFactor_pos.le]
  have hwork : 0 < s.carnotCycle.netWork := s.carnotCycle.carnot_netWork_pos
  have hcum : s.cumWork < s'.cumWork := by
    change s.cumWork < s.cumWork + s.carnotCycle.netWork
    linarith
  refine ⟨s'.hpop_sum, hdev, s.markovContractionFactor_lt_one,
    fun t i => relaxationTrajectory_hasDerivAt s.nuRate s.Ubarrier s.U_A s.U_B
      s.carnotCycle.kB s.carnotCycle.T_cold hkB_ne hT_ne s.twoStatePop s.hpop_sum t i,
    hwork, hcum, threeBit_fig5_entropy_drop s.carnotCycle.kB⟩

/-- **Unified Single-Cycle Closure Theorem (`fourStrokeStep_cycle_closure`):**
Composes all four coupled strokes on `fourStrokeStep s`, simultaneously certifying:
(1) symplectic `ω` & `ω(N_rad ·, ·)` invariance,
(2) Dikin `PosDef` interior preservation, Fisher–Rao Hessian stability & `2n/t` gap contraction,
(3) `thompsonMetric` nonexpansiveness & `birkhoffHilbertMetric` contraction `< 1`, and
(4) Markov probability conservation, exponential relaxation `< 1`, and `netWork > 0`. -/
theorem fourStrokeStep_cycle_closure {n : ℕ} (s : CycleState n)
    {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.IsSymm) :
    let s' := fourStrokeStep s
    (s'.sympCarrier.ω s'.uVec s'.vVec = s.sympCarrier.ω s.uVec s.vVec ∧
      s'.sympCarrier.ω (s'.sympCarrier.Nrad s'.uVec) s'.vVec =
        s.sympCarrier.ω (s.sympCarrier.Nrad s.uVec) s.vVec) ∧
    ((1 - s.dikinRadius) ^ 2 * hessianQuad s.barrierPosDef.mat⁻¹ K ≤
        hessianQuad s'.barrierPosDef.mat⁻¹ K ∧
      hessianQuad s'.barrierPosDef.mat⁻¹ K ≤
        (1 - s.dikinRadius)⁻¹ ^ 2 * hessianQuad s.barrierPosDef.mat⁻¹ K ∧
      (centralPathSDP s.sdpAnchor).c ⬝ᵥ centralPathPrimal s'.pathParam -
          Matrix.trace ((centralPathSDP s.sdpAnchor).B * (centralPathDual s.sdpAnchor).mat) ≤
        2 * (n : ℝ) / s'.pathParam) ∧
    (thompsonMetric (symmPSDCone n) s'.coneXSymm s'.coneYSymm ≤
        thompsonMetric (symmPSDCone n) s.coneXSymm s.coneYSymm ∧
      birkhoffHilbertMetric (symmPSDCone n) s'.coneXSymm s'.coneYSymm ≤
        Real.tanh (s.coneDiam / 4) * birkhoffHilbertMetric (symmPSDCone n) s.coneXSymm s.coneYSymm ∧
      Real.tanh (s.coneDiam / 4) < 1) ∧
    (s'.twoStatePop 0 + s'.twoStatePop 1 = 1 ∧
      (∀ i : Fin 2, |s'.twoStatePop i - s.eqPop i| =
        s.markovContractionFactor * |s.twoStatePop i - s.eqPop i|) ∧
      s.cumWork < s'.cumWork) := by
  obtain ⟨h1a, _, h1c, _⟩ := fourStrokeStep_stroke1_symplectic_invariance s
  obtain ⟨_, _, h2a, h2b, _, _, _, h2d⟩ := fourStrokeStep_stroke2_dikin_and_gap s hK
  obtain ⟨h3a, _, h3c, h3d, _⟩ := fourStrokeStep_stroke3_cone_contraction s
  obtain ⟨h4a, h4b, _, _, _, h4f, _⟩ := fourStrokeStep_stroke4_markov_and_work s
  exact ⟨⟨h1a, h1c⟩, ⟨h2a, h2b, h2d⟩, ⟨h3d, h3a, h3c⟩, ⟨h4a, h4b, h4f⟩⟩

/-! ## Section 7: Multi-Cycle Iterated Theorems (`fourStrokeStep^[k]`) -/

private lemma fourStrokeStep_static_fields {n : ℕ} (s : CycleState n) (k : ℕ) :
    (fourStrokeStep^[k] s).sympCarrier = s.sympCarrier ∧
    (fourStrokeStep^[k] s).tauStep = s.tauStep ∧
    (fourStrokeStep^[k] s).pathGrowth = s.pathGrowth ∧
    (fourStrokeStep^[k] s).sdpAnchor = s.sdpAnchor ∧
    (fourStrokeStep^[k] s).coneOp = s.coneOp ∧
    (fourStrokeStep^[k] s).coneDiam = s.coneDiam ∧
    (fourStrokeStep^[k] s).nuRate = s.nuRate ∧
    (fourStrokeStep^[k] s).Ubarrier = s.Ubarrier ∧
    (fourStrokeStep^[k] s).U_A = s.U_A ∧
    (fourStrokeStep^[k] s).U_B = s.U_B ∧
    (fourStrokeStep^[k] s).dtMarkov = s.dtMarkov ∧
    (fourStrokeStep^[k] s).carnotCycle = s.carnotCycle := by
  induction k with
  | zero => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih

/-- Iterated Stroke 1: after `k` cycles of `fourStrokeStep`, `(uVec, vVec)` equals
`parabolicFlow (k * tauStep)`, preserving `ω`, `ω(N_rad ·, ·)`, and `stab` identically. -/
theorem fourStrokeStep_iter_symplectic_invariance {n : ℕ} (s : CycleState n) (k : ℕ) :
    let sk := fourStrokeStep^[k] s
    sk.uVec = ParabolicSouriauFlow.parabolicFlow s.sympCarrier ((k : ℝ) * s.tauStep) s.uVec ∧
      sk.vVec = ParabolicSouriauFlow.parabolicFlow s.sympCarrier ((k : ℝ) * s.tauStep) s.vVec ∧
      sk.sympCarrier.ω sk.uVec sk.vVec = s.sympCarrier.ω s.uVec s.vVec ∧
      sk.sympCarrier.ω (sk.sympCarrier.Nrad sk.uVec) sk.vVec =
        s.sympCarrier.ω (s.sympCarrier.Nrad s.uVec) s.vVec ∧
      sk.sympCarrier.stab sk.uVec sk.vVec = s.sympCarrier.stab s.uVec s.vVec := by
  have hflow : ∀ k : ℕ,
      (fourStrokeStep^[k] s).uVec =
        ParabolicSouriauFlow.parabolicFlow s.sympCarrier ((k : ℝ) * s.tauStep) s.uVec ∧
      (fourStrokeStep^[k] s).vVec =
        ParabolicSouriauFlow.parabolicFlow s.sympCarrier ((k : ℝ) * s.tauStep) s.vVec := by
    intro m
    induction m with
    | zero =>
      simp [ParabolicSouriauFlow.parabolicFlow_zero]
    | succ m ihm =>
      obtain ⟨hstat_symp, hstat_tau, _⟩ := fourStrokeStep_static_fields s m
      rw [Function.iterate_succ_apply']
      have hu_step :
          (fourStrokeStep (fourStrokeStep^[m] s)).uVec =
            ParabolicSouriauFlow.parabolicFlow s.sympCarrier s.tauStep
              ((fourStrokeStep^[m] s).uVec) := by
        change ParabolicSouriauFlow.parabolicFlow (fourStrokeStep^[m] s).sympCarrier
          (fourStrokeStep^[m] s).tauStep (fourStrokeStep^[m] s).uVec = _
        rw [hstat_symp, hstat_tau]
      have hv_step :
          (fourStrokeStep (fourStrokeStep^[m] s)).vVec =
            ParabolicSouriauFlow.parabolicFlow s.sympCarrier s.tauStep
              ((fourStrokeStep^[m] s).vVec) := by
        change ParabolicSouriauFlow.parabolicFlow (fourStrokeStep^[m] s).sympCarrier
          (fourStrokeStep^[m] s).tauStep (fourStrokeStep^[m] s).vVec = _
        rw [hstat_symp, hstat_tau]
      rw [hu_step, hv_step, ihm.1, ihm.2]
      have hcomp := ParabolicSouriauFlow.parabolicFlow_add s.sympCarrier s.tauStep ((m : ℝ) * s.tauStep)
      have hu_c := congrArg (fun f : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) => f s.uVec) hcomp
      have hv_c := congrArg (fun f : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) => f s.vVec) hcomp
      have hcast : s.tauStep + (m : ℝ) * s.tauStep = ((m + 1 : ℕ) : ℝ) * s.tauStep := by
        push_cast
        ring
      rw [hcast] at hu_c hv_c
      exact ⟨hu_c, hv_c⟩
  obtain ⟨hu, hv⟩ := hflow k
  have hsymp := (fourStrokeStep_static_fields s k).1
  refine ⟨hu, hv, ?_, ?_, ?_⟩
  · rw [hsymp, hu, hv]
    exact ParabolicSouriauFlow.parabolicFlow_preserves_symp s.sympCarrier _ s.uVec s.vVec
  · rw [hsymp, hu, hv]
    exact ParabolicSouriauFlow.parabolicFlow_preserves_inertia s.sympCarrier _ s.uVec s.vVec
  · rw [hsymp, hu, hv]
    exact ParabolicSouriauFlow.parabolicFlow_preserves_stab s.sympCarrier _ s.uVec s.vVec

/-- Iterated Stroke 2: after `k` cycles, `pathParam = pathGrowth^k * s.pathParam`, and the
central-path SDP duality gap decays exponentially as `(n / s.pathParam) * s.pathGrowth⁻¹ ^ k`. -/
theorem fourStrokeStep_iter_central_path_gap {n : ℕ} (s : CycleState n) (k : ℕ) :
    let sk := fourStrokeStep^[k] s
    sk.pathParam = s.pathGrowth ^ k * s.pathParam ∧
      (centralPathSDP s.sdpAnchor).c ⬝ᵥ centralPathPrimal sk.pathParam -
          Matrix.trace ((centralPathSDP s.sdpAnchor).B * (centralPathDual s.sdpAnchor).mat) =
        ((n : ℝ) / s.pathParam) * s.pathGrowth⁻¹ ^ k ∧
      (centralPathSDP s.sdpAnchor).c ⬝ᵥ centralPathPrimal sk.pathParam -
          Matrix.trace ((centralPathSDP s.sdpAnchor).B * (centralPathDual s.sdpAnchor).mat) ≤
        (2 * (n : ℝ) / s.pathParam) * s.pathGrowth⁻¹ ^ k := by
  have hparam : ∀ m : ℕ, (fourStrokeStep^[m] s).pathParam = s.pathGrowth ^ m * s.pathParam := by
    intro m
    induction m with
    | zero => simp
    | succ m ihm =>
      have hpg := (fourStrokeStep_static_fields s m).2.2.1
      rw [Function.iterate_succ_apply']
      change (fourStrokeStep^[m] s).pathGrowth * (fourStrokeStep^[m] s).pathParam =
        s.pathGrowth ^ (m + 1) * s.pathParam
      rw [hpg, ihm, pow_succ', mul_assoc]
  have hp := hparam k
  have hgap := centralPathSDP_gap_decay s.sdpAnchor (fourStrokeStep^[k] s).hpathPos
  have hdec : (n : ℝ) / (fourStrokeStep^[k] s).pathParam =
      ((n : ℝ) / s.pathParam) * s.pathGrowth⁻¹ ^ k := by
    rw [hp]
    exact scalar_div_mul_pow_inv s.hpathPos s.hpathGrowth k
  have h2dec : (n : ℝ) / (fourStrokeStep^[k] s).pathParam ≤
      (2 * (n : ℝ) / s.pathParam) * s.pathGrowth⁻¹ ^ k := by
    rw [hdec]
    have hg_nn : 0 ≤ s.pathGrowth⁻¹ ^ k := pow_nonneg (inv_pos.mpr (zero_lt_one.trans s.hpathGrowth)).le k
    exact mul_le_mul_of_nonneg_right
      (scalar_div_le_two_div (Nat.cast_nonneg n) le_rfl s.hpathPos) hg_nn
  exact ⟨hp, hgap.1.trans hdec, hgap.1.symm ▸ h2dec⟩

/-- Iterated Stroke 3: after `k` cycles of `fourStrokeStep`, `birkhoffHilbertMetric` contracts by
`(Real.tanh (s.coneDiam / 4)) ^ k` (`Real.tanh (s.coneDiam / 4) < 1`) and `thompsonMetric`
remains bounded by its initial value. -/
theorem fourStrokeStep_iter_cone_contraction {n : ℕ} (s : CycleState n) (k : ℕ) :
    let sk := fourStrokeStep^[k] s
    birkhoffHilbertMetric (symmPSDCone n) sk.coneXSymm sk.coneYSymm ≤
        (Real.tanh (s.coneDiam / 4)) ^ k *
          birkhoffHilbertMetric (symmPSDCone n) s.coneXSymm s.coneYSymm ∧
      thompsonMetric (symmPSDCone n) sk.coneXSymm sk.coneYSymm ≤
        thompsonMetric (symmPSDCone n) s.coneXSymm s.coneYSymm := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hstep := fourStrokeStep_stroke3_cone_contraction (fourStrokeStep^[k] s)
    have hdiam_eq : (fourStrokeStep^[k] s).coneDiam = s.coneDiam :=
      (fourStrokeStep_static_fields s k).2.2.2.2.2.1
    have hcontr :
        birkhoffHilbertMetric (symmPSDCone n)
            (fourStrokeStep (fourStrokeStep^[k] s)).coneXSymm
            (fourStrokeStep (fourStrokeStep^[k] s)).coneYSymm ≤
          Real.tanh (s.coneDiam / 4) *
            birkhoffHilbertMetric (symmPSDCone n)
              (fourStrokeStep^[k] s).coneXSymm (fourStrokeStep^[k] s).coneYSymm := by
      simpa [hdiam_eq] using hstep.1
    have hB :
        birkhoffHilbertMetric (symmPSDCone n)
            (fourStrokeStep (fourStrokeStep^[k] s)).coneXSymm
            (fourStrokeStep (fourStrokeStep^[k] s)).coneYSymm ≤
          (Real.tanh (s.coneDiam / 4)) ^ (k + 1) *
            birkhoffHilbertMetric (symmPSDCone n) s.coneXSymm s.coneYSymm := by
      calc
        birkhoffHilbertMetric (symmPSDCone n)
            (fourStrokeStep (fourStrokeStep^[k] s)).coneXSymm
            (fourStrokeStep (fourStrokeStep^[k] s)).coneYSymm
            ≤ Real.tanh (s.coneDiam / 4) *
                birkhoffHilbertMetric (symmPSDCone n)
                  (fourStrokeStep^[k] s).coneXSymm (fourStrokeStep^[k] s).coneYSymm := hcontr
        _ ≤ Real.tanh (s.coneDiam / 4) *
              ((Real.tanh (s.coneDiam / 4)) ^ k *
                birkhoffHilbertMetric (symmPSDCone n) s.coneXSymm s.coneYSymm) :=
            mul_le_mul_of_nonneg_left ih.1 s.coneContractionFactor_nonneg
        _ = (Real.tanh (s.coneDiam / 4)) ^ (k + 1) *
              birkhoffHilbertMetric (symmPSDCone n) s.coneXSymm s.coneYSymm := by
            rw [pow_succ', mul_assoc]
    have hT :
        thompsonMetric (symmPSDCone n)
            (fourStrokeStep (fourStrokeStep^[k] s)).coneXSymm
            (fourStrokeStep (fourStrokeStep^[k] s)).coneYSymm ≤
          thompsonMetric (symmPSDCone n) s.coneXSymm s.coneYSymm :=
      hstep.2.2.2.1.trans ih.2
    exact ⟨hB, hT⟩

/-- Iterated Stroke 4 (Markov relaxation & cumulative work): after `k` cycles,
`twoStatePop` equals `relaxationTrajectory s.eqPop s.twoStatePop s.markovTau (k * s.dtMarkov)`,
its deviation from `boltzmannEq` decays as `(exp (-dtMarkov / τ)) ^ k`, and cumulative net work
grows linearly as `s.cumWork + k * s.carnotCycle.netWork`. -/
theorem fourStrokeStep_iter_markov_and_work {n : ℕ} (s : CycleState n) (k : ℕ) :
    let sk := fourStrokeStep^[k] s
    sk.twoStatePop = relaxationTrajectory s.eqPop s.twoStatePop s.markovTau ((k : ℝ) * s.dtMarkov) ∧
      sk.twoStatePop 0 + sk.twoStatePop 1 = 1 ∧
      (∀ i : Fin 2, |sk.twoStatePop i - s.eqPop i| =
        s.markovContractionFactor ^ k * |s.twoStatePop i - s.eqPop i|) ∧
      sk.cumWork = s.cumWork + (k : ℝ) * s.carnotCycle.netWork := by
  have hpop : ∀ m : ℕ,
      (fourStrokeStep^[m] s).twoStatePop =
        relaxationTrajectory s.eqPop s.twoStatePop s.markovTau ((m : ℝ) * s.dtMarkov) ∧
      (fourStrokeStep^[m] s).cumWork = s.cumWork + (m : ℝ) * s.carnotCycle.netWork := by
    intro m
    induction m with
    | zero =>
      simp [relaxationTrajectory]
    | succ m ihm =>
      have hst := fourStrokeStep_static_fields s m
      have heq_m : (fourStrokeStep^[m] s).eqPop = s.eqPop := by
        unfold CycleState.eqPop
        rw [hst.2.2.2.2.2.2.2.2.1, hst.2.2.2.2.2.2.2.2.2.1, hst.2.2.2.2.2.2.2.2.2.2.2]
      have htau_m : (fourStrokeStep^[m] s).markovTau = s.markovTau := by
        unfold CycleState.markovTau
        rw [hst.2.2.2.2.2.2.1, hst.2.2.2.2.2.2.2.1, hst.2.2.2.2.2.2.2.2.1,
          hst.2.2.2.2.2.2.2.2.2.1, hst.2.2.2.2.2.2.2.2.2.2.2]
      have hdt_m : (fourStrokeStep^[m] s).dtMarkov = s.dtMarkov :=
        hst.2.2.2.2.2.2.2.2.2.2.1
      have hcar_m : (fourStrokeStep^[m] s).carnotCycle = s.carnotCycle :=
        hst.2.2.2.2.2.2.2.2.2.2.2
      rw [Function.iterate_succ_apply']
      constructor
      · ext i
        change (fourStrokeStep^[m] s).eqPop i +
            Real.exp (-(fourStrokeStep^[m] s).dtMarkov / (fourStrokeStep^[m] s).markovTau) *
              ((fourStrokeStep^[m] s).twoStatePop i - (fourStrokeStep^[m] s).eqPop i) =
          s.eqPop i + Real.exp (-(((m + 1 : ℕ) : ℝ) * s.dtMarkov) / s.markovTau) *
            (s.twoStatePop i - s.eqPop i)
        rw [heq_m, htau_m, hdt_m, ihm.1]
        simp only [relaxationTrajectory, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        rw [← scalar_exp_nat_mul s.dtMarkov s.markovTau m,
          ← scalar_exp_nat_mul s.dtMarkov s.markovTau (m + 1)]
        exact scalar_affine_pow_compose (s.eqPop i) (s.twoStatePop i)
          (Real.exp (-s.dtMarkov / s.markovTau)) m
      · change (fourStrokeStep^[m] s).cumWork + (fourStrokeStep^[m] s).carnotCycle.netWork =
          s.cumWork + ((m + 1 : ℕ) : ℝ) * s.carnotCycle.netWork
        rw [hcar_m, ihm.2]
        push_cast
        ring
  obtain ⟨hp, hw⟩ := hpop k
  have hsum : (fourStrokeStep^[k] s).twoStatePop 0 + (fourStrokeStep^[k] s).twoStatePop 1 = 1 :=
    (fourStrokeStep^[k] s).hpop_sum
  have hdev : ∀ i : Fin 2, |(fourStrokeStep^[k] s).twoStatePop i - s.eqPop i| =
      s.markovContractionFactor ^ k * |s.twoStatePop i - s.eqPop i| := by
    intro i
    rw [hp]
    change |s.eqPop i + Real.exp (-((k : ℝ) * s.dtMarkov) / s.markovTau) *
        (s.twoStatePop i - s.eqPop i) - s.eqPop i| =
      s.markovContractionFactor ^ k * |s.twoStatePop i - s.eqPop i|
    rw [add_sub_cancel_left, ← scalar_exp_nat_mul s.dtMarkov s.markovTau k]
    have hpow_nn : 0 ≤ (Real.exp (-s.dtMarkov / s.markovTau)) ^ k :=
      pow_nonneg (Real.exp_pos _).le k
    exact scalar_abs_mul_pow hpow_nn
  exact ⟨hp, hsum, hdev, hw⟩

/-- **Iterated `k`-Cycle Stability, Contraction, and Work Theorem (`fourStrokeStep_iter_closure`):**
For every `k : ℕ`, `fourStrokeStep^[k] s` preserves the symplectic and radical inertia forms,
achieves exponential `2n/t` gap decay, contracts `birkhoffHilbertMetric` by `tanh (Δ₁ / 4) ^ k`,
relaxes `twoStatePop` exponentially toward `boltzmannEq`, and yields net work `k * W_net`
(strictly positive for `0 < k`). -/
theorem fourStrokeStep_iter_closure {n : ℕ} (s : CycleState n) (k : ℕ) :
    let sk := fourStrokeStep^[k] s
    sk.sympCarrier.ω sk.uVec sk.vVec = s.sympCarrier.ω s.uVec s.vVec ∧
      sk.sympCarrier.ω (sk.sympCarrier.Nrad sk.uVec) sk.vVec =
        s.sympCarrier.ω (s.sympCarrier.Nrad s.uVec) s.vVec ∧
      (centralPathSDP s.sdpAnchor).c ⬝ᵥ centralPathPrimal sk.pathParam -
          Matrix.trace ((centralPathSDP s.sdpAnchor).B * (centralPathDual s.sdpAnchor).mat) ≤
        (2 * (n : ℝ) / s.pathParam) * s.pathGrowth⁻¹ ^ k ∧
      birkhoffHilbertMetric (symmPSDCone n) sk.coneXSymm sk.coneYSymm ≤
        (Real.tanh (s.coneDiam / 4)) ^ k *
          birkhoffHilbertMetric (symmPSDCone n) s.coneXSymm s.coneYSymm ∧
      thompsonMetric (symmPSDCone n) sk.coneXSymm sk.coneYSymm ≤
        thompsonMetric (symmPSDCone n) s.coneXSymm s.coneYSymm ∧
      (∀ i : Fin 2, |sk.twoStatePop i - s.eqPop i| =
        s.markovContractionFactor ^ k * |s.twoStatePop i - s.eqPop i|) ∧
      sk.cumWork = s.cumWork + (k : ℝ) * s.carnotCycle.netWork ∧
      (0 < k → s.cumWork < sk.cumWork) := by
  intro sk
  obtain ⟨_, _, h1ω, h1rad, _⟩ := fourStrokeStep_iter_symplectic_invariance s k
  obtain ⟨_, _, h2gap⟩ := fourStrokeStep_iter_central_path_gap s k
  obtain ⟨h3b, h3t⟩ := fourStrokeStep_iter_cone_contraction s k
  obtain ⟨_, _, h4dev, h4work⟩ := fourStrokeStep_iter_markov_and_work s k
  refine ⟨h1ω, h1rad, h2gap, h3b, h3t, h4dev, h4work, fun hk => ?_⟩
  rw [h4work]
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hw_pos : 0 < (k : ℝ) * s.carnotCycle.netWork :=
    mul_pos hk_pos s.carnotCycle.carnot_netWork_pos
  linarith

/-- Concrete specialization on `canonicalCycleState`: after `k` cycles, `birkhoffHilbertMetric`
contracts by `(1 / 3) ^ k`, the gap decays by `(1 / 2) ^ k`, and cumulative work equals
`k * fig5CarnotCycle.netWork`. -/
theorem canonicalCycleState_iter_summary (k : ℕ) :
    let sk := fourStrokeStep^[k] canonicalCycleState
    sk.sympCarrier.ω (sk.sympCarrier.Nrad sk.uVec) sk.vVec = 1 ∧
      (centralPathSDP canonicalCycleState.sdpAnchor).c ⬝ᵥ centralPathPrimal sk.pathParam -
          Matrix.trace ((centralPathSDP canonicalCycleState.sdpAnchor).B *
            (centralPathDual canonicalCycleState.sdpAnchor).mat) =
        2 * (1 / 2 : ℝ) ^ k ∧
      birkhoffHilbertMetric (symmPSDCone 2) sk.coneXSymm sk.coneYSymm ≤
        (1 / 3 : ℝ) ^ k *
          birkhoffHilbertMetric (symmPSDCone 2)
            canonicalCycleState.coneXSymm canonicalCycleState.coneYSymm ∧
      sk.cumWork = (k : ℝ) * fig5CarnotCycle.netWork := by
  intro sk
  obtain ⟨_, _, _, h1rad, _⟩ := fourStrokeStep_iter_symplectic_invariance canonicalCycleState k
  obtain ⟨_, h2eq, _⟩ := fourStrokeStep_iter_central_path_gap canonicalCycleState k
  obtain ⟨h3b, _⟩ := fourStrokeStep_iter_cone_contraction canonicalCycleState k
  obtain ⟨_, _, _, h4w⟩ := fourStrokeStep_iter_markov_and_work canonicalCycleState k
  have hrad0 :
      canonicalCycleState.sympCarrier.ω
          (canonicalCycleState.sympCarrier.Nrad canonicalCycleState.uVec)
          canonicalCycleState.vVec = 1 := by
    have hret := rotorGeneratorSymplecticDrazin_retains_inertia 1 (by norm_num)
    have hu : canonicalCycleState.uVec = (1 : ℝ) • momentumSource := by
      ext i; fin_cases i <;> simp [canonicalCycleState, momentumSource]
    have hv : canonicalCycleState.vVec = (1 : ℝ) • momentumSource := by
      ext i; fin_cases i <;> simp [canonicalCycleState, momentumSource]
    have hsymp : canonicalCycleState.sympCarrier = rotorGeneratorSymplecticDrazin 1 := rfl
    rw [hsymp, hu, hv, hret.2.2.2.1]
    exact hret.2.2.2.2
  have htanh : Real.tanh (canonicalCycleState.coneDiam / 4) = 1 / 3 := by
    change Real.tanh ((2 * Real.log 2) / 4) = 1 / 3
    have harg : (2 * Real.log 2) / 4 = Real.log 2 / 2 := by ring
    rw [harg, tanh_half_eq_exp_ratio, Real.exp_log (by norm_num)]
    norm_num
  have hgap_norm :
      (((2 : ℕ) : ℝ) / canonicalCycleState.pathParam) * canonicalCycleState.pathGrowth⁻¹ ^ k =
        2 * (1 / 2 : ℝ) ^ k := by
    change ((2 : ℝ) / 1) * (2 : ℝ)⁻¹ ^ k = 2 * (1 / 2 : ℝ) ^ k
    norm_num
  refine ⟨h1rad.trans hrad0, h2eq.trans hgap_norm, ?_, ?_⟩
  · simpa [htanh] using h3b
  · rw [h4w]
    have h0 : canonicalCycleState.cumWork = 0 := rfl
    rw [h0, zero_add]
    rfl

end InfoGeometry.Synthesis.FourStrokePredictorCorrectorCarnot

end noncomputable section
