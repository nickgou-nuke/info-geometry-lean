/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Basic.Complex.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Chiral Birefringent (n+, n-) Lax-Madelung-Grassmannian Bridge

Formalizes:
1. `chiral_double_commutator_decoupling`: `sqrt(Dirac)` chiral splitting `Psi_+ = Phi + J`,
   `Psi_- = Phi - J` and nested double-commutator decoupling into dispersive (real) and
   chiral vorticity (imaginary) sectors over any associative ring.
2. `birefringent_dirac_bdg_dispersion` & `birefringent_index_split_dispersion`:
   2-component chiral Dirac-BdG dispersion `(E - sigma0)^2 = (v k)^2 + ((n_+ - n_-)/2)^2`.
3. `isospectral_lax_flow_invariants`: isospectral Lax flow `P_dot = [B, P]` preserves
   projector tangency `P_dot P + P P_dot = P_dot` and trace `Tr(P_dot) = 0`.
4. `metriplectic_double_bracket_dissipation`: orthogonal traceless-dilation double-bracket
   flow `P_diss = -gamma [P, [P, H]]` (`gamma >= 0`) satisfies
   `Re Tr(H * P_diss) = -gamma * Re Tr([P, H]^dagger [P, H]) <= 0`.
-/

set_option autoImplicit false

namespace InfoGeometry.Physics.ChiralBirefringentLaxMadelungBridge

open Matrix Finset BigOperators

noncomputable section

section ChiralSqrtDiracMadelung

variable {R : Type*} [Ring R]

/-- Associative commutator `[X, Y] = X * Y - Y * X`. -/
def ringComm (X Y : R) : R := X * Y - Y * X

/-- Left chiral `sqrt(Dirac)` operator `Psi_+ = Phi + J`. -/
def chiralPsiPlus (Φ J : R) : R := Φ + J

/-- Right chiral `sqrt(Dirac)` operator `Psi_- = Phi - J`. -/
def chiralPsiMinus (Φ J : R) : R := Φ - J

/-- Nested double-commutator chiral decoupling into dispersive (real) and
    chiral vorticity (imaginary) sectors. -/
theorem chiral_double_commutator_decoupling (Φ J Z : R) :
    let psiP := chiralPsiPlus Φ J
    let psiM := chiralPsiMinus Φ J
    ringComm psiP (ringComm psiM Z) + ringComm psiM (ringComm psiP Z) =
      2 • (ringComm Φ (ringComm Φ Z) - ringComm J (ringComm J Z)) ∧
    ringComm psiP (ringComm psiM Z) - ringComm psiM (ringComm psiP Z) =
      2 • ringComm (ringComm J Φ) Z := by
  dsimp only
  unfold chiralPsiPlus chiralPsiMinus ringComm
  refine ⟨?_, ?_⟩
  · rw [two_nsmul]; noncomm_ring
  · rw [two_nsmul]; noncomm_ring

end ChiralSqrtDiracMadelung

section BirefringentDiracBdG

/-- 2-component chiral Dirac-BdG matrix with chiral velocity `v`, momentum `k`,
    mean-field shift `sigma0`, and birefringent mass `m_biref = (n_+ - n_-) / 2`. -/
def chiralDiracBdGMatrix (sigma0 v k m_biref : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![sigma0 + v * k, m_biref;
     m_biref, sigma0 - v * k]

/-- Relativistic chiral Dirac-BdG dispersion relation:
    `det(E * 1 - H_BdG(k)) = (E - sigma0)^2 - ((v * k)^2 + m_biref^2)`. -/
theorem birefringent_dirac_bdg_dispersion (E sigma0 v k m_biref : ℝ) :
    (E • (1 : Matrix (Fin 2) (Fin 2) ℝ) - chiralDiracBdGMatrix sigma0 v k m_biref).det =
      (E - sigma0) ^ 2 - ((v * k) ^ 2 + m_biref ^ 2) := by
  rw [Matrix.det_fin_two]
  simp [chiralDiracBdGMatrix]
  ring

/-- Birefringent index split `m_biref = (n_+ - n_-) / 2` relativistic dispersion law. -/
theorem birefringent_index_split_dispersion (E sigma0 v k np nm : ℝ) :
    (E • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
        chiralDiracBdGMatrix sigma0 v k ((np - nm) / 2)).det = 0 ↔
      (E - sigma0) ^ 2 = (v * k) ^ 2 + ((np - nm) / 2) ^ 2 := by
  rw [birefringent_dirac_bdg_dispersion, sub_eq_zero]

end BirefringentDiracBdG

section LaxAndMetriplecticFlow

variable {n : Type*} [Fintype n]

/-- Isospectral Lax flow `P_dot = [B, P]` preserves projector tangency
    (`P_dot * P + P * P_dot = P_dot`) and has zero trace (`Tr(P_dot) = 0`). -/
theorem isospectral_lax_flow_invariants
    (P B : Matrix n n ℂ) (hP : P * P = P) :
    let P_dot := B * P - P * B
    P_dot * P + P * P_dot = P_dot ∧ Matrix.trace P_dot = 0 := by
  intro P_dot
  refine ⟨?_, ?_⟩
  · dsimp [P_dot]
    calc
      (B * P - P * B) * P + P * (B * P - P * B)
          = B * (P * P) - P * B * P + P * B * P - (P * P) * B := by
              rw [sub_mul, mul_sub]; simp only [mul_assoc]; abel
      _ = B * P - P * B := by rw [hP]; abel
  · dsimp [P_dot]
    rw [Matrix.trace_sub, Matrix.trace_mul_comm B P, sub_self]

/-- Metriplectic double-bracket dissipation inequality along `P_diss = -gamma * [P, [P, H]]`
    (`gamma >= 0`) for Hermitian `P` and `H`:
    `Re Tr(H * P_diss) = -gamma * Re Tr([P, H]^dagger * [P, H]) <= 0`. -/
theorem metriplectic_double_bracket_dissipation
    (P H : Matrix n n ℂ) (hP : Pᴴ = P) (hH : Hᴴ = H)
    (γ : ℝ) (hγ : 0 ≤ γ) :
    let C := P * H - H * P
    let P_diss := (-(γ : ℂ)) • (P * C - C * P)
    (Matrix.trace (H * P_diss)).re = -γ * (Matrix.trace (Cᴴ * C)).re ∧
    (Matrix.trace (H * P_diss)).re ≤ 0 := by
  intro C P_diss
  have hC_skew : Cᴴ = -C := by
    dsimp [C]
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hP, hH]
    abel
  have hcyc : Matrix.trace (H * (P * C - C * P)) = Matrix.trace ((H * P - P * H) * C) := by
    calc
      Matrix.trace (H * (P * C - C * P)) =
          Matrix.trace (H * (P * C)) - Matrix.trace (H * (C * P)) := by
            rw [mul_sub, Matrix.trace_sub]
      _ = Matrix.trace (H * P * C) - Matrix.trace (P * H * C) := by
            congr 1
            · rw [Matrix.mul_assoc]
            · rw [Matrix.trace_mul_comm H (C * P), Matrix.mul_assoc,
                Matrix.trace_mul_comm C (P * H)]
      _ = Matrix.trace ((H * P - P * H) * C) := by
            rw [sub_mul, Matrix.trace_sub]
  have hHP : H * P - P * H = -C := by dsimp [C]; abel
  have htr_id : Matrix.trace (H * (P * C - C * P)) = Matrix.trace (Cᴴ * C) := by
    rw [hcyc, hHP, neg_mul, Matrix.trace_neg, hC_skew, neg_mul, Matrix.trace_neg]
  have hre_eq : (Matrix.trace (H * P_diss)).re = -γ * (Matrix.trace (Cᴴ * C)).re := by
    dsimp [P_diss]
    rw [Matrix.mul_smul, Matrix.trace_smul, htr_id, smul_eq_mul, Complex.mul_re,
      Complex.neg_re, Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im,
      neg_zero, zero_mul, sub_zero]
  have hnorm_nonneg : 0 ≤ (Matrix.trace (Cᴴ * C)).re := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      neg_mul, sub_neg_eq_add]
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    ring_nf
    positivity
  exact ⟨hre_eq, by rw [hre_eq]; nlinarith [hγ, hnorm_nonneg]⟩

end LaxAndMetriplecticFlow

section IncompressibleDropletDecomposition

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Division-Free Arnold–SDiff Skew Rotation `Ω_rot(X) = |n| • (X - Xᵀ)`.** -/
def dropletSkewRotation (X : Matrix n n ℝ) : Matrix n n ℝ :=
  (Fintype.card n : ℝ) • (X - Xᵀ)

/-- **Division-Free Traceless Quadrupole Shear `Σ_shear(X) = |n| • (X + Xᵀ) - (2 * Tr X) • 1`.** -/
def dropletQuadrupoleShear (X : Matrix n n ℝ) : Matrix n n ℝ :=
  (Fintype.card n : ℝ) • (X + Xᵀ) - (2 * Matrix.trace X) • (1 : Matrix n n ℝ)

/-- **Weyl Conformal Volume Dilation `Δ_weyl(X) = (2 * Tr X) • 1`.** -/
def dropletWeylDilation (X : Matrix n n ℝ) : Matrix n n ℝ :=
  (2 * Matrix.trace X) • (1 : Matrix n n ℝ)

/-- **Theorem 5 (Division-Free Incompressible Droplet Characterization):**
Over `Matrix n n ℝ` without any division or matrix inversion:
1. **Exact Decomposition:** `Ω_rot(X) + Σ_shear(X) + Δ_weyl(X) = (2 * |n|) • X`,
2. **Arnold–SDiff Skew-Symmetry:** `(Ω_rot(X))ᵀ = -Ω_rot(X)`,
3. **Traceless Quadrupole Shear:** `Tr(Σ_shear(X)) = 0`,
4. **Incompressible Droplet Criterion:** `Δ_weyl(X) = 0 ↔ Matrix.trace X = 0` (for `Nonempty n`). -/
theorem incompressible_droplet_characterization [Nonempty n] (X : Matrix n n ℝ) :
    dropletSkewRotation X + dropletQuadrupoleShear X + dropletWeylDilation X =
      (2 * (Fintype.card n : ℝ)) • X ∧
    (dropletSkewRotation X)ᵀ = -dropletSkewRotation X ∧
    Matrix.trace (dropletQuadrupoleShear X) = 0 ∧
    (dropletWeylDilation X = 0 ↔ Matrix.trace X = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold dropletSkewRotation dropletQuadrupoleShear dropletWeylDilation
    ext i j
    simp [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.transpose_apply]
    ring
  · unfold dropletSkewRotation
    rw [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_transpose]
    ext i j
    simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply]
    ring
  · unfold dropletQuadrupoleShear
    rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_transpose,
      Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, smul_eq_mul]
    ring
  · unfold dropletWeylDilation
    constructor
    · intro h0
      have htr := congr_arg Matrix.trace h0
      rw [Matrix.trace_smul, Matrix.trace_zero, Matrix.trace_one, smul_eq_mul] at htr
      have hcard_ne : (Fintype.card n : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have h2 : (2 : ℝ) ≠ 0 := by norm_num
      exact (mul_eq_zero.mp ((mul_eq_zero.mp htr).resolve_right hcard_ne)).resolve_left h2
    · intro htr0
      rw [htr0, mul_zero, zero_smul]

end IncompressibleDropletDecomposition

end

end InfoGeometry.Physics.ChiralBirefringentLaxMadelungBridge
