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

section StrutinskyPeirceShellDroplet

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Macroscopic Bulk / Droplet Energy `E_macro_droplet = Tr(P H P)`** on the Peirce bulk projector `P`. -/
def peirceBulkDropletEnergy (P H : Matrix n n ℝ) : ℝ :=
  Matrix.trace (P * H * P)

/-- **Microscopic Shell + Off-Diagonal Pairing Correction `E_shell_pairing = Tr(Q H Q) + Tr(P H Q + Q H P)`.** -/
def peirceShellPairingEnergy (P Q H : Matrix n n ℝ) : ℝ :=
  Matrix.trace (Q * H * Q) + Matrix.trace (P * H * Q + Q * H * P)

/-- **Theorem 6 (Strutinsky Peirce Bulk–Cavity Shell-Plus-Droplet Decomposition):**
For any complementary Peirce idempotents `P, Q` (`P + Q = 1`, `P * P = P`, `Q * Q = Q`):
1. **Exact Additive Decomposition:** `E_macro_droplet + E_shell_pairing = Tr(H)`,
2. **Trace-Cyclic Compression:** `E_macro_droplet = Tr(P H)` and `Tr(Q H Q) = Tr(Q H)`,
3. **Zero-Pairing Limit:** if `P * H * Q = 0` and `Q * H * P = 0`, then
   `peirceShellPairingEnergy P Q H = Matrix.trace (Q * H * Q)`. -/
theorem strutinsky_peirce_shell_droplet_decomposition
    (P Q H : Matrix n n ℝ) (hPQ : P + Q = 1) (hP2 : P * P = P) (hQ2 : Q * Q = Q) :
    peirceBulkDropletEnergy P H + peirceShellPairingEnergy P Q H = Matrix.trace H ∧
    peirceBulkDropletEnergy P H = Matrix.trace (P * H) ∧
    Matrix.trace (Q * H * Q) = Matrix.trace (Q * H) ∧
    (P * H * Q = 0 → Q * H * P = 0 →
      peirceShellPairingEnergy P Q H = Matrix.trace (Q * H * Q)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold peirceBulkDropletEnergy peirceShellPairingEnergy
    have hsplit : P * H * P + (Q * H * Q + (P * H * Q + Q * H * P)) = (P + Q) * H * (P + Q) := by
      simp only [add_mul, mul_add]
      abel
    rw [← Matrix.trace_add, ← Matrix.trace_add, hsplit, hPQ, Matrix.one_mul, Matrix.mul_one]
  · unfold peirceBulkDropletEnergy
    rw [Matrix.trace_mul_comm (P * H) P, ← Matrix.mul_assoc, hP2]
  · rw [Matrix.trace_mul_comm (Q * H) Q, ← Matrix.mul_assoc, hQ2]
  · intro hPHQ hQHP
    unfold peirceShellPairingEnergy
    rw [hPHQ, hQHP, add_zero, Matrix.trace_zero, add_zero]

end StrutinskyPeirceShellDroplet

section McWeenyPurification

/-- **Division-Free McWeeny Cubic Purification `M(P) = 3P² - 2P³`.** -/
def mcweenyPurify {R : Type*} [Ring R] (P : R) : R :=
  3 * P ^ 2 - 2 * P ^ 3

/-- **Theorem 7 (Quadratic McWeeny Contraction Identity):**
Over any associative ring `R` (including `Matrix n n ℝ` and `Matrix n n ℂ`), the idempotency
defect contracts quadratically under McWeeny purification:
`(3P² - 2P³)² - (3P² - 2P³) = (P² - P)² * (4P² - 4P - 3)`. -/
theorem mcweeny_quadratic_contraction {R : Type*} [Ring R] (P : R) :
    (mcweenyPurify P) ^ 2 - mcweenyPurify P =
      (P ^ 2 - P) ^ 2 * (4 * P ^ 2 - 4 * P - 3) := by
  unfold mcweenyPurify
  noncomm_ring

/-- **Division-Free Newton–Schulz Inversion Step `NS(M, X) = X * (2 - M * X)`.** -/
def newtonSchulzInvStep {R : Type*} [Ring R] (M X : R) : R :=
  X * (2 - M * X)

/-- **Theorem 8 (Quadratic Newton–Schulz Inversion Contraction):**
Over any associative ring `R`, the residual `1 - M * X` contracts quadratically under
one Newton–Schulz step: `1 - M * NS(M, X) = (1 - M * X)^2`. -/
theorem newton_schulz_quadratic_contraction {R : Type*} [Ring R] (M X : R) :
    1 - M * newtonSchulzInvStep M X = (1 - M * X) ^ 2 := by
  unfold newtonSchulzInvStep
  noncomm_ring

/-- **Theorem 9 (Cayley Spectral Horizon Compactification):**
For every real spectral parameter `λ : ℝ` (modeling an arbitrary skew-Hermitian
eigenvalue `i * λ` of `α • Ω`), `1 - i * λ ≠ 0` and the Cayley multiplier
`(1 + i * λ) / (1 - i * λ)` lies strictly on the unit circle `‖·‖ = 1`. -/
theorem cayley_imaginary_axis_unit_circle (lam : ℝ) :
    (1 - Complex.I * (lam : ℂ)) ≠ 0 ∧
    ‖(1 + Complex.I * (lam : ℂ)) / (1 - Complex.I * (lam : ℂ))‖ = 1 := by
  have hden : (1 - Complex.I * (lam : ℂ)) ≠ 0 := by
    intro h0
    have hre := congr_arg Complex.re h0
    simp [Complex.sub_re, Complex.mul_re] at hre
  refine ⟨hden, ?_⟩
  rw [norm_div]
  have hnorm_eq : ‖1 + Complex.I * (lam : ℂ)‖ = ‖1 - Complex.I * (lam : ℂ)‖ := by
    have hsq : Complex.normSq (1 + Complex.I * (lam : ℂ)) =
        Complex.normSq (1 - Complex.I * (lam : ℂ)) := by
      simp [Complex.normSq_apply]
    simp [Complex.norm_eq_sqrt_sq_add_sq]
  rw [hnorm_eq, div_self (norm_ne_zero_iff.mpr hden)]

end McWeenyPurification

section KKTGrassmannianAndMcWeenyOSp

/-- **Theorem 10 (Wigner Little-Group Annihilation `ad_P(g_0) = 0`):**
For any idempotent `P * P = P` and `Q = 1 - P` in an associative ring `R`, the
adjoint action `ringComm P` annihilates the Peirce diagonal stabilizer `g_0`. -/
theorem peirce_ad_little_group_vanishes {R : Type*} [Ring R]
    (P X : R) (hP : P * P = P) :
    ringComm P (P * X * P + (1 - P) * X * (1 - P)) = 0 := by
  have hP2 : ∀ A : R, P * (P * A) = P * A := fun A => by rw [← mul_assoc, hP]
  unfold ringComm
  simp only [add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, mul_assoc, hP, hP2]
  abel

/-- **Theorem 11 (Para-Kähler Tangent Projection `ad_P^2|_m = id_m`):**
On the off-diagonal Peirce tangent space `m = P X Q + Q X P`, `ad_P^2` acts as the
exact identity. -/
theorem peirce_ad_sq_para_kahler_tangent {R : Type*} [Ring R]
    (P X : R) (hP : P * P = P) :
    ringComm P (ringComm P (P * X * (1 - P) + (1 - P) * X * P)) =
      P * X * (1 - P) + (1 - P) * X * P := by
  have hP2 : ∀ A : R, P * (P * A) = P * A := fun A => by rw [← mul_assoc, hP]
  unfold ringComm
  simp only [add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, mul_assoc, hP, hP2]
  abel

/-- **Theorem 12 (KKT Minimal Polynomial `ad_P^3 = ad_P`):**
For any idempotent `P * P = P` and any operator `X` in an associative ring `R`,
`ad_P^3(X) = ad_P(X)`. -/
theorem peirce_ad_cubed_eq_ad {R : Type*} [Ring R]
    (P X : R) (hP : P * P = P) :
    ringComm P (ringComm P (ringComm P X)) = ringComm P X := by
  have hP2 : ∀ A : R, P * (P * A) = P * A := fun A => by rw [← mul_assoc, hP]
  unfold ringComm
  simp only [sub_mul, mul_sub, mul_assoc, hP, hP2]
  abel

/-- **Theorem 13 (McWeeny Equivariance with Little-Group / OSp Symmetries):**
If `U` commutes with `P`, then `U` commutes with `mcweenyPurify P = 3P² - 2P³`. -/
theorem mcweeny_commutes_with_symmetry {R : Type*} [Ring R]
    (U P : R) (hUP : U * P = P * U) :
    U * mcweenyPurify P = mcweenyPurify P * U := by
  have hUP2 : U * P ^ 2 = P ^ 2 * U := by
    rw [pow_two, ← mul_assoc, hUP, mul_assoc, hUP, ← mul_assoc]
  have hUP3 : U * P ^ 3 = P ^ 3 * U := by
    rw [pow_succ, ← mul_assoc, hUP2, mul_assoc, hUP, ← mul_assoc]
  unfold mcweenyPurify
  have hc3 : U * (3 : R) = (3 : R) * U := (Nat.cast_commute 3 U).symm.eq
  have hc2 : U * (2 : R) = (2 : R) * U := (Nat.cast_commute 2 U).symm.eq
  calc
    U * (3 * P ^ 2 - 2 * P ^ 3)
        = (U * 3) * P ^ 2 - (U * 2) * P ^ 3 := by rw [mul_sub, mul_assoc, mul_assoc]
    _ = 3 * (U * P ^ 2) - 2 * (U * P ^ 3) := by rw [hc3, hc2, mul_assoc, mul_assoc]
    _ = (3 * P ^ 2 - 2 * P ^ 3) * U := by rw [hUP2, hUP3, sub_mul, mul_assoc, mul_assoc]

/-- **Theorem 14 (McWeeny Preservation of Orthosymplectic `J`-Symmetry):**
Over `Matrix n n ℝ`, if `J * P = Pᵀ * J`, then `J * mcweenyPurify P = (mcweenyPurify P)ᵀ * J`. -/
theorem mcweeny_osp_j_symmetry_preserved {n : Type*} [Fintype n] [DecidableEq n]
    (J P : Matrix n n ℝ) (hJP : J * P = Pᵀ * J) :
    J * mcweenyPurify P = (mcweenyPurify P)ᵀ * J := by
  have hJP2 : J * P ^ 2 = (P ^ 2)ᵀ * J := by
    rw [pow_two, ← Matrix.mul_assoc, hJP, Matrix.mul_assoc, hJP, ← Matrix.mul_assoc,
      ← Matrix.transpose_mul]
  have hJP3 : J * P ^ 3 = (P ^ 3)ᵀ * J := by
    rw [pow_succ', ← Matrix.mul_assoc, hJP, Matrix.mul_assoc, hJP2, ← Matrix.mul_assoc,
      ← Matrix.transpose_mul]
    simp only [pow_succ', pow_zero, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  unfold mcweenyPurify
  rw [show (3 : Matrix n n ℝ) * P ^ 2 = (3 : ℕ) • P ^ 2 from (nsmul_eq_mul 3 (P ^ 2)).symm,
    show (2 : Matrix n n ℝ) * P ^ 3 = (2 : ℕ) • P ^ 3 from (nsmul_eq_mul 2 (P ^ 3)).symm,
    Matrix.mul_sub, Matrix.transpose_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.transpose_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.transpose_smul, Matrix.smul_mul, hJP2, hJP3]

end KKTGrassmannianAndMcWeenyOSp

section McWeenyKleinFactorization

/-- **Theorem 15 (Linear Operator Factorizations of `mcweenyPurify`):**
1. `M(P) = P^2 * (3 - 2 * P)` (double root at `0`, basin edge at `3/2`),
2. `1 - M(P) = (1 - P)^2 * (1 + 2 * P)` (double root at `1`, basin edge at `-1/2`),
3. `M(P) - P = P * (1 - P) * (2 * P - 1)` (fixed points at `0`, `1`, and Fermi horizon `1/2`). -/
theorem mcweeny_linear_factorizations {R : Type*} [Ring R] (P : R) :
    mcweenyPurify P = P ^ 2 * (3 - 2 * P) ∧
    1 - mcweenyPurify P = (1 - P) ^ 2 * (1 + 2 * P) ∧
    mcweenyPurify P - P = P * (1 - P) * (2 * P - 1) := by
  unfold mcweenyPurify
  refine ⟨?_, ?_, ?_⟩ <;> noncomm_ring

/-- **Theorem 16 (Particle–Hole `ℤ₂` Involution Equivariance `M(1 - P) = 1 - M(P)`):**
Certifies that McWeeny purification commutes with particle–hole duality `P ↦ 1 - P`
across any associative ring `R`. -/
theorem mcweeny_particle_hole_equivariant {R : Type*} [Ring R] (P : R) :
    mcweenyPurify (1 - P) = 1 - mcweenyPurify P := by
  unfold mcweenyPurify
  noncomm_ring

/-- **Theorem 17 (Ising / Spin Variable `S = 2P - 1` Odd Cubic Form):**
Under `S = 2P - 1`, `2 * (2 * M(P) - 1) = 3 * S - S ^ 3` and
`(3 * S - S ^ 3) ^ 2 - 4 = (S ^ 2 - 1) ^ 2 * (S ^ 2 - 4)`. -/
theorem mcweeny_ising_odd_cubic {R : Type*} [Ring R] (P : R) :
    let S := 2 * P - 1
    2 * (2 * mcweenyPurify P - 1) = 3 * S - S ^ 3 ∧
    (3 * S - S ^ 3) ^ 2 - 4 = (S ^ 2 - 1) ^ 2 * (S ^ 2 - 4) := by
  intro S
  dsimp [S, mcweenyPurify]
  refine ⟨?_, ?_⟩ <;> (noncomm_ring; try (simp; abel))

end McWeenyKleinFactorization

section McWeenyRiemannCriticalLine

/-- **Theorem 18 (Complex Functional-Equation Reflection Symmetry `M(1 - s) = 1 - M(s)`):**
Over `ℂ`, `mcweenyPurify` commutes with `s ↦ 1 - s` across `Re(s) = 1/2`. -/
theorem mcweeny_complex_reflection_symmetry (s : ℂ) :
    mcweenyPurify (1 - s) = 1 - mcweenyPurify s :=
  mcweeny_particle_hole_equivariant s

/-- **Theorem 19 (Riemann Critical-Line Invariance Identity):**
For any `t : ℝ` on `s = 1/2 + i * t`:
`mcweenyPurify (1/2 + i * t) = 1/2 + i * ((3/2) * t + 2 * t^3)`. -/
theorem mcweeny_riemann_critical_line_invariance (t : ℝ) :
    mcweenyPurify ((1 / 2 : ℂ) + Complex.I * (t : ℂ)) =
      (1 / 2 : ℂ) + Complex.I * (((3 / 2 : ℝ) * t + 2 * t ^ 3 : ℝ) : ℂ) := by
  unfold mcweenyPurify
  push_cast
  have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hi3 : Complex.I ^ 3 = -Complex.I := by
    calc
      Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
      _ = (-1) * Complex.I := by rw [hi2]
      _ = -Complex.I := by ring
  calc
    3 * ((1 / 2 : ℂ) + Complex.I * (t : ℂ)) ^ 2 -
        2 * ((1 / 2 : ℂ) + Complex.I * (t : ℂ)) ^ 3
        = 3 * (1 / 4 + Complex.I * (t : ℂ) + Complex.I ^ 2 * (t : ℂ) ^ 2) -
          2 * (1 / 8 + (3 / 4 : ℂ) * Complex.I * (t : ℂ) +
               (3 / 2 : ℂ) * Complex.I ^ 2 * (t : ℂ) ^ 2 +
               Complex.I ^ 3 * (t : ℂ) ^ 3) := by ring
    _ = 3 * (1 / 4 + Complex.I * (t : ℂ) + (-1) * (t : ℂ) ^ 2) -
        2 * (1 / 8 + (3 / 4 : ℂ) * Complex.I * (t : ℂ) +
             (3 / 2 : ℂ) * (-1) * (t : ℂ) ^ 2 +
             (-Complex.I) * (t : ℂ) ^ 3) := by rw [hi2, hi3]
    _ = (1 / 2 : ℂ) + Complex.I * ((3 / 2 : ℂ) * (t : ℂ) + 2 * (t : ℂ) ^ 3) := by ring

/-- **Theorem 20 (Critical-Line Real-Part Preservation & Imaginary Expansion):** -/
theorem mcweeny_riemann_critical_line_re_im (t : ℝ) :
    (mcweenyPurify ((1 / 2 : ℂ) + Complex.I * (t : ℂ))).re = 1 / 2 ∧
    (mcweenyPurify ((1 / 2 : ℂ) + Complex.I * (t : ℂ))).im = (3 / 2 : ℝ) * t + 2 * t ^ 3 := by
  rw [mcweeny_riemann_critical_line_invariance]
  simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, ← Complex.ofReal_pow]

/-- **Theorem 21 (Off-Line Basin Polarization Identity):**
For any `s = σ + i * t`, `(mcweenyPurify s).re - 1/2 = (σ - 1/2) * (3/2 + 6*t^2 - 2*(σ - 1/2)^2)`. -/
theorem mcweeny_offline_basin_polarization (σ t : ℝ) :
    (mcweenyPurify ((σ : ℂ) + Complex.I * (t : ℂ))).re - 1 / 2 =
      (σ - 1 / 2) * (3 / 2 + 6 * t ^ 2 - 2 * (σ - 1 / 2) ^ 2) := by
  unfold mcweenyPurify
  simp only [Complex.sub_re, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, pow_two, pow_three,
    Complex.mul_im, Complex.add_im]
  norm_num
  ring

/-- **Theorem 22 (Critical-Strip Off-Line Repulsion & Polarization):**
For `0 < σ < 1`, `mcweenyPurify` strictly pulls `σ < 1/2` toward `0` and pushes `1/2 < σ` toward `1`. -/
theorem mcweeny_critical_strip_polarization (σ t : ℝ) (h0 : 0 < σ) (h1 : σ < 1) :
    (1 : ℝ) < 3 / 2 + 6 * t ^ 2 - 2 * (σ - 1 / 2) ^ 2 ∧
    (σ < 1 / 2 → (mcweenyPurify ((σ : ℂ) + Complex.I * (t : ℂ))).re < σ) ∧
    (1 / 2 < σ → σ < (mcweenyPurify ((σ : ℂ) + Complex.I * (t : ℂ))).re) := by
  have hsq : (σ - 1 / 2) ^ 2 < 1 / 4 := by
    have hmul : 0 < σ * (1 - σ) := mul_pos h0 (sub_pos.mpr h1)
    nlinarith
  have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
  have hfac : (1 : ℝ) < 3 / 2 + 6 * t ^ 2 - 2 * (σ - 1 / 2) ^ 2 := by linarith
  have hpol := mcweeny_offline_basin_polarization σ t
  refine ⟨hfac, ?_, ?_⟩
  · intro hlt
    have hneg : σ - 1 / 2 < 0 := by linarith
    nlinarith
  · intro hgt
    have hpos : 0 < σ - 1 / 2 := by linarith
    nlinarith

/-- **Theorem 23 (Critical-Strip Sign-Separation & Conjugate-Pair Repulsion):**
For `0 < σ < 1`:
1. `σ < 1/2 → (mcweenyPurify s).re < σ ∧ (mcweenyPurify s).re < 1/2`,
2. `σ = 1/2 → (mcweenyPurify s).re = 1/2`,
3. `1/2 < σ → 1/2 < (mcweenyPurify s).re ∧ σ < (mcweenyPurify s).re`,
4. Conjugate-pair separation:
   `|σ - (1 - σ)| ≤ |(mcweenyPurify s).re - (mcweenyPurify s').re|`. -/
theorem mcweeny_critical_strip_sign_separation (σ t : ℝ) (h0 : 0 < σ) (h1 : σ < 1) :
    ((σ < 1 / 2 →
        (mcweenyPurify ((σ : ℂ) + Complex.I * (t : ℂ))).re < σ ∧
        (mcweenyPurify ((σ : ℂ) + Complex.I * (t : ℂ))).re < 1 / 2) ∧
     (σ = 1 / 2 →
        (mcweenyPurify ((σ : ℂ) + Complex.I * (t : ℂ))).re = 1 / 2) ∧
     (1 / 2 < σ →
        1 / 2 < (mcweenyPurify ((σ : ℂ) + Complex.I * (t : ℂ))).re ∧
        σ < (mcweenyPurify ((σ : ℂ) + Complex.I * (t : ℂ))).re)) ∧
    |σ - (1 - σ)| ≤
      |(mcweenyPurify ((σ : ℂ) + Complex.I * (t : ℂ))).re -
       (mcweenyPurify (((1 - σ : ℝ) : ℂ) + Complex.I * (t : ℂ))).re| := by
  have ⟨hfac, hleft, hright⟩ := mcweeny_critical_strip_polarization σ t h0 h1
  have hpol1 := mcweeny_offline_basin_polarization σ t
  have hpol2 := mcweeny_offline_basin_polarization (1 - σ) t
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro hlt
    have hl := hleft hlt
    exact ⟨hl, lt_trans hl hlt⟩
  · rintro rfl
    simpa using (mcweeny_riemann_critical_line_re_im t).1
  · intro hgt
    have hr := hright hgt
    exact ⟨lt_trans hgt hr, hr⟩
  · have hdiff_eq :
        (mcweenyPurify ((σ : ℂ) + Complex.I * (t : ℂ))).re -
        (mcweenyPurify (((1 - σ : ℝ) : ℂ) + Complex.I * (t : ℂ))).re =
          (σ - (1 - σ)) * (3 / 2 + 6 * t ^ 2 - 2 * (σ - 1 / 2) ^ 2) := by
      have hsq_symm : ((1 - σ) - 1 / 2) ^ 2 = (σ - 1 / 2) ^ 2 := by ring
      rw [hsq_symm] at hpol2
      linarith
    rw [hdiff_eq, abs_mul,
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ 3 / 2 + 6 * t ^ 2 - 2 * (σ - 1 / 2) ^ 2)]
    have habs_nonneg : 0 ≤ |σ - (1 - σ)| := abs_nonneg _
    nlinarith

end McWeenyRiemannCriticalLine

end

end InfoGeometry.Physics.ChiralBirefringentLaxMadelungBridge
