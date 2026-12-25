/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Physics.NuclearFMDGaussianCoordinates
import InfoGeometry.OperatorAlgebra.HalmosTwoProjectionBruhatHorizon
import InfoGeometry.OperatorAlgebra.PlaneWaveSpinorBoostIsospinPolarization
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring

/-!
# FMD Coherent-State Phase Space, Equilibrated Overlap, & Plane-Wave Spinor-Isospin Bridge

Connects the native FMD Gaussian wavepacket / `L²` overlap lane
(`NuclearFMDGaussianCoordinates`, `FMDGaussianL2Overlap`), two-sided Ruiz/Sinkhorn
overlap equilibration (`fmd_equilibrated_lu.c`), Halmos's two-projection Bruhat horizon
(`HalmosTwoProjectionBruhatHorizon`), and the relativistic nucleon plane-wave
spinor `⊗` isospin doublet (`PlaneWaveSpinorBoostIsospinPolarization`) (zero `sorry`,
`admit`, or custom axioms):

1. **FMD `ℤ₂` Parity & Antiunitary Time-Reversal on `b[3]` (`invertGaussian`, `timerevertGaussian`)**:
   - `complexCentre a (-r) (-p) = -complexCentre a r p` (involution under parity).
   - For real width `(a₀ : ℂ)`, `complexCentre (a₀ : ℂ) r (-p) = star (complexCentre (a₀ : ℂ) r p)`.
2. **Ruiz / Sinkhorn Two-Sided Overlap Equilibration Non-Singularity**:
   - `(D_L * G * D_R).det ≠ 0 ↔ G.det ≠ 0` whenever `D_L.det ≠ 0, D_R.det ≠ 0`.
   - Combined directly with `fmdGaussianPacketGram_det_ne_zero_iff_linearIndependent`,
     proving that two-sided overlap equilibration preserves exact Slater-determinant
     linear independence and detects the Halmos horizon `P₀ ≠ 0 ⇒ det (upsilon P Q) = 0`.
3. **Unified `FMDNucleonWavepacket` (`b[3]` + `a` + Weyl Spinor `u` `⊗` Isospin `τ`)**:
   - Boost `⊗` isospin covariance `(B ⊗ₖ U_T) * spinIsoDensity * (B ⊗ₖ U_T)ᴴ`,
     rank-1 nullity `det = 0`, and independent `U(1)` spin/isospin phase invariance.
-/

namespace InfoGeometry.Canonical.FMDPlaneWaveSpinorPinBridge

open scoped Matrix Kronecker
open InfoGeometry.Physics.NuclearFMDGaussianCoordinates
open InfoGeometry.OperatorAlgebra.HalmosTwoProjectionBruhatHorizon
open InfoGeometry.OperatorAlgebra.PlaneWaveSpinorBoostIsospinPolarization

/-! ## Part 1: FMD Phase-Space Parity & Time-Reversal Involutions -/

section FMDDiscreteInvolutions

/-- Spatial parity `(r, p) ↦ (-r, -p)` negates the FMD complex centroid `b = r + i a p`. -/
theorem complexCentre_parity (a : ℂ) (r p : Fin 3 → ℝ) (i : Fin 3) :
    complexCentre a (-r) (-p) i = -complexCentre a r p i := by
  simp only [complexCentre, Pi.neg_apply, Complex.ofReal_neg]
  ring

theorem complexCentre_parity_involutive (a : ℂ) (r p : Fin 3 → ℝ) :
    complexCentre a (-(-r)) (-(-p)) = complexCentre a r p := by
  funext i
  simp only [complexCentre, Pi.neg_apply, neg_neg]

/-- For real Gaussian width `a₀ : ℝ`, time-reversal `(r, p) ↦ (r, -p)` acts by
complex conjugation on the FMD centroid `b = r + i a₀ p`. -/
theorem complexCentre_timeReversal_realWidth (a₀ : ℝ) (r p : Fin 3 → ℝ) (i : Fin 3) :
    complexCentre (a₀ : ℂ) r (-p) i = star (complexCentre (a₀ : ℂ) r p i) := by
  simp only [complexCentre, Pi.neg_apply, Complex.ofReal_neg, star_add, star_mul',
    Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
  ring

end FMDDiscreteInvolutions

/-! ## Part 2: Ruiz / Sinkhorn Equilibration & Halmos Bruhat-Horizon Non-Singularity -/

section EquilibrationAndBruhatHorizon

/-- Two-sided Ruiz / Sinkhorn scaling (`D_L * G * D_R` with `det D_L, det D_R ≠ 0`)
preserves overlap nonsingularity identically. -/
theorem ruiz_sinkhorn_det_ne_zero_iff {n : ℕ}
    (D_L G D_R : Matrix (Fin n) (Fin n) ℂ)
    (hL : D_L.det ≠ 0) (hR : D_R.det ≠ 0) :
    (D_L * G * D_R).det ≠ 0 ↔ G.det ≠ 0 := by
  rw [Matrix.det_mul, Matrix.det_mul]
  constructor
  · intro h hG
    apply h
    rw [hG, mul_zero, zero_mul]
  · intro hG
    exact mul_ne_zero (mul_ne_zero hL hG) hR

/-- **Equilibrated FMD Slater-Determinant Nonsingularity Criterion**:
A Ruiz/Sinkhorn-equilibrated overlap matrix `D_L * Matrix.gram ℂ ψ * D_R` of complex wavepackets
`ψ : Fin n → E` is nonsingular if and only if the underlying wavepackets are linearly independent. -/
theorem gram_equilibrated_nonsingular_iff_linearIndependent
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {n : ℕ} (ψ : Fin n → E)
    (D_L D_R : Matrix (Fin n) (Fin n) ℂ)
    (hL : D_L.det ≠ 0) (hR : D_R.det ≠ 0) :
    (D_L * Matrix.gram ℂ ψ * D_R).det ≠ 0 ↔
      LinearIndependent ℂ ψ := by
  rw [ruiz_sinkhorn_det_ne_zero_iff D_L (Matrix.gram ℂ ψ) D_R hL hR]
  exact Matrix.det_gram_ne_zero_iff_linearIndependent

/-- Crossing a Halmos horizon (`P₀ ≠ 0`) forces the Kato overlap matrix `Υ = (P + Q - I)²`
to have vanishing determinant (`det Υ = 0`). -/
theorem kato_upsilon_det_zero_of_horizon {n : ℕ}
    {P Q : Matrix (Fin n) (Fin n) ℂ}
    (H : HalmosDecomposition P Q)
    (hne : H.P₀ ≠ 0) :
    (InfoGeometry.OperatorAlgebra.TwoIdempotentModularCutting.upsilon P Q).det = 0 := by
  have hnot : ¬ IsUnit (InfoGeometry.OperatorAlgebra.TwoIdempotentModularCutting.upsilon P Q) :=
    H.horizon_nonzero_not_isUnit_upsilon hne
  by_contra hdet
  exact hnot ((Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hdet))

end EquilibrationAndBruhatHorizon

/-! ## Part 3: Unified FMD Nucleon Wavepacket (`b[3]`, `a`, Spinor `u`, Isospin `τ`) -/

section UnifiedFMDNucleonWavepacket

/-- A single-nucleon FMD coherent wavepacket carrying complex width `a` (`Re a > 0`),
spatial centroid `r`, momentum `p`, Weyl 2-spinor `u`, and isospin doublet `τ`. -/
structure FMDNucleonWavepacket where
  a : ℂ
  ha : 0 < a.re
  r : Fin 3 → ℝ
  p : Fin 3 → ℝ
  u : Fin 2 → ℂ
  τ : Fin 2 → ℂ

/-- Spinor `⊗` isospin density matrix `K(u) ⊗ₖ K(τ)` of an FMD nucleon wavepacket. -/
def FMDNucleonWavepacket.spinIsoDensity (ψ : FMDNucleonWavepacket) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  spinorWavevector ψ.u ⊗ₖ spinorWavevector ψ.τ

/-- Simultaneous Lorentz spin boost `B` and `SU(2)_T` isospin rotation `U_T` act
factorizedly on both the spinor and isospin components of `ψ.spinIsoDensity`. -/
theorem FMDNucleonWavepacket.spinIsoDensity_boost_isospin_covariant
    (ψ : FMDNucleonWavepacket) (B U_T : Matrix (Fin 2) (Fin 2) ℂ) :
    (B ⊗ₖ U_T) * ψ.spinIsoDensity * (B ⊗ₖ U_T)ᴴ =
      spinorWavevector (B *ᵥ ψ.u) ⊗ₖ spinorWavevector (U_T *ᵥ ψ.τ) := by
  dsimp only [FMDNucleonWavepacket.spinIsoDensity]
  rw [nucleon_planeWave_factorized, spinorWavevector_boost_covariant,
    spinorWavevector_boost_covariant]

/-- Rank-1 pure spinor `⊗` isospin wavepacket sits on the null/degenerate determinant boundary. -/
theorem FMDNucleonWavepacket.spinIsoDensity_det_zero (ψ : FMDNucleonWavepacket) :
    (ψ.spinIsoDensity).det = 0 := by
  dsimp only [FMDNucleonWavepacket.spinIsoDensity]
  rw [nucleon_planeWave_det, spinorWavevector_det_zero, spinorWavevector_det_zero]
  simp

/-- Independent `U(1)` gauge phases on spinor and isospin leave `ψ.spinIsoDensity` invariant. -/
theorem FMDNucleonWavepacket.spinIsoDensity_phase_invariant
    (ψ : FMDNucleonWavepacket) (α β : ℂ) (hα : α * star α = 1) (hβ : β * star β = 1) :
    spinorWavevector (fun i => α * ψ.u i) ⊗ₖ spinorWavevector (fun i => β * ψ.τ i) =
      ψ.spinIsoDensity := by
  dsimp only [FMDNucleonWavepacket.spinIsoDensity]
  rw [spinorWavevector_phase_invariant α hα, spinorWavevector_phase_invariant β hβ]

end UnifiedFMDNucleonWavepacket

/-! ## Part 4: Bogoliubov–FMD Nambu Gram Lift & Siegel Upper-Half-Plane Positivity -/

section BogoliubovFMDLift

/-- **Siegel / Jacobi Width Positivity**: for any two FMD Gaussians with `0 < Re(a₁), Re(a₂)`,
the overlap denominator `star a₁ + a₂` has strictly positive real part and is nonzero. -/
theorem siegel_width_sum_re_pos (a₁ a₂ : ℂ) (h₁ : 0 < a₁.re) (h₂ : 0 < a₂.re) :
    0 < (star a₁ + a₂).re := by
  simp only [Complex.add_re, Complex.star_def, Complex.conj_re]
  exact add_pos h₁ h₂

theorem siegel_width_sum_ne_zero (a₁ a₂ : ℂ) (h₁ : 0 < a₁.re) (h₂ : 0 < a₂.re) :
    star a₁ + a₂ ≠ 0 := by
  intro h
  have hr : (star a₁ + a₂).re = 0 := by rw [h]; simp
  exact (ne_of_gt (siegel_width_sum_re_pos a₁ a₂ h₁ h₂)) hr

/-- Doubled `2n × 2n` Bogoliubov–Nambu Gram lift `diag(G, Gᵀ)` embedding an `n × n`
FMD Slater overlap matrix `G` into particle–hole Bogoliubov space. -/
def nambuGramLift {n : ℕ} (G : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  Matrix.fromBlocks G 0 0 Gᵀ

/-- Determinant law for the Bogoliubov–Nambu lift: `det(diag(G, Gᵀ)) = (det G)²`. -/
theorem nambuGramLift_det {n : ℕ} (G : Matrix (Fin n) (Fin n) ℂ) :
    (nambuGramLift G).det = G.det ^ 2 := by
  dsimp only [nambuGramLift]
  rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_transpose, sq]

theorem nambuGramLift_nonsingular_iff {n : ℕ} (G : Matrix (Fin n) (Fin n) ℂ) :
    (nambuGramLift G).det ≠ 0 ↔ G.det ≠ 0 := by
  rw [nambuGramLift_det]
  constructor
  · intro h hG
    apply h
    rw [hG, sq, mul_zero]
  · intro hG
    exact pow_ne_zero 2 hG

/-- **Bogoliubov–FMD Löwdin / Cholesky Orthonormalization**:
Any whitening frame `Sᴴ * G * S = 1` lifts identically to a doubled Nambu whitening frame
`S_Nambuᴴ * nambuGramLift G * S_Nambu = 1` into the orthonormal CAR basis. -/
theorem nambuGramLift_orthonormalize {n : ℕ}
    (G S : Matrix (Fin n) (Fin n) ℂ) (hS : Sᴴ * G * S = 1) :
    (Matrix.fromBlocks S 0 0 (S.map star))ᴴ * nambuGramLift G *
        Matrix.fromBlocks S 0 0 (S.map star) = 1 := by
  have hS_conj_ct : (S.map star)ᴴ = Sᵀ := by
    ext i j
    simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
  have hS_conj_eq : S.map star = (Sᴴ)ᵀ := by
    ext i j
    simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
  have hT : (S.map star)ᴴ * Gᵀ * (S.map star) = 1 := by
    rw [hS_conj_ct, hS_conj_eq]
    have ht := congrArg Matrix.transpose hS
    simpa [Matrix.transpose_mul, Matrix.mul_assoc] using ht
  dsimp only [nambuGramLift]
  rw [Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hS, hT, Matrix.fromBlocks_one]

end BogoliubovFMDLift

end InfoGeometry.Canonical.FMDPlaneWaveSpinorPinBridge
