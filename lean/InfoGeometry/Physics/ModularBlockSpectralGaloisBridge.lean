/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Physics.SpectralErlangenBerezinianGalois
import InfoGeometry.Physics.ArithmeticSpectralDeterminant
import InfoGeometry.Physics.RealCliffordModularSpectrum
import InfoGeometry.Physics.BlockCoherenceBKMEntropyBarrier
import InfoGeometry.Physics.FrobeniusSpectralTrace
import InfoGeometry.Canonical.LivsicWignerSmithGramBridge
import InfoGeometry.Canonical.RelativeSpectralShiftSchurKrein
import InfoGeometry.Spectral.RelativeBirmanKreinSchurBerezinian
import InfoGeometry.Physics.LivsicScatteringAndMultiPrimeCavity
import InfoGeometry.Physics.GeneralizedWeilBilinear
import InfoGeometry.Canonical.HermitianBKMSynthesis
import InfoGeometry.Physics.ArithmeticModularWeilRealization

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Physics.ModularBlockSpectralGaloisBridge

open scoped BigOperators Matrix
open Matrix

/-! ## Section 1: Real Clifford Modular Spectrum, Block Coherence, & BKM Duality -/

/-- Exact reciprocal duality between the `BlockCoherenceBKMEntropyBarrier.bkmLogMean` kernel
    and `FaithfulDensityState.bkmWeight`. -/
theorem bkmLogMean_mul_bkmWeight_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    (rho : KuboMoriBogoliubov.FaithfulDensityState n) (i j : n) :
    InfoGeometry.Physics.BlockCoherenceBKMEntropyBarrier.bkmLogMean
        (rho.eigenvalues i) (rho.eigenvalues j) *
      rho.bkmWeight i j = 1 := by
  unfold InfoGeometry.Physics.BlockCoherenceBKMEntropyBarrier.bkmLogMean
    KuboMoriBogoliubov.FaithfulDensityState.bkmWeight
  by_cases hij : rho.eigenvalues i = rho.eigenvalues j
  · simp only [hij, ↓reduceIte]
    exact inv_mul_cancel₀ (rho.p_pos j).ne'
  · simp only [hij, ↓reduceIte]
    have hsub : rho.eigenvalues i - rho.eigenvalues j ≠ 0 := sub_ne_zero.mpr hij
    have hlog : Real.log (rho.eigenvalues i) - Real.log (rho.eigenvalues j) ≠ 0 := by
      intro h0
      exact hij (Real.log_injOn_pos (rho.p_pos i) (rho.p_pos j) (sub_eq_zero.mp h0))
    rw [div_mul_div_comm, mul_comm (Real.log _ - Real.log _),
      div_self (mul_ne_zero hsub hlog)]

/-- Bridge 1: Connects `RealCliffordModularSpectrum` (`doubledJ`, `doubledEpsilon`, `doubledK`,
    `realSpectralFlow_orthogonal`, `exp_neg_modularHamiltonianDiag`) with
    `SpectralErlangen.paraComplex_sq_eq_one`, `BlockCoherenceBKMEntropyBarrier`
    (`blockSignU`, `bkmLogMean_ge_log_floor_ratio`, `twoLevel_schur_positivity_iff`),
    and `HermitianBKMSynthesis.realBKM`. -/
theorem realClifford_orthogonalFlow_and_blockSign_bridge
    (n dP dQ : ℕ) {m : ℕ} (J H : Matrix (Fin m) (Fin m) ℝ)
    (hskew : (J * H)ᵀ = -(J * H)) (t : ℝ)
    {Δ : Fin m → ℝ} (hΔ : ∀ i, 0 < Δ i)
    (M : Matrix (Fin dP ⊕ Fin dQ) (Fin dP ⊕ Fin dQ) ℂ)
    {a₀ εQ a c x : ℝ}
    (ha₀ : 0 < a₀) (ha_lo : a₀ ≤ a) (ha_hi : a ≤ 1)
    (hc : 0 < c) (hcε : c ≤ εQ) (hε_hi : εQ ≤ a₀ / 2)
    (hx : 0 ≤ x)
    (rho : KuboMoriBogoliubov.FaithfulDensityState (Fin dP ⊕ Fin dQ))
    (hM_ne : M ≠ 0) :
    (RealCliffordModularSpectrum.doubledJ n * RealCliffordModularSpectrum.doubledEpsilon n) *
        (RealCliffordModularSpectrum.doubledJ n * RealCliffordModularSpectrum.doubledEpsilon n) = 1 ∧
      (RealCliffordModularSpectrum.realSpectralFlow J H t)ᵀ *
        RealCliffordModularSpectrum.realSpectralFlow J H t = 1 ∧
      Matrix.diagonal (fun i =>
        Real.exp (-(RealCliffordModularSpectrum.modularHamiltonianDiag Δ i i))) =
        Matrix.diagonal Δ ∧
      InfoGeometry.Physics.BlockCoherenceBKMEntropyBarrier.blockSignU dP dQ *
        InfoGeometry.Physics.BlockCoherenceBKMEntropyBarrier.blockSignU dP dQ = 1 ∧
      InfoGeometry.Physics.BlockCoherenceBKMEntropyBarrier.blockSignU dP dQ *
        InfoGeometry.Physics.BlockCoherenceBKMEntropyBarrier.blockPinch M *
        (InfoGeometry.Physics.BlockCoherenceBKMEntropyBarrier.blockSignU dP dQ)ᴴ =
        InfoGeometry.Physics.BlockCoherenceBKMEntropyBarrier.blockPinch M ∧
      InfoGeometry.Physics.BlockCoherenceBKMEntropyBarrier.blockSignU dP dQ *
        InfoGeometry.Physics.BlockCoherenceBKMEntropyBarrier.offBlockPart M *
        (InfoGeometry.Physics.BlockCoherenceBKMEntropyBarrier.blockSignU dP dQ)ᴴ =
        -InfoGeometry.Physics.BlockCoherenceBKMEntropyBarrier.offBlockPart M ∧
      Real.log (a₀ / εQ) ≤
        InfoGeometry.Physics.BlockCoherenceBKMEntropyBarrier.bkmLogMean a c ∧
      (0 ≤ (InfoGeometry.Physics.BlockCoherenceBKMEntropyBarrier.twoLevelMatrix a εQ x).det ↔
        x ≤ a * εQ) ∧
      0 < InfoGeometry.Canonical.HermitianBKMSynthesis.realBKM rho M M :=
  ⟨InfoGeometry.SpectralErlangen.paraComplex_sq_eq_one
      (RealCliffordModularSpectrum.doubledJ n)
      (RealCliffordModularSpectrum.doubledEpsilon n)
      (RealCliffordModularSpectrum.doubledJ_sq n)
      (RealCliffordModularSpectrum.doubledEpsilon_sq n)
      (RealCliffordModularSpectrum.doubledJ_anticomm_doubledEpsilon n),
    RealCliffordModularSpectrum.realSpectralFlow_orthogonal J H hskew t,
    RealCliffordModularSpectrum.exp_neg_modularHamiltonianDiag hΔ,
    InfoGeometry.Physics.BlockCoherenceBKMEntropyBarrier.blockSignU_sq dP dQ,
    InfoGeometry.Physics.BlockCoherenceBKMEntropyBarrier.blockSignU_conj_pinch M,
    InfoGeometry.Physics.BlockCoherenceBKMEntropyBarrier.blockSignU_conj_offBlock M,
    InfoGeometry.Physics.BlockCoherenceBKMEntropyBarrier.bkmLogMean_ge_log_floor_ratio
      ha₀ ha_lo ha_hi hc hcε hε_hi,
    InfoGeometry.Physics.BlockCoherenceBKMEntropyBarrier.twoLevel_schur_positivity_iff a εQ x hx,
    InfoGeometry.Canonical.HermitianBKMSynthesis.realBKM_pos rho M hM_ne⟩

/-! ## Section 2: Spectral Berezinian, Characteristic Determinants, & Frobenius Traces -/

/-- Bridge 2a: Connects `SpectralErlangen.logDeriv_spectralBerezinian` with
    `ArithmeticSpectralDeterminant.hasDerivAt_charDet`, `hasDerivAt_log_charDet`, and
    `resolvent_sub_resolvent` using certified right inverses `R₀, R₁`. -/
theorem spectralBerezinian_charDet_bridge
    {n₀ n₁ : ℕ}
    (H₀ : Matrix (Fin n₀) (Fin n₀) ℂ) (H₁ : Matrix (Fin n₁) (Fin n₁) ℂ)
    (z₀ w₀ : ℂ)
    (hR₀ : (z₀ • (1 : Matrix (Fin n₀) (Fin n₀) ℂ) - H₀) *
      ArithmeticSpectralDeterminant.resolvent H₀ z₀ = 1)
    (hR₁ : (z₀ • (1 : Matrix (Fin n₁) (Fin n₁) ℂ) - H₁) *
      ArithmeticSpectralDeterminant.resolvent H₁ z₀ = 1)
    (hz_slit : ArithmeticSpectralDeterminant.charDet H₀ z₀ ∈ Complex.slitPlane)
    (hw_unit : IsUnit (Matrix.det (w₀ • (1 : Matrix (Fin n₀) (Fin n₀) ℂ) - H₀))) :
    deriv (InfoGeometry.SpectralErlangen.spectralBerezinian H₀ H₁) z₀ /
        InfoGeometry.SpectralErlangen.spectralBerezinian H₀ H₁ z₀ =
      InfoGeometry.SpectralErlangen.supertrace
        (ArithmeticSpectralDeterminant.resolvent H₀ z₀)
        (ArithmeticSpectralDeterminant.resolvent H₁ z₀) ∧
      HasDerivAt (fun w => Complex.log (ArithmeticSpectralDeterminant.charDet H₀ w))
        (Matrix.trace (ArithmeticSpectralDeterminant.resolvent H₀ z₀)) z₀ ∧
      ArithmeticSpectralDeterminant.resolvent H₀ z₀ -
          ArithmeticSpectralDeterminant.resolvent H₀ w₀ =
        (w₀ - z₀) • (ArithmeticSpectralDeterminant.resolvent H₀ z₀ *
          ArithmeticSpectralDeterminant.resolvent H₀ w₀) := by
  have hz_unit : IsUnit (Matrix.det (z₀ • (1 : Matrix (Fin n₀) (Fin n₀) ℂ) - H₀)) :=
    isUnit_iff_ne_zero.mpr (Complex.slitPlane_ne_zero hz_slit)
  exact ⟨InfoGeometry.SpectralErlangen.logDeriv_spectralBerezinian H₀
      (ArithmeticSpectralDeterminant.resolvent H₀ z₀)
      H₁ (ArithmeticSpectralDeterminant.resolvent H₁ z₀) z₀ hR₀ hR₁,
    ArithmeticSpectralDeterminant.hasDerivAt_log_charDet H₀ hz_slit,
    ArithmeticSpectralDeterminant.resolvent_sub_resolvent H₀ hz_unit hw_unit⟩

/-- Bridge 2b: Connects `FrobeniusSpectralTrace` (`roundTripOp`, `det_one_sub_roundTripOp_diag`,
    `sum_neg_log_euler_channels_eq_tsum_trace`), `SpectralErlangen.frobenius_fabryPerot_echo_trace`,
    `blaschke_unitary_on_criticalAxis`, `hilbertPolya_berezinian_criticalLine`, and
    `ArithmeticModularWeilRealization.mirror_fixed_iff`. -/
theorem frobenius_blaschke_and_criticalMirror_bridge
    {G : Type*} [Monoid G] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) ℂ) (frob : G) (α : ℂ)
    (Q : Matrix (Fin d) (Fin d) ℂ)
    (hQ : ((1 : Matrix (Fin d) (Fin d) ℂ) - α • ρ frob) * Q = 1) (M : ℕ)
    (p : ℕ) (s : ℂ) (lam : Fin d → ℂ)
    (hnorm : ∀ i : Fin d,
      ‖Complex.exp (-s * (ArithmeticLengthSpectrum.primePowerLength p 1 : ℂ)) * lam i‖ < 1)
    (γ₀ η₀ k : ℝ) (hη : η₀ ≠ 0)
    {n₀ n₁ : ℕ} {H₀ : Matrix (Fin n₀) (Fin n₀) ℂ} (hH₀ : H₀.IsHermitian)
    (H₁ R₁ : Matrix (Fin n₁) (Fin n₁) ℂ) (s₀ : ℂ)
    (hR₁ : ((-Complex.I * (s₀ - 1 / 2)) • (1 : Matrix (Fin n₁) (Fin n₁) ℂ) - H₁) * R₁ = 1)
    (hzero : InfoGeometry.SpectralErlangen.spectralBerezinian
      H₀ H₁ (-Complex.I * (s₀ - 1 / 2)) = 0) :
    Matrix.trace ((α • ρ frob) * Q) =
        (∑ m ∈ Finset.range M,
          α ^ (m + 1) * InfoGeometry.SpectralErlangen.artinChar ρ (frob ^ (m + 1))) +
          Matrix.trace (((α • ρ frob) ^ (M + 1)) * Q) ∧
      (∑ i : Fin d, -Complex.log
        (1 - Complex.exp (-s * (ArithmeticLengthSpectrum.primePowerLength p 1 : ℂ)) * lam i)) =
        ∑' m : ℕ, Matrix.trace ((FrobeniusSpectralTrace.roundTripOp p s (Matrix.diagonal lam)) ^ (m + 1)) /
          ((m + 1 : ℕ) : ℂ) ∧
      star (InfoGeometry.SpectralErlangen.blaschkeComplex γ₀ η₀ (k : ℂ)) *
        InfoGeometry.SpectralErlangen.blaschkeComplex γ₀ η₀ (k : ℂ) = 1 ∧
      ArithmeticModularWeilRealization.criticalMirror s₀ = s₀ := by
  have hcrit : s₀.re = 1 / 2 :=
    InfoGeometry.SpectralErlangen.hilbertPolya_berezinian_criticalLine hH₀ H₁ R₁ s₀ hR₁ hzero
  exact ⟨InfoGeometry.SpectralErlangen.frobenius_fabryPerot_echo_trace ρ frob α Q hQ M,
    FrobeniusSpectralTrace.sum_neg_log_euler_channels_eq_tsum_trace p s lam hnorm,
    InfoGeometry.SpectralErlangen.blaschke_unitary_on_criticalAxis γ₀ η₀ k hη,
    (ArithmeticModularWeilRealization.mirror_fixed_iff s₀).mpr hcrit⟩

/-! ## Section 3: Realified Wigner–Smith Weil Form, Livšic Scattering, & Schur–Krein Bridge -/

/-- Explicit realified sesquilinear pairing `Form (nP → ℂ)` induced by the Wigner–Smith
    time-delay operator `livsicWignerSmithDelay W R η`, bridging `LivsicScatteringAndMultiPrimeCavity`
    into `GeneralizedWeilBilinear.Form`. -/
def realifiedWignerSmithForm {nP nQ : Type*} [Fintype nP] [Fintype nQ]
    [DecidableEq nP] [DecidableEq nQ]
    (W : Matrix nP nQ ℂ) (R : Matrix nQ nQ ℂ) (η : ℝ) :
    GeneralizedWeilBilinear.Form (nP → ℂ) where
  toFun u :=
    { toFun := fun v =>
        (star u ⬝ᵥ
          (LivsicScatteringAndMultiPrimeCavity.livsicWignerSmithDelay W R η *ᵥ v)).re
      map_add' := fun v w => by
        rw [Matrix.mulVec_add, dotProduct_add, Complex.add_re]
      map_smul' := fun a v => by
        change (star u ⬝ᵥ
            (LivsicScatteringAndMultiPrimeCavity.livsicWignerSmithDelay W R η *ᵥ (a • v))).re =
          a * (star u ⬝ᵥ
            (LivsicScatteringAndMultiPrimeCavity.livsicWignerSmithDelay W R η *ᵥ v)).re
        have hsmul : a • v = (a : ℂ) • v := by
          ext i; simp [Complex.real_smul]
        rw [hsmul, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] }
  map_add' := fun u₁ u₂ => by
    apply LinearMap.ext
    intro v
    change (star (u₁ + u₂) ⬝ᵥ
        (LivsicScatteringAndMultiPrimeCavity.livsicWignerSmithDelay W R η *ᵥ v)).re =
      (star u₁ ⬝ᵥ
        (LivsicScatteringAndMultiPrimeCavity.livsicWignerSmithDelay W R η *ᵥ v)).re +
      (star u₂ ⬝ᵥ
        (LivsicScatteringAndMultiPrimeCavity.livsicWignerSmithDelay W R η *ᵥ v)).re
    rw [star_add, add_dotProduct, Complex.add_re]
  map_smul' := fun a u => by
    apply LinearMap.ext
    intro v
    change (star (a • u) ⬝ᵥ
        (LivsicScatteringAndMultiPrimeCavity.livsicWignerSmithDelay W R η *ᵥ v)).re =
      a * (star u ⬝ᵥ
        (LivsicScatteringAndMultiPrimeCavity.livsicWignerSmithDelay W R η *ᵥ v)).re
    have hsmul : star (a • u) = (a : ℂ) • star u := by
      ext i; simp [Complex.real_smul]
    rw [hsmul, smul_dotProduct, smul_eq_mul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

theorem realifiedWignerSmithForm_apply {nP nQ : Type*} [Fintype nP] [Fintype nQ]
    [DecidableEq nP] [DecidableEq nQ]
    (W : Matrix nP nQ ℂ) (R : Matrix nQ nQ ℂ) (η : ℝ) (u v : nP → ℂ) :
    realifiedWignerSmithForm W R η u v =
      (star u ⬝ᵥ
        (LivsicScatteringAndMultiPrimeCavity.livsicWignerSmithDelay W R η *ᵥ v)).re := rfl

/-- Explicit realified sesquilinear pairing `Form (nP → ℂ)` induced by the canonical
    `LivsicWignerSmithGramBridge.wignerSmithMatrix`. -/
def realifiedCanonicalWignerSmithForm {nP nQ : Type*} [Fintype nP] [Fintype nQ]
    [DecidableEq nP] [DecidableEq nQ]
    (W : Matrix nQ nP ℂ) (Rplus : Matrix nQ nQ ℂ) (ε : ℝ) :
    GeneralizedWeilBilinear.Form (nP → ℂ) where
  toFun u :=
    { toFun := fun v =>
        (star u ⬝ᵥ
          (InfoGeometry.Canonical.LivsicWignerSmithGramBridge.wignerSmithMatrix W Rplus ε *ᵥ v)).re
      map_add' := fun v w => by
        rw [Matrix.mulVec_add, dotProduct_add, Complex.add_re]
      map_smul' := fun a v => by
        change (star u ⬝ᵥ
            (InfoGeometry.Canonical.LivsicWignerSmithGramBridge.wignerSmithMatrix W Rplus ε *ᵥ
              (a • v))).re =
          a * (star u ⬝ᵥ
            (InfoGeometry.Canonical.LivsicWignerSmithGramBridge.wignerSmithMatrix W Rplus ε *ᵥ v)).re
        have hsmul : a • v = (a : ℂ) • v := by
          ext i; simp [Complex.real_smul]
        rw [hsmul, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] }
  map_add' := fun u₁ u₂ => by
    apply LinearMap.ext
    intro v
    change (star (u₁ + u₂) ⬝ᵥ
        (InfoGeometry.Canonical.LivsicWignerSmithGramBridge.wignerSmithMatrix W Rplus ε *ᵥ v)).re =
      (star u₁ ⬝ᵥ
        (InfoGeometry.Canonical.LivsicWignerSmithGramBridge.wignerSmithMatrix W Rplus ε *ᵥ v)).re +
      (star u₂ ⬝ᵥ
        (InfoGeometry.Canonical.LivsicWignerSmithGramBridge.wignerSmithMatrix W Rplus ε *ᵥ v)).re
    rw [star_add, add_dotProduct, Complex.add_re]
  map_smul' := fun a u => by
    apply LinearMap.ext
    intro v
    change (star (a • u) ⬝ᵥ
        (InfoGeometry.Canonical.LivsicWignerSmithGramBridge.wignerSmithMatrix W Rplus ε *ᵥ v)).re =
      a * (star u ⬝ᵥ
        (InfoGeometry.Canonical.LivsicWignerSmithGramBridge.wignerSmithMatrix W Rplus ε *ᵥ v)).re
    have hsmul : star (a • u) = (a : ℂ) • star u := by
      ext i; simp [Complex.real_smul]
    rw [hsmul, smul_dotProduct, smul_eq_mul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- Passivity / nonnegativity of `realifiedWignerSmithForm W R η` on all external channel
    vectors `v : nP → ℂ` for `0 ≤ η`, proved via the Gram factorization
    `livsicWignerSmithDelay_eq_gram`. -/
theorem realifiedWignerSmithForm_nonneg
    {nP nQ : Type*} [Fintype nP] [Fintype nQ] [DecidableEq nP] [DecidableEq nQ]
    {D : Matrix nQ nQ ℂ} (hD : D.IsHermitian)
    (W : Matrix nP nQ ℂ) (E : ℝ) {η : ℝ} (hη : 0 ≤ η)
    (R : Matrix nQ nQ ℂ)
    (hKR : LivsicScatteringAndMultiPrimeCavity.livsicPencil D W E η * R = 1)
    (v : nP → ℂ) :
    0 ≤ realifiedWignerSmithForm W R η v v := by
  rw [realifiedWignerSmithForm_apply,
    LivsicScatteringAndMultiPrimeCavity.livsicWignerSmithDelay_eq_gram hD W E η R hKR,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  let z : nQ → ℂ := (W * Rᴴ)ᴴ *ᵥ v
  have hgram : star v ⬝ᵥ (((W * Rᴴ) * (W * Rᴴ)ᴴ) *ᵥ v) =
      ∑ j : nQ, star (z j) * z j := by
    rw [← Matrix.mulVec_mulVec]
    change (∑ i : nP, star (v i) * ((W * Rᴴ) *ᵥ z) i) = _
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hzstar : star (z j) = ∑ i : nP, star (v i) * (W * Rᴴ) i j := by
      dsimp only [z]
      simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum, star_mul,
        star_star, mul_comm]
    rw [hzstar, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
  rw [hgram]
  have hre_sum : (∑ j : nQ, star (z j) * z j).re = ∑ j : nQ, Complex.normSq (z j) := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hconj : star (z j) * z j = (Complex.normSq (z j) : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj]
    rw [hconj, Complex.ofReal_re]
  have him_sum : (∑ j : nQ, star (z j) * z j).im = 0 := by
    rw [Complex.im_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hconj : star (z j) * z j = (Complex.normSq (z j) : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj]
    rw [hconj, Complex.ofReal_im]
  rw [Complex.mul_re, hre_sum, him_sum]
  simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]
  exact mul_nonneg (mul_nonneg (by norm_num) hη)
    (Finset.sum_nonneg fun j _ => Complex.normSq_nonneg (z j))

/-- Passivity / nonnegativity of `realifiedCanonicalWignerSmithForm` via
    `LivsicWignerSmithGramBridge.wignerSmithMatrix_quadratic_nonneg`. -/
theorem realifiedCanonicalWignerSmithForm_nonneg
    {nP nQ : Type*} [Fintype nP] [Fintype nQ] [DecidableEq nP] [DecidableEq nQ]
    {HQ Rplus : Matrix nQ nQ ℂ} (hHQ : HQ.IsHermitian)
    (W : Matrix nQ nP ℂ) {ε : ℝ} (hε : 0 ≤ ε) (E : ℝ)
    (hR_right : InfoGeometry.Canonical.LivsicWignerSmithGramBridge.livsicEffPlus HQ W ε E *
      Rplus = 1)
    (v : nP → ℂ) :
    0 ≤ realifiedCanonicalWignerSmithForm W Rplus ε v v :=
  (InfoGeometry.Canonical.LivsicWignerSmithGramBridge.wignerSmithMatrix_quadratic_nonneg
    hHQ W hε E hR_right v).1

/-- Symmetry of `realifiedWignerSmithForm` under `livsicWignerSmithDelay_eq_gram`,
    feeding directly into `GeneralizedWeilBilinear.twisted_psd_iff_radical`. -/
theorem realifiedWignerSmithForm_symm_and_twisted_iff
    {nP nQ : Type*} [Fintype nP] [Fintype nQ] [DecidableEq nP] [DecidableEq nQ]
    {D : Matrix nQ nQ ℂ} (hD : D.IsHermitian)
    (W : Matrix nP nQ ℂ) (E : ℝ) {η : ℝ} (hη : 0 ≤ η)
    (R : Matrix nQ nQ ℂ)
    (hKR : LivsicScatteringAndMultiPrimeCavity.livsicPencil D W E η * R = 1)
    (S : (nP → ℂ) →ₗ[ℝ] (nP → ℂ)) (hS : ∀ x, S (S x) = x) :
    (∀ u v, realifiedWignerSmithForm W R η u v = realifiedWignerSmithForm W R η v u) →
      ((∀ v, 0 ≤ GeneralizedWeilBilinear.twistForm (realifiedWignerSmithForm W R η) S v) ↔
        ∀ x v, realifiedWignerSmithForm W R η x (v - S v) = 0) :=
  fun hsym =>
    GeneralizedWeilBilinear.twisted_psd_iff_radical
      (realifiedWignerSmithForm W R η) hsym
      (realifiedWignerSmithForm_nonneg hD W E hη R hKR) S hS

/-- Bridge 3: Complete Livšic scattering, Birman–Krein unitarity, Schur–Weinstein–Aronszajn
    cavity echo duality, and Klein Pin cancellation across
    `Canonical.LivsicWignerSmithGramBridge`, `Physics.LivsicScatteringAndMultiPrimeCavity`,
    `Canonical.RelativeSpectralShiftSchurKrein`, and `Physics.RelativeBirmanKreinSchurBerezinian`. -/
theorem livsic_wignerSmith_realified_weil_form_and_schur_bridge
    {nP nQ : Type*} [Fintype nP] [Fintype nQ] [DecidableEq nP] [DecidableEq nQ]
    (A RP0 : Matrix nP nP ℂ) (B : Matrix nP nQ ℂ)
    (C : Matrix nQ nP ℂ) (D RQ0 : Matrix nQ nQ ℂ) (z : ℂ)
    (hRP_l : RP0 * InfoGeometry.Canonical.RelativeSpectralShiftSchurKrein.pencil A z = 1)
    (hRP_r : (z • (1 : Matrix nP nP ℂ) - A) * RP0 = 1)
    (hRQ_l : RQ0 * InfoGeometry.Canonical.RelativeSpectralShiftSchurKrein.pencil D z = 1)
    (hRQ_r : (z • (1 : Matrix nQ nQ ℂ) - D) * RQ0 = 1)
    (hA_herm : A.IsHermitian) (hD_herm : D.IsHermitian)
    (hrel : InfoGeometry.Canonical.RelativeSpectralShiftSchurKrein.relativeDet A B Bᴴ D z ≠ 0)
    (W_p : Matrix nP nQ ℂ) (E η : ℝ) (hη : 0 ≤ η) (R_p : Matrix nQ nQ ℂ)
    (hKR_p : LivsicScatteringAndMultiPrimeCavity.livsicPencil D W_p E η * R_p = 1)
    (W_c : Matrix nQ nP ℂ) (R_c : Matrix nQ nQ ℂ)
    (hKR_c : InfoGeometry.Canonical.LivsicWignerSmithGramBridge.livsicEffPlus D W_c η E * R_c = 1)
    (dP dQ : ℕ) (cPin : ZMod 2) (v : nP → ℂ) :
    InfoGeometry.Canonical.RelativeSpectralShiftSchurKrein.relativeDet A B C D z =
        InfoGeometry.Spectral.RelativeBirmanKrein.relativeDet A B C D z ∧
      InfoGeometry.Spectral.RelativeBirmanKrein.relativeDet A B C D z =
        Matrix.det ((1 : Matrix nP nP ℂ) - RP0 *
          InfoGeometry.Spectral.RelativeBirmanKrein.selfEnergyP B RQ0 C) ∧
      Matrix.det ((1 : Matrix nP nP ℂ) - RP0 *
          InfoGeometry.Spectral.RelativeBirmanKrein.selfEnergyP B RQ0 C) =
        Matrix.det ((1 : Matrix nQ nQ ℂ) - RQ0 *
          InfoGeometry.Spectral.RelativeBirmanKrein.selfEnergyQ C RP0 B) ∧
      ‖InfoGeometry.Canonical.RelativeSpectralShiftSchurKrein.birmanKreinDet A B Bᴴ D z‖ = 1 ∧
      ((dP + dQ : ℕ) : ZMod 2) * cPin - ((dP + dQ : ℕ) : ZMod 2) * cPin = 0 ∧
      (LivsicScatteringAndMultiPrimeCavity.livsicSMatrix W_p R_p η)ᴴ *
        LivsicScatteringAndMultiPrimeCavity.livsicSMatrix W_p R_p η = 1 ∧
      (InfoGeometry.Canonical.LivsicWignerSmithGramBridge.livsicSMatrix W_c R_c η)ᴴ *
        InfoGeometry.Canonical.LivsicWignerSmithGramBridge.livsicSMatrix W_c R_c η = 1 ∧
      Matrix.det (InfoGeometry.Canonical.LivsicWignerSmithGramBridge.livsicSMatrix W_c R_c η) =
        Matrix.det (InfoGeometry.Canonical.LivsicWignerSmithGramBridge.livsicEffMinus D W_c η E) /
          Matrix.det (InfoGeometry.Canonical.LivsicWignerSmithGramBridge.livsicEffPlus D W_c η E) ∧
      0 ≤ realifiedWignerSmithForm W_p R_p η v v ∧
      0 ≤ realifiedCanonicalWignerSmithForm W_c R_c η v v := by
  have hrel_eq :
      InfoGeometry.Canonical.RelativeSpectralShiftSchurKrein.relativeDet A B C D z =
        InfoGeometry.Spectral.RelativeBirmanKrein.relativeDet A B C D z := rfl
  have hschur :=
    InfoGeometry.Spectral.RelativeBirmanKrein.relativeDet_eq_schur_and_duality
      A RP0 B C D RQ0 z hRP_r hRQ_r
  have hschur_c :=
    InfoGeometry.Canonical.RelativeSpectralShiftSchurKrein.relativeDet_eq_cavity_echo_det
      A B C D z RP0 hRP_l hRP_r RQ0 hRQ_l hRQ_r
  refine ⟨hrel_eq, hschur.1, hschur.2,
    InfoGeometry.Canonical.RelativeSpectralShiftSchurKrein.birmanKreinDet_norm_eq_one
      A B D hA_herm hD_herm z hrel,
    InfoGeometry.Canonical.RelativeSpectralShiftSchurKrein.relative_pin_zmod2_vanishes dP dQ cPin,
    LivsicScatteringAndMultiPrimeCavity.livsicSMatrix_conjTranspose_mul_self hD_herm W_p E η R_p hKR_p,
    InfoGeometry.Canonical.LivsicWignerSmithGramBridge.livsicSMatrix_conjTranspose_mul_self
      hD_herm W_c η E hKR_c,
    InfoGeometry.Canonical.LivsicWignerSmithGramBridge.det_livsicSMatrix_eq_birmanKrein_ratio
      D R_c W_c η E hKR_c,
    realifiedWignerSmithForm_nonneg hD_herm W_p E hη R_p hKR_p v,
    realifiedCanonicalWignerSmithForm_nonneg hD_herm W_c hη E hKR_c v⟩

end InfoGeometry.Physics.ModularBlockSpectralGaloisBridge
