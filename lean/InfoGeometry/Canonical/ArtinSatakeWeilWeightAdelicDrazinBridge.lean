/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.GLnArtinSatakeWeilPurity
import InfoGeometry.Arithmetic.IntegralDeterminantalIdeal
import InfoGeometry.Arithmetic.SmithAdelicSynthesisHeight
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Artin–Satake–Rankin–Selberg–Weil Purity–Adelic Drazin–Berezinian Bridge

This module unifies the Galois-equivariant Weil-weight purity layer
(`InfoGeometry.Canonical.GLnArtinSatakeWeilPurity`) with the integral determinantal and adelic
synthesis-height layer (`InfoGeometry.Arithmetic.IntegralDeterminantalIdeal`,
`InfoGeometry.Arithmetic.SmithAdelicSynthesisHeight`):

1. **Positive-definite metric determinant & scaled-metric determinant laws:**
   `posDef_det_ne_zero`, `scaled_metric_det_square_real`, `weilWeight_det_normSq`,
   `weilWeight_det_norm`, and `weilWeight_log_det_norm`.
2. **Weil weight determines adelic synthesis height & prime-valuation support:**
   For any integral operator `A : Matrix n n ℤ` satisfying `HasWeilWeight (complexMatrix A) H q w`,
   its top determinantal prime budget equals `(card n) * w / 2 * log q`. For `q = p^f` with `p`
   prime and `w : ℕ`, all prime losses outside `p` vanish and `2 * v_p(d_n(A)) = f * n * w`. For
   weight `w = 0`, `A` is unimodular and every determinantal divisor `d_k(A)` equals `1`.
3. **Weil purity rules out nilpotent Drazin radicals:**
   Direct metric-isometry proof (without constructing `H^{1/2}`) that `ker((F - μ I)^k) = ker(F - μ I)`
   for every `k ≥ 1`, forcing `(F - μ I) * Q = 0` and vanishing of all higher Drazin spectral jets
   `W * ((F - μ I) * Q)^j * Q = 0` (`j ≥ 1`).
4. **Graded Berezinian superdimension scaling, central Pin sign, & conjugate echo positivity:**
   `rankinSelberg_conj_echo_nonneg`, `graded_weilWeight_log_berezinian`, and
   `graded_neg_one_berezinian`.

## Honest Scope Boundary
Local Frobenius purity, adelic volume scaling, and nonnegativity of conjugate echo traces do not
determine the global nontrivial zeros of an `L`-function or prove the Grand Riemann Hypothesis;
the arithmetic spectral realization and global explicit formula remain separate obligations.
-/

namespace InfoGeometry.Canonical.ArtinSatakeWeilWeightAdelicDrazinBridge

noncomputable section

open InfoGeometry.Canonical.GLnArtinSatakeWeilPurity
open InfoGeometry.Arithmetic.IntegralDeterminantalIdeal
open InfoGeometry.Arithmetic.SmithAdelicSynthesisHeight
open scoped Matrix ComplexOrder Kronecker BigOperators

/-! ## 1. Positive-Definite Metric Determinant & Scaled-Metric Determinant Laws -/

/-- Every Hermitian positive-definite complex matrix has nonzero determinant. -/
theorem posDef_det_ne_zero {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.PosDef) : H.det ≠ 0 := by
  let U : Matrix n n ℂ := hH.isHermitian.eigenvectorUnitary
  have hspec : H = U * Matrix.diagonal (fun i => (hH.isHermitian.eigenvalues i : ℂ)) * Uᴴ := by
    have hs := hH.isHermitian.spectral_theorem
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using hs
  have hU_mul : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hH.isHermitian.eigenvectorUnitary
  rw [hspec, Matrix.det_mul, Matrix.det_mul, mul_right_comm U.det]
  have hdetU : U.det * Uᴴ.det = 1 := by rw [← Matrix.det_mul, hU_mul, Matrix.det_one]
  rw [hdetU, one_mul, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr fun i _ =>
    Complex.ofReal_ne_zero.mpr (hH.eigenvalues_pos i).ne'

/-- Real determinant-square law for a scaled symmetric metric `Fᵀ H F = c • H` (`det H ≠ 0`). -/
theorem scaled_metric_det_square_real {n : Type*} [Fintype n] [DecidableEq n]
    (F H : Matrix n n ℝ) (c : ℝ) (hH : H.det ≠ 0)
    (hF : F.transpose * H * F = c • H) :
    F.det ^ 2 = c ^ Fintype.card n := by
  have hd := congrArg Matrix.det hF
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul] at hd
  apply mul_right_cancel₀ hH
  calc F.det ^ 2 * H.det = F.det * H.det * F.det := by ring
    _ = c ^ Fintype.card n * H.det := hd

/-- Complex determinant norm-squared law for any operator of Weil weight `w` and base `q > 0`. -/
theorem weilWeight_det_normSq {n : Type*} [Fintype n] [DecidableEq n]
    {F H : Matrix n n ℂ} {q w : ℝ} (hW : HasWeilWeight F H q w) :
    ‖F.det‖ ^ 2 = q ^ (w * (Fintype.card n : ℝ)) := by
  obtain ⟨hq, hpos, hinv⟩ := hW
  have hHne : H.det ≠ 0 := posDef_det_ne_zero hpos
  have hd := congrArg Matrix.det hinv
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_smul] at hd
  have hmul : (F.det * star F.det) * H.det = (((q ^ w : ℝ) : ℂ) ^ Fintype.card n) * H.det := by
    calc (F.det * star F.det) * H.det
        = star F.det * H.det * F.det := by ring
      _ = (((q ^ w : ℝ) : ℂ) ^ Fintype.card n) * H.det := hd
  have hcancel := mul_right_cancel₀ hHne hmul
  rw [Complex.star_def, Complex.mul_conj, ← Complex.sq_norm] at hcancel
  have hre := congrArg Complex.re hcancel
  rw [Complex.ofReal_re, ← Complex.ofReal_pow, Complex.ofReal_re,
    ← Real.rpow_natCast (q ^ w) (Fintype.card n), ← Real.rpow_mul hq.le] at hre
  exact hre

/-- Complex determinant norm law: `‖det F‖ = q ^ (w * card n / 2)`. -/
theorem weilWeight_det_norm {n : Type*} [Fintype n] [DecidableEq n]
    {F H : Matrix n n ℂ} {q w : ℝ} (hW : HasWeilWeight F H q w) :
    ‖F.det‖ = q ^ (w * (Fintype.card n : ℝ) / 2) := by
  have hsq := weilWeight_det_normSq hW
  have hsqrt := congrArg Real.sqrt hsq
  rw [Real.sqrt_sq (norm_nonneg F.det), Real.sqrt_eq_rpow, ← Real.rpow_mul hW.1.le] at hsqrt
  simpa [div_eq_mul_inv] using hsqrt

/-- Logarithmic determinant scaling law: `log ‖det F‖ = (card n) * w / 2 * log q`. -/
theorem weilWeight_log_det_norm {n : Type*} [Fintype n] [DecidableEq n]
    {F H : Matrix n n ℂ} {q w : ℝ} (hW : HasWeilWeight F H q w) :
    Real.log ‖F.det‖ = (Fintype.card n : ℝ) * w / 2 * Real.log q := by
  rw [weilWeight_det_norm hW, Real.log_rpow hW.1]
  ring

/-! ## 2. Weil Weight Determines Adelic Synthesis Height & Prime-Valuation Support -/

/-- Canonical embedding of an integer matrix into complex matrices. -/
def complexMatrix {m n : Type*} (A : Matrix m n ℤ) : Matrix m n ℂ :=
  A.map (Int.castRingHom ℂ)

/-- Determinant commutes with the canonical embedding `ℤ → ℂ`. -/
theorem complexMatrix_det {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℤ) :
    (complexMatrix A).det = (A.det : ℂ) :=
  ((Int.castRingHom ℂ).map_det A).symm

/-- The complex determinant norm of an integer matrix equals `A.det.natAbs : ℝ`. -/
theorem norm_complexMatrix_det {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℤ) :
    ‖(complexMatrix A).det‖ = (A.det.natAbs : ℝ) := by
  rw [complexMatrix_det, Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs]
  simp

/-- **Weil Weight Determines Adelic Synthesis Height:** for an integral operator `A` of Weil
    weight `w` and base `q > 0`, the prime budget of its top determinantal divisor equals
    `(card n) * w / 2 * log q`. -/
theorem integral_weilWeight_adelic_height {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℤ) {H : Matrix n n ℂ} {q w : ℝ}
    (hW : HasWeilWeight (complexMatrix A) H q w) :
    primeBudget (divisor A (Fintype.card n)) =
      (Fintype.card n : ℝ) * w / 2 * Real.log q := by
  rw [divisor_top_card, ← height_primeBudget]
  unfold height
  rw [← norm_complexMatrix_det A, weilWeight_log_det_norm hW]

/-- **Prime-Power Residue-Characteristic Support:** if an integral matrix `A` has integer Weil
    weight `w : ℕ` for `q = p^f` (`p` prime), then `d_n(A)^2 = p^(f * n * w)`, every valuation
    `v_ℓ(d_n(A))` for `ℓ ≠ p` vanishes, and `2 * v_p(d_n(A)) = f * n * w`. -/
theorem integral_weilWeight_prime_power_support {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℤ) {H : Matrix n n ℂ} {p f w : ℕ} (hp : p.Prime)
    (hW : HasWeilWeight (complexMatrix A) H ((p : ℝ) ^ f) (w : ℝ)) :
    divisor A (Fintype.card n) ^ 2 = p ^ (f * Fintype.card n * w) ∧
      (∀ ℓ : ℕ, ℓ ≠ p → minorLoss A (Fintype.card n) ℓ = 0) ∧
      2 * minorLoss A (Fintype.card n) p = f * Fintype.card n * w := by
  have hsqR : ((divisor A (Fintype.card n) ^ 2 : ℕ) : ℝ) =
      ((p ^ (f * Fintype.card n * w) : ℕ) : ℝ) := by
    have hnorm := weilWeight_det_normSq hW
    rw [norm_complexMatrix_det, ← divisor_top_card A] at hnorm
    have hp_pos : (0 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.pos.le
    rw [← Real.rpow_natCast (p : ℝ) f, ← Real.rpow_mul hp_pos] at hnorm
    have hexp : (f : ℝ) * ((w : ℝ) * (Fintype.card n : ℝ)) = ((f * Fintype.card n * w : ℕ) : ℝ) := by
      push_cast; ring
    rw [hexp, Real.rpow_natCast] at hnorm
    exact_mod_cast hnorm
  have hsq : divisor A (Fintype.card n) ^ 2 = p ^ (f * Fintype.card n * w) := by
    exact_mod_cast hsqR
  have hfac := congrArg Nat.factorization hsq
  rw [Nat.factorization_pow, hp.factorization_pow] at hfac
  refine ⟨hsq, ?_, ?_⟩
  · intro ℓ hℓ
    have hℓf := congrArg (fun g : ℕ →₀ ℕ => g ℓ) hfac
    simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.single_eq_of_ne hℓ] at hℓf
    have h2 : 2 * minorLoss A (Fintype.card n) ℓ = 0 := hℓf
    omega
  · have hpf := congrArg (fun g : ℕ →₀ ℕ => g p) hfac
    simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.single_eq_same] at hpf
    exact hpf

/-- **Weight-Zero Conservation Law:** an integral operator of Weil weight `0` is unimodular, so
    every determinantal divisor `d_k(A)` (`k ≤ card n`) equals `1`, every prime valuation loss
    vanishes, and every determinantal height vanishes. -/
theorem integral_weilWeight_zero_unimodular {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℤ) {H : Matrix n n ℂ} {q : ℝ}
    (hW : HasWeilWeight (complexMatrix A) H q 0) :
    divisor A (Fintype.card n) = 1 ∧
      (∀ k : ℕ, k ≤ Fintype.card n → divisor A k = 1) ∧
      (∀ k : ℕ, k ≤ Fintype.card n → ∀ p : ℕ, minorLoss A k p = 0) ∧
      (∀ k : ℕ, k ≤ Fintype.card n → minorHeight A k = 0) := by
  have htopR : ((divisor A (Fintype.card n) : ℕ) : ℝ) = 1 := by
    rw [divisor_top_card, ← norm_complexMatrix_det A, weilWeight_det_norm hW]
    simp
  have htop : divisor A (Fintype.card n) = 1 := by exact_mod_cast htopR
  have hdvd : ∀ k : ℕ, k ≤ Fintype.card n → divisor A k ∣ divisor A (Fintype.card n) := by
    intro k hk
    have hstep : ∀ d : ℕ, divisor A k ∣ divisor A (k + d) := by
      intro d
      induction d with
      | zero => simp
      | succ d ih => exact dvd_trans ih (divisor_chain A (k + d))
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
    rw [hd]
    exact hstep d
  have hall1 : ∀ k : ℕ, k ≤ Fintype.card n → divisor A k = 1 := by
    intro k hk
    have h := hdvd k hk
    rw [htop] at h
    exact Nat.dvd_one.mp h
  refine ⟨htop, hall1, ?_, ?_⟩
  · intro k hk p
    unfold minorLoss localLoss
    rw [hall1 k hk]
    simp
  · intro k hk
    unfold minorHeight height
    rw [hall1 k hk]
    simp

/-! ## 3. Weil Purity Rules Out Nilpotent Drazin Radicals -/

/-- Normalizing a Weil-weight-`w` operator by `q^(-w/2)` yields an exact `H`-isometry. -/
theorem weilWeight_normalized_isometry {n : Type*} [Fintype n] [DecidableEq n]
    {F H : Matrix n n ℂ} {q w : ℝ} (hW : HasWeilWeight F H q w) :
    let U : Matrix n n ℂ := ((q ^ (-(w / 2)) : ℝ) : ℂ) • F
    Uᴴ * H * U = H := by
  obtain ⟨hq, _, hinv⟩ := hW
  dsimp only
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hinv, smul_smul]
  have hc : q ^ (-(w / 2)) * q ^ (-(w / 2)) * q ^ w = 1 := by
    rw [← Real.rpow_add hq, ← Real.rpow_add hq]
    have h0 : -(w / 2) + -(w / 2) + w = 0 := by ring
    rw [h0, Real.rpow_zero]
  have hcast : ((q ^ (-(w / 2)) : ℝ) : ℂ) * ((q ^ (-(w / 2)) : ℝ) : ℂ) * ((q ^ w : ℝ) : ℂ) = 1 := by
    exact_mod_cast hc
  rw [hcast, one_smul]

/-- For any `H`-isometry (`H > 0`, `Uᴴ H U = H`), every shifted operator `U - μ I` has trivial
    index-2 generalized kernel: `(U - μ I)^2 v = 0 → (U - μ I) v = 0`. -/
theorem isometry_shifted_ker_sq_eq_ker {n : Type*} [Fintype n] [DecidableEq n]
    {U H : Matrix n n ℂ} (hH : H.PosDef) (hU : Uᴴ * H * U = H)
    (μ : ℂ) (v : n → ℂ) (hsq : ((U - μ • 1) ^ 2) *ᵥ v = 0) :
    (U - μ • 1) *ᵥ v = 0 := by
  by_contra hu
  let u : n → ℂ := (U - μ • 1) *ᵥ v
  have hUu_sub : (U - μ • 1) *ᵥ u = 0 := by
    change (U - μ • 1) *ᵥ ((U - μ • 1) *ᵥ v) = 0
    rw [Matrix.mulVec_mulVec, ← pow_two, hsq]
  have hUu : U *ᵥ u = μ • u := by
    have hsub : U *ᵥ u - μ • u = 0 := by
      simpa [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] using hUu_sub
    exact sub_eq_zero.mp hsub
  have hW_iso : HasWeilWeight U H 1 0 := ⟨zero_lt_one, hH, by simpa using hU⟩
  have hμ_norm : ‖μ‖ = 1 := weilWeight_zero_eigenvalue_unit_circle hW_iso hu hUu
  have hμ_unit : μ * star μ = 1 := by
    rw [Complex.star_def, Complex.mul_conj, ← Complex.sq_norm, hμ_norm]
    norm_num
  have hUv : U *ᵥ v = μ • v + u := by
    have hsub : U *ᵥ v - μ • v = u := by
      simp [u, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    exact eq_add_of_sub_eq' hsub
  have hinner_eq : μ * (star u ⬝ᵥ (H *ᵥ v)) = star u ⬝ᵥ (H *ᵥ (U *ᵥ v)) := by
    have h1 : star u ⬝ᵥ (H *ᵥ v) = star μ * (star u ⬝ᵥ (H *ᵥ (U *ᵥ v))) := by
      calc star u ⬝ᵥ (H *ᵥ v)
          = star u ⬝ᵥ ((Uᴴ * H * U) *ᵥ v) := by rw [hU]
        _ = star u ⬝ᵥ (Uᴴ *ᵥ (H *ᵥ (U *ᵥ v))) := by
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        _ = (star u ᵥ* Uᴴ) ⬝ᵥ (H *ᵥ (U *ᵥ v)) :=
            Matrix.dotProduct_mulVec (star u) Uᴴ _
        _ = star (U *ᵥ u) ⬝ᵥ (H *ᵥ (U *ᵥ v)) := by rw [← Matrix.star_mulVec]
        _ = star (μ • u) ⬝ᵥ (H *ᵥ (U *ᵥ v)) := by rw [hUu]
        _ = star μ * (star u ⬝ᵥ (H *ᵥ (U *ᵥ v))) := by
            rw [star_smul, smul_dotProduct, smul_eq_mul]
    rw [h1, ← mul_assoc, hμ_unit, one_mul]
  have hzero : star u ⬝ᵥ (H *ᵥ u) = 0 := by
    have heq : star u ⬝ᵥ (H *ᵥ (U *ᵥ v)) =
        μ * (star u ⬝ᵥ (H *ᵥ v)) + star u ⬝ᵥ (H *ᵥ u) := by
      rw [hUv, Matrix.mulVec_add, dotProduct_add, Matrix.mulVec_smul, dotProduct_smul,
        smul_eq_mul]
    rw [← hinner_eq] at heq
    exact add_eq_left.mp heq.symm
  have hpos_u : 0 < (star u ⬝ᵥ (H *ᵥ u)).re := hH.re_dotProduct_pos hu
  rw [hzero, Complex.zero_re] at hpos_u
  exact lt_irrefl 0 hpos_u

/-- Every operator of Weil weight `w` has trivial index-2 generalized kernel at every `μ : ℂ`. -/
theorem weilWeight_shifted_ker_sq_eq_ker {n : Type*} [Fintype n] [DecidableEq n]
    {F H : Matrix n n ℂ} {q w : ℝ} (hW : HasWeilWeight F H q w)
    (μ : ℂ) (v : n → ℂ) (hsq : ((F - μ • 1) ^ 2) *ᵥ v = 0) :
    (F - μ • 1) *ᵥ v = 0 := by
  let c : ℝ := q ^ (-(w / 2))
  let U : Matrix n n ℂ := (c : ℂ) • F
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hW.1 _).ne'
  have hU : Uᴴ * H * U = H := weilWeight_normalized_isometry hW
  have hshift : U - ((c : ℂ) * μ) • 1 = (c : ℂ) • (F - μ • 1) := by
    simp [U, smul_sub, smul_smul]
  have hsqU : ((U - ((c : ℂ) * μ) • 1) ^ 2) *ᵥ v = 0 := by
    rw [hshift, pow_two, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_two (F - μ • 1),
      Matrix.smul_mulVec, hsq, smul_zero]
  have hkerU := isometry_shifted_ker_sq_eq_ker hW.2.1 hU ((c : ℂ) * μ) v hsqU
  rw [hshift, Matrix.smul_mulVec] at hkerU
  exact (smul_eq_zero.mp hkerU).resolve_left hc_ne

/-- By induction, every operator of Weil weight `w` satisfies `ker((F - μ I)^k) = ker(F - μ I)`
    for all `k ≥ 1`. -/
theorem weilWeight_shifted_ker_pow_eq_ker {n : Type*} [Fintype n] [DecidableEq n]
    {F H : Matrix n n ℂ} {q w : ℝ} (hW : HasWeilWeight F H q w)
    (μ : ℂ) : ∀ (k : ℕ), 1 ≤ k → ∀ (v : n → ℂ),
      ((F - μ • 1) ^ k) *ᵥ v = 0 → (F - μ • 1) *ᵥ v = 0 := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    intro v hv
    cases k with
    | zero => simpa using hv
    | succ m =>
      have hstep : ((F - μ • 1) ^ (m + 1)) *ᵥ ((F - μ • 1) *ᵥ v) = 0 := by
        rw [Matrix.mulVec_mulVec, ← pow_succ]
        exact hv
      have h2 : ((F - μ • 1) ^ 2) *ᵥ v = 0 := by
        have h1 := ih (Nat.succ_pos m) ((F - μ • 1) *ᵥ v) hstep
        rw [pow_two, ← Matrix.mulVec_mulVec]
        exact h1
      exact weilWeight_shifted_ker_sq_eq_ker hW μ v h2

/-- **Weil Purity Kills the Drazin Radical:** any nilpotent radical `(F - μ I) * Q` attached to a
    commuting idempotent `Q` vanishes identically. -/
theorem weilWeight_drazin_radical_zero {n : Type*} [Fintype n] [DecidableEq n]
    {F H Q : Matrix n n ℂ} {q w : ℝ} (hW : HasWeilWeight F H q w)
    (μ : ℂ) (hQ_idem : Q * Q = Q)
    (hcomm : (F - μ • 1) * Q = Q * (F - μ • 1))
    {k : ℕ} (hk : 1 ≤ k) (hnilp : ((F - μ • 1) * Q) ^ k = 0) :
    (F - μ • 1) * Q = 0 := by
  let D : Matrix n n ℂ := F - μ • 1
  have hcommD : D * Q = Q * D := hcomm
  have hpow : ∀ m : ℕ, 1 ≤ m → (D * Q) ^ m = D ^ m * Q := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero => simp
      | succ r =>
        calc (D * Q) ^ (r + 2)
            = (D * Q) ^ (r + 1) * (D * Q) := pow_succ (D * Q) (r + 1)
          _ = (D ^ (r + 1) * Q) * (D * Q) := by rw [ih (Nat.succ_pos r)]
          _ = D ^ (r + 1) * (Q * D) * Q := by simp only [Matrix.mul_assoc]
          _ = D ^ (r + 1) * (D * Q) * Q := by rw [← hcommD]
          _ = (D ^ (r + 1) * D) * (Q * Q) := by simp only [Matrix.mul_assoc]
          _ = D ^ (r + 2) * Q := by rw [hQ_idem, ← pow_succ]
  have hzero_mat : D ^ k * Q = 0 := by rw [← hpow k hk]; exact hnilp
  ext i j
  have hv_pow : D ^ k *ᵥ (Q *ᵥ Pi.single j 1) = 0 := by
    rw [Matrix.mulVec_mulVec, hzero_mat, Matrix.zero_mulVec]
  have hv : D *ᵥ (Q *ᵥ Pi.single j 1) = 0 :=
    weilWeight_shifted_ker_pow_eq_ker hW μ k hk (Q *ᵥ Pi.single j 1) hv_pow
  rw [Matrix.mulVec_mulVec] at hv
  have hcol := congrFun hv i
  simpa [D, Matrix.mulVec_single] using hcol

/-- All higher Drazin curvature spectral jets `W * ((F - μ I) * Q)^j * Q` (`j ≥ 1`) vanish under
    Weil purity. -/
theorem weilWeight_drazin_higher_jets_zero {n : Type*} [Fintype n] [DecidableEq n]
    {F H Q W : Matrix n n ℂ} {q w : ℝ} (hW : HasWeilWeight F H q w)
    (μ : ℂ) (hQ_idem : Q * Q = Q)
    (hcomm : (F - μ • 1) * Q = Q * (F - μ • 1))
    {k : ℕ} (hk : 1 ≤ k) (j : {j : ℕ // 1 ≤ j})
    (hnilp : ((F - μ • 1) * Q) ^ k = 0) :
    W * ((F - μ • 1) * Q) ^ j.1 * Q = 0 := by
  have hrad := weilWeight_drazin_radical_zero hW μ hQ_idem hcomm hk hnilp
  rw [hrad, zero_pow (Nat.ne_of_gt j.property), Matrix.mul_zero, Matrix.zero_mul]

/-! ## 4. Graded Berezinian Superdimension Scaling, Central Pin Sign, & Conjugate Echo Positivity -/

/-- The self-Rankin–Selberg conjugate echo trace is nonnegative real:
    `Tr((F ⊗ F̄)^m) = ‖Tr(F^m)‖²`. -/
theorem rankinSelberg_conj_echo_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    (F : Matrix n n ℂ) (m : ℕ) :
    ((F ⊗ₖ F.map (starRingEnd ℂ)) ^ m).trace = ((‖(F ^ m).trace‖ ^ 2 : ℝ) : ℂ) := by
  rw [kronecker_pow, kronecker_trace]
  have hmap_pow : (F.map (starRingEnd ℂ)) ^ m = (F ^ m).map (starRingEnd ℂ) := by
    induction m with
    | zero =>
      ext i j
      by_cases hij : i = j <;> simp [hij]
    | succ m ih =>
      rw [pow_succ, ih, pow_succ]
      ext i j
      simp [Matrix.mul_apply]
  rw [hmap_pow]
  have htr_map : ((F ^ m).map (starRingEnd ℂ)).trace = (starRingEnd ℂ) (F ^ m).trace := by
    simp [Matrix.trace, Matrix.diag]
  rw [htr_map, Complex.mul_conj, ← Complex.sq_norm]

/-- **Graded Weil–Berezinian Superdimension Scaling:** for graded pure operators `F₀, F₁` of a
    common Weil weight `w`, `log (‖det F₀‖ / ‖det F₁‖) = (w / 2) * (card n₀ - card n₁) * log q`. -/
theorem graded_weilWeight_log_berezinian
    {n₀ n₁ : Type*} [Fintype n₀] [DecidableEq n₀] [Fintype n₁] [DecidableEq n₁]
    {F₀ H₀ : Matrix n₀ n₀ ℂ} {F₁ H₁ : Matrix n₁ n₁ ℂ} {q w : ℝ}
    (hW₀ : HasWeilWeight F₀ H₀ q w) (hW₁ : HasWeilWeight F₁ H₁ q w) :
    Real.log (‖F₀.det‖ / ‖F₁.det‖) =
      w / 2 * ((Fintype.card n₀ : ℝ) - (Fintype.card n₁ : ℝ)) * Real.log q := by
  have hne₀ : ‖F₀.det‖ ≠ 0 := by rw [weilWeight_det_norm hW₀]; exact (Real.rpow_pos_of_pos hW₀.1 _).ne'
  have hne₁ : ‖F₁.det‖ ≠ 0 := by rw [weilWeight_det_norm hW₁]; exact (Real.rpow_pos_of_pos hW₁.1 _).ne'
  rw [Real.log_div hne₀ hne₁, weilWeight_log_det_norm hW₀, weilWeight_log_det_norm hW₁]
  ring

/-- The central sign Berezinian `Ber(-I) = (-1)^(card n₀) / (-1)^(card n₁)`. -/
theorem graded_neg_one_berezinian
    {n₀ n₁ : Type*} [Fintype n₀] [DecidableEq n₀] [Fintype n₁] [DecidableEq n₁] :
    (-(1 : Matrix n₀ n₀ ℂ)).det / (-(1 : Matrix n₁ n₁ ℂ)).det =
      (-1 : ℂ) ^ Fintype.card n₀ / (-1 : ℂ) ^ Fintype.card n₁ := by
  simp [Matrix.det_neg, Matrix.det_one]

/-! ## 5. Logarithmic Weil Weight Character & Graded Frobenius Berezinian Weight Formula -/

/-- The logarithmic Weil weight character `w_q(α) = 2 * log ‖α‖ / log q`. -/
def weilWeightChar (q : ℝ) (α : ℂ) : ℝ :=
  2 * Real.log ‖α‖ / Real.log q

/-- Additivity of the logarithmic Weil weight character on nonzero complex eigenvalues. -/
theorem weilWeightChar_mul {q : ℝ} {α₁ α₂ : ℂ} (h₁ : α₁ ≠ 0) (h₂ : α₂ ≠ 0) :
    weilWeightChar q (α₁ * α₂) = weilWeightChar q α₁ + weilWeightChar q α₂ := by
  unfold weilWeightChar
  rw [norm_mul, Real.log_mul (norm_ne_zero_iff.mpr h₁) (norm_ne_zero_iff.mpr h₂)]
  ring

/-- Power law for the logarithmic Weil weight character: `w_q(α^m) = m * w_q(α)`. -/
theorem weilWeightChar_pow {q : ℝ} {α : ℂ} (m : ℕ) :
    weilWeightChar q (α ^ m) = (m : ℝ) * weilWeightChar q α := by
  unfold weilWeightChar
  rw [norm_pow, Real.log_pow]
  ring

/-- Every eigenvalue of a Weil-weight-`w` operator (`q > 0`, `q ≠ 1`) has character `w_q(α) = w`. -/
theorem weilWeightChar_of_eigenpair {n : Type*} [Fintype n] [DecidableEq n]
    {F H : Matrix n n ℂ} {q w : ℝ} (hW : HasWeilWeight F H q w) (hq1 : q ≠ 1)
    {α : ℂ} {v : n → ℂ} (hv : v ≠ 0) (heig : F *ᵥ v = α • v) :
    weilWeightChar q α = w := by
  have hlog_ne : Real.log q ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hW.1 hq1
  unfold weilWeightChar
  rw [weilWeight_eigenvalue_norm hW hv heig, Real.log_rpow hW.1]
  field_simp [hlog_ne]

/-- Critical-line characterization for `p^s` (`p > 1`): `w_p(p^s) = 1 ↔ Re(s) = 1/2`. -/
theorem weilWeightChar_cpow_iff {p : ℝ} (hp : 1 < p) (s : ℂ) :
    weilWeightChar p ((p : ℂ) ^ s) = 1 ↔ s.re = 1 / 2 := by
  have hp_pos : 0 < p := lt_trans zero_lt_one hp
  have hlog_ne : Real.log p ≠ 0 := (Real.log_pos hp).ne'
  unfold weilWeightChar
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hp_pos, Real.log_rpow hp_pos]
  field_simp [hlog_ne]

/-- Critical-line characterization for `p^(-s)` (`p > 1`): `w_p(p^(-s)) = -1 ↔ Re(s) = 1/2`. -/
theorem weilWeightChar_neg_cpow_iff {p : ℝ} (hp : 1 < p) (s : ℂ) :
    weilWeightChar p ((p : ℂ) ^ (-s)) = -1 ↔ s.re = 1 / 2 := by
  have hp_pos : 0 < p := lt_trans zero_lt_one hp
  have hlog_ne : Real.log p ≠ 0 := (Real.log_pos hp).ne'
  unfold weilWeightChar
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hp_pos, Complex.neg_re, Real.log_rpow hp_pos]
  field_simp [hlog_ne]
  constructor <;> intro h <;> linarith

/-- Critical-line characterization for `p^(1-s)` (`p > 1`): `w_p(p^(1-s)) = 1 ↔ Re(s) = 1/2`. -/
theorem weilWeightChar_one_sub_cpow_iff {p : ℝ} (hp : 1 < p) (s : ℂ) :
    weilWeightChar p ((p : ℂ) ^ (1 - s)) = 1 ↔ s.re = 1 / 2 := by
  have hp_pos : 0 < p := lt_trans zero_lt_one hp
  have hlog_ne : Real.log p ≠ 0 := (Real.log_pos hp).ne'
  unfold weilWeightChar
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hp_pos, Complex.sub_re, Complex.one_re,
    Real.log_rpow hp_pos]
  field_simp [hlog_ne]
  constructor <;> intro h <;> linarith

/-- **Graded Frobenius Berezinian Weight Formula:** for any graded operator pair `(T₀, T₁)` whose
    determinants equal products of nonzero eigenvalues `α, β`,
    `log (‖det T₀‖ / ‖det T₁‖) = (log q / 2) * (∑ w_q(α_i) - ∑ w_q(β_j))`. -/
theorem graded_frobenius_log_berezinian_eq_weight_sum
    {n₀ n₁ : Type*} [Fintype n₀] [DecidableEq n₀] [Fintype n₁] [DecidableEq n₁]
    (T₀ : Matrix n₀ n₀ ℂ) (T₁ : Matrix n₁ n₁ ℂ)
    (α : n₀ → ℂ) (β : n₁ → ℂ)
    (hdet₀ : T₀.det = ∏ i : n₀, α i) (hdet₁ : T₁.det = ∏ j : n₁, β j)
    (hα : ∀ i : n₀, α i ≠ 0) (hβ : ∀ j : n₁, β j ≠ 0)
    {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) :
    Real.log (‖T₀.det‖ / ‖T₁.det‖) =
      Real.log q / 2 *
        ((∑ i : n₀, weilWeightChar q (α i)) - ∑ j : n₁, weilWeightChar q (β j)) := by
  have hlog_ne : Real.log q ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hq hq1
  have hprod_ne₀ : ‖T₀.det‖ ≠ 0 := by
    rw [hdet₀, norm_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => norm_ne_zero_iff.mpr (hα i)
  have hprod_ne₁ : ‖T₁.det‖ ≠ 0 := by
    rw [hdet₁, norm_prod]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => norm_ne_zero_iff.mpr (hβ j)
  rw [Real.log_div hprod_ne₀ hprod_ne₁, hdet₀, hdet₁, norm_prod, norm_prod,
    Real.log_prod (fun i _ => norm_ne_zero_iff.mpr (hα i)),
    Real.log_prod (fun j _ => norm_ne_zero_iff.mpr (hβ j))]
  unfold weilWeightChar
  simp only [← Finset.sum_div, ← Finset.mul_sum]
  field_simp [hlog_ne]

private lemma det_units_conj {n : Type*} [Fintype n] [DecidableEq n]
    (U : (Matrix n n ℂ)ˣ) (M : Matrix n n ℂ) :
    ((U : Matrix n n ℂ) * M * ((U⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)).det = M.det := by
  rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm (U : Matrix n n ℂ).det]
  have h1 : (U : Matrix n n ℂ).det * ((U⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ).det = 1 := by
    rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
  rw [h1, one_mul]

/-- Diagonalizable specialization of `graded_frobenius_log_berezinian_eq_weight_sum`. -/
theorem graded_diagonalizable_frobenius_log_berezinian
    {n₀ n₁ : Type*} [Fintype n₀] [DecidableEq n₀] [Fintype n₁] [DecidableEq n₁]
    (T₀ : Matrix n₀ n₀ ℂ) (T₁ : Matrix n₁ n₁ ℂ)
    (U₀ : (Matrix n₀ n₀ ℂ)ˣ) (U₁ : (Matrix n₁ n₁ ℂ)ˣ)
    (α : n₀ → ℂ) (β : n₁ → ℂ)
    (hT₀ : T₀ = (U₀ : Matrix n₀ n₀ ℂ) * Matrix.diagonal α *
      ((U₀⁻¹ : (Matrix n₀ n₀ ℂ)ˣ) : Matrix n₀ n₀ ℂ))
    (hT₁ : T₁ = (U₁ : Matrix n₁ n₁ ℂ) * Matrix.diagonal β *
      ((U₁⁻¹ : (Matrix n₁ n₁ ℂ)ˣ) : Matrix n₁ n₁ ℂ))
    (hα : ∀ i : n₀, α i ≠ 0) (hβ : ∀ j : n₁, β j ≠ 0)
    {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) :
    Real.log (‖T₀.det‖ / ‖T₁.det‖) =
      Real.log q / 2 *
        ((∑ i : n₀, weilWeightChar q (α i)) - ∑ j : n₁, weilWeightChar q (β j)) := by
  refine graded_frobenius_log_berezinian_eq_weight_sum T₀ T₁ α β ?_ ?_ hα hβ hq hq1
  · rw [hT₀, det_units_conj, Matrix.det_diagonal]
  · rw [hT₁, det_units_conj, Matrix.det_diagonal]

end

end InfoGeometry.Canonical.ArtinSatakeWeilWeightAdelicDrazinBridge
