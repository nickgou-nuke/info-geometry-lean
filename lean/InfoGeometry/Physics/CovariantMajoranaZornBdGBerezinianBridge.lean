/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Basic.Complex.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Covariant Real Majorana `Cl(3,1)`–Zorn–BdG–Berezinian Bridge

Finite-dimensional algebraic and kinematic owner theorem connecting three pillars:

1. **Real Majorana `Cl(3,1)` representation & `so(3,1) ↪ sp(4, ℝ)`:**
   - Signature `η = (-1, +1, +1, +1)` with purely real `4 × 4` gamma matrices `majGamma μ`.
   - Exact Clifford relations `{majGamma μ, majGamma ν} = 2 η_μ δ_{μν} I₄`.
   - Charge conjugation `majC = majGamma 0` satisfying `majC² = -I₄`, `majCᵀ = -majC`,
     and `majC * majGamma μ * (-majC) = -(majGamma μ)ᵀ`.
   - Chirality `majGamma5 = majGamma 0 * majGamma 1 * majGamma 2 * majGamma 3` satisfying
     `majGamma5² = -I₄` and `{majGamma5, majGamma μ} = 0`.
   - Lorentz spin generators `majLorentz μ ν = (1/4)(majGamma μ * majGamma ν - majGamma ν * majGamma μ)`
     lying in `sp(4, ℝ)` (`(majLorentz μ ν)ᵀ * majC + majC * majLorentz μ ν = 0`).
2. **Zorn–Schur–Berezinian BdG compatibility:**
   - Split-octonion Zorn field `(a, b, v, w)` with norm `zornNorm Z = a * b - v · w`.
   - Exact factorization `zornNorm Z = bdgSchurFromZorn Z * b` (`b ≠ 0`) and
     `bdgSchurFromZorn Z / b = zornNorm Z / b²`.
3. **Orthogonal 3-channel Weyl-gauge / traceless-dilation / central-volume split:**
   - Every `X : Matrix n n ℂ` decomposes uniquely into skew-Hermitian unitary Weyl gauge
     `weylGaugePart X`, traceless Hermitian orthogonal dilation `tracelessDilationPart X`,
     and central Weyl volume `centralVolumePart X`, mutually orthogonal under the real
     Hilbert–Schmidt inner product `Re Tr(Aᴴ B)`.

Scope note: This module proves exact finite-dimensional algebraic/kinematic compatibility only;
physical nuclear dynamics, self-consistent RHB convergence, and continuum QFT/CFT are explicitly
separated from this theorem.
-/

noncomputable section

namespace InfoGeometry.Physics.CovariantMajoranaZornBdGBerezinianBridge

open scoped Matrix BigOperators

/-! ## 1. Real Majorana `Cl(3,1)` & `so(3,1) ↪ sp(4, ℝ)` -/

/-- Minkowski metric signature `(-1, +1, +1, +1)` for real Majorana `Cl(3,1)`. -/
def majEta : Fin 4 → ℝ
  | 0 => -1
  | 1 => 1
  | 2 => 1
  | 3 => 1

/-- Purely real `4 × 4` Majorana gamma matrices realizing `Cl(3,1)`. -/
def majGamma : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ
  | 0 => !![0, 0, 1, 0;
            0, 0, 0, 1;
            -1, 0, 0, 0;
            0, -1, 0, 0]
  | 1 => !![0, 0, 0, 1;
            0, 0, 1, 0;
            0, 1, 0, 0;
            1, 0, 0, 0]
  | 2 => !![0, 0, 1, 0;
            0, 0, 0, -1;
            1, 0, 0, 0;
            0, -1, 0, 0]
  | 3 => !![1, 0, 0, 0;
            0, 1, 0, 0;
            0, 0, -1, 0;
            0, 0, 0, -1]

def majGammaOne : Matrix (Fin 4) (Fin 4) ℝ := majGamma 1
def majGammaTwo : Matrix (Fin 4) (Fin 4) ℝ := majGamma 2

/-- Real Majorana charge-conjugation matrix `C = γ⁰`. -/
def majC : Matrix (Fin 4) (Fin 4) ℝ := majGamma 0

/-- Real Majorana chirality matrix `γ⁵ = γ⁰ γ¹ γ² γ³`. -/
def majGamma5 : Matrix (Fin 4) (Fin 4) ℝ :=
  majGamma 0 * majGamma 1 * majGamma 2 * majGamma 3

/-- Lorentz spinor generator `M^{μν} = (1/4) [γ^μ, γ^ν]`. -/
def majLorentz (μ ν : Fin 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / 4 : ℝ) • (majGamma μ * majGamma ν - majGamma ν * majGamma μ)

/-- Exact real Majorana `Cl(3,1)` anticommutation relations `{γ^μ, γ^ν} = 2 η^{μν} I₄`. -/
theorem majGamma_anticomm (μ ν : Fin 4) :
    majGamma μ * majGamma ν + majGamma ν * majGamma μ =
      (if μ = ν then (2 * majEta μ) else 0) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  ext i j
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, Fin.sum_univ_four]
  fin_cases μ <;> fin_cases ν <;> fin_cases i <;> fin_cases j <;>
    simp [majGamma, majEta] <;> norm_num

/-- The real Majorana representation is genuinely noncommutative: two spatial
gamma matrices have a nonzero commutator. -/
theorem majGamma_one_two_noncommute :
    majGammaOne * majGammaTwo ≠ majGammaTwo * majGammaOne := by
  intro h
  have hentry := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 0 1) h
  norm_num [majGammaOne, majGammaTwo, majGamma, Matrix.mul_apply,
    Fin.sum_univ_four] at hentry

/-- `C² = -I₄`. -/
theorem majC_sq : majC * majC = -(1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [majC, majGamma, Matrix.mul_apply, Fin.sum_univ_four]

/-- `Cᵀ = -C`. -/
theorem majC_transpose : majCᵀ = -majC := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [majC, majGamma]

/-- Majorana charge-conjugation law `C γ^μ (-C) = -(γ^μ)ᵀ`. -/
theorem majC_conj_gamma (μ : Fin 4) :
    majC * majGamma μ * (-majC) = -(majGamma μ)ᵀ := by
  ext i j
  fin_cases μ <;> fin_cases i <;> fin_cases j <;>
    simp [majC, majGamma, Matrix.mul_apply, Fin.sum_univ_four]

/-- Explicit matrix form of `γ⁵ = τ₁ ⊗ ε`. -/
theorem majGamma5_eq :
    majGamma5 = !![0, 0, 0, 1;
                   0, 0, -1, 0;
                   0, 1, 0, 0;
                   -1, 0, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [majGamma5, majGamma, Matrix.mul_apply, Fin.sum_univ_four]

/-- `(γ⁵)² = -I₄`. -/
theorem majGamma5_sq : majGamma5 * majGamma5 = -(1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  rw [majGamma5_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four]

/-- `{γ⁵, γ^μ} = 0` for all `μ : Fin 4`. -/
theorem majGamma5_anticomm (μ : Fin 4) :
    majGamma5 * majGamma μ + majGamma μ * majGamma5 = 0 := by
  rw [majGamma5_eq]
  ext i j
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply, Fin.sum_univ_four]
  fin_cases μ <;> fin_cases i <;> fin_cases j <;>
    simp [majGamma]

/-- `so(3,1) ↪ sp(4, ℝ)` symplecticity: `(M^{μν})ᵀ C + C M^{μν} = 0`. -/
theorem majLorentz_symplectic (μ ν : Fin 4) :
    (majLorentz μ ν)ᵀ * majC + majC * majLorentz μ ν = 0 := by
  have hskew : ∀ a b : Fin 4,
      (majGamma a * majGamma b - majGamma b * majGamma a)ᵀ * majC +
        majC * (majGamma a * majGamma b - majGamma b * majGamma a) = 0 := by
    intro a b
    have hconj : ∀ μ : Fin 4, majC * majGamma μ = -(majGamma μ)ᵀ * majC := by
      intro μ
      have h := majC_conj_gamma μ
      have hc := congrArg (fun M => M * majC) h
      simp only [mul_assoc, neg_mul, majC_sq, neg_neg, mul_one] at hc
      simpa [neg_mul] using hc
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
      sub_mul, mul_sub, ← mul_assoc majC, hconj a, ← mul_assoc majC, hconj b]
    simp only [neg_mul, mul_assoc, hconj b, hconj a, mul_neg, neg_neg]
    abel
  unfold majLorentz
  rw [Matrix.transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, hskew μ ν, smul_zero]

/-! ## 2. Zorn–Schur–Berezinian BdG Compatibility -/

/-- Zorn vector–matrix field `(a, b, v, w)` over a commutative ring `R`. -/
structure ZornField (R : Type*) where
  a : R
  b : R
  v : Fin 3 → R
  w : Fin 3 → R

instance {R : Type*} [Zero R] : Inhabited (ZornField R) :=
  ⟨{ a := 0, b := 0, v := fun _ => 0, w := fun _ => 0 }⟩

/-- A concrete zero Zorn element over the coefficient field used by the
finite-dimensional bridge; this certifies that the carrier is inhabited. -/
def zornFieldZero : ZornField ℝ :=
  { a := 0, b := 0, v := fun _ => 0, w := fun _ => 0 }

/-- Pairing `v · w = ∑ i, v i * w i`. -/
def zornDot {R : Type*} [CommRing R] (v w : Fin 3 → R) : R :=
  ∑ i : Fin 3, v i * w i

/-- Zorn split-octonion norm `N(Z) = a * b - v · w`. -/
def zornNorm {R : Type*} [CommRing R] (Z : ZornField R) : R :=
  Z.a * Z.b - zornDot Z.v Z.w

/-- BdG Schur complement associated with a Zorn field: `S(Z) = a - (v · w) / b`. -/
def bdgSchurFromZorn {F : Type*} [Field F] (Z : ZornField F) : F :=
  Z.a - zornDot Z.v Z.w / Z.b

/-- Exact Zorn–Schur factorization `N(Z) = S(Z) * b` whenever `b ≠ 0`. -/
theorem zornNorm_eq_bdgSchur_mul {F : Type*} [Field F] (Z : ZornField F) (hb : Z.b ≠ 0) :
    zornNorm Z = bdgSchurFromZorn Z * Z.b := by
  unfold zornNorm bdgSchurFromZorn
  rw [sub_mul, div_mul_cancel₀ _ hb]

/-- Exact Zorn–Berezinian identity `S(Z) / b = N(Z) / b²` whenever `b ≠ 0`. -/
theorem zorn_berezinian_eq_norm_div_sq {F : Type*} [Field F] (Z : ZornField F) (hb : Z.b ≠ 0) :
    bdgSchurFromZorn Z / Z.b = zornNorm Z / (Z.b ^ 2) := by
  have h := zornNorm_eq_bdgSchur_mul Z hb
  rw [h, sq, div_mul_eq_div_div, mul_div_cancel_right₀ _ hb]

/-! ## 3. Orthogonal 3-Channel Weyl-Gauge / Traceless-Dilation / Central-Volume Split -/

section OrthogonalThreeChannel

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Real Hilbert–Schmidt inner product `Re Tr(Aᴴ B)`. -/
def hsInnerRe (A B : Matrix n n ℂ) : ℝ :=
  (Matrix.trace (Aᴴ * B)).re

/-- Skew-Hermitian unitary Weyl-gauge component `(X - Xᴴ) / 2`. -/
def weylGaugePart (X : Matrix n n ℂ) : Matrix n n ℂ :=
  ((1 / 2 : ℂ)) • (X - Xᴴ)

/-- Hermitian symmetric component `(X + Xᴴ) / 2`. -/
def hermPart (X : Matrix n n ℂ) : Matrix n n ℂ :=
  ((1 / 2 : ℂ)) • (X + Xᴴ)

/-- Central Weyl volume component `(Tr(hermPart X) / |n|) • I`. -/
def centralVolumePart (X : Matrix n n ℂ) : Matrix n n ℂ :=
  (Matrix.trace (hermPart X) / (Fintype.card n : ℂ)) • (1 : Matrix n n ℂ)

/-- Traceless Hermitian orthogonal dilation component `hermPart X - centralVolumePart X`. -/
def tracelessDilationPart (X : Matrix n n ℂ) : Matrix n n ℂ :=
  hermPart X - centralVolumePart X

/-- Exact additive 3-channel decomposition `X = gauge + dilation + central`. -/
theorem three_channel_decomp (X : Matrix n n ℂ) :
    X = weylGaugePart X + tracelessDilationPart X + centralVolumePart X := by
  unfold tracelessDilationPart
  rw [add_assoc, sub_add_cancel]
  unfold weylGaugePart hermPart
  rw [← smul_add]
  have h : (X - Xᴴ) + (X + Xᴴ) = (2 : ℂ) • X := by
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [h, smul_smul]
  norm_num

omit [Fintype n] [DecidableEq n] in
/-- `weylGaugePart X` is skew-Hermitian. -/
theorem weylGaugePart_skew (X : Matrix n n ℂ) :
    (weylGaugePart X)ᴴ = -weylGaugePart X := by
  unfold weylGaugePart
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose]
  have hhalf : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by simp
  rw [hhalf, ← smul_neg, neg_sub]

omit [Fintype n] [DecidableEq n] in
/-- `hermPart X` is Hermitian. -/
theorem hermPart_herm (X : Matrix n n ℂ) :
    (hermPart X)ᴴ = hermPart X := by
  unfold hermPart
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose]
  have hhalf : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by simp
  rw [hhalf, add_comm]

omit [DecidableEq n] in
/-- The trace of a Hermitian matrix is purely real (`star (Tr H) = Tr H`). -/
private lemma trace_herm_conj (H : Matrix n n ℂ) (hH : Hᴴ = H) :
    star (Matrix.trace H) = Matrix.trace H := by
  rw [← Matrix.trace_conjTranspose, hH]

/-- `centralVolumePart X` is Hermitian. -/
theorem centralVolumePart_herm (X : Matrix n n ℂ) :
    (centralVolumePart X)ᴴ = centralVolumePart X := by
  unfold centralVolumePart
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
  congr 1
  rw [star_div₀, trace_herm_conj (hermPart X) (hermPart_herm X)]
  simp

/-- `tracelessDilationPart X` is Hermitian. -/
theorem tracelessDilationPart_herm (X : Matrix n n ℂ) :
    (tracelessDilationPart X)ᴴ = tracelessDilationPart X := by
  unfold tracelessDilationPart
  rw [Matrix.conjTranspose_sub, hermPart_herm, centralVolumePart_herm]

omit [DecidableEq n] in
/-- For any skew-Hermitian `A` and Hermitian `B`, `Re Tr(Aᴴ B) = 0`. -/
private lemma hsInnerRe_skew_herm_zero (A B : Matrix n n ℂ)
    (hA : Aᴴ = -A) (hB : Bᴴ = B) :
    hsInnerRe A B = 0 := by
  unfold hsInnerRe
  have hconj : star (Matrix.trace (Aᴴ * B)) = -Matrix.trace (Aᴴ * B) := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hB, Matrix.trace_mul_comm B A, hA,
      Matrix.neg_mul, Matrix.trace_neg, neg_neg]
  have hre : (Matrix.trace (Aᴴ * B)).re = -(Matrix.trace (Aᴴ * B)).re := by
    have := congrArg Complex.re hconj
    simpa [Complex.star_def, Complex.conj_re] using this
  exact (add_self_eq_zero.mp ((eq_neg_iff_add_eq_zero).mp hre))

/-- The real trace of `weylGaugePart X` vanishes. -/
theorem trace_weylGaugePart_re_zero (X : Matrix n n ℂ) :
    (Matrix.trace (weylGaugePart X)).re = 0 := by
  have h := hsInnerRe_skew_herm_zero (weylGaugePart X) (1 : Matrix n n ℂ)
    (weylGaugePart_skew X) Matrix.conjTranspose_one
  unfold hsInnerRe at h
  rw [mul_one, Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re] at h
  exact h

/-- `centralVolumePart X` recovers `Tr(hermPart X)` when `n` is nonempty. -/
theorem trace_centralVolumePart (X : Matrix n n ℂ) (hn : Fintype.card n ≠ 0) :
    Matrix.trace (centralVolumePart X) = Matrix.trace (hermPart X) := by
  unfold centralVolumePart
  rw [Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
  have hc : (Fintype.card n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  exact div_mul_cancel₀ _ hc

/-- `tracelessDilationPart X` has identically zero trace when `n` is nonempty. -/
theorem trace_tracelessDilationPart_zero (X : Matrix n n ℂ) (hn : Fintype.card n ≠ 0) :
    Matrix.trace (tracelessDilationPart X) = 0 := by
  unfold tracelessDilationPart
  rw [Matrix.trace_sub, trace_centralVolumePart X hn, sub_self]

/-- Mutual orthogonality: Weyl gauge ⊥ traceless dilation. -/
theorem hsInner_re_gauge_dilation_zero (X : Matrix n n ℂ) :
    hsInnerRe (weylGaugePart X) (tracelessDilationPart X) = 0 :=
  hsInnerRe_skew_herm_zero _ _ (weylGaugePart_skew X) (tracelessDilationPart_herm X)

/-- Mutual orthogonality: Weyl gauge ⊥ central volume. -/
theorem hsInner_re_gauge_central_zero (X : Matrix n n ℂ) :
    hsInnerRe (weylGaugePart X) (centralVolumePart X) = 0 :=
  hsInnerRe_skew_herm_zero _ _ (weylGaugePart_skew X) (centralVolumePart_herm X)

/-- Mutual orthogonality: traceless dilation ⊥ central volume. -/
theorem hsInner_re_dilation_central_zero (X : Matrix n n ℂ) (hn : Fintype.card n ≠ 0) :
    hsInnerRe (tracelessDilationPart X) (centralVolumePart X) = 0 := by
  unfold hsInnerRe
  rw [tracelessDilationPart_herm X]
  unfold centralVolumePart
  rw [Matrix.mul_smul, mul_one, Matrix.trace_smul, trace_tracelessDilationPart_zero X hn,
    smul_zero, Complex.zero_re]

end OrthogonalThreeChannel

/-! ## 4. Master Finite-Dimensional Compatibility Theorem -/

/-- **Covariant Majorana–Zorn–BdG–Berezinian Bridge Theorem:**
    unifies real Majorana `Cl(3,1)` & `sp(4, ℝ)` Lorentz generators, Zorn–Schur–Berezinian
    factorization, and the mutually orthogonal 3-channel Weyl-gauge / traceless-dilation /
    central-volume decomposition. -/
theorem covariant_majorana_zorn_bdg_berezinian_bridge
    {F n : Type*} [Field F] [Fintype n] [DecidableEq n] (hn : Fintype.card n ≠ 0)
    (μ ν : Fin 4) (Z : ZornField F) (hb : Z.b ≠ 0) (X : Matrix n n ℂ) :
    (majGamma μ * majGamma ν + majGamma ν * majGamma μ =
      (if μ = ν then (2 * majEta μ) else 0) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) ∧
    ((majLorentz μ ν)ᵀ * majC + majC * majLorentz μ ν = 0) ∧
    (zornNorm Z = bdgSchurFromZorn Z * Z.b) ∧
    (bdgSchurFromZorn Z / Z.b = zornNorm Z / (Z.b ^ 2)) ∧
    (X = weylGaugePart X + tracelessDilationPart X + centralVolumePart X) ∧
    (Matrix.trace (tracelessDilationPart X) = 0) ∧
    (hsInnerRe (weylGaugePart X) (tracelessDilationPart X) = 0) ∧
    (hsInnerRe (weylGaugePart X) (centralVolumePart X) = 0) ∧
    (hsInnerRe (tracelessDilationPart X) (centralVolumePart X) = 0) :=
  ⟨majGamma_anticomm μ ν,
   majLorentz_symplectic μ ν,
   zornNorm_eq_bdgSchur_mul Z hb,
   zorn_berezinian_eq_norm_div_sq Z hb,
   three_channel_decomp X,
   trace_tracelessDilationPart_zero X hn,
   hsInner_re_gauge_dilation_zero X,
   hsInner_re_gauge_central_zero X,
   hsInner_re_dilation_central_zero X hn⟩

end InfoGeometry.Physics.CovariantMajoranaZornBdGBerezinianBridge
