/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import InfoGeometry.NCG.NoncommutativeOperatorMonotoneMetric

/-!
# Noncommutative SLD Positivity, Complex Uhlmann Submersion, Heisenberg–Lax Flow, and Abstract Noncommutative Derivations

Genuine noncommutative operator-geometry closure with **no diagonal, scalar, or commutative
surrogates**:

1. **General Noncommutative SLD Quantum Fisher Positivity (`Matrix n n ℂ`):**
   Proves `1/2 Tr((A Aᴴ) {L, L}) = Tr((L A)ᴴ (L A))` for arbitrary complex matrix
   purifications `A` and arbitrary Hermitian SLD operators `Lᴴ = L` (reusing
   `InfoGeometry.NCG.OperatorMetric.jordan`), establishes `0 ≤ Re (sldFisherInner ...)` and
   its exact zero-locus characterization `L * A = 0` without diagonalization, and exhibits a
   strictly noncommuting `2 × 2` complex witness `(ncWitnessA, ncWitnessL)`.
2. **Complex Uhlmann Purification Submersion `GL(n, ℂ) → Herm⁺_n`:**
   Proves right-unitary invariance of `uhlmannProj A := A * Aᴴ`, skew-Hermitian Killing
   symmetry of the real Hilbert–Schmidt metric, exact horizontality `L A ⊥ A Ω` (`Lᴴ = L`,
   `Ωᴴ = -Ω`), Lyapunov pushforward `dΠ_A(L A) = {Π(A), L}`, horizontal isometry to SLD
   Quantum Fisher Information, and entrywise `HasDerivAt` for Uhlmann geodesics.
3. **Heisenberg Unitary Evolution, Matrix Lax / Euler–Arnold Flow, & Infinite Spectral Casimirs:**
   Proves `Tr(M^k [M, Ω]) = 0` for all `k : ℕ`, derives conservation `(d/dt) Tr(M(t)^k) = 0`
   along arbitrary noncommutative Lax equations, proves energy conservation
   `(d/dt) Tr(Ω(t) I(Ω(t))) = 0` for symmetric inertia operators `I` on `Matrix n n ℂ`, and
   proves unitarity and Lax evolution `d/dt (U(t)ᴴ A₀ U(t)) = [A(t), i H]` for
   `NormedSpace.exp (t • (i • H))`.
4. **Abstract Noncommutative Derivations & Dirac Gauge Covariance (`[Ring A] [Algebra R A]`):**
   Constructs `NCDerivation R A` satisfying the two-sided Leibniz law on arbitrary
   noncommutative rings, proves the Lie bracket Jacobi law, proves that every element of the
   state centralizer `modularCentralizer ω` induces a noncommutative Killing derivation for both
   `ω` and the noncommutative GNS bilinear form `ω(x y)`, and proves algebraic covariance of
   `D + U [D, U⁻¹]` and `(D + U [D, U⁻¹])^2 = U D^2 U⁻¹`.
-/

namespace InfoGeometry.NCG.NoncommutativeUhlmannSLDLaxClosure

open Matrix
open scoped BigOperators
open InfoGeometry.NCG.OperatorMetric

/-! ## Section 1: Genuine Noncommutative SLD Quantum Fisher Positivity -/

section NoncommutativeSLDPositivity

private lemma re_half_add_self (z : ℂ) : ((1 / 2 : ℂ) * (z + z)).re = z.re := by
  have h : (1 / 2 : ℂ) * (z + z) = z := by ring
  rw [h]

private lemma re_sum_nonneg {α : Type*} (s : Finset α) (f : α → ℝ) (hf : ∀ x ∈ s, 0 ≤ f x) :
    0 ≤ ∑ x ∈ s, f x :=
  Finset.sum_nonneg hf

private lemma re_half_add_conj (z : ℂ) : ((1 / 2 : ℂ) * (z + star z)).re = z.re := by
  have hdiv : ((1 / 2 : ℂ) * ((z.re + z.re : ℝ) : ℂ)).re = (1 / 2 : ℝ) * (z.re + z.re) := by
    simp only [one_div, Complex.mul_re, Complex.inv_re, Complex.re_ofNat, Complex.im_ofNat,
      Complex.normSq_ofNat, Complex.inv_im, neg_zero, zero_div, zero_mul, sub_zero,
      Complex.ofReal_re]
    ring
  have h1 : (1 / 2 : ℂ) * (z + (starRingEnd ℂ) z) =
      (1 / 2 : ℂ) * (((z.re + z.re : ℝ) : ℂ)) := by
    have hz : (z + (starRingEnd ℂ) z).re = z.re + z.re := by
      simp only [Complex.add_re, Complex.conj_re]
    have him : (z + (starRingEnd ℂ) z).im = 0 := by
      simp only [Complex.add_im, Complex.conj_im, add_neg_cancel]
    congr 1
    apply Complex.ext
    · simp [hz]
    · simp [him]
  have hr : ((1 / 2 : ℂ) * (z + (starRingEnd ℂ) z)).re = (1 / 2 : ℝ) * (z.re + z.re) := by
    rw [h1, hdiv]
  have hr2 : (1 / 2 : ℝ) * (z.re + z.re) = z.re := by ring
  simpa only [Complex.star_def] using hr.trans hr2

private lemma re_conj_mul_self (z : ℂ) : (star z * z).re = Complex.normSq z := by
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.normSq_apply]
  ring

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- **Noncommutative SLD–Hilbert–Schmidt Square Identity:**
For any purification `A : Matrix n n ℂ` (`ρ = A * Aᴴ`) and any Hermitian operator `L` (`Lᴴ = L`),
the noncommutative SLD quadratic form equals the Hilbert–Schmidt norm squared of `L * A`:
`(1 / 2) * Tr((A * Aᴴ) * {L, L}) = Tr((L * A)ᴴ * (L * A))`. -/
theorem noncomm_sldFisher_eq_hilbertSchmidt_sq
    (A L : Matrix n n ℂ) (hL : Lᴴ = L) :
    (1 / 2 : ℂ) * Matrix.trace ((A * Aᴴ) * jordan L L) =
      Matrix.trace ((L * A)ᴴ * (L * A)) := by
  dsimp [jordan]
  have hJ : L * L + L * L = (2 : ℂ) • (L * L) := by
    rw [two_smul]
  have hmul : (1 / 2 : ℂ) * Matrix.trace ((A * Aᴴ) * (L * L + L * L)) =
      Matrix.trace ((A * Aᴴ) * (L * L)) := by
    rw [hJ, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ← mul_assoc]
    norm_num
  have hcyc : Matrix.trace ((A * Aᴴ) * (L * L)) = Matrix.trace ((L * A)ᴴ * (L * A)) := by
    calc
      Matrix.trace ((A * Aᴴ) * (L * L))
          = Matrix.trace ((A * Aᴴ * L) * L) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace (L * (A * Aᴴ * L)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((L * A) * (Aᴴ * L)) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((Aᴴ * L) * (L * A)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((L * A)ᴴ * (L * A)) := by
        rw [Matrix.conjTranspose_mul, hL]
  exact hmul.trans hcyc

omit [DecidableEq n] in
/-- Explicit coordinate formula for `Re Tr(Xᴴ * X) = ∑ᵢ ∑ⱼ ‖Xᵢⱼ‖²`. -/
theorem trace_conjTranspose_mul_self_re_eq_sum_normSq (X : Matrix n n ℂ) :
    (Matrix.trace (Xᴴ * X)).re = ∑ i : n, ∑ j : n, Complex.normSq (X j i) := by
  change (∑ i : n, (Xᴴ * X) i i).re = _
  simp only [Complex.re_sum, Matrix.mul_apply, Matrix.conjTranspose_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  exact re_conj_mul_self (X j i)

omit [DecidableEq n] in
/-- **Genuine Noncommutative SLD Positivity (Zero Diagonal Surrogates):**
For EVERY complex matrix `A : Matrix n n ℂ` (`ρ = A * Aᴴ`) and EVERY Hermitian `L` (`Lᴴ = L`),
`0 ≤ ((1 / 2) * Tr((A * Aᴴ) * {L, L})).re`. -/
theorem noncomm_sldFisher_nonneg
    (A L : Matrix n n ℂ) (hL : Lᴴ = L) :
    0 ≤ ((1 / 2 : ℂ) * Matrix.trace ((A * Aᴴ) * jordan L L)).re := by
  rw [noncomm_sldFisher_eq_hilbertSchmidt_sq A L hL,
    trace_conjTranspose_mul_self_re_eq_sum_normSq (L * A)]
  refine Finset.sum_nonneg fun i _ => ?_
  refine Finset.sum_nonneg fun j _ => ?_
  exact Complex.normSq_nonneg _

omit [DecidableEq n] in
/-- Exact vanishing characterization: `Re g_{A Aᴴ}(L, L) = 0 ↔ L * A = 0`. -/
theorem noncomm_sldFisher_eq_zero_iff
    (A L : Matrix n n ℂ) (hL : Lᴴ = L) :
    ((1 / 2 : ℂ) * Matrix.trace ((A * Aᴴ) * jordan L L)).re = 0 ↔ L * A = 0 := by
  rw [noncomm_sldFisher_eq_hilbertSchmidt_sq A L hL,
    trace_conjTranspose_mul_self_re_eq_sum_normSq (L * A)]
  constructor
  · intro hsum
    ext j i
    have hinner : ∑ k : n, Complex.normSq ((L * A) k i) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
        Finset.sum_nonneg fun m _ => Complex.normSq_nonneg _)).mp hsum i (Finset.mem_univ i)
    have hterm : Complex.normSq ((L * A) j i) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => Complex.normSq_nonneg _)).mp hinner j
        (Finset.mem_univ j)
    exact Complex.normSq_eq_zero.mp hterm
  · intro hLA
    simp only [hLA, Matrix.zero_apply, Complex.normSq_zero, Finset.sum_const_zero]

omit [DecidableEq n] in
/-- Strict noncommutative positivity whenever `L * A ≠ 0`. -/
theorem noncomm_sldFisher_pos_of_mul_ne_zero
    (A L : Matrix n n ℂ) (hL : Lᴴ = L) (hLA : L * A ≠ 0) :
    0 < ((1 / 2 : ℂ) * Matrix.trace ((A * Aᴴ) * jordan L L)).re :=
  lt_of_le_of_ne (noncomm_sldFisher_nonneg A L hL)
    (fun h => hLA ((noncomm_sldFisher_eq_zero_iff A L hL).mp h.symm))

/-- Strict noncommutative positivity for any invertible state factor `A` and nonzero Hermitian `L`. -/
theorem noncomm_sldFisher_pos_of_isUnit
    (A A_inv L : Matrix n n ℂ) (hA : A * A_inv = 1) (hL : Lᴴ = L) (hL_ne : L ≠ 0) :
    0 < ((1 / 2 : ℂ) * Matrix.trace ((A * Aᴴ) * jordan L L)).re := by
  apply noncomm_sldFisher_pos_of_mul_ne_zero A L hL
  intro hLA
  apply hL_ne
  calc
    L = L * 1 := (Matrix.mul_one L).symm
    _ = L * (A * A_inv) := by rw [hA]
    _ = (L * A) * A_inv := (Matrix.mul_assoc L A A_inv).symm
    _ = 0 * A_inv := by rw [hLA]
    _ = 0 := Matrix.zero_mul A_inv

/-- Noncommuting `2 × 2` complex witness purification factor. -/
def ncWitnessA : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, Complex.I; 0, 1]

/-- Noncommuting `2 × 2` complex witness Hermitian SLD operator (`X`-Pauli + shift). -/
def ncWitnessL : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 1; 1, 0]

theorem ncWitnessL_hermitian : ncWitnessLᴴ = ncWitnessL := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ncWitnessL, Matrix.conjTranspose_apply]

/-- Noncommuting `2 × 2` complex witness density operator `ncWitnessA * ncWitnessAᴴ`. -/
def ncWitnessRho : Matrix (Fin 2) (Fin 2) ℂ :=
  ncWitnessA * ncWitnessAᴴ

/-- Proves `ncWitnessRho * ncWitnessL ≠ ncWitnessL * ncWitnessRho` (strictly noncommuting!). -/
theorem ncWitness_noncommuting :
    ncWitnessRho * ncWitnessL ≠ ncWitnessL * ncWitnessRho := by
  intro heq
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) heq
  simp [ncWitnessRho, ncWitnessA, ncWitnessL, Matrix.mul_apply, Matrix.vecMul, dotProduct,
    Fin.sum_univ_two] at h00
  have him := congrArg Complex.im h00
  norm_num at him

/-- Proves `ncWitnessL * ncWitnessA ≠ 0` and strict positivity of the noncommuting witness SLD metric. -/
theorem ncWitness_sldFisher_pos :
    0 < ((1 / 2 : ℂ) * Matrix.trace ((ncWitnessA * ncWitnessAᴴ) * jordan ncWitnessL ncWitnessL)).re := by
  apply noncomm_sldFisher_pos_of_mul_ne_zero ncWitnessA ncWitnessL ncWitnessL_hermitian
  intro hzero
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) hzero
  simp [ncWitnessA, ncWitnessL, Matrix.mul_apply, Fin.sum_univ_two] at h00

end NoncommutativeSLDPositivity

/-! ## Section 2: Complex Uhlmann Purification Submersion `GL(n, ℂ) → Herm⁺_n` -/

section UhlmannSubmersion

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Complex Uhlmann purification projection `Π(A) = A * Aᴴ` sending invertible complex frames
to positive-definite Hermitian density matrices. -/
def uhlmannProj (A : Matrix n n ℂ) : Matrix n n ℂ :=
  A * Aᴴ

/-- Real Hilbert–Schmidt Riemannian metric on `Matrix n n ℂ`: `⟨X, Y⟩_HS = Re Tr(Xᴴ * Y)`. -/
def hsRealInner (X Y : Matrix n n ℂ) : ℝ :=
  (Matrix.trace (Xᴴ * Y)).re

omit [DecidableEq n] in
theorem uhlmannProj_conjTranspose (A : Matrix n n ℂ) :
    (uhlmannProj A)ᴴ = uhlmannProj A := by
  dsimp [uhlmannProj]
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

/-- Right unitary gauge invariance `Π(A U) = Π(A)` for every unitary `U * Uᴴ = 1`. -/
theorem uhlmannProj_right_unitary_invariant
    (A U : Matrix n n ℂ) (hU : U * Uᴴ = 1) :
    uhlmannProj (A * U) = uhlmannProj A := by
  dsimp [uhlmannProj]
  calc
    (A * U) * (A * U)ᴴ = (A * U) * (Uᴴ * Aᴴ) := by rw [Matrix.conjTranspose_mul]
    _ = A * (U * Uᴴ) * Aᴴ := by simp only [Matrix.mul_assoc]
    _ = A * 1 * Aᴴ := by rw [hU]
    _ = A * Aᴴ := by rw [Matrix.mul_one]

omit [DecidableEq n] in
/-- Skew-Hermitian right-multiplication Killing identity for the Hilbert–Schmidt metric:
`Ωᴴ = -Ω → ⟨X Ω, Y⟩_HS + ⟨X, Y Ω⟩_HS = 0`. -/
theorem hsRealInner_right_skewHerm_killing
    (X Y Ω : Matrix n n ℂ) (hΩ : Ωᴴ = -Ω) :
    hsRealInner (X * Ω) Y + hsRealInner X (Y * Ω) = 0 := by
  dsimp [hsRealInner]
  have h1 : (X * Ω)ᴴ * Y = -(Ω * (Xᴴ * Y)) := by
    rw [Matrix.conjTranspose_mul, hΩ, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_assoc]
  have h2 : Xᴴ * (Y * Ω) = (Xᴴ * Y) * Ω := by
    simp only [Matrix.mul_assoc]
  rw [h1, h2, Matrix.trace_neg, Complex.neg_re, Matrix.trace_mul_comm Ω (Xᴴ * Y), neg_add_cancel]

omit [DecidableEq n] in
/-- Orthogonality of Hermitian and skew-Hermitian matrices in `Re Tr(H * Ω) = 0`. -/
theorem trace_herm_mul_skewHerm_re_eq_zero
    (H Ω : Matrix n n ℂ) (hH : Hᴴ = H) (hΩ : Ωᴴ = -Ω) :
    (Matrix.trace (H * Ω)).re = 0 := by
  have hstar : star (Matrix.trace (H * Ω)) = -(Matrix.trace (H * Ω)) := by
    have ht := (Matrix.trace_conjTranspose (H * Ω)).symm
    have hmul : (H * Ω)ᴴ = -(Ω * H) := by
      rw [Matrix.conjTranspose_mul, hΩ, hH, Matrix.neg_mul]
    rw [hmul, Matrix.trace_neg, Matrix.trace_mul_comm Ω H] at ht
    exact ht
  have hre : (Matrix.trace (H * Ω)).re = -(Matrix.trace (H * Ω)).re := by
    have hc := congrArg Complex.re hstar
    simpa only [Complex.star_def, Complex.conj_re, Complex.neg_re] using hc
  exact self_eq_neg.mp hre

omit [DecidableEq n] in
/-- **Uhlmann Horizontal–Vertical Decomposition `H_A ⊥ V_A`:**
For any Hermitian `L` (`Lᴴ = L`) and skew-Hermitian `Ω` (`Ωᴴ = -Ω`), horizontal vectors `L * A`
are orthogonal to vertical vectors `A * Ω` under `hsRealInner`. -/
theorem hsRealInner_uhlmann_horizontal_vertical_orth
    (A L Ω : Matrix n n ℂ) (hL : Lᴴ = L) (hΩ : Ωᴴ = -Ω) :
    hsRealInner (L * A) (A * Ω) = 0 := by
  dsimp [hsRealInner]
  have htrace : Matrix.trace ((L * A)ᴴ * (A * Ω)) = Matrix.trace ((Aᴴ * L * A) * Ω) := by
    rw [Matrix.conjTranspose_mul, hL]
    simp only [Matrix.mul_assoc]
  have hHerm : (Aᴴ * L * A)ᴴ = Aᴴ * L * A := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hL, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  rw [htrace]
  exact trace_herm_mul_skewHerm_re_eq_zero (Aᴴ * L * A) Ω hHerm hΩ

omit [DecidableEq n] in
/-- Vertical vectors `A * Ω` (`Ωᴴ = -Ω`) lie in the kernel of `dΠ_A`. -/
theorem uhlmannPushforward_vertical_zero
    (A Ω : Matrix n n ℂ) (hΩ : Ωᴴ = -Ω) :
    (A * Ω) * Aᴴ + A * (A * Ω)ᴴ = 0 := by
  rw [Matrix.conjTranspose_mul, hΩ, Matrix.neg_mul, Matrix.mul_neg]
  simp only [Matrix.mul_assoc, add_neg_cancel]

omit [DecidableEq n] in
/-- Horizontal tangent vectors `L * A` (`Lᴴ = L`) push forward to the SLD Lyapunov operator:
`dΠ_A(L A) = L Π(A) + Π(A) L = jordan (Π(A)) L`. -/
theorem uhlmannPushforward_horizontal_eq_sld
    (A L : Matrix n n ℂ) (hL : Lᴴ = L) :
    (L * A) * Aᴴ + A * (L * A)ᴴ = jordan (uhlmannProj A) L := by
  dsimp [jordan, uhlmannProj]
  rw [Matrix.conjTranspose_mul, hL]
  simp only [Matrix.mul_assoc]
  exact add_comm _ _

omit [DecidableEq n] in
/-- **Uhlmann–SLD Isometric Submersion Theorem:**
On horizontal lifts `L₁ * A, L₂ * A` (`L₁ᴴ = L₁`, `L₂ᴴ = L₂`), the upstairs real Hilbert–Schmidt
metric equals the downstairs SLD Quantum Fisher metric `(1/2) Re Tr(Π(A) * {L₁, L₂})`. -/
theorem hsRealInner_horizontal_eq_sldFisher
    (A L₁ L₂ : Matrix n n ℂ) (hL₁ : L₁ᴴ = L₁) (hL₂ : L₂ᴴ = L₂) :
    hsRealInner (L₁ * A) (L₂ * A) =
      ((1 / 2 : ℂ) * Matrix.trace (uhlmannProj A * jordan L₁ L₂)).re := by
  dsimp [hsRealInner, uhlmannProj, jordan]
  have hLHS : Matrix.trace ((L₁ * A)ᴴ * (L₂ * A)) = Matrix.trace ((A * Aᴴ) * (L₁ * L₂)) := by
    calc
      Matrix.trace ((L₁ * A)ᴴ * (L₂ * A))
          = Matrix.trace ((Aᴴ * L₁) * (L₂ * A)) := by rw [Matrix.conjTranspose_mul, hL₁]
      _ = Matrix.trace ((L₂ * A) * (Aᴴ * L₁)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (L₂ * ((A * Aᴴ) * L₁)) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace (((A * Aᴴ) * L₁) * L₂) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((A * Aᴴ) * (L₁ * L₂)) := by simp only [Matrix.mul_assoc]
  have hRHS1 : Matrix.trace ((A * Aᴴ) * (L₁ * L₂ + L₂ * L₁)) =
      Matrix.trace ((A * Aᴴ) * (L₁ * L₂)) + Matrix.trace ((A * Aᴴ) * (L₂ * L₁)) := by
    rw [Matrix.mul_add, Matrix.trace_add]
  have hconj2 : star (Matrix.trace ((A * Aᴴ) * (L₁ * L₂))) =
      Matrix.trace ((A * Aᴴ) * (L₂ * L₁)) := by
    calc
      star (Matrix.trace ((A * Aᴴ) * (L₁ * L₂)))
          = Matrix.trace (((A * Aᴴ) * (L₁ * L₂))ᴴ) := (Matrix.trace_conjTranspose _).symm
      _ = Matrix.trace ((L₂ * L₁) * (A * Aᴴ)) := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hL₁, hL₂]
      _ = Matrix.trace ((A * Aᴴ) * (L₂ * L₁)) := Matrix.trace_mul_comm _ _
  rw [hLHS, hRHS1, ← hconj2, re_half_add_conj]

/-- Uhlmann straight-line horizontal geodesic on `Herm⁺_n`:
`γ_Uhl(t) = Π((1 + t • L) * A)`. -/
def uhlmannGeodesic (A L : Matrix n n ℂ) (t : ℝ) : Matrix n n ℂ :=
  uhlmannProj ((1 + (t : ℂ) • L) * A)

theorem uhlmannGeodesic_zero (A L : Matrix n n ℂ) :
    uhlmannGeodesic A L 0 = uhlmannProj A := by
  simp [uhlmannGeodesic]

theorem uhlmannGeodesic_poly (A L : Matrix n n ℂ) (hL : Lᴴ = L) (t : ℝ) :
    uhlmannGeodesic A L t =
      uhlmannProj A + (t : ℂ) • jordan (uhlmannProj A) L +
        ((t * t : ℝ) : ℂ) • (L * uhlmannProj A * L) := by
  dsimp [uhlmannGeodesic, uhlmannProj, jordan]
  have h1t : (1 + (t : ℂ) • L)ᴴ = 1 + (t : ℂ) • L := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
      Complex.star_def, Complex.conj_ofReal, hL]
  calc
    ((1 + (t : ℂ) • L) * A) * ((1 + (t : ℂ) • L) * A)ᴴ
        = (1 + (t : ℂ) • L) * (A * Aᴴ) * (1 + (t : ℂ) • L) := by
      rw [Matrix.conjTranspose_mul, h1t]
      simp only [Matrix.mul_assoc]
    _ = ((A * Aᴴ) + (t : ℂ) • (L * (A * Aᴴ))) * (1 + (t : ℂ) • L) := by
      rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]
    _ = (A * Aᴴ) + (t : ℂ) • (L * (A * Aᴴ)) +
          ((t : ℂ) • ((A * Aᴴ) * L) + ((t : ℂ) * (t : ℂ)) • (L * (A * Aᴴ) * L)) := by
      rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_smul, ← smul_assoc, smul_eq_mul]
    _ = (A * Aᴴ) + (t : ℂ) • ((A * Aᴴ) * L + L * (A * Aᴴ)) +
          ((t * t : ℝ) : ℂ) • (L * (A * Aᴴ) * L) := by
      rw [← Complex.ofReal_mul]
      calc
        A * Aᴴ + ↑t • (L * (A * Aᴴ)) + (↑t • (A * Aᴴ * L) + ↑(t * t) • (L * (A * Aᴴ) * L))
            = A * Aᴴ + (↑t • (A * Aᴴ * L) + ↑t • (L * (A * Aᴴ))) +
                ↑(t * t) • (L * (A * Aᴴ) * L) := by abel
        _ = A * Aᴴ + ↑t • (A * Aᴴ * L + L * (A * Aᴴ)) + ↑(t * t) • (L * (A * Aᴴ) * L) := by
          rw [← smul_add]

theorem hasDerivAt_uhlmannGeodesic_entry (A L : Matrix n n ℂ) (hL : Lᴴ = L) (t : ℝ) (i j : n) :
    HasDerivAt (fun s : ℝ => uhlmannGeodesic A L s i j)
      ((jordan (uhlmannProj A) L + ((2 * t : ℝ) : ℂ) • (L * uhlmannProj A * L)) i j) t := by
  have heq : (fun s : ℝ => uhlmannGeodesic A L s i j) =
      fun s : ℝ => uhlmannProj A i j + (s : ℂ) * (jordan (uhlmannProj A) L) i j +
        (s : ℂ) * (s : ℂ) * (L * uhlmannProj A * L) i j := by
    funext s
    rw [uhlmannGeodesic_poly A L hL s]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_assoc]
  rw [heq]
  have hid : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t :=
    Complex.ofRealCLM.hasDerivAt
  have hd1 : HasDerivAt
      (fun s : ℝ => uhlmannProj A i j + (s : ℂ) * (jordan (uhlmannProj A) L) i j)
      ((jordan (uhlmannProj A) L) i j) t := by
    have hm := (hid.mul_const ((jordan (uhlmannProj A) L) i j)).const_add (uhlmannProj A i j)
    simpa only [one_mul] using hm
  have hd2 : HasDerivAt
      (fun s : ℝ => (s : ℂ) * (s : ℂ) * (L * uhlmannProj A * L) i j)
      (((2 * t : ℝ) : ℂ) * (L * uhlmannProj A * L) i j) t := by
    have hsq := (hid.mul hid).mul_const ((L * uhlmannProj A * L) i j)
    refine hsq.congr_deriv ?_
    simp only [one_mul, mul_one, Complex.ofReal_mul, Complex.ofReal_ofNat]
    rw [two_mul, add_mul]
  convert hd1.add hd2 using 1
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]

end UhlmannSubmersion

/-! ## Section 3: Noncommutative Heisenberg Unitary Flow & Infinite Lax Casimirs -/

section NoncommutativeLaxAndHeisenberg

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Noncommutative matrix commutator `[X, Y] = X * Y - Y * X`. -/
def ncComm (X Y : Matrix n n ℂ) : Matrix n n ℂ :=
  X * Y - Y * X

omit [DecidableEq n] in
theorem ncComm_skew (X Y : Matrix n n ℂ) : ncComm X Y = -ncComm Y X := by
  dsimp [ncComm]
  abel

omit [DecidableEq n] in
theorem ncComm_jacobi (X Y Z : Matrix n n ℂ) :
    ncComm X (ncComm Y Z) + ncComm Y (ncComm Z X) + ncComm Z (ncComm X Y) = 0 := by
  dsimp [ncComm]
  noncomm_ring

omit [DecidableEq n] in
theorem trace_ncComm_zero (X Y : Matrix n n ℂ) :
    Matrix.trace (ncComm X Y) = 0 := by
  dsimp [ncComm]
  rw [Matrix.trace_sub, Matrix.trace_mul_comm X Y, sub_self]

omit [DecidableEq n] in
theorem trace_mul_ncComm_cyclic (A B C : Matrix n n ℂ) :
    Matrix.trace (A * ncComm B C) = Matrix.trace (ncComm C A * B) := by
  dsimp [ncComm]
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, Matrix.trace_sub]
  have h1 : Matrix.trace (A * (B * C)) = Matrix.trace ((C * A) * B) := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  have h2 : Matrix.trace (A * (C * B)) = Matrix.trace ((A * C) * B) := by
    simp only [Matrix.mul_assoc]
  rw [h1, h2]

/-- **Spectral Casimir Vanishing on Commutators:**
`Tr(M^k * [M, Ω]) = 0` for every `k : ℕ` (noncommutative isospectral hierarchy). -/
theorem trace_pow_mul_ncComm_zero (M Ω : Matrix n n ℂ) (k : ℕ) :
    Matrix.trace (M ^ k * ncComm M Ω) = 0 := by
  have hcomm2 : M ^ k * ncComm M Ω = M ^ (k + 1) * Ω - M ^ k * Ω * M := by
    dsimp [ncComm]
    rw [pow_succ, Matrix.mul_sub]
    simp only [Matrix.mul_assoc]
  rw [hcomm2, Matrix.trace_sub]
  have hcyc : Matrix.trace (M ^ k * Ω * M) = Matrix.trace (M ^ (k + 1) * Ω) := by
    rw [pow_succ']
    calc
      Matrix.trace (M ^ k * Ω * M) = Matrix.trace (M * (M ^ k * Ω)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((M * M ^ k) * Ω) := by simp only [Matrix.mul_assoc]
  rw [hcyc, sub_self]

omit [DecidableEq n] in
private lemma hasDerivAt_matrix_mul_entry
    (F G : ℝ → Matrix n n ℂ) (F' G' : Matrix n n ℂ) (t₀ : ℝ)
    (hF : ∀ i j : n, HasDerivAt (fun t => F t i j) (F' i j) t₀)
    (hG : ∀ i j : n, HasDerivAt (fun t => G t i j) (G' i j) t₀) (i k : n) :
    HasDerivAt (fun t => (F t * G t) i k) ((F' * G t₀ + F t₀ * G') i k) t₀ := by
  have hsum : HasDerivAt (fun t => ∑ j : n, F t i j * G t j k)
      (∑ j : n, (F' i j * G t₀ j k + F t₀ i j * G' j k)) t₀ :=
    HasDerivAt.fun_sum fun j _ => (hF i j).mul (hG j k)
  simpa only [Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib] using hsum

/-- Entrywise derivative of `t ↦ M(t)^k` in the noncommutative matrix ring `Matrix n n ℂ`. -/
theorem hasDerivAt_matrix_pow_entry
    (M : ℝ → Matrix n n ℂ) (M' : Matrix n n ℂ) (t₀ : ℝ)
    (hM : ∀ i j : n, HasDerivAt (fun t => M t i j) (M' i j) t₀) :
    ∀ (k : ℕ) (i j : n), HasDerivAt (fun t => (M t ^ k) i j)
      ((∑ m ∈ Finset.range k, M t₀ ^ m * M' * M t₀ ^ (k - 1 - m)) i j) t₀
  | 0, i, j => by
      simpa only [pow_zero, Finset.range_zero, Finset.sum_empty, Matrix.zero_apply] using
        hasDerivAt_const t₀ ((1 : Matrix n n ℂ) i j)
  | k + 1, i, j => by
      have ih : ∀ a b : n, HasDerivAt (fun t => (M t ^ k) a b)
          ((∑ m ∈ Finset.range k, M t₀ ^ m * M' * M t₀ ^ (k - 1 - m)) a b) t₀ :=
        fun a b => hasDerivAt_matrix_pow_entry M M' t₀ hM k a b
      have hprod := hasDerivAt_matrix_mul_entry (fun t => M t ^ k) M _ M' t₀ ih hM i j
      have hpow : (fun t => (M t ^ (k + 1)) i j) = (fun t => (M t ^ k * M t) i j) := by
        funext t
        rw [pow_succ]
      rw [hpow]
      refine hprod.congr_deriv ?_
      have hmat :
          (∑ m ∈ Finset.range k, M t₀ ^ m * M' * M t₀ ^ (k - 1 - m)) * M t₀ + M t₀ ^ k * M' =
            ∑ m ∈ Finset.range (k + 1), M t₀ ^ m * M' * M t₀ ^ (k + 1 - 1 - m) := by
        rw [Finset.sum_range_succ, Finset.sum_mul]
        have hsub : k + 1 - 1 - k = 0 := by omega
        rw [hsub, pow_zero, Matrix.mul_one]
        apply congrArg (· + M t₀ ^ k * M')
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm_lt : m < k := Finset.mem_range.mp hm
        have hsub1 : k + 1 - 1 - m = (k - 1 - m) + 1 := by omega
        rw [hsub1, pow_succ]
        simp only [Matrix.mul_assoc]
      exact congrArg (fun A : Matrix n n ℂ => A i j) hmat

omit [DecidableEq n] in
private lemma trace_linear_hasDerivAt_entry
    (F : ℝ → Matrix n n ℂ) (F' : Matrix n n ℂ) (t₀ : ℝ)
    (hF : ∀ i j : n, HasDerivAt (fun t => F t i j) (F' i j) t₀) :
    HasDerivAt (fun t => Matrix.trace (F t)) (Matrix.trace F') t₀ := by
  change HasDerivAt (fun t => ∑ i : n, F t i i) (∑ i : n, F' i i) t₀
  exact HasDerivAt.fun_sum fun i _ => hF i i

/-- **Noncommutative Lax Isospectral Casimir Conservation (`∀ k : ℕ`):**
Along any matrix Lax equation `M'(t₀) = [M(t₀), Ω]`, EVERY trace invariant
`(d/dt) Tr(M(t)^k) = 0` vanishes at `t₀`. -/
theorem noncomm_lax_trace_pow_conserved
    (M : ℝ → Matrix n n ℂ) (Ω : Matrix n n ℂ) (t₀ : ℝ)
    (hM : ∀ i j : n, HasDerivAt (fun t => M t i j) (ncComm (M t₀) Ω i j) t₀) (k : ℕ) :
    HasDerivAt (fun t => Matrix.trace (M t ^ k)) 0 t₀ := by
  have hp := hasDerivAt_matrix_pow_entry M (ncComm (M t₀) Ω) t₀ hM k
  have htr := trace_linear_hasDerivAt_entry _ _ t₀ hp
  refine htr.congr_deriv ?_
  rw [Matrix.trace_sum]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hj_lt : j < k := Finset.mem_range.mp hj
  have hexp : j + (k - 1 - j) = k - 1 := by omega
  calc
    Matrix.trace (M t₀ ^ j * ncComm (M t₀) Ω * M t₀ ^ (k - 1 - j))
        = Matrix.trace (M t₀ ^ (k - 1 - j) * (M t₀ ^ j * ncComm (M t₀) Ω)) :=
      Matrix.trace_mul_comm _ _
    _ = Matrix.trace ((M t₀ ^ (k - 1 - j) * M t₀ ^ j) * ncComm (M t₀) Ω) := by
      simp only [Matrix.mul_assoc]
    _ = Matrix.trace (M t₀ ^ (k - 1 - j + j) * ncComm (M t₀) Ω) := by
      rw [← pow_add]
    _ = Matrix.trace (M t₀ ^ (k - 1) * ncComm (M t₀) Ω) := by
      rw [add_comm, hexp]
    _ = 0 := trace_pow_mul_ncComm_zero (M t₀) Ω (k - 1)

/-- **Noncommutative Euler–Arnold Matrix Energy Conservation:**
For any linear inertia operator `I : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ` symmetric under the trace
pairing `Tr(X * I Y) = Tr(Y * I X)`, any curve satisfying `(d/dt) I(Ω) = [I(Ω), Ω]` has
`(d/dt) Tr(Ω(t) * I(Ω(t))) = 0`. -/
theorem noncomm_eulerArnold_energy_conserved
    (I : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    (hI : ∀ X Y : Matrix n n ℂ, Matrix.trace (X * I Y) = Matrix.trace (Y * I X))
    (Ω : ℝ → Matrix n n ℂ) (Ω' : Matrix n n ℂ) (t₀ : ℝ)
    (hΩ : ∀ i j : n, HasDerivAt (fun t => Ω t i j) (Ω' i j) t₀)
    (hIΩ : ∀ i j : n, HasDerivAt (fun t => I (Ω t) i j) (ncComm (I (Ω t₀)) (Ω t₀) i j) t₀) :
    HasDerivAt (fun t => Matrix.trace (Ω t * I (Ω t))) 0 t₀ := by
  have hprod : ∀ i k : n, HasDerivAt (fun t => (Ω t * I (Ω t)) i k)
      ((Ω' * I (Ω t₀) + Ω t₀ * ncComm (I (Ω t₀)) (Ω t₀)) i k) t₀ :=
    fun i k => hasDerivAt_matrix_mul_entry Ω (fun t => I (Ω t)) Ω' (ncComm (I (Ω t₀)) (Ω t₀))
      t₀ hΩ hIΩ i k
  have htr := trace_linear_hasDerivAt_entry _ _ t₀ hprod
  refine htr.congr_deriv ?_
  rw [Matrix.trace_add]
  have hsymm : Matrix.trace (Ω' * I (Ω t₀)) = Matrix.trace (Ω t₀ * ncComm (I (Ω t₀)) (Ω t₀)) := by
    rw [hI Ω' (Ω t₀)]
    have heq : I Ω' = ncComm (I (Ω t₀)) (Ω t₀) := by
      ext i j
      have hc : HasDerivAt (fun t => I (Ω t) i j) (I Ω' i j) t₀ := by
        have hsingle : ∀ (c : ℂ) (x y : n),
            Matrix.single x y c = c • Matrix.single x y (1 : ℂ) := by
          intro c x y
          simp only [Matrix.smul_single, smul_eq_mul, mul_one]
        have hmat_smul : ∀ (M : Matrix n n ℂ),
            M = ∑ a : n, ∑ b : n, M a b • Matrix.single a b (1 : ℂ) := by
          intro M
          conv_lhs => rw [Matrix.matrix_eq_sum_single M]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          exact hsingle (M a b) a b
        have hdecomp : ∀ t, I (Ω t) i j =
            ∑ a : n, ∑ b : n, Ω t a b * I (Matrix.single a b (1 : ℂ)) i j := by
          intro t
          conv_lhs => rw [hmat_smul (Ω t)]
          simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        have hd_sum : HasDerivAt
            (fun t => ∑ a : n, ∑ b : n, Ω t a b * I (Matrix.single a b (1 : ℂ)) i j)
            (∑ a : n, ∑ b : n, Ω' a b * I (Matrix.single a b (1 : ℂ)) i j) t₀ :=
          HasDerivAt.fun_sum fun a _ =>
            HasDerivAt.fun_sum fun b _ => (hΩ a b).mul_const _
        have hΩ'_eq : I Ω' i j = ∑ a : n, ∑ b : n, Ω' a b * I (Matrix.single a b (1 : ℂ)) i j := by
          conv_lhs => rw [hmat_smul Ω']
          simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        rw [hΩ'_eq]
        simpa only [← hdecomp] using hd_sum
      exact hc.unique (hIΩ i j)
    rw [heq]
  have hzero : Matrix.trace (Ω t₀ * ncComm (I (Ω t₀)) (Ω t₀)) = 0 := by
    calc
      Matrix.trace (Ω t₀ * ncComm (I (Ω t₀)) (Ω t₀))
          = Matrix.trace (ncComm (Ω t₀) (Ω t₀) * I (Ω t₀)) :=
        trace_mul_ncComm_cyclic _ _ _
      _ = Matrix.trace (0 * I (Ω t₀)) := by
        dsimp [ncComm]
        rw [sub_self]
      _ = 0 := by simp only [Matrix.zero_mul, Matrix.trace_zero]
  rw [hsymm, hzero, add_zero]

section HeisenbergUnitaryFlow

open scoped Matrix.Norms.Operator

/-- Heisenberg unitary evolution `U(t) = exp(t (i H))` for a Hermitian Hamiltonian `H`. -/
noncomputable def heisenbergUnitary (H : Matrix n n ℂ) (t : ℝ) : Matrix n n ℂ :=
  NormedSpace.exp (t • (Complex.I • H))

/-- Heisenberg-picture evolved observable `A(t) = U(t)ᴴ * A₀ * U(t)`. -/
noncomputable def heisenbergEvolve (H A₀ : Matrix n n ℂ) (t : ℝ) : Matrix n n ℂ :=
  (heisenbergUnitary H t)ᴴ * A₀ * heisenbergUnitary H t

theorem heisenbergUnitary_conjTranspose
    (H : Matrix n n ℂ) (hH : Hᴴ = H) (t : ℝ) :
    (heisenbergUnitary H t)ᴴ = NormedSpace.exp (t • (-(Complex.I • H))) := by
  dsimp [heisenbergUnitary]
  rw [← Matrix.exp_conjTranspose]
  congr 1
  rw [Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_smul, Complex.star_def,
    Complex.conj_I, hH, neg_smul]

theorem heisenbergUnitary_mul_conjTranspose
    (H : Matrix n n ℂ) (hH : Hᴴ = H) (t : ℝ) :
    heisenbergUnitary H t * (heisenbergUnitary H t)ᴴ = 1 := by
  rw [heisenbergUnitary_conjTranspose H hH t]
  dsimp [heisenbergUnitary]
  have hcomm : Commute (t • (Complex.I • H)) (t • (-(Complex.I • H))) := by
    rw [smul_neg]
    exact Commute.neg_right (Commute.refl _)
  rw [← Matrix.exp_add_of_commute _ _ hcomm, smul_neg, add_neg_cancel, NormedSpace.exp_zero]

theorem heisenbergUnitary_conjTranspose_mul
    (H : Matrix n n ℂ) (hH : Hᴴ = H) (t : ℝ) :
    (heisenbergUnitary H t)ᴴ * heisenbergUnitary H t = 1 := by
  rw [heisenbergUnitary_conjTranspose H hH t]
  dsimp [heisenbergUnitary]
  have hcomm : Commute (t • (-(Complex.I • H))) (t • (Complex.I • H)) := by
    rw [smul_neg]
    exact Commute.neg_left (Commute.refl _)
  rw [← Matrix.exp_add_of_commute _ _ hcomm, smul_neg, neg_add_cancel, NormedSpace.exp_zero]

theorem hasDerivAt_heisenbergUnitary (H : Matrix n n ℂ) (t : ℝ) :
    HasDerivAt (fun s => heisenbergUnitary H s) (heisenbergUnitary H t * (Complex.I • H)) t :=
  hasDerivAt_exp_smul_const (Complex.I • H) t

theorem hasDerivAt_heisenbergUnitary_conjTranspose
    (H : Matrix n n ℂ) (hH : Hᴴ = H) (t : ℝ) :
    HasDerivAt (fun s => (heisenbergUnitary H s)ᴴ)
      (-(Complex.I • H) * (heisenbergUnitary H t)ᴴ) t := by
  have heq : (fun s => (heisenbergUnitary H s)ᴴ) =
      fun s => NormedSpace.exp (s • (-(Complex.I • H))) := by
    funext s
    exact heisenbergUnitary_conjTranspose H hH s
  rw [heq, heisenbergUnitary_conjTranspose H hH t]
  exact hasDerivAt_exp_smul_const' (-(Complex.I • H)) t

/-- **Noncommutative Heisenberg–von Neumann Lax Equation:**
For any Hermitian Hamiltonian `Hᴴ = H` and any observable `A₀ : Matrix n n ℂ`,
`(d/dt) (U(t)ᴴ A₀ U(t)) = [A(t), i H]`. -/
theorem hasDerivAt_heisenbergEvolve
    (H A₀ : Matrix n n ℂ) (hH : Hᴴ = H) (t : ℝ) :
    HasDerivAt (fun s => heisenbergEvolve H A₀ s)
      (ncComm (heisenbergEvolve H A₀ t) (Complex.I • H)) t := by
  have hL := (hasDerivAt_heisenbergUnitary_conjTranspose H hH t).mul_const A₀
  have hprod := hL.mul (hasDerivAt_heisenbergUnitary H t)
  refine hprod.congr_deriv ?_
  dsimp [heisenbergEvolve, ncComm]
  simp only [Matrix.neg_mul, Matrix.mul_assoc]
  exact add_comm _ _

/-- Exact invariance of all moments `Tr(A(t)^k) = Tr(A₀^k)` under Heisenberg unitary evolution. -/
theorem heisenbergEvolve_trace_pow_eq
    (H A₀ : Matrix n n ℂ) (hH : Hᴴ = H) (t : ℝ) (k : ℕ) :
    Matrix.trace (heisenbergEvolve H A₀ t ^ k) = Matrix.trace (A₀ ^ k) := by
  have hpow : ∀ m : ℕ,
      (heisenbergEvolve H A₀ t) ^ m =
        (heisenbergUnitary H t)ᴴ * A₀ ^ m * heisenbergUnitary H t := by
    intro m
    induction m with
    | zero =>
      simp only [pow_zero, Matrix.mul_one, heisenbergUnitary_conjTranspose_mul H hH t]
    | succ m ih =>
      calc
        (heisenbergEvolve H A₀ t) ^ (m + 1)
            = (heisenbergEvolve H A₀ t) ^ m * heisenbergEvolve H A₀ t := pow_succ _ m
        _ = ((heisenbergUnitary H t)ᴴ * A₀ ^ m * heisenbergUnitary H t) *
              ((heisenbergUnitary H t)ᴴ * A₀ * heisenbergUnitary H t) := by rw [ih]; rfl
        _ = (heisenbergUnitary H t)ᴴ * A₀ ^ m *
              (heisenbergUnitary H t * (heisenbergUnitary H t)ᴴ) * A₀ * heisenbergUnitary H t := by
          simp only [Matrix.mul_assoc]
        _ = (heisenbergUnitary H t)ᴴ * A₀ ^ m * 1 * A₀ * heisenbergUnitary H t := by
          rw [heisenbergUnitary_mul_conjTranspose H hH t]
        _ = (heisenbergUnitary H t)ᴴ * (A₀ ^ m * A₀) * heisenbergUnitary H t := by
          simp only [Matrix.mul_one, Matrix.mul_assoc]
        _ = (heisenbergUnitary H t)ᴴ * A₀ ^ (m + 1) * heisenbergUnitary H t := by
          rw [← pow_succ]
  rw [hpow k]
  calc
    Matrix.trace ((heisenbergUnitary H t)ᴴ * A₀ ^ k * heisenbergUnitary H t)
        = Matrix.trace (heisenbergUnitary H t * ((heisenbergUnitary H t)ᴴ * A₀ ^ k)) :=
      Matrix.trace_mul_comm _ _
    _ = Matrix.trace ((heisenbergUnitary H t * (heisenbergUnitary H t)ᴴ) * A₀ ^ k) := by
      simp only [Matrix.mul_assoc]
    _ = Matrix.trace (1 * A₀ ^ k) := by rw [heisenbergUnitary_mul_conjTranspose H hH t]
    _ = Matrix.trace (A₀ ^ k) := by rw [Matrix.one_mul]

end HeisenbergUnitaryFlow

end NoncommutativeLaxAndHeisenberg

/-! ## Section 4: Noncommutative Derivations, Modular Centralizer, and Dirac Covariance -/

section NoncommutativeRingGeometry

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- Noncommutative `R`-linear derivation `D : A →ₗ[R] A` satisfying the genuine two-sided
Leibniz law `D(ab) = D(a)b + a D(b)` on an arbitrary noncommutative ring `A`. -/
structure NCDerivation (R A : Type*) [CommRing R] [Ring A] [Algebra R A] where
  toLinearMap : A →ₗ[R] A
  leibniz : ∀ a b : A, toLinearMap (a * b) = toLinearMap a * b + a * toLinearMap b

instance : CoeFun (NCDerivation R A) (fun _ => A → A) :=
  ⟨fun D a => D.toLinearMap a⟩

/-- Inner derivation `ad_h(a) = h * a - a * h` on any noncommutative ring `A`. -/
def innerDeriv (h : A) : NCDerivation R A where
  toLinearMap :=
    { toFun := fun a => h * a - a * h
      map_add' := fun x y => by noncomm_ring
      map_smul' := fun r x => by
        simp only [RingHom.id_apply, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_sub] }
  leibniz a b := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    noncomm_ring

/-- Constructive zero derivation witness (`ad_0`). -/
def zeroNCDeriv : NCDerivation R A :=
  innerDeriv 0

theorem innerDeriv_apply (h a : A) : innerDeriv (R := R) h a = h * a - a * h := rfl

/-- Lie bracket `[D₁, D₂] = D₁ ∘ D₂ - D₂ ∘ D₁` on `NCDerivation R A`, closed under the
two-sided noncommutative Leibniz law. -/
def ncDerivBracket (D₁ D₂ : NCDerivation R A) : NCDerivation R A where
  toLinearMap := D₁.toLinearMap.comp D₂.toLinearMap - D₂.toLinearMap.comp D₁.toLinearMap
  leibniz a b := by
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, D₁.leibniz, D₂.leibniz,
      D₁.toLinearMap.map_add, D₂.toLinearMap.map_add]
    noncomm_ring

theorem ncDerivBracket_apply (D₁ D₂ : NCDerivation R A) (a : A) :
    ncDerivBracket D₁ D₂ a = D₁ (D₂ a) - D₂ (D₁ a) := rfl

theorem ncDerivBracket_skew (D₁ D₂ : NCDerivation R A) (a : A) :
    ncDerivBracket D₁ D₂ a = -ncDerivBracket D₂ D₁ a := by
  simp only [ncDerivBracket_apply]
  abel

theorem ncDerivBracket_jacobi (D₁ D₂ D₃ : NCDerivation R A) (a : A) :
    ncDerivBracket D₁ (ncDerivBracket D₂ D₃) a +
      ncDerivBracket D₂ (ncDerivBracket D₃ D₁) a +
      ncDerivBracket D₃ (ncDerivBracket D₁ D₂) a = 0 := by
  simp only [ncDerivBracket_apply, map_sub]
  abel

/-- Adjoint Lie homomorphism `[ad_x, ad_y] = ad_{[x, y]}` on an arbitrary noncommutative ring. -/
theorem ncDerivBracket_innerDeriv (x y a : A) :
    ncDerivBracket (innerDeriv (R := R) x) (innerDeriv (R := R) y) a =
      innerDeriv (R := R) (x * y - y * x) a := by
  simp only [ncDerivBracket_apply, innerDeriv_apply]
  noncomm_ring

/-- Modular centralizer subalgebra `{h ∈ A | ∀ a, ω(h a) = ω(a h)}` of a linear functional
`ω : A →ₗ[R] R` (the infinitesimal modular invariance / KMS centralizer). -/
def modularCentralizer (ω : A →ₗ[R] R) : Subalgebra R A where
  carrier := { h : A | ∀ a : A, ω (h * a) = ω (a * h) }
  mul_mem' := by
    intro x y hx hy a
    calc
      ω ((x * y) * a) = ω (x * (y * a)) := by rw [mul_assoc]
      _ = ω ((y * a) * x) := hx (y * a)
      _ = ω (y * (a * x)) := by rw [mul_assoc]
      _ = ω ((a * x) * y) := hy (a * x)
      _ = ω (a * (x * y)) := by rw [mul_assoc]
  one_mem' := fun a => by simp only [one_mul, mul_one]
  add_mem' := by
    intro x y hx hy a
    simp only [add_mul, mul_add, map_add, hx a, hy a]
  zero_mem' := fun a => by simp only [zero_mul, mul_zero]
  algebraMap_mem' r a := by
    simp only [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]

/-- Noncommutative GNS bilinear pairing `g_ω(x, y) = ω(x * y)`. -/
def ncGNSMetric (ω : A →ₗ[R] R) (x y : A) : R :=
  ω (x * y)

/-- State-invariance and Killing predicate for a noncommutative derivation `D`. -/
def IsNCKillingDeriv (ω : A →ₗ[R] R) (g : A → A → R) (D : NCDerivation R A) : Prop :=
  (∀ a : A, ω (D a) = 0) ∧ (∀ x y : A, g (D x) y + g x (D y) = 0)

/-- Bracket closure: the Lie bracket of two noncommutative Killing derivations is a Killing derivation. -/
theorem isNCKillingDeriv_bracket
    (ω : A →ₗ[R] R) (g : A → A → R)
    (hg_left : ∀ x y z, g (x - y) z = g x z - g y z)
    (hg_right : ∀ x y z, g x (y - z) = g x y - g x z)
    {D₁ D₂ : NCDerivation R A}
    (h₁ : IsNCKillingDeriv ω g D₁) (h₂ : IsNCKillingDeriv ω g D₂) :
    IsNCKillingDeriv ω g (ncDerivBracket D₁ D₂) := by
  refine ⟨fun a => ?_, fun x y => ?_⟩
  · simp only [ncDerivBracket_apply, map_sub, h₁.1 (D₂ a), h₂.1 (D₁ a), sub_zero]
  · rw [ncDerivBracket_apply, ncDerivBracket_apply, hg_left, hg_right]
    have e₁ : g (D₁ (D₂ x)) y + g (D₂ x) (D₁ y) = 0 := h₁.2 (D₂ x) y
    have e₂ : g (D₂ (D₁ x)) y + g (D₁ x) (D₂ y) = 0 := h₂.2 (D₁ x) y
    have e₃ : g x (D₁ (D₂ y)) + g (D₁ x) (D₂ y) = 0 := by rw [add_comm]; exact h₁.2 x (D₂ y)
    have e₄ : g x (D₂ (D₁ y)) + g (D₂ x) (D₁ y) = 0 := by rw [add_comm]; exact h₂.2 x (D₁ y)
    calc
      (g (D₁ (D₂ x)) y - g (D₂ (D₁ x)) y) + (g x (D₁ (D₂ y)) - g x (D₂ (D₁ y)))
          = (g (D₁ (D₂ x)) y + g (D₂ x) (D₁ y)) - (g (D₂ (D₁ x)) y + g (D₁ x) (D₂ y)) +
              (g x (D₁ (D₂ y)) + g (D₁ x) (D₂ y)) - (g x (D₂ (D₁ y)) + g (D₂ x) (D₁ y)) := by
        abel
      _ = 0 := by rw [e₁, e₂, e₃, e₄]; abel

/-- **Every element of `modularCentralizer ω` induces a noncommutative Killing derivation
for both `ω` and the GNS pairing `ncGNSMetric ω`.** -/
theorem innerDeriv_isNCKillingDeriv_of_mem_modularCentralizer
    (ω : A →ₗ[R] R) {h : A} (hh : h ∈ modularCentralizer ω) :
    IsNCKillingDeriv ω (ncGNSMetric ω) (innerDeriv (R := R) h) := by
  refine ⟨fun a => ?_, fun x y => ?_⟩
  · simp only [innerDeriv_apply, map_sub]
    have ha := hh a
    rw [sub_eq_zero]
    calc
      ω (h * a) = ω (a * h) := ha
      _ = ω (a * h) := rfl
    -- simplify via one_mul not needed: h*a vs a*h already matched
  · dsimp [ncGNSMetric]
    simp only [innerDeriv_apply, sub_mul, mul_sub, map_sub]
    have hc : ω (h * (x * y)) = ω ((x * y) * h) := hh (x * y)
    simp only [mul_assoc] at hc ⊢
    rw [hc]
    abel

/-- Covariant Dirac operator `D + A` in a noncommutative algebra `A`. -/
def diracCovariant (D A_pot : A) : A :=
  D + A_pot

/-- Pure noncommutative gauge connection `U [D, U⁻¹]`. -/
def pureGaugePotential (D U U_inv : A) : A :=
  U * (D * U_inv - U_inv * D)

/-- **Noncommutative Dirac First-Order Gauge Covariance:**
For any two-sided invertible `U` (`U * U_inv = 1`), `D + U [D, U⁻¹] = U D U⁻¹`. -/
theorem diracCovariant_pureGauge_eq_conj
    (D U U_inv : A) (hU : U * U_inv = 1) :
    diracCovariant D (pureGaugePotential D U U_inv) = U * D * U_inv := by
  dsimp [diracCovariant, pureGaugePotential]
  calc
    D + U * (D * U_inv - U_inv * D)
        = D + (U * D * U_inv - (U * U_inv) * D) := by
      rw [mul_sub, mul_assoc U D U_inv, mul_assoc U U_inv D]
    _ = D + (U * D * U_inv - 1 * D) := by rw [hU]
    _ = D + (U * D * U_inv - D) := by rw [one_mul]
    _ = U * D * U_inv := add_sub_cancel _ _

/-- **Noncommutative Dirac–Laplacian `D²` Gauge Covariance:**
`((D + U [D, U⁻¹])^2) = U D^2 U⁻¹` in any noncommutative ring `A`. -/
theorem diracLaplacian_pureGauge_covariant
    (D U U_inv : A) (hU : U * U_inv = 1) (hU' : U_inv * U = 1) :
    diracCovariant D (pureGaugePotential D U U_inv) ^ 2 = U * D ^ 2 * U_inv := by
  rw [diracCovariant_pureGauge_eq_conj D U U_inv hU, sq, sq]
  calc
    (U * D * U_inv) * (U * D * U_inv)
        = U * D * (U_inv * U) * D * U_inv := by simp only [mul_assoc]
    _ = U * D * 1 * D * U_inv := by rw [hU']
    _ = U * (D * D) * U_inv := by simp only [mul_one, mul_assoc]

end NoncommutativeRingGeometry

end InfoGeometry.NCG.NoncommutativeUhlmannSLDLaxClosure
