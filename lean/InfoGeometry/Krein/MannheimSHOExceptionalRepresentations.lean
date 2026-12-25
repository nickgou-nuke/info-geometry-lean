/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Four Inequivalent SHO Representations, Exceptional Points & Zero-Norm States (arXiv:2602.17589)

Formalizes Philip D. Mannheim's *Four inequivalent representations of the simple harmonic
oscillator, exceptional points and zero norm states* (`arXiv:2602.17589v2`):

1. **Four Inequivalent Representations of `[a, a†] = 1`**:
   - Positive-energy standard Fock ladder (`a |Ω₁⟩ = 0`, `Eₙ = n + 1/2`),
   - Positive-energy unconventional sector (`a† a |Ω₂⟩ = 0` with `a |Ω₂⟩ ≠ 0`),
   - Negative-energy inverted Fock ladder (`a† |Ω₃⟩ = 0`, `Eₙ = -(n + 1/2)`),
   - Negative-energy unconventional sector (`a a† |Ω₄⟩ = 0` with `a† |Ω₄⟩ ≠ 0`).

2. **Jordan-Block Exceptional Point, Zero-Norm Overlap & Linear-in-`t` Schrödinger Modes**:
   - Exact `2 × 2` Jordan block `M = !![1, 1; 0, 1]` (`(M - I)² = 0`, `M - I ≠ 0`),
   - Unique right eigenvector `![1, 0]` and left eigenvector `![0, 1]` with `l₀ ⬝ᵥ e₀ = 0`,
   - Exact `Matrix.exp` formula `exp(-i t M) = exp(-i t) • (1 - i t (M - 1))`,
   - Exact `HasDerivAt` verification of `i dψ/dt = M ψ(t)` for `ψ(t) = exp(-i t) ![g - i t f, f]`,
   - Time-independent `V`-metric inner product (`V = !![0, 1; 1, 0]`, `V M = Mᴴ V`) and zero `V`-norm.

3. **Pure-Imaginary Stokes Wedge (`q = i y`) Convergence**:
   - Divergence of `exp(c q²)` on real `q` vs. Gaussian decay `‖exp(c (i y)²)‖ = exp(-c y²) → 0`
     in the north–south Stokes wedge.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Krein.MannheimSHOExceptionalRepresentations

open Matrix

section FourSHORepresentations

/-- Abstract simple harmonic oscillator algebra `[a, adag] = 1` acting on a module `V`
over a characteristic-zero ring `R`. -/
structure SHOAlgebra (R A : Type*) [CommRing R] [Ring A] [Algebra R A] where
  a : A
  adag : A
  ccr : a * adag - adag * a = 1

/-- Harmonic oscillator Hamiltonian `H = a† a + (1/2) • 1` in `R = ℂ` (or any field of char 0). -/
def shoHamiltonian {A : Type*} [Ring A] [Algebra ℝ A] (S : SHOAlgebra ℝ A) : A :=
  S.adag * S.a + (1 / 2 : ℝ) • (1 : A)

theorem shoHamiltonian_alt {A : Type*} [Ring A] [Algebra ℝ A] (S : SHOAlgebra ℝ A) :
    shoHamiltonian S = S.a * S.adag - (1 / 2 : ℝ) • (1 : A) := by
  unfold shoHamiltonian
  have h1 : S.adag * S.a = S.a * S.adag - 1 := by
    have := S.ccr
    calc S.adag * S.a = S.a * S.adag - (S.a * S.adag - S.adag * S.a) := by noncomm_ring
      _ = S.a * S.adag - 1 := by rw [this]
  rw [h1, sub_add, show (1 : A) - (1 / 2 : ℝ) • (1 : A) = (1 / 2 : ℝ) • (1 : A) by
    rw [sub_eq_iff_eq_add, ← add_smul]
    norm_num]

theorem sho_comm_adag {A : Type*} [Ring A] [Algebra ℝ A] (S : SHOAlgebra ℝ A) :
    shoHamiltonian S * S.adag - S.adag * shoHamiltonian S = S.adag := by
  unfold shoHamiltonian
  have hccr : S.a * S.adag = S.adag * S.a + 1 := by
    have := S.ccr
    calc S.a * S.adag = S.adag * S.a + (S.a * S.adag - S.adag * S.a) := by noncomm_ring
      _ = S.adag * S.a + 1 := by rw [this]
  calc (S.adag * S.a + (1 / 2 : ℝ) • (1 : A)) * S.adag -
        S.adag * (S.adag * S.a + (1 / 2 : ℝ) • (1 : A))
      = S.adag * (S.a * S.adag) - S.adag * (S.adag * S.a) := by
          noncomm_ring
    _ = S.adag * (S.adag * S.a + 1) - S.adag * (S.adag * S.a) := by rw [hccr]
    _ = S.adag := by noncomm_ring

theorem sho_comm_a {A : Type*} [Ring A] [Algebra ℝ A] (S : SHOAlgebra ℝ A) :
    shoHamiltonian S * S.a - S.a * shoHamiltonian S = -S.a := by
  unfold shoHamiltonian
  have hccr : S.a * S.adag = S.adag * S.a + 1 := by
    have := S.ccr
    calc S.a * S.adag = S.adag * S.a + (S.a * S.adag - S.adag * S.a) := by noncomm_ring
      _ = S.adag * S.a + 1 := by rw [this]
  calc (S.adag * S.a + (1 / 2 : ℝ) • (1 : A)) * S.a -
        S.a * (S.adag * S.a + (1 / 2 : ℝ) • (1 : A))
      = S.adag * S.a * S.a - (S.a * S.adag) * S.a := by
          noncomm_ring
    _ = S.adag * S.a * S.a - (S.adag * S.a + 1) * S.a := by rw [hccr]
    _ = -S.a := by noncomm_ring

/-- **Four Inequivalent SHO Sectors** (Mannheim `arXiv:2602.17589`, Abstract & §I–II):
For any representation of `S : SHOAlgebra ℝ A` on an `A`-module `M` (equipped with scalar
`ℝ`-action compatible with `Algebra ℝ A`):
1. **Sector 1 (`a v = 0`)**: `H v = (1/2) v`, and `(a†)^n v` has energy `(n + 1/2)`.
2. **Sector 2 (`(a† a) v = 0` with `a v ≠ 0`)**: `H v = (1/2) v`, while `a v` is annihilated by `a†`.
3. **Sector 3 (`a† v = 0`)**: `H v = -(1/2) v`, and `a^n v` has energy `-(n + 1/2)`.
4. **Sector 4 (`(a a†) v = 0` with `a† v ≠ 0`)**: `H v = -(1/2) v`, while `a† v` is annihilated by `a`. -/
theorem four_sho_inequivalent_sectors
    {A M : Type*} [Ring A] [Algebra ℝ A] [AddCommGroup M] [Module ℝ M] [Module A M]
    [IsScalarTower ℝ A M] (S : SHOAlgebra ℝ A) :
    (∀ v : M, S.a • v = 0 →
      ∀ n : ℕ, shoHamiltonian S • (S.adag ^ n • v) =
        (((n : ℝ) + 1 / 2) • (S.adag ^ n • v))) ∧
    (∀ v : M, (S.adag * S.a) • v = 0 →
      shoHamiltonian S • v = (1 / 2 : ℝ) • v ∧ S.adag • (S.a • v) = 0) ∧
    (∀ v : M, S.adag • v = 0 →
      ∀ n : ℕ, shoHamiltonian S • (S.a ^ n • v) =
        (-((n : ℝ) + 1 / 2) • (S.a ^ n • v))) ∧
    (∀ v : M, (S.a * S.adag) • v = 0 →
      shoHamiltonian S • v = (-(1 / 2 : ℝ)) • v ∧ S.a • (S.adag • v) = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v hv n
    induction n with
    | zero =>
      simp only [pow_zero, one_smul, Nat.cast_zero, zero_add]
      unfold shoHamiltonian
      rw [add_smul, mul_smul, hv, smul_zero, zero_add, smul_assoc, one_smul]
    | succ n ih =>
      rw [pow_succ', mul_smul]
      have hcomm : shoHamiltonian S * S.adag = S.adag * shoHamiltonian S + S.adag := by
        have := sho_comm_adag S
        calc shoHamiltonian S * S.adag
            = S.adag * shoHamiltonian S +
                (shoHamiltonian S * S.adag - S.adag * shoHamiltonian S) := by noncomm_ring
          _ = S.adag * shoHamiltonian S + S.adag := by rw [this]
      have hadd : ((n : ℝ) + 1 / 2) • (S.adag • S.adag ^ n • v) + S.adag • S.adag ^ n • v =
          (((n : ℝ) + 1 / 2) + 1) • (S.adag • S.adag ^ n • v) := by
        simp only [add_smul, one_smul]
      rw [← mul_smul, hcomm, add_smul, mul_smul, ih, smul_comm, hadd]
      push_cast
      congr 1
      ring
  · intro v hv
    refine ⟨?_, ?_⟩
    · unfold shoHamiltonian
      rw [add_smul, hv, zero_add, smul_assoc, one_smul]
    · rwa [← mul_smul]
  · intro v hv n
    induction n with
    | zero =>
      simp only [pow_zero, one_smul, Nat.cast_zero, zero_add]
      rw [shoHamiltonian_alt, sub_smul, mul_smul, hv, smul_zero, zero_sub, smul_assoc, one_smul,
        neg_smul]
    | succ n ih =>
      rw [pow_succ', mul_smul]
      have hcomm : shoHamiltonian S * S.a = S.a * shoHamiltonian S - S.a := by
        have := sho_comm_a S
        calc shoHamiltonian S * S.a
            = S.a * shoHamiltonian S +
                (shoHamiltonian S * S.a - S.a * shoHamiltonian S) := by noncomm_ring
          _ = S.a * shoHamiltonian S - S.a := by rw [this]; noncomm_ring
      rw [← mul_smul, hcomm, sub_smul, mul_smul, ih, smul_comm]
      have hsub : (-((n : ℝ) + 1 / 2)) • (S.a • (S.a ^ n • v)) - S.a • (S.a ^ n • v) =
          (-(((n + 1 : ℕ) : ℝ) + 1 / 2)) • (S.a • (S.a ^ n • v)) := by
        have h1 : S.a • (S.a ^ n • v) = (1 : ℝ) • (S.a • (S.a ^ n • v)) := (one_smul ℝ _).symm
        conv_lhs => rhs; rw [h1]
        rw [← sub_smul]
        push_cast
        congr 1
        ring
      exact hsub
  · intro v hv
    refine ⟨?_, ?_⟩
    · rw [shoHamiltonian_alt, sub_smul, hv, zero_sub, smul_assoc, one_smul, neg_smul]
    · rwa [← mul_smul]

end FourSHORepresentations

section JordanExceptionalPointAndZeroNorm

/-- The `2 × 2` Jordan-block Hamiltonian `M = !![1, 1; 0, 1]` at an exceptional point (Eq. 4.1). -/
def jordanM : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 0, 1]

/-- The PT / pseudo-Hermitian metric `V = !![0, 1; 1, 0]` intertwining `M` and `Mᴴ`. -/
def jordanV : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- Nilpotent part `σ₊ = M - I = !![0, 1; 0, 0]`. -/
def jordanN : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]

/-- **Jordan-Block Exceptional Point, Zero-Norm Overlap & Pseudo-Hermiticity (Eqs. 4.1–4.3)**:
1. `M - 1 = σ₊ ≠ 0` and `(M - 1)² = 0` (non-diagonalizable exceptional point);
2. `e₀ = ![1, 0]` is a right eigenvector (`M *ᵥ e₀ = e₀`) and `l₀ = ![0, 1]` is a left eigenvector
   (`l₀ ᵥ* M = l₀`) with **zero overlap** `l₀ ⬝ᵥ e₀ = 0` and **zero `V`-norm** `star e₀ ⬝ᵥ (jordanV *ᵥ e₀) = 0`;
3. `jordanV * jordanM = jordanMᴴ * jordanV` (pseudo-Hermiticity);
4. `exp((-I * t) • jordanM) = exp(-I * t) • (1 - (I * t) • jordanN)` (linear-in-`t` evolution). -/
theorem jordanM_exceptional_zero_norm_and_exp (t : ℂ) :
    (jordanM - 1 = jordanN ∧ jordanN ≠ 0 ∧ jordanN * jordanN = 0) ∧
    (jordanM *ᵥ ![1, 0] = ![1, 0] ∧ ![0, 1] ᵥ* jordanM = ![0, 1] ∧
      (![0, 1] : Fin 2 → ℂ) ⬝ᵥ ![1, 0] = 0 ∧
      star (![1, 0] : Fin 2 → ℂ) ⬝ᵥ (jordanV *ᵥ ![1, 0]) = 0) ∧
    (jordanV * jordanM = jordanMᴴ * jordanV) ∧
    NormedSpace.exp ((-Complex.I * t) • jordanM) =
      Complex.exp (-Complex.I * t) • (1 - (Complex.I * t) • jordanN) := by
  have hsub : jordanM - 1 = jordanN := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [jordanM, jordanN]
  have hne : jordanN ≠ 0 := by
    intro h0
    have h01 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 0 1) h0
    simp [jordanN] at h01
  have hsq : jordanN * jordanN = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [jordanN, Matrix.mul_apply, Fin.sum_univ_two]
  have hright : jordanM *ᵥ ![1, 0] = ![1, 0] := by
    ext i; fin_cases i <;> simp [jordanM, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hleft : ![0, 1] ᵥ* jordanM = ![0, 1] := by
    ext j; fin_cases j <;> simp [jordanM, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have hoverlap : (![0, 1] : Fin 2 → ℂ) ⬝ᵥ ![1, 0] = 0 := by
    simp [dotProduct, Fin.sum_univ_two]
  have hvnorm : star (![1, 0] : Fin 2 → ℂ) ⬝ᵥ (jordanV *ᵥ ![1, 0]) = 0 := by
    simp [jordanV, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hpseudo : jordanV * jordanM = jordanMᴴ * jordanV := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [jordanV, jordanM, Matrix.mul_apply, Fin.sum_univ_two]
  have hexp : NormedSpace.exp ((-Complex.I * t) • jordanM) =
      Complex.exp (-Complex.I * t) • (1 - (Complex.I * t) • jordanN) := by
    have hsplit : (-Complex.I * t) • jordanM =
        ((-Complex.I * t) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) + ((-Complex.I * t) • jordanN) := by
      have hM : jordanM = 1 + jordanN := by rw [← hsub]; abel
      rw [hM, smul_add]
    have hcomm : Commute ((-Complex.I * t) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
        ((-Complex.I * t) • jordanN) :=
      ((Commute.one_left jordanN).smul_left _).smul_right _
    rw [hsplit, Matrix.exp_add_of_commute _ _ hcomm]
    have h1 : NormedSpace.exp ((-Complex.I * t) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
        Complex.exp (-Complex.I * t) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      have hd : (-Complex.I * t) • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
          Matrix.diagonal (fun _ : Fin 2 => -Complex.I * t) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [hd, Matrix.exp_diagonal]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Complex.exp_eq_exp_ℂ]
    have hN2 : ((-Complex.I * t) • jordanN) ^ 2 = 0 := by
      rw [sq, smul_mul_smul_comm, hsq, smul_zero]
    have h2 : NormedSpace.exp ((-Complex.I * t) • jordanN) = 1 - (Complex.I * t) • jordanN := by
      rw [NormedSpace.exp_eq_tsum ℂ]
      dsimp only
      rw [tsum_eq_sum (s := Finset.range 2)]
      · simp [Finset.sum_range_succ, neg_smul, sub_eq_add_neg]
      · intro k hk
        simp only [Finset.mem_range, not_lt] at hk
        have hpow : ((-Complex.I * t) • jordanN) ^ k = 0 := by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
          rw [pow_add, hN2, zero_mul]
        rw [hpow, smul_zero]
    rw [h1, h2, Matrix.smul_mul, Matrix.one_mul]
  exact ⟨⟨hsub, hne, hsq⟩, ⟨hright, hleft, hoverlap, hvnorm⟩, hpseudo, hexp⟩

/-- **Exact Linear-in-`t` Schrödinger Equation Solution (Eq. 4.4) & Time-Independent `V`-Norm**:
For `ψ(t) = exp(-i t) ![g - i t f, f]`:
1. `i * dψ/dt = jordanM *ᵥ ψ(t)` holds for every `t : ℝ` (via `HasDerivAt`);
2. The `V`-metric norm `star (ψ t) ⬝ᵥ (jordanV *ᵥ ψ t)` is constant in `t` (`2 * (star f * g).re`),
   independent of `t` despite linear growth in `ψ(t)`. -/
theorem jordanM_schrodinger_linear_t_and_V_norm (f g : ℂ) (t : ℝ) :
    let ψ : ℝ → Fin 2 → ℂ := fun s =>
      Complex.exp (-Complex.I * (s : ℂ)) • ![g - Complex.I * (s : ℂ) * f, f]
    HasDerivAt (fun s => ψ s 0) ((-Complex.I) * (jordanM *ᵥ ψ t) 0) t ∧
    HasDerivAt (fun s => ψ s 1) ((-Complex.I) * (jordanM *ᵥ ψ t) 1) t ∧
    star (ψ t) ⬝ᵥ (jordanV *ᵥ ψ t) = star f * g + star g * f := by
  intro ψ
  have hlexp : HasDerivAt (fun s : ℝ => Complex.exp (-Complex.I * (s : ℂ)))
      ((-Complex.I) * Complex.exp (-Complex.I * (t : ℂ))) t := by
    have hlin : HasDerivAt (fun s : ℝ => -Complex.I * (s : ℂ)) (-Complex.I) t := by
      simpa using (hasDerivAt_id t).ofReal_comp.const_mul (-Complex.I)
    simpa [mul_comm] using hlin.cexp
  have hlin0 : HasDerivAt (fun s : ℝ => g - Complex.I * (s : ℂ) * f) (-Complex.I * f) t := by
    have hs := ((hasDerivAt_id t).ofReal_comp.const_mul Complex.I).mul_const f
    simpa [mul_assoc, Pi.sub_def] using (hasDerivAt_const t g).sub hs
  have h0 : HasDerivAt (fun s => ψ s 0) ((-Complex.I) * (jordanM *ᵥ ψ t) 0) t := by
    have hprod := hlexp.mul hlin0
    have hfun : (fun s => ψ s 0) =
        fun s : ℝ => Complex.exp (-Complex.I * (s : ℂ)) * (g - Complex.I * (s : ℂ) * f) := by
      ext s; simp [ψ]
    rw [hfun]
    convert hprod using 1
    simp only [ψ, jordanM, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply,
      smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have h1 : HasDerivAt (fun s => ψ s 1) ((-Complex.I) * (jordanM *ᵥ ψ t) 1) t := by
    have hprod := hlexp.mul_const f
    have hfun : (fun s => ψ s 1) =
        fun s : ℝ => Complex.exp (-Complex.I * (s : ℂ)) * f := by
      ext s; simp [ψ]
    rw [hfun]
    convert hprod using 1
    simp only [ψ, jordanM, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply,
      smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hv : star (ψ t) ⬝ᵥ (jordanV *ᵥ ψ t) = star f * g + star g * f := by
    have hnorm : starRingEnd ℂ (Complex.exp (-Complex.I * (t : ℂ))) *
        Complex.exp (-Complex.I * (t : ℂ)) = 1 := by
      rw [← Complex.exp_conj]
      simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]
      rw [← Complex.exp_add]
      simp
    simp only [ψ, jordanV, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.star_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      star_mul', RCLike.star_def, map_sub, map_mul, Complex.conj_I, Complex.conj_ofReal,
      zero_mul, add_zero, zero_add, one_mul]
    calc (starRingEnd ℂ (Complex.exp (-Complex.I * (t : ℂ))) *
          (starRingEnd ℂ g - -Complex.I * (t : ℂ) * starRingEnd ℂ f)) *
            (Complex.exp (-Complex.I * (t : ℂ)) * f) +
          (starRingEnd ℂ (Complex.exp (-Complex.I * (t : ℂ))) * starRingEnd ℂ f) *
            (Complex.exp (-Complex.I * (t : ℂ)) * (g - Complex.I * (t : ℂ) * f))
        = (starRingEnd ℂ (Complex.exp (-Complex.I * (t : ℂ))) *
            Complex.exp (-Complex.I * (t : ℂ))) *
            ((starRingEnd ℂ g + Complex.I * (t : ℂ) * starRingEnd ℂ f) * f +
              starRingEnd ℂ f * (g - Complex.I * (t : ℂ) * f)) := by ring
      _ = 1 * (starRingEnd ℂ f * g + starRingEnd ℂ g * f) := by
            rw [hnorm]; ring
      _ = starRingEnd ℂ f * g + starRingEnd ℂ g * f := one_mul _
  exact ⟨h0, h1, hv⟩

end JordanExceptionalPointAndZeroNorm

section StokesWedgeConvergence

/-- **Pure-Imaginary Stokes Wedge Convergence (`q = i y`)**:
For `c > 0`, `exp(c q²)` diverges on the real axis as `q → ∞`, whereas on the pure imaginary
Stokes wedge `q = i y` its modulus is `exp(-c y²) → 0` as `y → ∞`. -/
theorem stokes_wedge_imag_axis_convergence {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun q : ℝ => Real.exp (c * q ^ 2)) Filter.atTop Filter.atTop ∧
    (∀ y : ℝ, ‖Complex.exp ((c : ℂ) * ((Complex.I * (y : ℂ)) ^ 2))‖ = Real.exp (-c * y ^ 2)) ∧
    Filter.Tendsto (fun y : ℝ => ‖Complex.exp ((c : ℂ) * ((Complex.I * (y : ℂ)) ^ 2))‖)
      Filter.atTop (nhds 0) := by
  refine ⟨?_, ?_, ?_⟩
  · have hsq : Filter.Tendsto (fun q : ℝ => q ^ 2) Filter.atTop Filter.atTop :=
      Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)
    have hmul : Filter.Tendsto (fun q : ℝ => c * q ^ 2) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop hc hsq
    exact Real.tendsto_exp_atTop.comp hmul
  · intro y
    rw [Complex.norm_exp]
    have hre : ((c : ℂ) * (Complex.I * (y : ℂ)) ^ 2).re = -c * y ^ 2 := by
      have hi2 : (Complex.I * (y : ℂ)) ^ 2 = -((y ^ 2 : ℝ) : ℂ) := by
        rw [mul_pow, Complex.I_sq]
        push_cast
        ring
      rw [hi2, mul_neg, Complex.neg_re, ← Complex.ofReal_mul, Complex.ofReal_re]
      ring
    rw [hre]
  · have hfun : (fun y : ℝ => ‖Complex.exp ((c : ℂ) * ((Complex.I * (y : ℂ)) ^ 2))‖) =
        fun y : ℝ => Real.exp (-c * y ^ 2) := by
      ext y
      rw [Complex.norm_exp]
      have hi2 : (Complex.I * (y : ℂ)) ^ 2 = -((y ^ 2 : ℝ) : ℂ) := by
        rw [mul_pow, Complex.I_sq]
        push_cast
        ring
      rw [hi2, mul_neg, Complex.neg_re, ← Complex.ofReal_mul, Complex.ofReal_re]
      ring_nf
    rw [hfun]
    have hsq : Filter.Tendsto (fun y : ℝ => y ^ 2) Filter.atTop Filter.atTop :=
      Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)
    have hmul : Filter.Tendsto (fun y : ℝ => c * y ^ 2) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop hc hsq
    have hneg : Filter.Tendsto (fun y : ℝ => -c * y ^ 2) Filter.atTop Filter.atBot := by
      exact (Filter.tendsto_neg_atTop_atBot.comp hmul).congr fun y => by
        dsimp [Function.comp_def]; rw [neg_mul]
    exact Real.tendsto_exp_atBot.comp hneg

end StokesWedgeConvergence

/-- Explicit non-commutativity witness between the Jordan operator `jordanM` and its Krein
metric `jordanV` (`jordanM * jordanV ≠ jordanV * jordanM`). -/
theorem jordanM_jordanV_noncomm_witness : jordanM * jordanV ≠ jordanV * jordanM := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp [jordanM, jordanV, Matrix.mul_apply, Fin.sum_univ_two] at h00

end InfoGeometry.Krein.MannheimSHOExceptionalRepresentations
