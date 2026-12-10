/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import InfoGeometry.Algebra.FiniteSpinAlgebra
import InfoGeometry.Geometry.RindlerLapseCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Quantum Proper-Time Hamiltonian, COW vs. Time-Dilation Splitting, and Entanglement

Derives clock–path entanglement and interference visibility from the unitary
Schrödinger evolution of a bipartite `path ⊗ internal_clock` system (`Fin 2 × Fin 2`),
reusing `InfoGeometry.Geometry.RindlerLapseCalculus.lapse`:

1. Splits the post-Newtonian clock Hamiltonian into the commuting COW mass term
   `cowHamiltonian` (`m N(x) ⊗ I`) and internal time-dilation term
   `clockCouplingHamiltonian` (`N(x) ⊗ H_int`), proving `i dU/dt = H_tot U`.
2. Proves the reduced path purity formula
   `Tr(ρ_path²) = 1/2 + 1/2 * cos²((ω₁ - ω₀)(τ₁ - τ₀) / 2)`
   for an initially separable `(path_+ ⊗ clock_+)` state, independent of the COW mass `m`.
3. Separates the pure Newtonian/COW limit (`ω₁ = ω₀` or `τ₁ = τ₀`, purity `= 1`) from
   proper-time clock–path entanglement (`sin(...) ≠ 0 → purity < 1`, dropping to `1/2`
   at a half-period), specialized to `RindlerLapseCalculus.lapse`.
-/

noncomputable section

namespace InfoGeometry.Quantum.QuantumProperTimeHamiltonian

open Matrix Complex
open InfoGeometry.Algebra.FiniteSpin
open InfoGeometry.Geometry.RindlerLapseCalculus

/-! ## 1. Bipartite `path ⊗ clock` Carrier and Non-Commutativity Guards (`T16`) -/

local notation "BipartiteState" => Fin 2 × Fin 2 → ℂ
local notation "BipartiteOp" => Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ

/-- Explicit Kronecker product on `Fin 2 × Fin 2`. -/
def kronProd (A B : Mat2C) : BipartiteOp :=
  fun i j => A i.1 j.1 * B i.2 j.2

@[simp] theorem kronProd_apply (A B : Mat2C) (i j : Fin 2 × Fin 2) :
    kronProd A B i j = A i.1 j.1 * B i.2 j.2 := rfl

theorem kronProd_mul (A₁ A₂ B₁ B₂ : Mat2C) :
    kronProd A₁ B₁ * kronProd A₂ B₂ = kronProd (A₁ * A₂) (B₁ * B₂) := by
  ext i j
  simp only [Matrix.mul_apply, kronProd_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

def sigZ : Mat2C := !![1, 0; 0, -1]
def sigX : Mat2C := !![0, 1; 1, 0]

/-- Non-commutativity witness on `Mat2C` (`[σ_z, σ_x] ≠ 0`). -/
theorem mat2C_sigZ_sigX_noncomm : sigZ * sigX ≠ sigX * sigZ := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [sigZ, sigX, Matrix.mul_apply, Fin.sum_univ_two] at h01
  norm_num at h01

/-- Non-commutativity witness on `BipartiteOp` (`[σ_z ⊗ I, σ_x ⊗ I] ≠ 0`). -/
theorem bipartiteOp_path_noncomm :
    kronProd sigZ (1 : Mat2C) * kronProd sigX (1 : Mat2C) ≠
      kronProd sigX (1 : Mat2C) * kronProd sigZ (1 : Mat2C) := by
  intro h
  have h01 := congrFun (congrFun h (0, 0)) (1, 0)
  simp [kronProd, sigZ, sigX, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] at h01
  norm_num at h01

/-! ## 2. Proper-Time Operator, COW vs. Time-Dilation Splitting, and Schrödinger Flow -/

/-- Path-conditioned proper-time operator `diag(τ₀, τ₁)`. -/
def properTimeOp (τ₀ τ₁ : ℝ) : Mat2C :=
  Matrix.diagonal ![(τ₀ : ℂ), (τ₁ : ℂ)]

/-- Rindler proper-time operator `t * diag(lapse a x₀, lapse a x₁)`. -/
def rindlerProperTimeOp (a x₀ x₁ t : ℝ) : Mat2C :=
  properTimeOp (t * lapse a x₀) (t * lapse a x₁)

theorem rindlerProperTimeOp_diff (a x₀ x₁ t : ℝ) :
    t * lapse a x₁ - t * lapse a x₀ = a * (x₁ - x₀) * t := by
  unfold lapse
  ring

/-- COW (mass × gravitational potential) term `m N(x) ⊗ I`, affecting only path phase. -/
def cowHamiltonian (m N₀ N₁ : ℝ) : BipartiteOp :=
  kronProd (Matrix.diagonal ![(m * N₀ : ℂ), (m * N₁ : ℂ)]) (1 : Mat2C)

/-- Internal clock–gravity coupling `N(x) ⊗ H_int`, entangling internal levels with path. -/
def clockCouplingHamiltonian (ω₀ ω₁ N₀ N₁ : ℝ) : BipartiteOp :=
  kronProd (Matrix.diagonal ![(N₀ : ℂ), (N₁ : ℂ)])
    (Matrix.diagonal ![(ω₀ : ℂ), (ω₁ : ℂ)])

/-- Total post-Newtonian clock Hamiltonian `H_tot = H_COW + H_clock`. -/
def properTimeTotalHamiltonian (m ω₀ ω₁ N₀ N₁ : ℝ) : BipartiteOp :=
  cowHamiltonian m N₀ N₁ + clockCouplingHamiltonian ω₀ ω₁ N₀ N₁

private lemma kronProd_diagonal (d₁ d₂ : Fin 2 → ℂ) :
    kronProd (Matrix.diagonal d₁) (Matrix.diagonal d₂) =
      Matrix.diagonal fun p : Fin 2 × Fin 2 => d₁ p.1 * d₂ p.2 := by
  ext i j
  rcases i with ⟨ia, ib⟩
  rcases j with ⟨ja, jb⟩
  fin_cases ia <;> fin_cases ib <;> fin_cases ja <;> fin_cases jb <;> simp [kronProd]

private lemma properTimeTotalHamiltonian_eq_diagonal (m ω₀ ω₁ N₀ N₁ : ℝ) :
    properTimeTotalHamiltonian m ω₀ ω₁ N₀ N₁ =
      Matrix.diagonal fun p : Fin 2 × Fin 2 =>
        (((m + (if p.2 = 0 then ω₀ else ω₁)) * (if p.1 = 0 then N₀ else N₁) : ℝ) : ℂ) := by
  dsimp [properTimeTotalHamiltonian, cowHamiltonian, clockCouplingHamiltonian]
  rw [← Matrix.diagonal_one (α := ℂ), kronProd_diagonal, kronProd_diagonal]
  ext i j
  rcases i with ⟨ia, ib⟩
  rcases j with ⟨ja, jb⟩
  fin_cases ia <;> fin_cases ib <;> fin_cases ja <;> fin_cases jb <;>
    simp <;> ring

theorem cow_clock_commute (m ω₀ ω₁ N₀ N₁ : ℝ) :
    cowHamiltonian m N₀ N₁ * clockCouplingHamiltonian ω₀ ω₁ N₀ N₁ =
      clockCouplingHamiltonian ω₀ ω₁ N₀ N₁ * cowHamiltonian m N₀ N₁ := by
  simp only [cowHamiltonian, clockCouplingHamiltonian]
  rw [← Matrix.diagonal_one (α := ℂ), kronProd_diagonal, kronProd_diagonal,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  ext p
  ring

/-- Unitary evolution operator `U(m, ω₀, ω₁, τ₀, τ₁) = exp(-i (m + ω_k) τ_i)`. -/
def unitaryEvolution (m ω₀ ω₁ τ₀ τ₁ : ℝ) : BipartiteOp :=
  Matrix.diagonal fun p : Fin 2 × Fin 2 =>
    let τ := if p.1 = 0 then τ₀ else τ₁
    let ω := if p.2 = 0 then ω₀ else ω₁
    Complex.exp (-Complex.I * (((m + ω) * τ : ℝ) : ℂ))

theorem unitaryEvolution_eq_cow_mul_clock (m ω₀ ω₁ τ₀ τ₁ : ℝ) :
    unitaryEvolution m ω₀ ω₁ τ₀ τ₁ =
      unitaryEvolution m 0 0 τ₀ τ₁ * unitaryEvolution 0 ω₀ ω₁ τ₀ τ₁ := by
  ext i j
  by_cases hij : i = j
  · subst hij
    rcases i with ⟨a, b⟩
    fin_cases a <;> fin_cases b <;>
    · simp only [unitaryEvolution, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq,
        Fin.isValue]
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
  · simp [unitaryEvolution, hij]

theorem unitaryEvolution_unitary (m ω₀ ω₁ τ₀ τ₁ : ℝ) :
    (unitaryEvolution m ω₀ ω₁ τ₀ τ₁)ᴴ * unitaryEvolution m ω₀ ω₁ τ₀ τ₁ = 1 ∧
    unitaryEvolution m ω₀ ω₁ τ₀ τ₁ * (unitaryEvolution m ω₀ ω₁ τ₀ τ₁)ᴴ = 1 := by
  have hdiagConj :
      (unitaryEvolution m ω₀ ω₁ τ₀ τ₁)ᴴ =
        Matrix.diagonal fun p : Fin 2 × Fin 2 =>
          let τ := if p.1 = 0 then τ₀ else τ₁
          let ω := if p.2 = 0 then ω₀ else ω₁
          Complex.exp (Complex.I * (((m + ω) * τ : ℝ) : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.conjTranspose_apply, unitaryEvolution, Matrix.diagonal_apply_eq,
        Complex.star_def]
      rw [← Complex.exp_conj]
      simp [Complex.conj_I, Complex.conj_ofReal]
    · simp [Matrix.conjTranspose_apply, unitaryEvolution, hij, Ne.symm hij]
  rw [hdiagConj]
  dsimp [unitaryEvolution]
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  constructor
  · ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      rw [← Complex.exp_add, show Complex.I * _ + -Complex.I * _ = 0 by ring, Complex.exp_zero]
    · simp [hij]
  · ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      rw [← Complex.exp_add, show -Complex.I * _ + Complex.I * _ = 0 by ring, Complex.exp_zero]
    · simp [hij]

private lemma exp_phase_hasDerivAt (a b t : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp (-Complex.I * ((a * (s * b) : ℝ) : ℂ)))
      (-Complex.I * (((a * b : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((a * (t * b) : ℝ) : ℂ)))) t := by
  have hlin : HasDerivAt (fun s : ℝ => -Complex.I * ((a * (s * b) : ℝ) : ℂ))
      (-Complex.I * ((a * b : ℝ) : ℂ)) t := by
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    have h2 := h1.const_mul (-Complex.I * ((a * b : ℝ) : ℂ))
    convert h2 using 1
    · funext s; push_cast; ring
    · ring
  have hcexp := hlin.cexp
  convert hcexp using 1
  ring

/-- The unitary evolution solves the exact Schrödinger equation `i dU/dt = H_tot U`
entrywise at proper times `τ_i(t) = t * N_i`. -/
theorem unitaryEvolution_schrodinger_hasDerivAt (m ω₀ ω₁ N₀ N₁ t : ℝ) :
    ∀ i j : Fin 2 × Fin 2,
      HasDerivAt (fun s => unitaryEvolution m ω₀ ω₁ (s * N₀) (s * N₁) i j)
        (-Complex.I * (properTimeTotalHamiltonian m ω₀ ω₁ N₀ N₁ *
          unitaryEvolution m ω₀ ω₁ (t * N₀) (t * N₁)) i j) t := by
  intro i j
  rw [properTimeTotalHamiltonian_eq_diagonal]
  dsimp [unitaryEvolution]
  rw [Matrix.diagonal_mul_diagonal]
  by_cases hij : i = j
  · subst hij
    rcases i with ⟨a, b⟩
    fin_cases a <;> fin_cases b
    · simpa [Matrix.diagonal_apply_eq] using exp_phase_hasDerivAt (m + ω₀) N₀ t
    · simpa [Matrix.diagonal_apply_eq] using exp_phase_hasDerivAt (m + ω₁) N₀ t
    · simpa [Matrix.diagonal_apply_eq] using exp_phase_hasDerivAt (m + ω₀) N₁ t
    · simpa [Matrix.diagonal_apply_eq] using exp_phase_hasDerivAt (m + ω₁) N₁ t
  · have hzero : (fun s => (Matrix.diagonal fun p : Fin 2 × Fin 2 =>
        Complex.exp (-Complex.I * (((m + if p.2 = 0 then ω₀ else ω₁) *
          if p.1 = 0 then s * N₀ else s * N₁ : ℝ) : ℂ))) i j) = fun _ => 0 := by
      funext s; simp [hij]
    rw [hzero, Matrix.diagonal_apply_ne _ hij, mul_zero]
    exact hasDerivAt_const t 0

/-! ## 3. Reduced Path State, Visibility, and COW vs. Proper-Time Entanglement -/

/-- Separable initial state `(|0⟩ + |1⟩)/√2 ⊗ (|0⟩ + |1⟩)/√2`. -/
def initialSeparableState : BipartiteState := fun _ => (1 / 2 : ℂ)

theorem initialSeparableState_normSq :
    ∑ p : Fin 2 × Fin 2, Complex.normSq (initialSeparableState p) = 1 := by
  simp [initialSeparableState]
  norm_num

/-- Unitary time-evolved bipartite state `|ψ⟩ = U |ψ₀⟩`. -/
def evolvedState (m ω₀ ω₁ τ₀ τ₁ : ℝ) : BipartiteState :=
  (unitaryEvolution m ω₀ ω₁ τ₀ τ₁).mulVec initialSeparableState

/-- Reduced path density matrix obtained by partial trace over the internal clock. -/
def reducedPathRho (m ω₀ ω₁ τ₀ τ₁ : ℝ) : Mat2C :=
  Matrix.of fun i j =>
    ∑ k : Fin 2, evolvedState m ω₀ ω₁ τ₀ τ₁ (i, k) *
      starRingEnd ℂ (evolvedState m ω₀ ω₁ τ₀ τ₁ (j, k))

/-- Purity `Tr(ρ_path²)` of a `2 × 2` density matrix. -/
def purity2 (ρ : Mat2C) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2, Complex.normSq (ρ i j)

private lemma normSq_half_exp_add_exp (α β : ℝ) :
    Complex.normSq ((1 / 4 : ℂ) * (Complex.exp (Complex.I * (α : ℂ)) +
        Complex.exp (Complex.I * (β : ℂ)))) =
      (1 / 4 : ℝ) * Real.cos ((α - β) / 2) ^ 2 := by
  have h1 : Complex.exp (Complex.I * (α : ℂ)) = (Real.cos α : ℂ) + (Real.sin α : ℂ) * Complex.I := by
    rw [mul_comm]; exact Complex.exp_ofReal_mul_I α
  have h2 : Complex.exp (Complex.I * (β : ℂ)) = (Real.cos β : ℂ) + (Real.sin β : ℂ) * Complex.I := by
    rw [mul_comm]; exact Complex.exp_ofReal_mul_I β
  rw [h1, h2]
  have hnorm : Complex.normSq ((1 / 4 : ℂ) * (((Real.cos α : ℂ) + (Real.sin α : ℂ) * Complex.I) +
      ((Real.cos β : ℂ) + (Real.sin β : ℂ) * Complex.I))) =
      ((Real.cos α + Real.cos β) ^ 2 + (Real.sin α + Real.sin β) ^ 2) / 16 := by
    rw [Complex.normSq_mul, show Complex.normSq (1 / 4 : ℂ) = 1 / 16 by norm_num [Complex.normSq_apply],
      Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [hnorm]
  have hcos : Real.cos (α - β) = Real.cos α * Real.cos β + Real.sin α * Real.sin β :=
    Real.cos_sub α β
  have hsq1 := Real.cos_sq_add_sin_sq α
  have hsq2 := Real.cos_sq_add_sin_sq β
  have hhalf : Real.cos ((α - β) / 2) ^ 2 = (1 + Real.cos (α - β)) / 2 := by
    have h2x := Real.cos_two_mul ((α - β) / 2)
    rw [show 2 * ((α - β) / 2) = α - β by ring] at h2x
    linarith [Real.cos_sq_add_sin_sq ((α - β) / 2)]
  rw [hhalf, hcos]
  linarith

private lemma complex_exp_add_split (m ω dτ : ℝ) :
    Complex.exp (Complex.I * (((m + ω) * dτ : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((m * dτ : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((ω * dτ : ℝ) : ℂ)) := by
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma complex_half_quarter_mul (z w : ℂ) :
    (1 / 2 : ℂ) * z * ((1 / 2 : ℂ) * w) = (1 / 4 : ℂ) * (z * w) := by
  ring

private lemma complex_factor_quarter_sum (a b c : ℂ) :
    (1 / 4 : ℂ) * (a * b) + (1 / 4 : ℂ) * (a * c) =
      a * ((1 / 4 : ℂ) * (b + c)) := by
  ring

private lemma real_cos_sq_lt_one_of_sin_ne_zero (θ : ℝ) (hsin : Real.sin θ ≠ 0) :
    1 / 2 + (1 / 2 : ℝ) * Real.cos θ ^ 2 < 1 := by
  have hsin_pos : 0 < Real.sin θ ^ 2 := sq_pos_of_ne_zero hsin
  have hcos_lt : Real.cos θ ^ 2 < 1 := by
    linarith [Real.cos_sq_add_sin_sq θ]
  linarith

private lemma real_mul_div_two_comm (a b c d : ℝ) :
    (a * (b - c) - d * (b - c)) / 2 = ((a - d) * (b - c)) / 2 := by
  ring

private lemma real_purity_sum_reduce (c : ℝ) :
    (1 / 4 : ℝ) + (1 / 4 : ℝ) * c ^ 2 + ((1 / 4 : ℝ) * c ^ 2 + (1 / 4 : ℝ)) =
      1 / 2 + (1 / 2 : ℝ) * c ^ 2 := by
  ring

private lemma evolvedState_apply (m ω₀ ω₁ τ₀ τ₁ : ℝ) (i k : Fin 2) :
    evolvedState m ω₀ ω₁ τ₀ τ₁ (i, k) =
      (1 / 2 : ℂ) * Complex.exp (-Complex.I * (((m + (if k = 0 then ω₀ else ω₁)) *
        (if i = 0 then τ₀ else τ₁) : ℝ) : ℂ)) := by
  dsimp [evolvedState, unitaryEvolution, initialSeparableState, Matrix.mulVec, dotProduct]
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two]
  fin_cases i <;> fin_cases k <;> simp [mul_comm]

private lemma complex_exp_neg_I_mul_conj (x : ℝ) :
    Complex.exp (-Complex.I * (x : ℂ)) *
      starRingEnd ℂ (Complex.exp (-Complex.I * (x : ℂ))) = 1 := by
  rw [← Complex.exp_conj]
  simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]
  rw [← Complex.exp_add, show -Complex.I * (x : ℂ) + Complex.I * (x : ℂ) = 0 by ring,
    Complex.exp_zero]

private lemma complex_exp_cross_pair (a b : ℝ) :
    Complex.exp (-Complex.I * (a : ℂ)) *
      starRingEnd ℂ (Complex.exp (-Complex.I * (b : ℂ))) =
        Complex.exp (Complex.I * ((b - a : ℝ) : ℂ)) := by
  rw [← Complex.exp_conj]
  simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma normSq_exp_I_ofReal (x : ℝ) :
    Complex.normSq (Complex.exp (Complex.I * (x : ℂ))) = 1 := by
  have h : (Complex.normSq (Complex.exp (Complex.I * (x : ℂ))) : ℂ) = 1 := by
    rw [Complex.normSq_eq_conj_mul_self, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    rw [← Complex.exp_add, show -Complex.I * (x : ℂ) + Complex.I * (x : ℂ) = 0 by ring,
      Complex.exp_zero]
  exact_mod_cast h

theorem evolved_reducedPath_entries (m ω₀ ω₁ τ₀ τ₁ : ℝ) :
    reducedPathRho m ω₀ ω₁ τ₀ τ₁ 0 0 = (1 / 2 : ℂ) ∧
    reducedPathRho m ω₀ ω₁ τ₀ τ₁ 1 1 = (1 / 2 : ℂ) ∧
    Complex.normSq (reducedPathRho m ω₀ ω₁ τ₀ τ₁ 0 1) =
      (1 / 4 : ℝ) * Real.cos ((ω₁ - ω₀) * (τ₁ - τ₀) / 2) ^ 2 ∧
    Complex.normSq (reducedPathRho m ω₀ ω₁ τ₀ τ₁ 1 0) =
      (1 / 4 : ℝ) * Real.cos ((ω₁ - ω₀) * (τ₁ - τ₀) / 2) ^ 2 := by
  have hhalf_conj : starRingEnd ℂ (1 / 2 : ℂ) = 1 / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal]
  have hdiag : ∀ i : Fin 2, reducedPathRho m ω₀ ω₁ τ₀ τ₁ i i = (1 / 2 : ℂ) := by
    intro i
    dsimp [reducedPathRho]
    rw [Fin.sum_univ_two, evolvedState_apply, evolvedState_apply]
    simp only [map_mul, hhalf_conj, complex_half_quarter_mul, complex_exp_neg_I_mul_conj, mul_one]
    norm_num
  have h01_eq :
      reducedPathRho m ω₀ ω₁ τ₀ τ₁ 0 1 =
        Complex.exp (Complex.I * ((m * (τ₁ - τ₀) : ℝ) : ℂ)) *
          ((1 / 4 : ℂ) * (Complex.exp (Complex.I * ((ω₀ * (τ₁ - τ₀) : ℝ) : ℂ)) +
            Complex.exp (Complex.I * ((ω₁ * (τ₁ - τ₀) : ℝ) : ℂ)))) := by
    dsimp [reducedPathRho]
    rw [Fin.sum_univ_two]
    simp only [evolvedState_apply, Fin.isValue, show ((1 : Fin 2) = 0) ↔ False by decide,
      ↓reduceIte, map_mul, hhalf_conj, complex_half_quarter_mul, complex_exp_cross_pair]
    rw [show (m + ω₀) * τ₁ - (m + ω₀) * τ₀ = (m + ω₀) * (τ₁ - τ₀) from (mul_sub (m + ω₀) τ₁ τ₀).symm,
      show (m + ω₁) * τ₁ - (m + ω₁) * τ₀ = (m + ω₁) * (τ₁ - τ₀) from (mul_sub (m + ω₁) τ₁ τ₀).symm,
      complex_exp_add_split, complex_exp_add_split, complex_factor_quarter_sum]
  have h01_ns : Complex.normSq (reducedPathRho m ω₀ ω₁ τ₀ τ₁ 0 1) =
      (1 / 4 : ℝ) * Real.cos ((ω₁ - ω₀) * (τ₁ - τ₀) / 2) ^ 2 := by
    rw [h01_eq, Complex.normSq_mul, normSq_exp_I_ofReal, one_mul, normSq_half_exp_add_exp,
      real_mul_div_two_comm, ← neg_sub ω₁ ω₀, neg_mul, neg_div, Real.cos_neg]
  have h10_conj : reducedPathRho m ω₀ ω₁ τ₀ τ₁ 1 0 =
      starRingEnd ℂ (reducedPathRho m ω₀ ω₁ τ₀ τ₁ 0 1) := by
    dsimp [reducedPathRho]
    simp only [Fin.sum_univ_two, map_add, map_mul]
    have hss : ∀ z : ℂ, starRingEnd ℂ (starRingEnd ℂ z) = z := fun z => by
      simp
    rw [hss, hss, mul_comm (evolvedState m ω₀ ω₁ τ₀ τ₁ (1, 0)),
      mul_comm (evolvedState m ω₀ ω₁ τ₀ τ₁ (1, 1))]
  refine ⟨hdiag 0, hdiag 1, h01_ns, ?_⟩
  rw [h10_conj, Complex.normSq_conj, h01_ns]

/-- Squared path visibility is the squared coherence normalized by the balanced
path populations.  The exact two-level clock law depends only on the internal
frequency gap and proper-time difference. -/
theorem evolved_path_visibility_squared (m ω₀ ω₁ τ₀ τ₁ : ℝ) :
    4 * Complex.normSq (reducedPathRho m ω₀ ω₁ τ₀ τ₁ 0 1) =
      Real.cos ((ω₁ - ω₀) * (τ₁ - τ₀) / 2) ^ 2 := by
  rw [(evolved_reducedPath_entries m ω₀ ω₁ τ₀ τ₁).2.2.1, ← mul_assoc]
  norm_num

/-- Proper-time phase difference of `π` suppresses the path visibility fully. -/
theorem evolved_path_visibility_zero_at_half_period
    (m ω₀ ω₁ τ₀ τ₁ : ℝ)
    (hphase : (ω₁ - ω₀) * (τ₁ - τ₀) = Real.pi) :
    4 * Complex.normSq (reducedPathRho m ω₀ ω₁ τ₀ τ₁ 0 1) = 0 := by
  rw [evolved_path_visibility_squared, hphase, Real.cos_pi_div_two]
  norm_num

/-- Proper-time phase difference of `2π` revives unit path visibility, so a
single full-visibility observation does not identify zero proper-time gap. -/
theorem evolved_path_visibility_revival
    (m ω₀ ω₁ τ₀ τ₁ : ℝ)
    (hphase : (ω₁ - ω₀) * (τ₁ - τ₀) = 2 * Real.pi) :
    4 * Complex.normSq (reducedPathRho m ω₀ ω₁ τ₀ τ₁ 0 1) = 1 := by
  rw [evolved_path_visibility_squared, hphase,
    mul_div_cancel_left₀ Real.pi (two_ne_zero), Real.cos_pi]
  norm_num

/-- Exact reduced path purity `Tr(ρ_path²)` after unitary proper-time evolution:
completely independent of the COW mass `m`, controlled solely by `(ω₁ - ω₀)(τ₁ - τ₀)`. -/
theorem evolved_reducedPathPurity_exact (m ω₀ ω₁ τ₀ τ₁ : ℝ) :
    purity2 (reducedPathRho m ω₀ ω₁ τ₀ τ₁) =
      1 / 2 + (1 / 2 : ℝ) * Real.cos ((ω₁ - ω₀) * (τ₁ - τ₀) / 2) ^ 2 := by
  rcases evolved_reducedPath_entries m ω₀ ω₁ τ₀ τ₁ with ⟨h00, h11, h01, h10⟩
  have hns_half : Complex.normSq (1 / 2 : ℂ) = 1 / 4 := by
    norm_num [Complex.normSq_apply]
  dsimp [purity2]
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  rw [h00, h11, h01, h10, hns_half]
  exact real_purity_sum_reduce (Real.cos ((ω₁ - ω₀) * (τ₁ - τ₀) / 2))

/-- **Pure Newtonian / COW Limit (`ω₁ = ω₀` or `τ₁ = τ₀`):**
When internal energy splitting vanishes or proper times agree, the evolved state
remains separable and the reduced path purity is identically `1`. -/
theorem cow_limit_remains_pure (m ω₀ ω₁ τ₀ τ₁ : ℝ)
    (h : ω₁ = ω₀ ∨ τ₁ = τ₀) :
    purity2 (reducedPathRho m ω₀ ω₁ τ₀ τ₁) = 1 := by
  rw [evolved_reducedPathPurity_exact]
  rcases h with rfl | rfl <;> simp <;> norm_num

/-- **Gravitational Time-Dilation Entanglement:**
Whenever `(ω₁ - ω₀)(τ₁ - τ₀) / 2` is not a multiple of `π`, clock and path are
strictly entangled (`purity2 < 1`); at half-period, the reduced path state is
maximally mixed (`purity2 = 1/2`). -/
theorem properTime_entangles_clock_and_path (m ω₀ ω₁ τ₀ τ₁ : ℝ) :
    (Real.sin ((ω₁ - ω₀) * (τ₁ - τ₀) / 2) ≠ 0 →
      purity2 (reducedPathRho m ω₀ ω₁ τ₀ τ₁) < 1) ∧
    ((ω₁ - ω₀) * (τ₁ - τ₀) = Real.pi →
      purity2 (reducedPathRho m ω₀ ω₁ τ₀ τ₁) = 1 / 2) := by
  constructor
  · intro hsin
    rw [evolved_reducedPathPurity_exact]
    exact real_cos_sq_lt_one_of_sin_ne_zero _ hsin
  · intro hpi
    rw [evolved_reducedPathPurity_exact, hpi, Real.cos_pi_div_two]
    norm_num

/-- **Quantum Twin Specialization on the Rindler Lapse Owner:**
Using `RindlerLapseCalculus.lapse a x`, two stationary heights `x₀ ≠ x₁` at
acceleration `a ≠ 0` maximally entangle the clock and path at coordinate time
`t = π / ((ω₁ - ω₀) * a * (x₁ - x₀))`. -/
theorem rindler_quantum_twin_entanglement (m ω₀ ω₁ a x₀ x₁ : ℝ)
    (hω : ω₁ ≠ ω₀) (ha : a ≠ 0) (hx : x₁ ≠ x₀) :
    let t := Real.pi / ((ω₁ - ω₀) * a * (x₁ - x₀))
    purity2 (reducedPathRho m ω₀ ω₁ (t * lapse a x₀) (t * lapse a x₁)) = 1 / 2 := by
  intro t
  apply (properTime_entangles_clock_and_path m ω₀ ω₁ (t * lapse a x₀) (t * lapse a x₁)).2
  rw [rindlerProperTimeOp_diff]
  have h1 : ω₁ - ω₀ ≠ 0 := sub_ne_zero.mpr hω
  have h2 : x₁ - x₀ ≠ 0 := sub_ne_zero.mpr hx
  dsimp [t]
  field_simp [h1, ha, h2]

end InfoGeometry.Quantum.QuantumProperTimeHamiltonian
