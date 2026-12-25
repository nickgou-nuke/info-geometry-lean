/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Lie.SemiDirect
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import InfoGeometry.PureMath.KirillovSouriauChernCharacter
import InfoGeometry.PureMath.OzakiIIModularGEMM
import InfoGeometry.PureMath.OzakiNarainLeechCRT

/-!
# Oscillatory Unitary Characters, Euler-Haar Projectors, Contractions, and Dual Contractions

Pure-mathematics formalization of:
1. **Complex Oscillatory Unitary Characters (`complexWeylCharacter`):**
   - Exact finite exponential sum `χ_n(θ) = ∑_{k=0}^n exp(i (k - n/2) θ)` and symmetric
     integer-index form `χ_j^{int}(θ) = ∑_{m=-j}^j exp(i m θ)`, satisfying
     `χ_n(0) = n + 1`, real-valuedness `(χ_n(θ)).im = 0`, and exact telescoping
     `χ_n(θ) * (2 i sin(θ / 2)) = 2 i sin(((n + 1) / 2) θ)`.
2. **Harmonic Matrix Representations, Euler-Angle Haar Orthogonality, and Projectors:**
   - Explicit unitary matrices `wignerD0`, `wignerD1Half`, `wignerD1`, subgroup
     composition, trace-character identity, and continuous Euler-angle Haar orthogonality
     on `[0, 2π] × [0, π] × [0, 4π]` with volume `8π²`.
   - Constructive `WeightedHarmonicProjector` operator with linearity, idempotence,
     self-adjointness, and mutually orthogonal block annihilation, instantiated concretely
     on the exact 18-node Gauss-Euler quadrature grid.
   - Exact `s`-channel Ozaki-II symmetric-modulo CRT reconstruction for complex matrix
     products and scaled integer projectors.
3. **Parameterized 3D Lie Bracket Contraction Family `[X, Y]_Δ`:**
   - Skew-symmetry and Jacobi identity for all `Δ : ℝ`, explicit Lie algebra isomorphism
     to `so(3)` for `Δ ≠ 0`, contraction to the semidirect sum `ℝ² ⋊ so(2)` with abelian
     ideal at `Δ = 0`, and `Filter.Tendsto` limit as `Δ → 0`.
4. **4D Levi-Civita Antisymmetric Contraction Dual `W_μ`:**
   - Exact orthogonality `p · W(p, m) = 0` and signature-`(1,3)` orthogonality in all
     coordinate frames, canonical-fiber reduction, and quadratic invariant ratio.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.PureMath.WignerLittleGroupProjection

open scoped BigOperators Matrix Topology

/-! ## Section 1A: Complex Oscillatory Weyl Character -/

section ComplexWeylCharacter

/-- Complex oscillatory weight character `χ_n(θ) = ∑_{k=0}^n exp(i (k - n/2) θ)`. -/
def complexWeylCharacter (n : ℕ) (θ : ℝ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1),
    Complex.exp ((((k : ℝ) - (n : ℝ) / 2) * θ : ℝ) * Complex.I)

/-- Symmetric integer-weight oscillatory character `∑_{m=-j}^j exp(i m θ)`. -/
def complexWeylCharacterInt (j : ℕ) (θ : ℝ) : ℂ :=
  ∑ m ∈ Finset.Icc (-(j : ℤ)) (j : ℤ),
    Complex.exp (((m : ℝ) * θ : ℝ) * Complex.I)

/-- Equivalence of the integer-index character with `complexWeylCharacter (2 * j) θ`. -/
theorem complex_weyl_character_int_eq (j : ℕ) (θ : ℝ) :
    complexWeylCharacterInt j θ = complexWeylCharacter (2 * j) θ := by
  unfold complexWeylCharacterInt complexWeylCharacter
  refine Finset.sum_bij (fun m _ => (m + (j : ℤ)).toNat) ?_ ?_ ?_ ?_
  · intro m hm
    rw [Finset.mem_Icc] at hm
    rw [Finset.mem_range]
    omega
  · intro m₁ hm₁ m₂ hm₂ h
    rw [Finset.mem_Icc] at hm₁ hm₂
    have h1 : (0 : ℤ) ≤ m₁ + j := by omega
    have h2 : (0 : ℤ) ≤ m₂ + j := by omega
    have hcast : ((m₁ + j).toNat : ℤ) = ((m₂ + j).toNat : ℤ) := congrArg Nat.cast h
    rw [Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2] at hcast
    omega
  · intro k hk
    rw [Finset.mem_range] at hk
    refine ⟨(k : ℤ) - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    simp
  · intro m hm
    rw [Finset.mem_Icc] at hm
    have hnonneg : (0 : ℤ) ≤ m + j := by omega
    have hnat : (((m + j).toNat : ℕ) : ℝ) = ((m : ℝ) + (j : ℝ)) := by
      exact_mod_cast Int.toNat_of_nonneg hnonneg
    congr 2
    rw [hnat]
    push_cast
    ring

/-- Evaluation at `θ = 0`: `χ_n(0) = n + 1`. -/
theorem complex_weyl_character_zero (n : ℕ) :
    complexWeylCharacter n 0 = (n : ℂ) + 1 := by
  unfold complexWeylCharacter
  simp

/-- Integer-weight evaluation at `θ = 0`: `χ_j^{int}(0) = 2j + 1`. -/
theorem complex_weyl_character_int_zero (j : ℕ) :
    complexWeylCharacterInt j 0 = 2 * (j : ℂ) + 1 := by
  rw [complex_weyl_character_int_eq, complex_weyl_character_zero]
  push_cast
  ring

/-- Consistency at `θ = 0` with `KirillovSouriauChernCharacter.su2WeightCharacter`. -/
theorem complex_weyl_character_eq_real_at_zero (n : ℕ) :
    complexWeylCharacter n 0 =
      ((KirillovSouriauChernCharacter.su2WeightCharacter n 0 : ℝ) : ℂ) := by
  rw [complex_weyl_character_zero, KirillovSouriauChernCharacter.su2_character_zero]
  push_cast
  ring

/-- Helper identity `2 i sin(z) = exp(i z) - exp(-i z)`. -/
lemma two_mul_i_mul_sin_eq (z : ℂ) :
    2 * Complex.I * Complex.sin z = Complex.exp (z * Complex.I) - Complex.exp (-z * Complex.I) := by
  rw [Complex.sin]
  calc
    2 * Complex.I * ((Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I)) *
        Complex.I / 2)
        = (Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I)) *
            (Complex.I * Complex.I) := by ring
    _ = (Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I)) * (-1) := by
            rw [Complex.I_mul_I]
    _ = Complex.exp (z * Complex.I) - Complex.exp (-z * Complex.I) := by ring

/-- Exact telescoping identity:
`χ_n(θ) * (2 i sin(θ / 2)) = 2 i sin(((n + 1) / 2) θ)`. -/
theorem complex_weyl_character_mul_denom (n : ℕ) (θ : ℝ) :
    complexWeylCharacter n θ * (2 * Complex.I * Complex.sin ((θ / 2 : ℝ))) =
      2 * Complex.I * Complex.sin ((((n : ℝ) + 1) / 2 * θ : ℝ)) := by
  rw [two_mul_i_mul_sin_eq, two_mul_i_mul_sin_eq]
  unfold complexWeylCharacter
  rw [Finset.sum_mul]
  let f : ℕ → ℂ := fun k =>
    Complex.exp ((((k : ℝ) - ((n : ℝ) + 1) / 2) * θ : ℝ) * Complex.I)
  have hterm : ∀ k ∈ Finset.range (n + 1),
      Complex.exp ((((k : ℝ) - (n : ℝ) / 2) * θ : ℝ) * Complex.I) *
        (Complex.exp ((θ / 2 : ℝ) * Complex.I) -
          Complex.exp (-(θ / 2 : ℝ) * Complex.I)) = f (k + 1) - f k := by
    intro k _
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    dsimp only [f]
    congr 2
    · push_cast
      ring
    · push_cast
      ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub f (n + 1)]
  dsimp only [f]
  congr 2
  · push_cast
    ring
  · push_cast
    ring

/-- Integer-weight telescoping identity:
`χ_j^{int}(θ) * (2 i sin(θ / 2)) = 2 i sin((j + 1 / 2) θ)`. -/
theorem complex_weyl_character_int_mul_denom (j : ℕ) (θ : ℝ) :
    complexWeylCharacterInt j θ * (2 * Complex.I * Complex.sin ((θ / 2 : ℝ))) =
      2 * Complex.I * Complex.sin ((((j : ℝ) + 1 / 2) * θ : ℝ)) := by
  rw [complex_weyl_character_int_eq, complex_weyl_character_mul_denom]
  congr 2
  push_cast
  ring

/-- The oscillatory character `χ_n(θ)` is real-valued for all `θ : ℝ`. -/
theorem complex_weyl_character_im_zero (n : ℕ) (θ : ℝ) :
    (complexWeylCharacter n θ).im = 0 := by
  have hstar : star (complexWeylCharacter n θ) = complexWeylCharacter n θ := by
    unfold complexWeylCharacter
    rw [Complex.star_def, map_sum]
    rw [← Finset.sum_range_reflect
      (fun k => Complex.exp ((((k : ℝ) - (n : ℝ) / 2) * θ : ℝ) * Complex.I)) (n + 1)]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hcast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hle
    change star (Complex.exp _) = _
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    rw [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, hcast]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  rw [Complex.star_def] at hstar
  exact Complex.conj_eq_iff_im.mp hstar

end ComplexWeylCharacter

/-! ## Section 1B: Harmonic Matrices, Euler-Haar Integrals, and Projectors -/

section HarmonicMatricesAndHaar

/-- Degree tag for the represented harmonic degrees `0`, `1/2`, and `1`. -/
inductive HarmonicDegree where
  | degZero
  | degHalf
  | degOne
  deriving DecidableEq, Repr

/-- Dimension `2J + 1` of the harmonic degree `d`. -/
def harmonicDegreeDim : HarmonicDegree → ℕ
  | .degZero => 1
  | .degHalf => 2
  | .degOne => 3

/-- Weight index `M ∈ {J, ..., -J}` as a real number for row/column `i`. -/
def harmonicWeightVal : (d : HarmonicDegree) → Fin (harmonicDegreeDim d) → ℝ
  | .degZero, _ => 0
  | .degHalf, ⟨0, _⟩ => 1 / 2
  | .degHalf, ⟨1, _⟩ => -(1 / 2)
  | .degOne, ⟨0, _⟩ => 1
  | .degOne, ⟨1, _⟩ => 0
  | .degOne, ⟨2, _⟩ => -1

/-- Azimuthal phase factor `exp(-i m θ)`. -/
def phaseExpNeg (m : ℝ) (θ : ℝ) : ℂ :=
  Complex.exp (-((m * θ : ℝ) : ℂ) * Complex.I)

/-- Degree-`0` harmonic matrix (`1 × 1` identity). -/
def wignerD0 (_α _β _γ : ℝ) : Matrix (Fin 1) (Fin 1) ℂ :=
  Matrix.of fun _ _ => 1

/-- Real `2 × 2` reduced matrix `d^{1/2}(β)`. -/
def wignerSmallDHalf (β : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => Real.cos (β / 2)
    | 0, 1 => -Real.sin (β / 2)
    | 1, 0 => Real.sin (β / 2)
    | _, _ => Real.cos (β / 2)

/-- Degree-`1/2` harmonic matrix `D^{1/2}(α, β, γ)`. -/
def wignerD1Half (α β γ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j =>
    phaseExpNeg (harmonicWeightVal .degHalf i) α *
      (wignerSmallDHalf β i j : ℂ) *
      phaseExpNeg (harmonicWeightVal .degHalf j) γ

/-- Real `3 × 3` reduced matrix `d^1(β)`. -/
def wignerSmallDOne (β : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => (1 + Real.cos β) / 2
    | 0, 1 => -(Real.sin β / Real.sqrt 2)
    | 0, 2 => (1 - Real.cos β) / 2
    | 1, 0 => Real.sin β / Real.sqrt 2
    | 1, 1 => Real.cos β
    | 1, 2 => -(Real.sin β / Real.sqrt 2)
    | 2, 0 => (1 - Real.cos β) / 2
    | 2, 1 => Real.sin β / Real.sqrt 2
    | _, _ => (1 + Real.cos β) / 2

/-- Degree-`1` harmonic matrix `D^1(α, β, γ)`. -/
def wignerD1 (α β γ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j =>
    phaseExpNeg (harmonicWeightVal .degOne i) α *
      (wignerSmallDOne β i j : ℂ) *
      phaseExpNeg (harmonicWeightVal .degOne j) γ

/-- Unified harmonic matrix `D^d(α, β, γ)` for `d ∈ {0, 1/2, 1}`. -/
def wignerDMatrix : (d : HarmonicDegree) → ℝ → ℝ → ℝ →
    Matrix (Fin (harmonicDegreeDim d)) (Fin (harmonicDegreeDim d)) ℂ
  | .degZero => wignerD0
  | .degHalf => wignerD1Half
  | .degOne => wignerD1

/-- Real reduced matrix `d^d(β)` for `d ∈ {0, 1/2, 1}`. -/
def wignerSmallD : (d : HarmonicDegree) → ℝ →
    Matrix (Fin (harmonicDegreeDim d)) (Fin (harmonicDegreeDim d)) ℝ
  | .degZero => fun _ => Matrix.of fun _ _ => 1
  | .degHalf => wignerSmallDHalf
  | .degOne => wignerSmallDOne

lemma star_phaseExpNeg (m θ : ℝ) :
    star (phaseExpNeg m θ) = Complex.exp (((m * θ : ℝ) : ℂ) * Complex.I) := by
  unfold phaseExpNeg
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

lemma star_phaseExpNeg_mul_self (m θ : ℝ) :
    star (phaseExpNeg m θ) * phaseExpNeg m θ = 1 := by
  rw [star_phaseExpNeg]
  unfold phaseExpNeg
  rw [← Complex.exp_add]
  simp

lemma phaseExpNeg_mul_star_self (m θ : ℝ) :
    phaseExpNeg m θ * star (phaseExpNeg m θ) = 1 := by
  rw [mul_comm, star_phaseExpNeg_mul_self]

/-- Unitarity of `wignerD0`. -/
theorem wigner_d0_unitary (α β γ : ℝ) :
    (wignerD0 α β γ)ᴴ * wignerD0 α β γ = 1 := by
  ext i j
  fin_cases i
  fin_cases j
  simp [wignerD0, Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- Unitarity of `wignerD1Half`. -/
theorem wigner_d1_half_unitary (α β γ : ℝ) :
    (wignerD1Half α β γ)ᴴ * wignerD1Half α β γ = 1 := by
  ext i j
  have hsc : Real.cos (β / 2) ^ 2 + Real.sin (β / 2) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq (β / 2)
  have hp : ∀ m : ℝ, phaseExpNeg m α * star (phaseExpNeg m α) = 1 := fun m =>
    phaseExpNeg_mul_star_self m α
  have hq : ∀ k : ℝ, star (phaseExpNeg k γ) * phaseExpNeg k γ = 1 := fun k =>
    star_phaseExpNeg_mul_self k γ
  have hd_orth : ∀ a b : Fin 2,
      ∑ k : Fin 2, wignerSmallDHalf β k a * wignerSmallDHalf β k b =
        if a = b then 1 else 0 := by
    intro a b
    fin_cases a <;> fin_cases b <;>
      dsimp [wignerSmallDHalf] <;>
      simp only [Fin.sum_univ_two, Fin.isValue, Fin.val_zero, Fin.val_one]
    · linarith [hsc]
    · ring
    · ring
    · linarith [hsc]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, wignerD1Half, Matrix.of_apply]
  have hsum :
      ∑ k : Fin 2,
        star (phaseExpNeg (harmonicWeightVal .degHalf k) α *
            ↑(wignerSmallDHalf β k i) * phaseExpNeg (harmonicWeightVal .degHalf i) γ) *
          (phaseExpNeg (harmonicWeightVal .degHalf k) α *
            ↑(wignerSmallDHalf β k j) * phaseExpNeg (harmonicWeightVal .degHalf j) γ) =
      star (phaseExpNeg (harmonicWeightVal .degHalf i) γ) *
        phaseExpNeg (harmonicWeightVal .degHalf j) γ *
        ∑ k : Fin 2,
          (phaseExpNeg (harmonicWeightVal .degHalf k) α *
            star (phaseExpNeg (harmonicWeightVal .degHalf k) α)) *
            ((wignerSmallDHalf β k i * wignerSmallDHalf β k j : ℝ) : ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [star_mul', Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
    ring
  rw [hsum]
  have hinner :
      (∑ k : Fin 2,
        (phaseExpNeg (harmonicWeightVal .degHalf k) α *
          star (phaseExpNeg (harmonicWeightVal .degHalf k) α)) *
          ((wignerSmallDHalf β k i * wignerSmallDHalf β k j : ℝ) : ℂ)) =
      if i = j then 1 else 0 := by
    have h1 : ∀ k : Fin 2,
        (phaseExpNeg (harmonicWeightVal .degHalf k) α *
          star (phaseExpNeg (harmonicWeightVal .degHalf k) α)) *
          ((wignerSmallDHalf β k i * wignerSmallDHalf β k j : ℝ) : ℂ) =
        ((wignerSmallDHalf β k i * wignerSmallDHalf β k j : ℝ) : ℂ) := fun k => by
      rw [hp, one_mul]
    rw [Finset.sum_congr rfl fun k _ => h1 k, ← Complex.ofReal_sum, hd_orth i j]
    split_ifs <;> simp
  rw [hinner]
  by_cases hij : i = j
  · subst hij
    simpa using hq _
  · simp [hij]

/-- Unitarity of `wignerD1`. -/
theorem wigner_d1_unitary (α β γ : ℝ) :
    (wignerD1 α β γ)ᴴ * wignerD1 α β γ = 1 := by
  ext i j
  have hsc : Real.cos β ^ 2 + Real.sin β ^ 2 = 1 := Real.cos_sq_add_sin_sq β
  have hsqrt2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hp : ∀ m : ℝ, phaseExpNeg m α * star (phaseExpNeg m α) = 1 := fun m =>
    phaseExpNeg_mul_star_self m α
  have hq : ∀ k : ℝ, star (phaseExpNeg k γ) * phaseExpNeg k γ = 1 := fun k =>
    star_phaseExpNeg_mul_self k γ
  have hd_orth : ∀ a b : Fin 3,
      ∑ k : Fin 3, wignerSmallDOne β k a * wignerSmallDOne β k b =
        if a = b then 1 else 0 := by
    intro a b
    fin_cases a <;> fin_cases b <;>
      dsimp [wignerSmallDOne] <;>
      simp only [Fin.sum_univ_three, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
    · calc
        ((1 + Real.cos β) / 2) * ((1 + Real.cos β) / 2) +
            (Real.sin β / Real.sqrt 2) * (Real.sin β / Real.sqrt 2) +
            ((1 - Real.cos β) / 2) * ((1 - Real.cos β) / 2)
            = (1 + (Real.cos β ^ 2 + Real.sin β ^ 2)) / 2 := by
              field_simp [hsqrt2]
              rw [show Real.sqrt 2 ^ 2 = 2 from hsqrt2]
              ring
        _ = 1 := by rw [hsc]; norm_num
    · ring
    · calc
        ((1 + Real.cos β) / 2) * ((1 - Real.cos β) / 2) +
            (Real.sin β / Real.sqrt 2) * -(Real.sin β / Real.sqrt 2) +
            ((1 - Real.cos β) / 2) * ((1 + Real.cos β) / 2)
            = (1 - (Real.cos β ^ 2 + Real.sin β ^ 2)) / 2 := by
              field_simp [hsqrt2]
              rw [show Real.sqrt 2 ^ 2 = 2 from hsqrt2]
              ring
        _ = 0 := by rw [hsc]; norm_num
    · ring
    · calc
        -(Real.sin β / Real.sqrt 2) * -(Real.sin β / Real.sqrt 2) +
            Real.cos β * Real.cos β +
            (Real.sin β / Real.sqrt 2) * (Real.sin β / Real.sqrt 2)
            = Real.cos β ^ 2 + Real.sin β ^ 2 := by
              field_simp [hsqrt2]
              rw [show Real.sqrt 2 ^ 2 = 2 from hsqrt2]
              ring
        _ = 1 := hsc
    · ring
    · calc
        ((1 - Real.cos β) / 2) * ((1 + Real.cos β) / 2) +
            -(Real.sin β / Real.sqrt 2) * (Real.sin β / Real.sqrt 2) +
            ((1 + Real.cos β) / 2) * ((1 - Real.cos β) / 2)
            = (1 - (Real.cos β ^ 2 + Real.sin β ^ 2)) / 2 := by
              field_simp [hsqrt2]
              rw [show Real.sqrt 2 ^ 2 = 2 from hsqrt2]
              ring
        _ = 0 := by rw [hsc]; norm_num
    · ring
    · calc
        ((1 - Real.cos β) / 2) * ((1 - Real.cos β) / 2) +
            -(Real.sin β / Real.sqrt 2) * -(Real.sin β / Real.sqrt 2) +
            ((1 + Real.cos β) / 2) * ((1 + Real.cos β) / 2)
            = (1 + (Real.cos β ^ 2 + Real.sin β ^ 2)) / 2 := by
              field_simp [hsqrt2]
              rw [show Real.sqrt 2 ^ 2 = 2 from hsqrt2]
              ring
        _ = 1 := by rw [hsc]; norm_num
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, wignerD1, Matrix.of_apply]
  have hsum :
      ∑ k : Fin 3,
        star (phaseExpNeg (harmonicWeightVal .degOne k) α *
            ↑(wignerSmallDOne β k i) * phaseExpNeg (harmonicWeightVal .degOne i) γ) *
          (phaseExpNeg (harmonicWeightVal .degOne k) α *
            ↑(wignerSmallDOne β k j) * phaseExpNeg (harmonicWeightVal .degOne j) γ) =
      star (phaseExpNeg (harmonicWeightVal .degOne i) γ) *
        phaseExpNeg (harmonicWeightVal .degOne j) γ *
        ∑ k : Fin 3,
          (phaseExpNeg (harmonicWeightVal .degOne k) α *
            star (phaseExpNeg (harmonicWeightVal .degOne k) α)) *
            ((wignerSmallDOne β k i * wignerSmallDOne β k j : ℝ) : ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [star_mul', Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
    ring
  rw [hsum]
  have hinner :
      (∑ k : Fin 3,
        (phaseExpNeg (harmonicWeightVal .degOne k) α *
          star (phaseExpNeg (harmonicWeightVal .degOne k) α)) *
          ((wignerSmallDOne β k i * wignerSmallDOne β k j : ℝ) : ℂ)) =
      if i = j then 1 else 0 := by
    have h1 : ∀ k : Fin 3,
        (phaseExpNeg (harmonicWeightVal .degOne k) α *
          star (phaseExpNeg (harmonicWeightVal .degOne k) α)) *
          ((wignerSmallDOne β k i * wignerSmallDOne β k j : ℝ) : ℂ) =
        ((wignerSmallDOne β k i * wignerSmallDOne β k j : ℝ) : ℂ) := fun k => by
      rw [hp, one_mul]
    rw [Finset.sum_congr rfl fun k _ => h1 k, ← Complex.ofReal_sum, hd_orth i j]
    split_ifs <;> simp
  rw [hinner]
  by_cases hij : i = j
  · subst hij
    simpa using hq _
  · simp [hij]

/-- Trace of `wignerD1Half 0 θ 0` equals `complexWeylCharacter 1 θ`. -/
theorem wigner_d1_half_trace_eq_character (θ : ℝ) :
    Matrix.trace (wignerD1Half 0 θ 0) = complexWeylCharacter 1 θ := by
  unfold Matrix.trace wignerD1Half wignerSmallDHalf complexWeylCharacter
  simp only [Matrix.diag_apply, Matrix.of_apply, phaseExpNeg, mul_zero, Complex.ofReal_zero,
    neg_zero, zero_mul, Complex.exp_zero, one_mul, mul_one, Fin.sum_univ_two, Fin.isValue,
    Fin.val_zero, Fin.val_one, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add]
  have hcos : (2 : ℂ) * ((Real.cos (θ / 2) : ℝ) : ℂ) =
      Complex.exp (((((0 : ℕ) : ℝ) - (1 : ℕ) / 2) * θ : ℝ) * Complex.I) +
        Complex.exp (((((1 : ℕ) : ℝ) - (1 : ℕ) / 2) * θ : ℝ) * Complex.I) := by
    rw [Complex.ofReal_cos, Complex.cos]
    have h1 : (((((0 : ℕ) : ℝ) - (1 : ℕ) / 2) * θ : ℝ) : ℂ) * Complex.I =
        -((θ / 2 : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    have h2 : (((((1 : ℕ) : ℝ) - (1 : ℕ) / 2) * θ : ℝ) : ℂ) * Complex.I =
        ((θ / 2 : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [h1, h2]
    ring
  linear_combination hcos

/-- Trace of `wignerD1 0 θ 0` equals `complexWeylCharacter 2 θ`. -/
theorem wigner_d1_trace_eq_character (θ : ℝ) :
    Matrix.trace (wignerD1 0 θ 0) = complexWeylCharacter 2 θ := by
  unfold Matrix.trace wignerD1 wignerSmallDOne complexWeylCharacter
  simp only [Matrix.diag_apply, Matrix.of_apply, phaseExpNeg, mul_zero, Complex.ofReal_zero,
    neg_zero, zero_mul, Complex.exp_zero, one_mul, mul_one, Fin.sum_univ_three, Fin.isValue,
    Fin.val_zero, Fin.val_one, Fin.val_two, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add]
  have hcos : (2 : ℂ) * ((Real.cos θ : ℝ) : ℂ) =
      Complex.exp (((((0 : ℕ) : ℝ) - (2 : ℕ) / 2) * θ : ℝ) * Complex.I) +
        Complex.exp (((((2 : ℕ) : ℝ) - (2 : ℕ) / 2) * θ : ℝ) * Complex.I) := by
    rw [Complex.ofReal_cos, Complex.cos]
    have h1 : (((((0 : ℕ) : ℝ) - (2 : ℕ) / 2) * θ : ℝ) : ℂ) * Complex.I =
        -(θ : ℂ) * Complex.I := by
      push_cast
      ring
    have h2 : (((((2 : ℕ) : ℝ) - (2 : ℕ) / 2) * θ : ℝ) : ℂ) * Complex.I =
        (θ : ℂ) * Complex.I := by
      push_cast
      ring
    rw [h1, h2]
    ring
  have hmid : Complex.exp (((((1 : ℕ) : ℝ) - (2 : ℕ) / 2) * θ : ℝ) * Complex.I) = 1 := by
    have hzero : (((((1 : ℕ) : ℝ) - (2 : ℕ) / 2) * θ : ℝ) : ℂ) = 0 := by
      push_cast
      ring
    rw [hzero, zero_mul, Complex.exp_zero]
  rw [hmid]
  rw [Complex.ofReal_cos] at hcos
  push_cast at hcos ⊢
  linear_combination hcos

private lemma wignerSmallDHalf_add (θ₁ θ₂ : ℝ) :
    wignerSmallDHalf θ₁ * wignerSmallDHalf θ₂ = wignerSmallDHalf (θ₁ + θ₂) := by
  ext i j
  have hcos : Real.cos ((θ₁ + θ₂) / 2) =
      Real.cos (θ₁ / 2) * Real.cos (θ₂ / 2) - Real.sin (θ₁ / 2) * Real.sin (θ₂ / 2) := by
    rw [add_div, Real.cos_add]
  have hsin : Real.sin ((θ₁ + θ₂) / 2) =
      Real.sin (θ₁ / 2) * Real.cos (θ₂ / 2) + Real.cos (θ₁ / 2) * Real.sin (θ₂ / 2) := by
    rw [add_div, Real.sin_add]
  fin_cases i <;> fin_cases j <;>
    simp only [wignerSmallDHalf, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two,
      Fin.isValue, Fin.val_zero, Fin.val_one]
  · linarith [hcos]
  · linarith [hsin]
  · linarith [hsin]
  · linarith [hcos]

/-- `SO(2)` subgroup composition law for `wignerD1Half 0 θ 0`. -/
theorem wigner_d1_half_add (θ₁ θ₂ : ℝ) :
    wignerD1Half 0 θ₁ 0 * wignerD1Half 0 θ₂ 0 = wignerD1Half 0 (θ₁ + θ₂) 0 := by
  ext i j
  have hreal := congrFun (congrFun (wignerSmallDHalf_add θ₁ θ₂) i) j
  have hcast := congrArg Complex.ofReal hreal
  simpa [Matrix.mul_apply, wignerD1Half, phaseExpNeg] using hcast

private lemma wignerSmallDOne_add (θ₁ θ₂ : ℝ) :
    wignerSmallDOne θ₁ * wignerSmallDOne θ₂ = wignerSmallDOne (θ₁ + θ₂) := by
  ext i j
  have hcos : Real.cos (θ₁ + θ₂) =
      Real.cos θ₁ * Real.cos θ₂ - Real.sin θ₁ * Real.sin θ₂ := Real.cos_add θ₁ θ₂
  have hsin : Real.sin (θ₁ + θ₂) =
      Real.sin θ₁ * Real.cos θ₂ + Real.cos θ₁ * Real.sin θ₂ := Real.sin_add θ₁ θ₂
  have hsqrt2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  fin_cases i <;> fin_cases j <;>
    simp only [wignerSmallDOne, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_three,
      Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
  · rw [hcos]; field_simp [hsqrt2]; rw [show Real.sqrt 2 ^ 2 = 2 from hsqrt2]; ring
  · rw [hsin]; ring
  · rw [hcos]; field_simp [hsqrt2]; rw [show Real.sqrt 2 ^ 2 = 2 from hsqrt2]; ring
  · rw [hsin]; ring
  · rw [hcos]; field_simp [hsqrt2]; rw [show Real.sqrt 2 ^ 2 = 2 from hsqrt2]; ring
  · rw [hsin]; ring
  · rw [hcos]; field_simp [hsqrt2]; rw [show Real.sqrt 2 ^ 2 = 2 from hsqrt2]; ring
  · rw [hsin]; ring
  · rw [hcos]; field_simp [hsqrt2]; rw [show Real.sqrt 2 ^ 2 = 2 from hsqrt2]; ring

/-- `SO(2)` subgroup composition law for `wignerD1 0 θ 0`. -/
theorem wigner_d1_add (θ₁ θ₂ : ℝ) :
    wignerD1 0 θ₁ 0 * wignerD1 0 θ₂ 0 = wignerD1 0 (θ₁ + θ₂) 0 := by
  ext i j
  have hreal := congrFun (congrFun (wignerSmallDOne_add θ₁ θ₂) i) j
  have hcast := congrArg Complex.ofReal hreal
  simpa [Matrix.mul_apply, wignerD1, phaseExpNeg] using hcast

/-- Azimuthal integral orthogonality on `[0, 2π]` for integer differences `m - m'`. -/
theorem azimuthal_phase_integral_orthog (m m' : ℤ) :
    ∫ α in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (((((m - m' : ℤ) : ℝ) * α : ℝ) * Complex.I)) =
      if m = m' then (2 * Real.pi : ℂ) else 0 := by
  by_cases h : m = m'
  · subst h
    simp only [sub_self, Int.cast_zero, zero_mul, Complex.ofReal_zero, Complex.exp_zero,
      intervalIntegral.integral_const, Complex.real_smul, sub_zero, ↓reduceIte]
    push_cast
    ring
  · simp only [h, ↓reduceIte]
    have hne_z : m - m' ≠ 0 := sub_ne_zero.mpr h
    let c : ℂ := ((m - m' : ℤ) : ℂ) * Complex.I
    have hc_ne : c ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hne_z) Complex.I_ne_zero
    let F : ℝ → ℂ := fun α => Complex.exp (c * (α : ℂ)) / c
    have hderiv : ∀ α ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt F (Complex.exp (((((m - m' : ℤ) : ℝ) * α : ℝ) * Complex.I))) α := by
      intro α _
      have h1 : HasDerivAt (fun z : ℂ => c * z) c (α : ℂ) := by
        simpa using (hasDerivAt_id (α : ℂ)).const_mul c
      have h2 : HasDerivAt (fun z : ℂ => Complex.exp (c * z))
          (Complex.exp (c * (α : ℂ)) * c) (α : ℂ) :=
        (Complex.hasDerivAt_exp (c * (α : ℂ))).comp (α : ℂ) h1
      have h3 : HasDerivAt F (Complex.exp (c * (α : ℂ)) * c / c) α :=
        (h2.comp_ofReal).div_const c
      convert h3 using 1
      rw [mul_div_cancel_right₀ _ hc_ne]
      congr 1
      dsimp only [c]
      push_cast
      ring
    have hint : IntervalIntegrable
        (fun α : ℝ => Complex.exp (((((m - m' : ℤ) : ℝ) * α : ℝ) * Complex.I)))
        MeasureTheory.volume 0 (2 * Real.pi) :=
      (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    dsimp only [F]
    have h2pi : Complex.exp (c * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      have hexp : c * ((2 * Real.pi : ℝ) : ℂ) =
          ((m - m' : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        dsimp only [c]
        push_cast
        ring
      rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
    have h0 : Complex.exp (c * ((0 : ℝ) : ℂ)) = 1 := by simp
    rw [h2pi, h0]
    ring

/-- Double-cover azimuthal integral orthogonality on `[0, 4π]` for integer and
half-integer differences `k - k'` satisfying `2 * (k - k') = n`. -/
theorem azimuthal_double_cover_integral_orthog (k k' : ℝ) (hk : ∃ n : ℤ, 2 * (k - k') = n) :
    ∫ γ in (0 : ℝ)..(4 * Real.pi), Complex.exp (((k - k') * γ : ℝ) * Complex.I) =
      if k = k' then (4 * Real.pi : ℂ) else 0 := by
  rcases hk with ⟨n, hn⟩
  by_cases h : k = k'
  · subst h
    simp only [sub_self, zero_mul, Complex.ofReal_zero, Complex.exp_zero,
      intervalIntegral.integral_const, Complex.real_smul, sub_zero, ↓reduceIte]
    push_cast
    ring
  · simp only [h, ↓reduceIte]
    have hne_r : k - k' ≠ 0 := sub_ne_zero.mpr h
    have hkc : k - k' = (n : ℝ) / 2 := by linarith
    let c : ℂ := (((k - k' : ℝ) : ℂ) * Complex.I)
    have hc_ne : c ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hne_r) Complex.I_ne_zero
    let F : ℝ → ℂ := fun γ => Complex.exp (c * (γ : ℂ)) / c
    have hderiv : ∀ γ ∈ Set.uIcc (0 : ℝ) (4 * Real.pi),
        HasDerivAt F (Complex.exp (((k - k') * γ : ℝ) * Complex.I)) γ := by
      intro γ _
      have h1 : HasDerivAt (fun z : ℂ => c * z) c (γ : ℂ) := by
        simpa using (hasDerivAt_id (γ : ℂ)).const_mul c
      have h2 : HasDerivAt (fun z : ℂ => Complex.exp (c * z))
          (Complex.exp (c * (γ : ℂ)) * c) (γ : ℂ) :=
        (Complex.hasDerivAt_exp (c * (γ : ℂ))).comp (γ : ℂ) h1
      have h3 : HasDerivAt F (Complex.exp (c * (γ : ℂ)) * c / c) γ :=
        (h2.comp_ofReal).div_const c
      convert h3 using 1
      rw [mul_div_cancel_right₀ _ hc_ne]
      congr 1
      dsimp only [c]
      push_cast
      ring
    have hint : IntervalIntegrable
        (fun γ : ℝ => Complex.exp (((k - k') * γ : ℝ) * Complex.I))
        MeasureTheory.volume 0 (4 * Real.pi) :=
      (Continuous.intervalIntegrable (by fun_prop) 0 (4 * Real.pi))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    dsimp only [F]
    have h4pi : Complex.exp (c * ((4 * Real.pi : ℝ) : ℂ)) = 1 := by
      have hexp : c * ((4 * Real.pi : ℝ) : ℂ) = (n : ℂ) * (2 * Real.pi * Complex.I) := by
        dsimp only [c]
        rw [hkc]
        push_cast
        ring
      rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
    have h0 : Complex.exp (c * ((0 : ℝ) : ℂ)) = 1 := by simp
    rw [h4pi, h0]
    ring

/-- Triple Euler-angle Haar integral on `[0, 2π] × [0, π] × [0, 4π]` with normalization
factor `1 / 2` so total volume equals `8π²`. -/
def eulerHaarIntegral (f : ℝ → ℝ → ℝ → ℂ) : ℂ :=
  (1 / 2 : ℂ) *
    ∫ α in (0 : ℝ)..(2 * Real.pi),
      ∫ β in (0 : ℝ)..Real.pi,
        (Real.sin β : ℂ) * (∫ γ in (0 : ℝ)..(4 * Real.pi), f α β γ)

/-- Total Euler-Haar volume equals `8π²`. -/
theorem euler_haar_integral_one :
    eulerHaarIntegral (fun _ _ _ => 1) = 8 * (Real.pi : ℂ) ^ 2 := by
  unfold eulerHaarIntegral
  have hγ : ∫ _γ in (0 : ℝ)..(4 * Real.pi), (1 : ℂ) = (4 * Real.pi : ℂ) := by
    simp [Complex.real_smul]
  have hβ_real : ∫ β in (0 : ℝ)..Real.pi, Real.sin β = 2 := by
    have hderiv : ∀ β ∈ Set.uIcc (0 : ℝ) Real.pi,
        HasDerivAt (fun t : ℝ => -Real.cos t) (Real.sin β) β := fun β _ => by
      convert (Real.hasDerivAt_cos β).neg using 1
      ring
    have hint : IntervalIntegrable Real.sin MeasureTheory.volume 0 Real.pi :=
      Real.continuous_sin.intervalIntegrable 0 Real.pi
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp [Real.cos_pi, Real.cos_zero]
    norm_num
  have hβ : ∫ β in (0 : ℝ)..Real.pi, (Real.sin β : ℂ) * (4 * Real.pi : ℂ) =
      2 * (4 * Real.pi : ℂ) := by
    rw [intervalIntegral.integral_mul_const]
    have hcast : ∫ β in (0 : ℝ)..Real.pi, (Real.sin β : ℂ) =
        ((∫ β in (0 : ℝ)..Real.pi, Real.sin β : ℝ) : ℂ) :=
      intervalIntegral.integral_ofReal
    rw [hcast, hβ_real]
    norm_cast
  simp only [hγ, hβ, intervalIntegral.integral_const, Complex.real_smul, sub_zero]
  push_cast
  ring

private lemma sin_cos_poly_integral_zero_pi (c₀ c₁ c₂ : ℝ) :
    ∫ β in (0 : ℝ)..Real.pi,
      Real.sin β * (c₀ + c₁ * Real.cos β + c₂ * Real.cos β ^ 2) =
      2 * c₀ + 2 / 3 * c₂ := by
  let F : ℝ → ℝ := fun β =>
    -(c₀ * Real.cos β + c₁ / 2 * Real.cos β ^ 2 + c₂ / 3 * Real.cos β ^ 3)
  have hderiv : ∀ β ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt F (Real.sin β * (c₀ + c₁ * Real.cos β + c₂ * Real.cos β ^ 2)) β := by
    intro β _
    have hc := Real.hasDerivAt_cos β
    have hc2 : HasDerivAt (fun t : ℝ => Real.cos t ^ 2) (2 * Real.cos β * (-Real.sin β)) β := by
      convert hc.pow 2 using 1
      ring
    have hc3 : HasDerivAt (fun t : ℝ => Real.cos t ^ 3)
        (3 * Real.cos β ^ 2 * (-Real.sin β)) β := by
      convert hc.pow 3 using 1
    have hcomb := ((hc.const_mul c₀).add ((hc2.const_mul (c₁ / 2)))).add
      (hc3.const_mul (c₂ / 3))
    have hneg := hcomb.neg
    convert hneg using 1
    ring
  have hint : IntervalIntegrable
      (fun β => Real.sin β * (c₀ + c₁ * Real.cos β + c₂ * Real.cos β ^ 2))
      MeasureTheory.volume 0 Real.pi :=
    Continuous.intervalIntegrable (by fun_prop) 0 Real.pi
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  rw [Real.cos_pi, Real.cos_zero]
  ring

private lemma wigner_small_d_deg_zero_val (β : ℝ) (i j : Fin (harmonicDegreeDim .degZero)) :
    wignerSmallD .degZero β i j = 1 := rfl

private lemma wigner_small_d_deg_half_val (β : ℝ) (i j : Fin (harmonicDegreeDim .degHalf)) :
    wignerSmallD .degHalf β i j =
      match i.val, j.val with
      | 0, 0 => Real.cos (β / 2)
      | 0, 1 => -Real.sin (β / 2)
      | 1, 0 => Real.sin (β / 2)
      | _, _ => Real.cos (β / 2) := rfl

private lemma wigner_small_d_deg_one_val (β : ℝ) (i j : Fin (harmonicDegreeDim .degOne)) :
    wignerSmallD .degOne β i j =
      match i.val, j.val with
      | 0, 0 => (1 + Real.cos β) / 2
      | 0, 1 => -(Real.sin β / Real.sqrt 2)
      | 0, 2 => (1 - Real.cos β) / 2
      | 1, 0 => Real.sin β / Real.sqrt 2
      | 1, 1 => Real.cos β
      | 1, 2 => -(Real.sin β / Real.sqrt 2)
      | 2, 0 => (1 - Real.cos β) / 2
      | 2, 1 => Real.sin β / Real.sqrt 2
      | _, _ => (1 + Real.cos β) / 2 := rfl

private lemma polar_orthog_eval (d₁ d₂ : HarmonicDegree)
    (i₁ j₁ : Fin (harmonicDegreeDim d₁)) (i₂ j₂ : Fin (harmonicDegreeDim d₂))
    (hm : harmonicWeightVal d₁ i₁ = harmonicWeightVal d₂ i₂)
    (hk : harmonicWeightVal d₁ j₁ = harmonicWeightVal d₂ j₂) :
    ∫ β in (0 : ℝ)..Real.pi,
      Real.sin β * wignerSmallD d₁ β i₁ j₁ * wignerSmallD d₂ β i₂ j₂ =
      if d₁ = d₂ then 2 / (harmonicDegreeDim d₁ : ℝ) else 0 := by
  have hcos_half : ∀ β : ℝ, Real.cos (β / 2) ^ 2 = (1 + Real.cos β) / 2 := fun β => by
    have h := Real.cos_two_mul (β / 2)
    rw [show 2 * (β / 2) = β by ring] at h
    have hsc := Real.cos_sq_add_sin_sq (β / 2)
    linarith
  have hsin_half : ∀ β : ℝ, Real.sin (β / 2) ^ 2 = (1 - Real.cos β) / 2 := fun β => by
    have hsc := Real.cos_sq_add_sin_sq (β / 2)
    linarith [hcos_half β]
  have hsqrt2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  cases d₁ <;> cases d₂ <;> dsimp only [harmonicDegreeDim] at *
  · fin_cases i₁; fin_cases j₁; fin_cases i₂; fin_cases j₂
    simp only [wignerSmallD, Matrix.of_apply, mul_one, ↓reduceIte]
    have h1 : (fun β : ℝ => Real.sin β * 1) =
        fun β => Real.sin β * (1 + 0 * Real.cos β + 0 * Real.cos β ^ 2) := by
      ext β; ring
    simpa [h1] using sin_cos_poly_integral_zero_pi 1 0 0
  · fin_cases i₁; fin_cases j₁; fin_cases i₂ <;>
      simp [harmonicWeightVal] at hm
  · fin_cases i₁; fin_cases j₁; fin_cases i₂ <;> fin_cases j₂ <;>
      simp only [harmonicWeightVal] at hm hk
    all_goals try norm_num at hm
    all_goals try norm_num at hk
    simp only [wigner_small_d_deg_zero_val, wigner_small_d_deg_one_val, mul_one,
      show (HarmonicDegree.degZero = HarmonicDegree.degOne) = False by decide, ite_false]
    have heq : (fun β : ℝ => Real.sin β * Real.cos β) =
        fun β => Real.sin β * (0 + 1 * Real.cos β + 0 * Real.cos β ^ 2) := by
      ext β; ring
    rw [heq, sin_cos_poly_integral_zero_pi]
    norm_num
  · fin_cases i₁ <;> fin_cases i₂ <;> simp [harmonicWeightVal] at hm
  · fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;>
      simp only [harmonicWeightVal] at hm hk
    all_goals try norm_num at hm
    all_goals try norm_num at hk
    all_goals
      simp only [wigner_small_d_deg_half_val, ↓reduceIte]
    · have heq : (fun β : ℝ => Real.sin β * Real.cos (β / 2) * Real.cos (β / 2)) =
          fun β => Real.sin β * (1 / 2 + 1 / 2 * Real.cos β + 0 * Real.cos β ^ 2) := by
        ext β
        rw [mul_assoc, ← sq, hcos_half β]
        ring
      rw [heq, sin_cos_poly_integral_zero_pi]
      norm_num
    · have heq : (fun β : ℝ => Real.sin β * -Real.sin (β / 2) * -Real.sin (β / 2)) =
          fun β => Real.sin β * (1 / 2 + -(1 / 2) * Real.cos β + 0 * Real.cos β ^ 2) := by
        ext β
        have h := hsin_half β
        calc
          Real.sin β * -Real.sin (β / 2) * -Real.sin (β / 2) =
              Real.sin β * Real.sin (β / 2) ^ 2 := by ring
          _ = Real.sin β * ((1 - Real.cos β) / 2) := by rw [h]
          _ = Real.sin β * (1 / 2 + -(1 / 2) * Real.cos β + 0 * Real.cos β ^ 2) := by ring
      rw [heq, sin_cos_poly_integral_zero_pi]
      norm_num
    · have heq : (fun β : ℝ => Real.sin β * Real.sin (β / 2) * Real.sin (β / 2)) =
          fun β => Real.sin β * (1 / 2 + -(1 / 2) * Real.cos β + 0 * Real.cos β ^ 2) := by
        ext β
        rw [mul_assoc, ← sq, hsin_half β]
        ring
      rw [heq, sin_cos_poly_integral_zero_pi]
      norm_num
    · have heq : (fun β : ℝ => Real.sin β * Real.cos (β / 2) * Real.cos (β / 2)) =
          fun β => Real.sin β * (1 / 2 + 1 / 2 * Real.cos β + 0 * Real.cos β ^ 2) := by
        ext β
        rw [mul_assoc, ← sq, hcos_half β]
        ring
      rw [heq, sin_cos_poly_integral_zero_pi]
      norm_num
  · fin_cases i₁ <;> fin_cases i₂ <;> simp [harmonicWeightVal] at hm
    all_goals norm_num at hm
  · fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;>
      simp only [harmonicWeightVal] at hm hk
    all_goals try norm_num at hm
    all_goals try norm_num at hk
    simp only [wigner_small_d_deg_one_val, wigner_small_d_deg_zero_val, mul_one,
      show (HarmonicDegree.degOne = HarmonicDegree.degZero) = False by decide, ite_false]
    have heq : (fun β : ℝ => Real.sin β * Real.cos β) =
        fun β => Real.sin β * (0 + 1 * Real.cos β + 0 * Real.cos β ^ 2) := by
      ext β; ring
    rw [heq, sin_cos_poly_integral_zero_pi]
    norm_num
  · fin_cases i₁ <;> fin_cases i₂ <;> simp [harmonicWeightVal] at hm
    all_goals norm_num at hm
  · fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;>
      simp only [harmonicWeightVal] at hm hk
    all_goals try norm_num at hm
    all_goals try norm_num at hk
    all_goals
      simp only [wigner_small_d_deg_one_val, ↓reduceIte]
    · have heq : (fun β : ℝ => Real.sin β * ((1 + Real.cos β) / 2) *
          ((1 + Real.cos β) / 2)) =
          fun β => Real.sin β * (1 / 4 + 1 / 2 * Real.cos β + 1 / 4 * Real.cos β ^ 2) := by
        ext β; ring
      rw [heq, sin_cos_poly_integral_zero_pi]
      norm_num
    · have heq : (fun β : ℝ => Real.sin β * -(Real.sin β / Real.sqrt 2) *
          -(Real.sin β / Real.sqrt 2)) =
          fun β => Real.sin β * (1 / 2 + 0 * Real.cos β + -(1 / 2) * Real.cos β ^ 2) := by
        ext β
        have hsin2 : Real.sin β ^ 2 = 1 - Real.cos β ^ 2 := by
          linarith [Real.cos_sq_add_sin_sq β]
        have hsq : Real.sin β * -(Real.sin β / Real.sqrt 2) *
            -(Real.sin β / Real.sqrt 2) = Real.sin β * (Real.sin β ^ 2 / 2) := by
          field_simp [hsqrt2]
          rw [show Real.sqrt 2 ^ 2 = 2 from hsqrt2]
        rw [hsq, hsin2]
        ring
      rw [heq, sin_cos_poly_integral_zero_pi]
      norm_num
    · have heq : (fun β : ℝ => Real.sin β * ((1 - Real.cos β) / 2) *
          ((1 - Real.cos β) / 2)) =
          fun β => Real.sin β * (1 / 4 + -(1 / 2) * Real.cos β + 1 / 4 * Real.cos β ^ 2) := by
        ext β; ring
      rw [heq, sin_cos_poly_integral_zero_pi]
      norm_num
    · have heq : (fun β : ℝ => Real.sin β * (Real.sin β / Real.sqrt 2) *
          (Real.sin β / Real.sqrt 2)) =
          fun β => Real.sin β * (1 / 2 + 0 * Real.cos β + -(1 / 2) * Real.cos β ^ 2) := by
        ext β
        have hsin2 : Real.sin β ^ 2 = 1 - Real.cos β ^ 2 := by
          linarith [Real.cos_sq_add_sin_sq β]
        have hsq : Real.sin β * (Real.sin β / Real.sqrt 2) *
            (Real.sin β / Real.sqrt 2) = Real.sin β * (Real.sin β ^ 2 / 2) := by
          field_simp [hsqrt2]
          rw [show Real.sqrt 2 ^ 2 = 2 from hsqrt2]
        rw [hsq, hsin2]
        ring
      rw [heq, sin_cos_poly_integral_zero_pi]
      norm_num
    · have heq : (fun β : ℝ => Real.sin β * Real.cos β * Real.cos β) =
          fun β => Real.sin β * (0 + 0 * Real.cos β + 1 * Real.cos β ^ 2) := by
        ext β; ring
      rw [heq, sin_cos_poly_integral_zero_pi]
      norm_num
    · have heq : (fun β : ℝ => Real.sin β * -(Real.sin β / Real.sqrt 2) *
          -(Real.sin β / Real.sqrt 2)) =
          fun β => Real.sin β * (1 / 2 + 0 * Real.cos β + -(1 / 2) * Real.cos β ^ 2) := by
        ext β
        have hsin2 : Real.sin β ^ 2 = 1 - Real.cos β ^ 2 := by
          linarith [Real.cos_sq_add_sin_sq β]
        have hsq : Real.sin β * -(Real.sin β / Real.sqrt 2) *
            -(Real.sin β / Real.sqrt 2) = Real.sin β * (Real.sin β ^ 2 / 2) := by
          field_simp [hsqrt2]
          rw [show Real.sqrt 2 ^ 2 = 2 from hsqrt2]
        rw [hsq, hsin2]
        ring
      rw [heq, sin_cos_poly_integral_zero_pi]
      norm_num
    · have heq : (fun β : ℝ => Real.sin β * ((1 - Real.cos β) / 2) *
          ((1 - Real.cos β) / 2)) =
          fun β => Real.sin β * (1 / 4 + -(1 / 2) * Real.cos β + 1 / 4 * Real.cos β ^ 2) := by
        ext β; ring
      rw [heq, sin_cos_poly_integral_zero_pi]
      norm_num
    · have heq : (fun β : ℝ => Real.sin β * (Real.sin β / Real.sqrt 2) *
          (Real.sin β / Real.sqrt 2)) =
          fun β => Real.sin β * (1 / 2 + 0 * Real.cos β + -(1 / 2) * Real.cos β ^ 2) := by
        ext β
        have hsin2 : Real.sin β ^ 2 = 1 - Real.cos β ^ 2 := by
          linarith [Real.cos_sq_add_sin_sq β]
        have hsq : Real.sin β * (Real.sin β / Real.sqrt 2) *
            (Real.sin β / Real.sqrt 2) = Real.sin β * (Real.sin β ^ 2 / 2) := by
          field_simp [hsqrt2]
          rw [show Real.sqrt 2 ^ 2 = 2 from hsqrt2]
        rw [hsq, hsin2]
        ring
      rw [heq, sin_cos_poly_integral_zero_pi]
      norm_num
    · have heq : (fun β : ℝ => Real.sin β * ((1 + Real.cos β) / 2) *
          ((1 + Real.cos β) / 2)) =
          fun β => Real.sin β * (1 / 4 + 1 / 2 * Real.cos β + 1 / 4 * Real.cos β ^ 2) := by
        ext β; ring
      rw [heq, sin_cos_poly_integral_zero_pi]
      norm_num

private lemma wignerDMatrix_entry (d : HarmonicDegree) (α β γ : ℝ)
    (i j : Fin (harmonicDegreeDim d)) :
    wignerDMatrix d α β γ i j =
      phaseExpNeg (harmonicWeightVal d i) α *
        (wignerSmallD d β i j : ℂ) *
        phaseExpNeg (harmonicWeightVal d j) γ := by
  cases d <;> dsimp only [harmonicDegreeDim] at i j
  · fin_cases i; fin_cases j
    dsimp [wignerDMatrix, wignerD0, wignerSmallD, harmonicWeightVal, phaseExpNeg]
    erw [Matrix.of_apply]
    simp
  · rfl
  · rfl

private lemma harmonicWeightVal_half_int (d : HarmonicDegree) (i : Fin (harmonicDegreeDim d)) :
    ∃ n : ℤ, 2 * harmonicWeightVal d i = n := by
  cases d <;> dsimp only [harmonicDegreeDim] at i <;> fin_cases i <;> simp [harmonicWeightVal]
  · exact ⟨0, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨-1, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨-2, by norm_num⟩

private lemma harmonicWeightVal_inj (d : HarmonicDegree) {i j : Fin (harmonicDegreeDim d)}
    (h : harmonicWeightVal d i = harmonicWeightVal d j) : i = j := by
  match d with
  | .degZero => fin_cases i; fin_cases j; rfl
  | .degHalf =>
      fin_cases i <;> fin_cases j <;> simp [harmonicWeightVal] at h ⊢ <;> norm_num at h
  | .degOne =>
      fin_cases i <;> fin_cases j <;> simp [harmonicWeightVal] at h ⊢ <;> norm_num at h

private lemma harmonicWeightVal_int_if_not_half (d : HarmonicDegree)
    (hd : d ≠ .degHalf) (i : Fin (harmonicDegreeDim d)) :
    ∃ m : ℤ, harmonicWeightVal d i = m := by
  cases d
  · exact ⟨0, by simp [harmonicWeightVal]⟩
  · exact absurd rfl hd
  · dsimp only [harmonicDegreeDim] at i
    fin_cases i <;> simp [harmonicWeightVal]
    · exact ⟨1, by norm_num⟩
    · exact ⟨0, by norm_num⟩
    · exact ⟨-1, by norm_num⟩

private lemma harmonicWeightVal_diff_int_of_double_cover (d₁ d₂ : HarmonicDegree)
    (i₁ : Fin (harmonicDegreeDim d₁)) (i₂ : Fin (harmonicDegreeDim d₂))
    (j₁ : Fin (harmonicDegreeDim d₁)) (j₂ : Fin (harmonicDegreeDim d₂))
    (hk : harmonicWeightVal d₁ j₁ = harmonicWeightVal d₂ j₂) :
    ∃ m : ℤ, harmonicWeightVal d₁ i₁ - harmonicWeightVal d₂ i₂ = m := by
  by_cases h1 : d₁ = .degHalf
  · subst h1
    by_cases h2 : d₂ = .degHalf
    · subst h2
      dsimp only [harmonicDegreeDim] at i₁ i₂
      fin_cases i₁ <;> fin_cases i₂ <;> simp [harmonicWeightVal]
      · exact ⟨0, by norm_num⟩
      · exact ⟨1, by norm_num⟩
      · exact ⟨-1, by norm_num⟩
      · exact ⟨0, by norm_num⟩
    · obtain ⟨n₂, hn₂⟩ := harmonicWeightVal_int_if_not_half d₂ h2 j₂
      have h_eq : harmonicWeightVal .degHalf j₁ = (n₂ : ℝ) := hk.trans hn₂
      dsimp only [harmonicDegreeDim] at j₁
      fin_cases j₁ <;> simp [harmonicWeightVal] at h_eq
      · exfalso
        have h2eq : (1 : ℝ) = 2 * (n₂ : ℝ) := by linarith
        have : (1 : ℤ) = 2 * n₂ := by exact_mod_cast h2eq
        omega
      · exfalso
        have h2eq : (-1 : ℝ) = 2 * (n₂ : ℝ) := by linarith
        have : (-1 : ℤ) = 2 * n₂ := by exact_mod_cast h2eq
        omega
  · by_cases h2 : d₂ = .degHalf
    · subst h2
      obtain ⟨n₁, hn₁⟩ := harmonicWeightVal_int_if_not_half d₁ h1 j₁
      have h_eq : (n₁ : ℝ) = harmonicWeightVal .degHalf j₂ := hn₁.symm.trans hk
      dsimp only [harmonicDegreeDim] at j₂
      fin_cases j₂ <;> simp [harmonicWeightVal] at h_eq
      · exfalso
        have h2eq : 2 * (n₁ : ℝ) = 1 := by linarith
        have : 2 * n₁ = (1 : ℤ) := by exact_mod_cast h2eq
        omega
      · exfalso
        have h2eq : 2 * (n₁ : ℝ) = -1 := by linarith
        have : 2 * n₁ = (-1 : ℤ) := by exact_mod_cast h2eq
        omega
    · obtain ⟨m₁, hm₁⟩ := harmonicWeightVal_int_if_not_half d₁ h1 i₁
      obtain ⟨m₂, hm₂⟩ := harmonicWeightVal_int_if_not_half d₂ h2 i₂
      exact ⟨m₁ - m₂, by rw [hm₁, hm₂]; push_cast; ring⟩

/-- **Peter–Weyl Euler-Haar Orthogonality Theorem:**
For any harmonic degrees `d₁, d₂ ∈ {0, 1/2, 1}` and matrix indices `(i₁, j₁)` and `(i₂, j₂)`,
`∫_Ω D^{d₁*}_{i₁ j₁}(Ω) D^{d₂}_{i₂ j₂}(Ω) = (8π² / dim d₁) δ_{d₁ d₂} δ_{i₁ i₂} δ_{j₁ j₂}`. -/
theorem peter_weyl_haar_orthogonality (d₁ d₂ : HarmonicDegree)
    (i₁ j₁ : Fin (harmonicDegreeDim d₁)) (i₂ j₂ : Fin (harmonicDegreeDim d₂)) :
    eulerHaarIntegral (fun α β γ =>
      star (wignerDMatrix d₁ α β γ i₁ j₁) * wignerDMatrix d₂ α β γ i₂ j₂) =
      if d₁ = d₂ ∧ (i₁ : ℕ) = (i₂ : ℕ) ∧ (j₁ : ℕ) = (j₂ : ℕ) then
        (8 * (Real.pi : ℂ) ^ 2 / (harmonicDegreeDim d₁ : ℂ))
      else 0 := by
  let k₁ := harmonicWeightVal d₁ j₁
  let k₂ := harmonicWeightVal d₂ j₂
  let m₁ := harmonicWeightVal d₁ i₁
  let m₂ := harmonicWeightVal d₂ i₂
  have hfac : ∀ α β γ : ℝ,
      star (wignerDMatrix d₁ α β γ i₁ j₁) * wignerDMatrix d₂ α β γ i₂ j₂ =
        (Complex.exp (((m₁ - m₂) * α : ℝ) * Complex.I) *
          ((wignerSmallD d₁ β i₁ j₁ * wignerSmallD d₂ β i₂ j₂ : ℝ) : ℂ)) *
          Complex.exp (((k₁ - k₂) * γ : ℝ) * Complex.I) := by
    intro α β γ
    rw [wignerDMatrix_entry, wignerDMatrix_entry]
    change star (phaseExpNeg m₁ α * (wignerSmallD d₁ β i₁ j₁ : ℂ) * phaseExpNeg k₁ γ) *
        (phaseExpNeg m₂ α * (wignerSmallD d₂ β i₂ j₂ : ℂ) * phaseExpNeg k₂ γ) = _
    have hm_exp : Complex.exp (((m₁ * α : ℝ) : ℂ) * Complex.I) * phaseExpNeg m₂ α =
        Complex.exp (((m₁ - m₂) * α : ℝ) * Complex.I) := by
      unfold phaseExpNeg
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hk_exp : Complex.exp (((k₁ * γ : ℝ) : ℂ) * Complex.I) * phaseExpNeg k₂ γ =
        Complex.exp (((k₁ - k₂) * γ : ℝ) * Complex.I) := by
      unfold phaseExpNeg
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hrearr :
        star (phaseExpNeg m₁ α * ↑(wignerSmallD d₁ β i₁ j₁) * phaseExpNeg k₁ γ) *
          (phaseExpNeg m₂ α * ↑(wignerSmallD d₂ β i₂ j₂) * phaseExpNeg k₂ γ) =
        (star (phaseExpNeg m₁ α) * phaseExpNeg m₂ α *
          (↑(wignerSmallD d₁ β i₁ j₁) * ↑(wignerSmallD d₂ β i₂ j₂))) *
          (star (phaseExpNeg k₁ γ) * phaseExpNeg k₂ γ) := by
      simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
      ring
    rw [hrearr, star_phaseExpNeg, star_phaseExpNeg, hm_exp, hk_exp, ← Complex.ofReal_mul]
  unfold eulerHaarIntegral
  simp_rw [hfac, intervalIntegral.integral_const_mul]
  obtain ⟨n₁, hn₁⟩ := harmonicWeightVal_half_int d₁ j₁
  obtain ⟨n₂, hn₂⟩ := harmonicWeightVal_half_int d₂ j₂
  have hk_half : ∃ n : ℤ, 2 * (k₁ - k₂) = n := ⟨n₁ - n₂, by push_cast; linarith⟩
  have hγ := azimuthal_double_cover_integral_orthog k₁ k₂ hk_half
  simp_rw [hγ]
  by_cases hkeq : k₁ = k₂
  · simp only [hkeq, ↓reduceIte]
    obtain ⟨mdiff, hmdiff⟩ := harmonicWeightVal_diff_int_of_double_cover d₁ d₂ i₁ i₂ j₁ j₂ hkeq
    have hβ_pull : ∀ α : ℝ,
        ∫ β in (0 : ℝ)..Real.pi,
          (Real.sin β : ℂ) *
            (Complex.exp (((m₁ - m₂) * α : ℝ) * Complex.I) *
              ((wignerSmallD d₁ β i₁ j₁ * wignerSmallD d₂ β i₂ j₂ : ℝ) : ℂ) *
              (4 * Real.pi : ℂ)) =
          Complex.exp (((m₁ - m₂) * α : ℝ) * Complex.I) * (4 * Real.pi : ℂ) *
            ((∫ β in (0 : ℝ)..Real.pi,
              Real.sin β * wignerSmallD d₁ β i₁ j₁ * wignerSmallD d₂ β i₂ j₂ : ℝ) : ℂ) := by
      intro α
      have hre : ∀ β : ℝ,
          (Real.sin β : ℂ) *
            (Complex.exp (((m₁ - m₂) * α : ℝ) * Complex.I) *
              ((wignerSmallD d₁ β i₁ j₁ * wignerSmallD d₂ β i₂ j₂ : ℝ) : ℂ) *
              (4 * Real.pi : ℂ)) =
            (Complex.exp (((m₁ - m₂) * α : ℝ) * Complex.I) * (4 * Real.pi : ℂ)) *
              ((Real.sin β * wignerSmallD d₁ β i₁ j₁ * wignerSmallD d₂ β i₂ j₂ : ℝ) : ℂ) := by
        intro β
        push_cast
        ring
      simp_rw [hre, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
    simp_rw [hβ_pull, intervalIntegral.integral_mul_const]
    have hα_int : ∫ α in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (((m₁ - m₂) * α : ℝ) * Complex.I) =
        if mdiff = 0 then (2 * Real.pi : ℂ) else 0 := by
      have hrewrite : (fun α : ℝ => Complex.exp (((m₁ - m₂) * α : ℝ) * Complex.I)) =
          fun α : ℝ => Complex.exp (((((mdiff - 0 : ℤ) : ℝ) * α : ℝ) * Complex.I)) := by
        ext α
        congr 2
        rw [sub_zero, hmdiff]
      rw [hrewrite]
      simpa using azimuthal_phase_integral_orthog mdiff 0
    rw [hα_int]
    by_cases hmeq : m₁ = m₂
    · have hmdiff0 : mdiff = 0 := by
        have h0 : (mdiff : ℝ) = 0 := by linarith
        exact Int.cast_eq_zero.mp h0
      simp only [hmdiff0, ↓reduceIte]
      rw [polar_orthog_eval d₁ d₂ i₁ j₁ i₂ j₂ hmeq hkeq]
      by_cases hd : d₁ = d₂
      · subst hd
        have hi : i₁ = i₂ := harmonicWeightVal_inj d₁ hmeq
        have hj : j₁ = j₂ := harmonicWeightVal_inj d₁ hkeq
        subst hi hj
        simp only [and_self, ↓reduceIte]
        have hdim_ne : (harmonicDegreeDim d₁ : ℂ) ≠ 0 := by
          cases d₁ <;> simp [harmonicDegreeDim]
        push_cast
        field_simp [hdim_ne]
        ring
      · simp [hd]
    · have hmdiff_ne : mdiff ≠ 0 := by
        intro h0
        rw [h0, Int.cast_zero] at hmdiff
        exact hmeq (sub_eq_zero.mp hmdiff)
      have hnot : ¬ (d₁ = d₂ ∧ (i₁ : ℕ) = (i₂ : ℕ) ∧ (j₁ : ℕ) = (j₂ : ℕ)) := by
        rintro ⟨hd, hi, _⟩
        subst hd
        have hi' : i₁ = i₂ := Fin.ext hi
        subst hi'
        exact hmeq rfl
      simp [hmdiff_ne, hnot]
  · have hnot : ¬ (d₁ = d₂ ∧ (i₁ : ℕ) = (i₂ : ℕ) ∧ (j₁ : ℕ) = (j₂ : ℕ)) := by
      rintro ⟨hd, _, hj⟩
      subst hd
      have hj' : j₁ = j₂ := Fin.ext hj
      subst hj'
      exact hkeq rfl
    simp [hkeq, hnot]

/-! ### Constructive Weighted Harmonic Projector and 18-Node Gauss-Euler Grid -/

/-- Constructive weighted discrete harmonic block projector on `Q` quadrature nodes
and `M` orthonormalized harmonic basis functions of representation dimension `dim`. -/
structure WeightedHarmonicProjector (Q M : ℕ) where
  w : Fin Q → ℝ
  hw_pos : ∀ q, 0 < w q
  dim : ℕ
  hdim_pos : 0 < dim
  basis : Fin M → Fin Q → ℂ
  hbasis_orth : ∀ a b : Fin M,
    ∑ q : Fin Q, (w q : ℂ) * star (basis a q) * basis b q =
      if a = b then (1 / (dim : ℂ)) else 0

/-- Orthogonal projection operator `P_block f` acting on grid functions `Fin Q → ℂ`. -/
def projectOntoBlock {Q M : ℕ} (P : WeightedHarmonicProjector Q M)
    (f : Fin Q → ℂ) (q : Fin Q) : ℂ :=
  (P.dim : ℂ) *
    ∑ a : Fin M,
      (∑ q' : Fin Q, (P.w q' : ℂ) * star (P.basis a q') * f q') * P.basis a q

/-- Additivity of `projectOntoBlock`. -/
theorem project_onto_block_add {Q M : ℕ} (P : WeightedHarmonicProjector Q M)
    (f g : Fin Q → ℂ) :
    projectOntoBlock P (fun q => f q + g q) =
      fun q => projectOntoBlock P f q + projectOntoBlock P g q := by
  ext q
  unfold projectOntoBlock
  have hinner : ∀ a : Fin M,
      ∑ q' : Fin Q, (P.w q' : ℂ) * star (P.basis a q') * (f q' + g q') =
        (∑ q' : Fin Q, (P.w q' : ℂ) * star (P.basis a q') * f q') +
          (∑ q' : Fin Q, (P.w q' : ℂ) * star (P.basis a q') * g q') := by
    intro a
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q' _ => by ring
  simp_rw [hinner, add_mul, Finset.sum_add_distrib, mul_add]

/-- Complex scalar homogeneity of `projectOntoBlock`. -/
theorem project_onto_block_smul {Q M : ℕ} (P : WeightedHarmonicProjector Q M)
    (c : ℂ) (f : Fin Q → ℂ) :
    projectOntoBlock P (fun q => c * f q) = fun q => c * projectOntoBlock P f q := by
  ext q
  unfold projectOntoBlock
  have hinner : ∀ a : Fin M,
      ∑ q' : Fin Q, (P.w q' : ℂ) * star (P.basis a q') * (c * f q') =
        c * ∑ q' : Fin Q, (P.w q' : ℂ) * star (P.basis a q') * f q' := by
    intro a
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q' _ => by ring
  simp_rw [hinner, mul_assoc]
  rw [← Finset.mul_sum]
  ring

/-- Idempotence `P (P f) = P f` of `projectOntoBlock`. -/
theorem project_onto_block_idempotent {Q M : ℕ} (P : WeightedHarmonicProjector Q M)
    (f : Fin Q → ℂ) :
    projectOntoBlock P (projectOntoBlock P f) = projectOntoBlock P f := by
  ext q
  have hdim_ne : (P.dim : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr P.hdim_pos.ne'
  have hcoeff : ∀ a : Fin M,
      ∑ q' : Fin Q, (P.w q' : ℂ) * star (P.basis a q') * projectOntoBlock P f q' =
        ∑ q' : Fin Q, (P.w q' : ℂ) * star (P.basis a q') * f q' := by
    intro a
    unfold projectOntoBlock
    have hexpand : ∀ q' : Fin Q,
        (P.w q' : ℂ) * star (P.basis a q') *
          ((P.dim : ℂ) * ∑ b : Fin M,
            (∑ q'' : Fin Q, (P.w q'' : ℂ) * star (P.basis b q'') * f q'') * P.basis b q') =
          (P.dim : ℂ) * ∑ b : Fin M,
            (∑ q'' : Fin Q, (P.w q'' : ℂ) * star (P.basis b q'') * f q'') *
              ((P.w q' : ℂ) * star (P.basis a q') * P.basis b q') := by
      intro q'
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    simp_rw [hexpand, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hswap : ∀ b : Fin M,
        ∑ q' : Fin Q,
          (∑ q'' : Fin Q, (P.w q'' : ℂ) * star (P.basis b q'') * f q'') *
            ((P.w q' : ℂ) * star (P.basis a q') * P.basis b q') =
          (∑ q'' : Fin Q, (P.w q'' : ℂ) * star (P.basis b q'') * f q'') *
            (if a = b then (1 / (P.dim : ℂ)) else 0) := by
      intro b
      rw [← Finset.mul_sum, P.hbasis_orth a b]
    have hdelta : (∑ b : Fin M,
        (∑ q'' : Fin Q, (P.w q'' : ℂ) * star (P.basis b q'') * f q'') *
          (if a = b then (1 / (P.dim : ℂ)) else 0)) =
        (∑ q'' : Fin Q, (P.w q'' : ℂ) * star (P.basis a q'') * f q'') *
          (1 / (P.dim : ℂ)) := by
      have hterm : ∀ b : Fin M,
          (∑ q'' : Fin Q, (P.w q'' : ℂ) * star (P.basis b q'') * f q'') *
            (if a = b then (1 / (P.dim : ℂ)) else 0) =
          if b = a then
            (∑ q'' : Fin Q, (P.w q'' : ℂ) * star (P.basis a q'') * f q'') *
              (1 / (P.dim : ℂ)) else 0 := by
        intro b
        by_cases hba : b = a
        · subst hba; simp
        · simp [hba, Ne.symm hba]
      simp
    rw [Finset.sum_congr rfl fun b _ => hswap b, hdelta]
    field_simp [hdim_ne]
  unfold projectOntoBlock
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  have hc := hcoeff a
  unfold projectOntoBlock at hc
  rw [hc]

/-- Self-adjointness of `projectOntoBlock` with respect to the weighted `L²` inner product. -/
theorem project_onto_block_self_adjoint {Q M : ℕ} (P : WeightedHarmonicProjector Q M)
    (f g : Fin Q → ℂ) :
    ∑ q : Fin Q, (P.w q : ℂ) * star (projectOntoBlock P f q) * g q =
      ∑ q : Fin Q, (P.w q : ℂ) * star (f q) * projectOntoBlock P g q := by
  unfold projectOntoBlock
  have hlhs :
      ∑ q : Fin Q,
        (P.w q : ℂ) * star ((P.dim : ℂ) * ∑ a : Fin M,
          (∑ q' : Fin Q, (P.w q' : ℂ) * star (P.basis a q') * f q') * P.basis a q) * g q =
      (P.dim : ℂ) * ∑ a : Fin M,
        (∑ q' : Fin Q, (P.w q' : ℂ) * star (f q') * P.basis a q') *
          (∑ q : Fin Q, (P.w q : ℂ) * star (P.basis a q) * g q) := by
    have h1 : ∀ q : Fin Q,
        (P.w q : ℂ) * star ((P.dim : ℂ) * ∑ a : Fin M,
          (∑ q' : Fin Q, (P.w q' : ℂ) * star (P.basis a q') * f q') * P.basis a q) * g q =
        (P.dim : ℂ) * ∑ a : Fin M,
          (∑ q' : Fin Q, (P.w q' : ℂ) * star (f q') * P.basis a q') *
            ((P.w q : ℂ) * star (P.basis a q) * g q) := by
      intro q
      rw [Complex.star_def, map_mul, map_sum, map_natCast]
      have hterm : ∀ a : Fin M,
          (P.w q : ℂ) * ((P.dim : ℂ) *
            (starRingEnd ℂ) ((∑ q' : Fin Q, (P.w q' : ℂ) * star (P.basis a q') * f q') *
              P.basis a q)) * g q =
          (P.dim : ℂ) * ((∑ q' : Fin Q, (P.w q' : ℂ) * star (f q') * P.basis a q') *
            ((P.w q : ℂ) * star (P.basis a q) * g q)) := by
        intro a
        rw [map_mul, map_sum]
        have hsum :
            (∑ q' : Fin Q, (starRingEnd ℂ) ((P.w q' : ℂ) * star (P.basis a q') * f q')) =
              ∑ q' : Fin Q, (P.w q' : ℂ) * star (f q') * P.basis a q' := by
          refine Finset.sum_congr rfl fun q' _ => ?_
          simp only [map_mul, Complex.star_def, Complex.conj_ofReal, starRingEnd_self_apply]
          ring
        rw [hsum, Complex.star_def]
        ring
      calc
        (P.w q : ℂ) * ((P.dim : ℂ) * ∑ a : Fin M,
            (starRingEnd ℂ) ((∑ q' : Fin Q, (P.w q' : ℂ) * star (P.basis a q') * f q') *
              P.basis a q)) * g q
            = ((P.w q : ℂ) * ∑ a : Fin M, (P.dim : ℂ) *
                (starRingEnd ℂ) ((∑ q' : Fin Q, (P.w q' : ℂ) * star (P.basis a q') * f q') *
                  P.basis a q)) * g q := by rw [Finset.mul_sum]
        _ = (∑ a : Fin M, (P.w q : ℂ) * ((P.dim : ℂ) *
              (starRingEnd ℂ) ((∑ q' : Fin Q, (P.w q' : ℂ) * star (P.basis a q') * f q') *
                P.basis a q))) * g q := by rw [Finset.mul_sum]
        _ = ∑ a : Fin M, (P.w q : ℂ) * ((P.dim : ℂ) *
              (starRingEnd ℂ) ((∑ q' : Fin Q, (P.w q' : ℂ) * star (P.basis a q') * f q') *
                P.basis a q)) * g q := by rw [Finset.sum_mul]
        _ = ∑ a : Fin M, (P.dim : ℂ) *
              ((∑ q' : Fin Q, (P.w q' : ℂ) * star (f q') * P.basis a q') *
                ((P.w q : ℂ) * star (P.basis a q) * g q)) :=
              Finset.sum_congr rfl fun a _ => hterm a
        _ = (P.dim : ℂ) * ∑ a : Fin M,
              (∑ q' : Fin Q, (P.w q' : ℂ) * star (f q') * P.basis a q') *
                ((P.w q : ℂ) * star (P.basis a q) * g q) := by rw [Finset.mul_sum]
    simp_rw [h1, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.mul_sum]
  have hrhs :
      ∑ q : Fin Q,
        (P.w q : ℂ) * star (f q) * ((P.dim : ℂ) * ∑ a : Fin M,
          (∑ q' : Fin Q, (P.w q' : ℂ) * star (P.basis a q') * g q') * P.basis a q) =
      (P.dim : ℂ) * ∑ a : Fin M,
        (∑ q : Fin Q, (P.w q : ℂ) * star (f q) * P.basis a q) *
          (∑ q' : Fin Q, (P.w q' : ℂ) * star (P.basis a q') * g q') := by
    have h2 : ∀ q : Fin Q,
        (P.w q : ℂ) * star (f q) * ((P.dim : ℂ) * ∑ a : Fin M,
          (∑ q' : Fin Q, (P.w q' : ℂ) * star (P.basis a q') * g q') * P.basis a q) =
        (P.dim : ℂ) * ∑ a : Fin M,
          ((P.w q : ℂ) * star (f q) * P.basis a q) *
            (∑ q' : Fin Q, (P.w q' : ℂ) * star (P.basis a q') * g q') := by
      intro q
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    simp_rw [h2, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_mul]
  rw [hlhs, hrhs]

/-- Basis functions are fixed points of `projectOntoBlock`. -/
theorem project_onto_block_basis_fixed {Q M : ℕ} (P : WeightedHarmonicProjector Q M)
    (a : Fin M) :
    projectOntoBlock P (P.basis a) = P.basis a := by
  ext q
  have hdim_ne : (P.dim : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr P.hdim_pos.ne'
  unfold projectOntoBlock
  simp_rw [P.hbasis_orth]
  have hterm : ∀ b : Fin M,
      (if b = a then (1 / (P.dim : ℂ)) else 0) * P.basis b q =
        if b = a then (1 / (P.dim : ℂ)) * P.basis a q else 0 := by
    intro b
    by_cases hba : b = a
    · subst hba; simp
    · simp [hba]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  field_simp [hdim_ne]

/-- Mutually orthogonal blocks annihilate each other under composition. -/
theorem project_onto_block_orthogonal_blocks {Q M₁ M₂ : ℕ}
    (P₁ : WeightedHarmonicProjector Q M₁) (P₂ : WeightedHarmonicProjector Q M₂)
    (horth : ∀ a : Fin M₁, ∀ b : Fin M₂,
      ∑ q : Fin Q, (P₁.w q : ℂ) * star (P₁.basis a q) * P₂.basis b q = 0)
    (f : Fin Q → ℂ) :
    projectOntoBlock P₁ (projectOntoBlock P₂ f) = 0 := by
  ext q
  unfold projectOntoBlock
  have hinner : ∀ a : Fin M₁,
      ∑ q' : Fin Q, (P₁.w q' : ℂ) * star (P₁.basis a q') *
        ((P₂.dim : ℂ) * ∑ b : Fin M₂,
          (∑ q'' : Fin Q, (P₂.w q'' : ℂ) * star (P₂.basis b q'') * f q'') *
            P₂.basis b q') = 0 := by
    intro a
    have h1 : ∀ q' : Fin Q,
        (P₁.w q' : ℂ) * star (P₁.basis a q') *
          ((P₂.dim : ℂ) * ∑ b : Fin M₂,
            (∑ q'' : Fin Q, (P₂.w q'' : ℂ) * star (P₂.basis b q'') * f q'') *
              P₂.basis b q') =
        (P₂.dim : ℂ) * ∑ b : Fin M₂,
          (∑ q'' : Fin Q, (P₂.w q'' : ℂ) * star (P₂.basis b q'') * f q'') *
            ((P₁.w q' : ℂ) * star (P₁.basis a q') * P₂.basis b q') := by
      intro q'
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    simp_rw [h1, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have h2 : ∀ b : Fin M₂,
        ∑ q' : Fin Q,
          (∑ q'' : Fin Q, (P₂.w q'' : ℂ) * star (P₂.basis b q'') * f q'') *
            ((P₁.w q' : ℂ) * star (P₁.basis a q') * P₂.basis b q') = 0 := by
      intro b
      rw [← Finset.mul_sum, horth a b, mul_zero]
    rw [Finset.sum_congr rfl fun b _ => h2 b, Finset.sum_const_zero, mul_zero]
  simp only [Pi.zero_apply]
  rw [Finset.sum_congr rfl fun a _ => by rw [hinner a, zero_mul], Finset.sum_const_zero,
    mul_zero]

/-- 18-node Gauss-Euler grid angle coordinates `(α, β, γ)`. -/
def gaussEulerAlpha (a : Fin 3) : ℝ :=
  2 * Real.pi * (a : ℝ) / 3

/-- Polar nodes `β_0 = arccos(-1/√3)` and `β_1 = arccos(1/√3)` on `[0, π]`. -/
def gaussEulerBeta : Fin 2 → ℝ
  | ⟨0, _⟩ => Real.arccos (-(1 / Real.sqrt 3))
  | ⟨1, _⟩ => Real.arccos (1 / Real.sqrt 3)

/-- Uniform weights `w = 1 / 18` on the 18-node Gauss-Euler grid. -/
def gaussEulerWeight (_q : Fin 18) : ℝ :=
  1 / 18

private lemma gaussEulerWeight_pos (q : Fin 18) : 0 < gaussEulerWeight q := by
  unfold gaussEulerWeight
  norm_num

private def fin18ToTriple (q : Fin 18) : Fin 3 × Fin 2 × Fin 3 :=
  (⟨q.val / 6, by omega⟩, ⟨(q.val / 3) % 2, by omega⟩, ⟨q.val % 3, by omega⟩)

private def tripleToFin18 (t : Fin 3 × Fin 2 × Fin 3) : Fin 18 :=
  ⟨t.1.val * 6 + t.2.1.val * 3 + t.2.2.val, by omega⟩

private def fin18EquivTriple : Fin 18 ≃ Fin 3 × Fin 2 × Fin 3 where
  toFun := fin18ToTriple
  invFun := tripleToFin18
  left_inv q := by
    ext
    simp only [fin18ToTriple, tripleToFin18]
    omega
  right_inv t := by
    rcases t with ⟨a, b, c⟩
    ext <;> simp only [fin18ToTriple, tripleToFin18] <;> omega

private lemma cos_gaussEulerBeta_zero : Real.cos (gaussEulerBeta 0) = -(1 / Real.sqrt 3) := by
  unfold gaussEulerBeta
  apply Real.cos_arccos
  · have h : (1 : ℝ) ≤ Real.sqrt 3 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hinv : 1 / Real.sqrt 3 ≤ 1 := div_le_one_of_le₀ h (Real.sqrt_nonneg 3)
    linarith
  · have hpos : 0 ≤ 1 / Real.sqrt 3 := div_nonneg zero_le_one (Real.sqrt_nonneg 3)
    linarith

private lemma cos_gaussEulerBeta_one : Real.cos (gaussEulerBeta 1) = 1 / Real.sqrt 3 := by
  unfold gaussEulerBeta
  apply Real.cos_arccos
  · have hpos : 0 ≤ 1 / Real.sqrt 3 := div_nonneg zero_le_one (Real.sqrt_nonneg 3)
    linarith
  · have h : (1 : ℝ) ≤ Real.sqrt 3 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    exact div_le_one_of_le₀ h (Real.sqrt_nonneg 3)

private lemma sin_sq_gaussEulerBeta (b : Fin 2) : Real.sin (gaussEulerBeta b) ^ 2 = 2 / 3 := by
  have hsqrt3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsc := Real.cos_sq_add_sin_sq (gaussEulerBeta b)
  fin_cases b
  · rw [show (⟨0, by omega⟩ : Fin 2) = 0 from rfl] at hsc ⊢
    rw [cos_gaussEulerBeta_zero] at hsc
    have hsq : (-(1 / Real.sqrt 3)) ^ 2 = 1 / 3 := by
      field_simp [hsqrt3]
      rw [show Real.sqrt 3 ^ 2 = 3 from hsqrt3]
    linarith
  · rw [show (⟨1, by omega⟩ : Fin 2) = 1 from rfl] at hsc ⊢
    rw [cos_gaussEulerBeta_one] at hsc
    have hsq : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by
      field_simp [hsqrt3]
      rw [show Real.sqrt 3 ^ 2 = 3 from hsqrt3]
    linarith

private lemma harmonicWeightVal_degOne_cases (i : Fin 3) :
    harmonicWeightVal .degOne i = 1 ∨ harmonicWeightVal .degOne i = 0 ∨
      harmonicWeightVal .degOne i = -1 := by
  fin_cases i <;> simp [harmonicWeightVal]

private lemma gauss_euler_phase_orth (m₁ m₂ : ℝ)
    (hm₁ : m₁ = 1 ∨ m₁ = 0 ∨ m₁ = -1) (hm₂ : m₂ = 1 ∨ m₂ = 0 ∨ m₂ = -1) :
    ∑ a : Fin 3,
      Complex.exp (((m₁ * gaussEulerAlpha a : ℝ) : ℂ) * Complex.I) *
        phaseExpNeg m₂ (gaussEulerAlpha a) =
      if m₁ = m₂ then 3 else 0 := by
  let ω : ℂ := Complex.exp ((2 * Real.pi / 3 : ℝ) * Complex.I)
  have hω3 : ω ^ 3 = 1 := by
    dsimp only [ω]
    rw [← Complex.exp_nat_mul]
    have harg : (3 : ℕ) * (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) =
        2 * Real.pi * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_two_pi_mul_I]
  have hω_ne : ω ≠ 1 := by
    intro h
    have hre := congrArg Complex.re h
    dsimp only [ω] at hre
    have hcos_23 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_three]
    rw [Complex.exp_ofReal_mul_I_re, Complex.one_re, hcos_23] at hre
    norm_num at hre
  have hcyc : 1 + ω + ω ^ 2 = 0 := by
    have hfac : (ω - 1) * (1 + ω + ω ^ 2) = ω ^ 3 - 1 := by ring
    rw [hω3, sub_self] at hfac
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hω_ne)
  have hω_inv : ω * Complex.exp (-((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) = 1 := by
    dsimp only [ω]
    rw [← Complex.exp_add]
    simp
  have hω_neg1 : Complex.exp (-((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) = ω ^ 2 := by
    have h := congrArg (fun z => z * ω ^ 2) hω_inv
    have hmul : ω * Complex.exp (-((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) * ω ^ 2 =
        ω ^ 3 * Complex.exp (-((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by ring
    rw [hmul, hω3, one_mul, one_mul] at h
    exact h
  have hω2_inv : ω ^ 2 * Complex.exp (-((4 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) = 1 := by
    dsimp only [ω]
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    have harg : (2 : ℕ) * (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) +
        -(((4 * Real.pi / 3 : ℝ) : ℂ)) * Complex.I = 0 := by
      push_cast
      ring
    rw [harg, Complex.exp_zero]
  have hω_neg2 : Complex.exp (-((4 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) = ω := by
    have h := congrArg (fun z => z * ω) hω2_inv
    have hmul : ω ^ 2 * Complex.exp (-((4 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) * ω =
        ω ^ 3 * Complex.exp (-((4 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by ring
    rw [hmul, hω3, one_mul, one_mul] at h
    exact h
  have hα0 : gaussEulerAlpha 0 = 0 := by simp [gaussEulerAlpha]
  have hα1 : gaussEulerAlpha 1 = 2 * Real.pi / 3 := by
    simp [gaussEulerAlpha]
  have hα2 : gaussEulerAlpha 2 = 4 * Real.pi / 3 := by
    simp [gaussEulerAlpha]; ring
  have hω_2 : Complex.exp (((4 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) = ω ^ 2 := by
    dsimp only [ω]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hω_4 : Complex.exp (((8 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) = ω := by
    dsimp only [ω]
    have hsplit : (((8 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) =
        2 * Real.pi * Complex.I + ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hsplit, Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]
  have hω_neg4 : Complex.exp (-((8 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) = ω ^ 2 := by
    have hsplit : (-((8 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) =
        (-1 : ℤ) * (2 * Real.pi * Complex.I) + (-((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by
      push_cast
      ring
    rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul, hω_neg1]
  have hexp : ∀ a : Fin 3,
      Complex.exp (((m₁ * gaussEulerAlpha a : ℝ) : ℂ) * Complex.I) *
        phaseExpNeg m₂ (gaussEulerAlpha a) =
      Complex.exp ((((m₁ - m₂) * gaussEulerAlpha a : ℝ) : ℂ) * Complex.I) := by
    intro a
    unfold phaseExpNeg
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [hexp, Fin.sum_univ_three, hα0, hα1, hα2]
  rcases hm₁ with rfl | rfl | rfl <;> rcases hm₂ with rfl | rfl | rfl
  · ring_nf; simp
  · have harg1 : ((((1 : ℝ) - 0) * (2 * Real.pi / 3) : ℝ) : ℂ) * Complex.I =
        ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have harg2 : ((((1 : ℝ) - 0) * (4 * Real.pi / 3) : ℝ) : ℂ) * Complex.I =
        ((4 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have hω_1 : Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) = ω := rfl
    simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
    rw [harg1, harg2, hω_1, hω_2, ite_eq_right_iff.mpr (by norm_num)]
    exact hcyc
  · have harg1 : ((((1 : ℝ) - (-1 : ℝ)) * (2 * Real.pi / 3) : ℝ) : ℂ) * Complex.I =
        ((4 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have harg2 : ((((1 : ℝ) - (-1 : ℝ)) * (4 * Real.pi / 3) : ℝ) : ℂ) * Complex.I =
        ((8 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
    rw [harg1, harg2, hω_2, hω_4, ite_eq_right_iff.mpr (by norm_num)]
    linear_combination hcyc
  · have harg1 : ((((0 : ℝ) - 1) * (2 * Real.pi / 3) : ℝ) : ℂ) * Complex.I =
        -((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have harg2 : ((((0 : ℝ) - 1) * (4 * Real.pi / 3) : ℝ) : ℂ) * Complex.I =
        -((4 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
    rw [harg1, harg2, hω_neg1, hω_neg2, ite_eq_right_iff.mpr (by norm_num)]
    linear_combination hcyc
  · simp; norm_num
  · have harg1 : ((((0 : ℝ) - (-1 : ℝ)) * (2 * Real.pi / 3) : ℝ) : ℂ) * Complex.I =
        ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have harg2 : ((((0 : ℝ) - (-1 : ℝ)) * (4 * Real.pi / 3) : ℝ) : ℂ) * Complex.I =
        ((4 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have hω_1 : Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) = ω := rfl
    simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
    rw [harg1, harg2, hω_1, hω_2, ite_eq_right_iff.mpr (by norm_num)]
    exact hcyc
  · have harg1 : ((((-1 : ℝ) - 1) * (2 * Real.pi / 3) : ℝ) : ℂ) * Complex.I =
        -((4 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have harg2 : ((((-1 : ℝ) - 1) * (4 * Real.pi / 3) : ℝ) : ℂ) * Complex.I =
        -((8 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
    rw [harg1, harg2, hω_neg2, hω_neg4, ite_eq_right_iff.mpr (by norm_num)]
    exact hcyc
  · have harg1 : ((((-1 : ℝ) - 0) * (2 * Real.pi / 3) : ℝ) : ℂ) * Complex.I =
        -((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have harg2 : ((((-1 : ℝ) - 0) * (4 * Real.pi / 3) : ℝ) : ℂ) * Complex.I =
        -((4 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
    rw [harg1, harg2, hω_neg1, hω_neg2, ite_eq_right_iff.mpr (by norm_num)]
    linear_combination hcyc
  · simp; norm_num

/-- Grid-node basis evaluation for the `J = 0` harmonic block on `Fin 18`. -/
def gaussEulerBasisJ0 (_a : Fin 1) (_q : Fin 18) : ℂ := 1

/-- Grid-node basis evaluation for the `J = 1` harmonic block on `Fin 18`. -/
def gaussEulerBasisJ1 (a : Fin 9) (q : Fin 18) : ℂ :=
  let t := fin18EquivTriple q
  let i : Fin 3 := ⟨a.val / 3, by omega⟩
  let j : Fin 3 := ⟨a.val % 3, by omega⟩
  wignerD1 (gaussEulerAlpha t.1) (gaussEulerBeta t.2.1) (gaussEulerAlpha t.2.2) i j

private lemma gauss_euler_j1_inner (a₁ a₂ : Fin 9) :
    ∑ q : Fin 18,
      (gaussEulerWeight q : ℂ) * star (gaussEulerBasisJ1 a₁ q) * gaussEulerBasisJ1 a₂ q =
      if a₁ = a₂ then (1 / (3 : ℂ)) else 0 := by
  let i₁ : Fin 3 := ⟨a₁.val / 3, by omega⟩
  let j₁ : Fin 3 := ⟨a₁.val % 3, by omega⟩
  let i₂ : Fin 3 := ⟨a₂.val / 3, by omega⟩
  let j₂ : Fin 3 := ⟨a₂.val % 3, by omega⟩
  have hsum_eq :
      (∑ q : Fin 18,
        (gaussEulerWeight q : ℂ) * star (gaussEulerBasisJ1 a₁ q) * gaussEulerBasisJ1 a₂ q) =
      (1 / 18 : ℂ) *
        (∑ a : Fin 3,
          Complex.exp (((harmonicWeightVal .degOne i₁ * gaussEulerAlpha a : ℝ) : ℂ) * Complex.I) *
            phaseExpNeg (harmonicWeightVal .degOne i₂) (gaussEulerAlpha a)) *
        ((∑ b : Fin 2, wignerSmallDOne (gaussEulerBeta b) i₁ j₁ *
            wignerSmallDOne (gaussEulerBeta b) i₂ j₂ : ℝ) : ℂ) *
        (∑ c : Fin 3,
          Complex.exp (((harmonicWeightVal .degOne j₁ * gaussEulerAlpha c : ℝ) : ℂ) * Complex.I) *
            phaseExpNeg (harmonicWeightVal .degOne j₂) (gaussEulerAlpha c)) := by
    rw [Fintype.sum_equiv fin18EquivTriple _ (fun t =>
      (1 / 18 : ℂ) *
        star (wignerD1 (gaussEulerAlpha t.1) (gaussEulerBeta t.2.1)
          (gaussEulerAlpha t.2.2) i₁ j₁) *
        wignerD1 (gaussEulerAlpha t.1) (gaussEulerBeta t.2.1)
          (gaussEulerAlpha t.2.2) i₂ j₂) (fun q => by
      simp [gaussEulerWeight, gaussEulerBasisJ1, i₁, j₁, i₂, j₂])]
    simp_rw [Fintype.sum_prod_type]
    have hprod : ∀ a : Fin 3, ∀ b : Fin 2, ∀ c : Fin 3,
        (1 / 18 : ℂ) *
          star (wignerD1 (gaussEulerAlpha a) (gaussEulerBeta b) (gaussEulerAlpha c) i₁ j₁) *
          wignerD1 (gaussEulerAlpha a) (gaussEulerBeta b) (gaussEulerAlpha c) i₂ j₂ =
        (1 / 18 : ℂ) *
          (Complex.exp (((harmonicWeightVal .degOne i₁ * gaussEulerAlpha a : ℝ) : ℂ) *
              Complex.I) *
            phaseExpNeg (harmonicWeightVal .degOne i₂) (gaussEulerAlpha a)) *
          ((wignerSmallDOne (gaussEulerBeta b) i₁ j₁ *
              wignerSmallDOne (gaussEulerBeta b) i₂ j₂ : ℝ) : ℂ) *
          (Complex.exp (((harmonicWeightVal .degOne j₁ * gaussEulerAlpha c : ℝ) : ℂ) *
              Complex.I) *
            phaseExpNeg (harmonicWeightVal .degOne j₂) (gaussEulerAlpha c)) := by
      intro a b c
      simp only [wignerD1, Matrix.of_apply, star_mul', star_phaseExpNeg, Complex.star_def,
        Complex.conj_ofReal, Complex.ofReal_mul]
      ring
    symm
    rw [Complex.ofReal_sum]
    have h18 :
        (1 / 18 : ℂ) *
          (∑ a : Fin 3,
            Complex.exp (((harmonicWeightVal .degOne i₁ * gaussEulerAlpha a : ℝ) : ℂ) *
              Complex.I) *
              phaseExpNeg (harmonicWeightVal .degOne i₂) (gaussEulerAlpha a)) =
          ∑ a : Fin 3,
            (1 / 18 : ℂ) *
              (Complex.exp (((harmonicWeightVal .degOne i₁ * gaussEulerAlpha a : ℝ) : ℂ) *
                Complex.I) *
                phaseExpNeg (harmonicWeightVal .degOne i₂) (gaussEulerAlpha a)) :=
      Finset.mul_sum _ _ _
    rw [h18, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h_inner :
        ((1 / 18 : ℂ) *
          (Complex.exp (((harmonicWeightVal .degOne i₁ * gaussEulerAlpha a : ℝ) : ℂ) *
            Complex.I) *
            phaseExpNeg (harmonicWeightVal .degOne i₂) (gaussEulerAlpha a))) *
          (∑ b : Fin 2,
            ((wignerSmallDOne (gaussEulerBeta b) i₁ j₁ *
              wignerSmallDOne (gaussEulerBeta b) i₂ j₂ : ℝ) : ℂ)) =
          ∑ b : Fin 2,
            ((1 / 18 : ℂ) *
              (Complex.exp (((harmonicWeightVal .degOne i₁ * gaussEulerAlpha a : ℝ) : ℂ) *
                Complex.I) *
                phaseExpNeg (harmonicWeightVal .degOne i₂) (gaussEulerAlpha a))) *
              ((wignerSmallDOne (gaussEulerBeta b) i₁ j₁ *
                wignerSmallDOne (gaussEulerBeta b) i₂ j₂ : ℝ) : ℂ) :=
      Finset.mul_sum _ _ _
    rw [h_inner, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hprod a b c]
  have hm₁ := harmonicWeightVal_degOne_cases i₁
  have hm₂ := harmonicWeightVal_degOne_cases i₂
  have hk₁ := harmonicWeightVal_degOne_cases j₁
  have hk₂ := harmonicWeightVal_degOne_cases j₂
  rw [hsum_eq, gauss_euler_phase_orth _ _ hm₁ hm₂, gauss_euler_phase_orth _ _ hk₁ hk₂]
  by_cases hi : i₁ = i₂
  · have hmi : harmonicWeightVal .degOne i₁ = harmonicWeightVal .degOne i₂ := by rw [hi]
    by_cases hj : j₁ = j₂
    · have hkj : harmonicWeightVal .degOne j₁ = harmonicWeightVal .degOne j₂ := by rw [hj]
      have ha : a₁ = a₂ := by
        ext
        have hi' : a₁.val / 3 = a₂.val / 3 := congrArg Fin.val hi
        have hj' : a₁.val % 3 = a₂.val % 3 := congrArg Fin.val hj
        omega
      simp only [hmi, hkj, ha, ↓reduceIte]
      have hbeta_gen : ∀ u v : Fin 3,
          ∑ b : Fin 2, wignerSmallDOne (gaussEulerBeta b) u v ^ 2 = 2 / 3 := by
        intro u v
        have hsqrt2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hsqrt3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        fin_cases u <;> fin_cases v <;>
          dsimp [wignerSmallDOne] <;>
          simp only [Fin.sum_univ_two, Fin.isValue]
        · rw [cos_gaussEulerBeta_zero, cos_gaussEulerBeta_one]
          field_simp [hsqrt3]
          ring_nf
          rw [hsqrt3]
          norm_num
        · have h0 := sin_sq_gaussEulerBeta 0
          have h1 := sin_sq_gaussEulerBeta 1
          have hsq : ∀ x : ℝ, (-(x / Real.sqrt 2)) ^ 2 = x ^ 2 / 2 := fun x => by
            field_simp [hsqrt2]; rw [show Real.sqrt 2 ^ 2 = 2 from hsqrt2]
          rw [hsq, hsq, h0, h1]
          norm_num
        · rw [cos_gaussEulerBeta_zero, cos_gaussEulerBeta_one]
          field_simp [hsqrt3]
          ring_nf
          rw [hsqrt3]
          norm_num
        · have h0 := sin_sq_gaussEulerBeta 0
          have h1 := sin_sq_gaussEulerBeta 1
          have hsq : ∀ x : ℝ, (x / Real.sqrt 2) ^ 2 = x ^ 2 / 2 := fun x => by
            field_simp [hsqrt2]; rw [show Real.sqrt 2 ^ 2 = 2 from hsqrt2]
          rw [hsq, hsq, h0, h1]
          norm_num
        · rw [cos_gaussEulerBeta_zero, cos_gaussEulerBeta_one]
          field_simp [hsqrt3]
          ring_nf
          rw [hsqrt3]
          norm_num
        · have h0 := sin_sq_gaussEulerBeta 0
          have h1 := sin_sq_gaussEulerBeta 1
          have hsq : ∀ x : ℝ, (-(x / Real.sqrt 2)) ^ 2 = x ^ 2 / 2 := fun x => by
            field_simp [hsqrt2]; rw [show Real.sqrt 2 ^ 2 = 2 from hsqrt2]
          rw [hsq, hsq, h0, h1]
          norm_num
        · rw [cos_gaussEulerBeta_zero, cos_gaussEulerBeta_one]
          field_simp [hsqrt3]
          ring_nf
          rw [hsqrt3]
          norm_num
        · have h0 := sin_sq_gaussEulerBeta 0
          have h1 := sin_sq_gaussEulerBeta 1
          have hsq : ∀ x : ℝ, (x / Real.sqrt 2) ^ 2 = x ^ 2 / 2 := fun x => by
            field_simp [hsqrt2]; rw [show Real.sqrt 2 ^ 2 = 2 from hsqrt2]
          rw [hsq, hsq, h0, h1]
          norm_num
        · rw [cos_gaussEulerBeta_zero, cos_gaussEulerBeta_one]
          field_simp [hsqrt3]
          ring_nf
          rw [hsqrt3]
          norm_num
      have hbeta : ∑ b : Fin 2, wignerSmallDOne (gaussEulerBeta b) i₁ j₁ *
          wignerSmallDOne (gaussEulerBeta b) i₂ j₂ = 2 / 3 := by
        rw [← hi, ← hj]
        simpa [sq] using hbeta_gen i₁ j₁
      rw [hbeta]
      norm_num
    · have hkj : harmonicWeightVal .degOne j₁ ≠ harmonicWeightVal .degOne j₂ :=
        fun h => hj (harmonicWeightVal_inj .degOne h)
      have ha : a₁ ≠ a₂ := fun h => hj (by simp [j₁, j₂, h])
      simp [hkj, ha]
  · have hmi : harmonicWeightVal .degOne i₁ ≠ harmonicWeightVal .degOne i₂ :=
      fun h => hi (harmonicWeightVal_inj .degOne h)
    have ha : a₁ ≠ a₂ := fun h => hi (by simp [i₁, i₂, h])
    simp [hmi, ha]

/-- Concrete 18-node Gauss-Euler projector for `J = 0` (`dim = 1`, `M = 1`). -/
def gaussEulerProjectorJ0 : WeightedHarmonicProjector 18 1 where
  w := gaussEulerWeight
  hw_pos := gaussEulerWeight_pos
  dim := 1
  hdim_pos := by omega
  basis := gaussEulerBasisJ0
  hbasis_orth a b := by
    fin_cases a
    fin_cases b
    simp [gaussEulerWeight, gaussEulerBasisJ0]

/-- Concrete 18-node Gauss-Euler projector for `J = 1` (`dim = 3`, `M = 9`). -/
def gaussEulerProjectorJ1 : WeightedHarmonicProjector 18 9 where
  w := gaussEulerWeight
  hw_pos := gaussEulerWeight_pos
  dim := 3
  hdim_pos := by omega
  basis := gaussEulerBasisJ1
  hbasis_orth := gauss_euler_j1_inner

/-- Mutual discrete orthogonality of the `J = 0` and `J = 1` Gauss-Euler blocks. -/
theorem gauss_euler_j0_j1_orthogonal (a : Fin 1) (b : Fin 9) :
    ∑ q : Fin 18,
      (gaussEulerProjectorJ0.w q : ℂ) * star (gaussEulerProjectorJ0.basis a q) *
        gaussEulerProjectorJ1.basis b q = 0 := by
  let i : Fin 3 := ⟨b.val / 3, by omega⟩
  let j : Fin 3 := ⟨b.val % 3, by omega⟩
  have hsum_eq :
      ∑ q : Fin 18,
        (gaussEulerProjectorJ0.w q : ℂ) * star (gaussEulerProjectorJ0.basis a q) *
          gaussEulerProjectorJ1.basis b q =
      (1 / 18 : ℂ) *
        (∑ α : Fin 3,
          Complex.exp (((0 * gaussEulerAlpha α : ℝ) : ℂ) * Complex.I) *
            phaseExpNeg (harmonicWeightVal .degOne i) (gaussEulerAlpha α)) *
        ((∑ β : Fin 2, wignerSmallDOne (gaussEulerBeta β) i j : ℝ) : ℂ) *
        (∑ γ : Fin 3,
          Complex.exp (((0 * gaussEulerAlpha γ : ℝ) : ℂ) * Complex.I) *
            phaseExpNeg (harmonicWeightVal .degOne j) (gaussEulerAlpha γ)) := by
    change ∑ q : Fin 18,
        (gaussEulerWeight q : ℂ) * star (gaussEulerBasisJ0 a q) * gaussEulerBasisJ1 b q = _
    rw [Fintype.sum_equiv fin18EquivTriple _ (fun t =>
      (1 / 18 : ℂ) *
        wignerD1 (gaussEulerAlpha t.1) (gaussEulerBeta t.2.1) (gaussEulerAlpha t.2.2) i j)
      (fun q => by simp [gaussEulerWeight, gaussEulerBasisJ0, gaussEulerBasisJ1, i, j])]
    simp_rw [Fintype.sum_prod_type]
    have hprod : ∀ α : Fin 3, ∀ β : Fin 2, ∀ γ : Fin 3,
        (1 / 18 : ℂ) *
          wignerD1 (gaussEulerAlpha α) (gaussEulerBeta β) (gaussEulerAlpha γ) i j =
        (1 / 18 : ℂ) *
          (Complex.exp (((0 * gaussEulerAlpha α : ℝ) : ℂ) * Complex.I) *
            phaseExpNeg (harmonicWeightVal .degOne i) (gaussEulerAlpha α)) *
          ((wignerSmallDOne (gaussEulerBeta β) i j : ℝ) : ℂ) *
          (Complex.exp (((0 * gaussEulerAlpha γ : ℝ) : ℂ) * Complex.I) *
            phaseExpNeg (harmonicWeightVal .degOne j) (gaussEulerAlpha γ)) := by
      intro α β γ
      simp [wignerD1, Matrix.of_apply]
      ring
    symm
    rw [Complex.ofReal_sum]
    have h18 :
        (1 / 18 : ℂ) *
          (∑ α : Fin 3,
            Complex.exp (((0 * gaussEulerAlpha α : ℝ) : ℂ) * Complex.I) *
              phaseExpNeg (harmonicWeightVal .degOne i) (gaussEulerAlpha α)) =
          ∑ α : Fin 3,
            (1 / 18 : ℂ) *
              (Complex.exp (((0 * gaussEulerAlpha α : ℝ) : ℂ) * Complex.I) *
                phaseExpNeg (harmonicWeightVal .degOne i) (gaussEulerAlpha α)) :=
      Finset.mul_sum _ _ _
    rw [h18, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ => ?_
    have h_inner :
        ((1 / 18 : ℂ) *
          (Complex.exp (((0 * gaussEulerAlpha α : ℝ) : ℂ) * Complex.I) *
            phaseExpNeg (harmonicWeightVal .degOne i) (gaussEulerAlpha α))) *
          (∑ β : Fin 2, ((wignerSmallDOne (gaussEulerBeta β) i j : ℝ) : ℂ)) =
          ∑ β : Fin 2,
            ((1 / 18 : ℂ) *
              (Complex.exp (((0 * gaussEulerAlpha α : ℝ) : ℂ) * Complex.I) *
                phaseExpNeg (harmonicWeightVal .degOne i) (gaussEulerAlpha α))) *
              ((wignerSmallDOne (gaussEulerBeta β) i j : ℝ) : ℂ) :=
      Finset.mul_sum _ _ _
    rw [h_inner, Finset.sum_mul]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [hprod α β γ]
  have hm := harmonicWeightVal_degOne_cases i
  have hk := harmonicWeightVal_degOne_cases j
  rw [hsum_eq, gauss_euler_phase_orth 0 _ (Or.inr (Or.inl rfl)) hm,
    gauss_euler_phase_orth 0 _ (Or.inr (Or.inl rfl)) hk]
  by_cases hi : (0 : ℝ) = harmonicWeightVal .degOne i
  · by_cases hj : (0 : ℝ) = harmonicWeightVal .degOne j
    · have hi1 : i = 1 := harmonicWeightVal_inj .degOne (by simpa [harmonicWeightVal] using hi.symm)
      have hj1 : j = 1 := harmonicWeightVal_inj .degOne (by simpa [harmonicWeightVal] using hj.symm)
      have hbeta : ∑ β : Fin 2, wignerSmallDOne (gaussEulerBeta β) i j = 0 := by
        rw [hi1, hj1]
        dsimp [wignerSmallDOne]
        simp only [Fin.sum_univ_two, Fin.isValue]
        rw [cos_gaussEulerBeta_zero, cos_gaussEulerBeta_one]
        ring
      simp [hbeta]
    · simp [hj]
  · simp [hi]

/-- Annihilation of `J = 0` and `J = 1` Gauss-Euler projectors under composition. -/
theorem gauss_euler_projectors_orthogonal (f : Fin 18 → ℂ) :
    projectOntoBlock gaussEulerProjectorJ0 (projectOntoBlock gaussEulerProjectorJ1 f) = 0 :=
  project_onto_block_orthogonal_blocks gaussEulerProjectorJ0 gaussEulerProjectorJ1
    gauss_euler_j0_j1_orthogonal f

/-! ### Real Ozaki-II CRT Euler-Grid Reconstruction Exactness -/

/-- Exact `s`-channel Ozaki-II CRT congruence for complex integer matrix products
`(A_re + i A_im) * (B_re + i B_im)` modulo each coprime channel `m t`. -/
theorem crt_complex_matrix_entry_mod_eq {p q r s : ℕ}
    (A_re A_im : Matrix (Fin p) (Fin q) ℤ)
    (B_re B_im : Matrix (Fin q) (Fin r) ℤ)
    (A_re_res A_im_res : Fin s → Matrix (Fin p) (Fin q) ℤ)
    (B_re_res B_im_res : Fin s → Matrix (Fin q) (Fin r) ℤ)
    (C_re_res C_im_res : Fin s → Matrix (Fin p) (Fin r) ℤ)
    (m : Fin s → ℕ) (M_cof y_inv : Fin s → ℤ)
    (hAre : ∀ t i k, A_re_res t i k ≡ A_re i k [ZMOD (m t : ℤ)])
    (hAim : ∀ t i k, A_im_res t i k ≡ A_im i k [ZMOD (m t : ℤ)])
    (hBre : ∀ t k j, B_re_res t k j ≡ B_re k j [ZMOD (m t : ℤ)])
    (hBim : ∀ t k j, B_im_res t k j ≡ B_im k j [ZMOD (m t : ℤ)])
    (hCre : ∀ t i j, C_re_res t i j ≡
      (A_re_res t * B_re_res t - A_im_res t * B_im_res t) i j [ZMOD (m t : ℤ)])
    (hCim : ∀ t i j, C_im_res t i j ≡
      (A_re_res t * B_im_res t + A_im_res t * B_re_res t) i j [ZMOD (m t : ℤ)])
    (hinv : ∀ t, M_cof t * y_inv t ≡ 1 [ZMOD (m t : ℤ)])
    (hdvd : ∀ t u, u ≠ t → (m t : ℤ) ∣ M_cof u)
    (t : Fin s) (i : Fin p) (j : Fin r) :
    (∑ u : Fin s, C_re_res u i j * (M_cof u * y_inv u)) ≡
      (A_re * B_re - A_im * B_im) i j [ZMOD (m t : ℤ)] ∧
    (∑ u : Fin s, C_im_res u i j * (M_cof u * y_inv u)) ≡
      (A_re * B_im + A_im * B_re) i j [ZMOD (m t : ℤ)] := by
  have hprod_re : C_re_res t i j ≡ (A_re * B_re - A_im * B_im) i j [ZMOD (m t : ℤ)] := by
    refine (hCre t i j).trans ?_
    simp only [Matrix.sub_apply, Matrix.mul_apply]
    refine Int.ModEq.sub ?_ ?_
    · exact OzakiIIModularGEMM.int_mod_eq_sum Finset.univ _ _ _ fun k _ =>
        (hAre t i k).mul (hBre t k j)
    · exact OzakiIIModularGEMM.int_mod_eq_sum Finset.univ _ _ _ fun k _ =>
        (hAim t i k).mul (hBim t k j)
  have hprod_im : C_im_res t i j ≡ (A_re * B_im + A_im * B_re) i j [ZMOD (m t : ℤ)] := by
    refine (hCim t i j).trans ?_
    simp only [Matrix.add_apply, Matrix.mul_apply]
    refine Int.ModEq.add ?_ ?_
    · exact OzakiIIModularGEMM.int_mod_eq_sum Finset.univ _ _ _ fun k _ =>
        (hAre t i k).mul (hBim t k j)
    · exact OzakiIIModularGEMM.int_mod_eq_sum Finset.univ _ _ _ fun k _ =>
        (hAim t i k).mul (hBre t k j)
  constructor
  · have hterm : ∀ u : Fin s,
        C_re_res u i j * (M_cof u * y_inv u) ≡
          (if u = t then (A_re * B_re - A_im * B_im) i j else 0) [ZMOD (m t : ℤ)] := by
      intro u
      by_cases hu : u = t
      · subst hu
        simpa using hprod_re.mul (hinv u)
      · simp only [hu, ↓reduceIte]
        rw [Int.modEq_zero_iff_dvd]
        obtain ⟨c, hc⟩ := hdvd t u hu
        exact ⟨C_re_res u i j * (c * y_inv u), by rw [hc]; ring⟩
    simpa using OzakiIIModularGEMM.int_mod_eq_sum Finset.univ _ _ _ fun u _ => hterm u
  · have hterm : ∀ u : Fin s,
        C_im_res u i j * (M_cof u * y_inv u) ≡
          (if u = t then (A_re * B_im + A_im * B_re) i j else 0) [ZMOD (m t : ℤ)] := by
      intro u
      by_cases hu : u = t
      · subst hu
        simpa using hprod_im.mul (hinv u)
      · simp only [hu, ↓reduceIte]
        rw [Int.modEq_zero_iff_dvd]
        obtain ⟨c, hc⟩ := hdvd t u hu
        exact ⟨C_im_res u i j * (c * y_inv u), by rw [hc]; ring⟩
    simpa using OzakiIIModularGEMM.int_mod_eq_sum Finset.univ _ _ _ fun u _ => hterm u

/-- Exact `smod` CRT recovery for complex integer matrix products within `[-M_prod, M_prod)`. -/
theorem crt_complex_matrix_exact_smod {p q r s : ℕ}
    (A_re A_im : Matrix (Fin p) (Fin q) ℤ)
    (B_re B_im : Matrix (Fin q) (Fin r) ℤ)
    (A_re_res A_im_res : Fin s → Matrix (Fin p) (Fin q) ℤ)
    (B_re_res B_im_res : Fin s → Matrix (Fin q) (Fin r) ℤ)
    (C_re_res C_im_res : Fin s → Matrix (Fin p) (Fin r) ℤ)
    (m : Fin s → ℕ) (M_cof y_inv : Fin s → ℤ)
    (hm_pos : ∀ t, 0 < m t)
    (hcop : ∀ t₁ t₂ : Fin s, t₁ ≠ t₂ → Nat.Coprime (m t₁) (m t₂))
    (hAre : ∀ t i k, A_re_res t i k ≡ A_re i k [ZMOD (m t : ℤ)])
    (hAim : ∀ t i k, A_im_res t i k ≡ A_im i k [ZMOD (m t : ℤ)])
    (hBre : ∀ t k j, B_re_res t k j ≡ B_re k j [ZMOD (m t : ℤ)])
    (hBim : ∀ t k j, B_im_res t k j ≡ B_im k j [ZMOD (m t : ℤ)])
    (hCre : ∀ t i j, C_re_res t i j ≡
      (A_re_res t * B_re_res t - A_im_res t * B_im_res t) i j [ZMOD (m t : ℤ)])
    (hCim : ∀ t i j, C_im_res t i j ≡
      (A_re_res t * B_im_res t + A_im_res t * B_re_res t) i j [ZMOD (m t : ℤ)])
    (hinv : ∀ t, M_cof t * y_inv t ≡ 1 [ZMOD (m t : ℤ)])
    (hdvd : ∀ t u, u ≠ t → (m t : ℤ) ∣ M_cof u)
    (i : Fin p) (j : Fin r)
    (hre_lo : -(∏ t : Fin s, m t : ℤ) ≤ 2 * (A_re * B_re - A_im * B_im) i j)
    (hre_hi : 2 * (A_re * B_re - A_im * B_im) i j < (∏ t : Fin s, m t : ℤ))
    (him_lo : -(∏ t : Fin s, m t : ℤ) ≤ 2 * (A_re * B_im + A_im * B_re) i j)
    (him_hi : 2 * (A_re * B_im + A_im * B_re) i j < (∏ t : Fin s, m t : ℤ)) :
    OzakiIIModularGEMM.smod (∑ u : Fin s, C_re_res u i j * (M_cof u * y_inv u))
        (∏ t : Fin s, m t) = (A_re * B_re - A_im * B_im) i j ∧
    OzakiIIModularGEMM.smod (∑ u : Fin s, C_im_res u i j * (M_cof u * y_inv u))
        (∏ t : Fin s, m t) = (A_re * B_im + A_im * B_re) i j := by
  have hMpos : 0 < ∏ t : Fin s, m t :=
    Finset.prod_pos fun t _ => hm_pos t
  have hmod_all : ∀ t : Fin s,
      ((∑ u : Fin s, C_re_res u i j * (M_cof u * y_inv u) : ℤ) : ZMod (m t)) =
        (((A_re * B_re - A_im * B_im) i j : ℤ) : ZMod (m t)) ∧
      ((∑ u : Fin s, C_im_res u i j * (M_cof u * y_inv u) : ℤ) : ZMod (m t)) =
        (((A_re * B_im + A_im * B_re) i j : ℤ) : ZMod (m t)) := by
    intro t
    have hc := crt_complex_matrix_entry_mod_eq A_re A_im B_re B_im
      A_re_res A_im_res B_re_res B_im_res C_re_res C_im_res
      m M_cof y_inv hAre hAim hBre hBim hCre hCim hinv hdvd t i j
    constructor
    · exact (ZMod.intCast_eq_intCast_iff _ _ (m t)).mpr hc.1
    · exact (ZMod.intCast_eq_intCast_iff _ _ (m t)).mpr hc.2
  have hprod_re : (∑ u : Fin s, C_re_res u i j * (M_cof u * y_inv u)) ≡
      (A_re * B_re - A_im * B_im) i j [ZMOD ((∏ t : Fin s, m t : ℕ) : ℤ)] :=
    (ZMod.intCast_eq_intCast_iff _ _ (∏ t : Fin s, m t)).mp
      (OzakiNarainLeechCRT.crt_fin_prod_unique m hcop _ _ fun t => (hmod_all t).1)
  have hprod_im : (∑ u : Fin s, C_im_res u i j * (M_cof u * y_inv u)) ≡
      (A_re * B_im + A_im * B_re) i j [ZMOD ((∏ t : Fin s, m t : ℕ) : ℤ)] :=
    (ZMod.intCast_eq_intCast_iff _ _ (∏ t : Fin s, m t)).mp
      (OzakiNarainLeechCRT.crt_fin_prod_unique m hcop _ _ fun t => (hmod_all t).2)
  exact ⟨OzakiIIModularGEMM.smod_eq_of_mod_eq hMpos hprod_re (by push_cast; exact hre_lo)
      (by push_cast; exact hre_hi),
    OzakiIIModularGEMM.smod_eq_of_mod_eq hMpos hprod_im (by push_cast; exact him_lo)
      (by push_cast; exact him_hi)⟩

/-- Exact Ozaki-II CRT idempotence for a scaled complex integer projector. -/
theorem scaled_integer_projector_crt_idempotent {n s : ℕ} (scale : ℤ)
    (P_re P_im : Matrix (Fin n) (Fin n) ℤ)
    (P_re_res P_im_res C_re_res C_im_res : Fin s → Matrix (Fin n) (Fin n) ℤ)
    (m : Fin s → ℕ) (M_cof y_inv : Fin s → ℤ)
    (hm_pos : ∀ t, 0 < m t)
    (hcop : ∀ t₁ t₂ : Fin s, t₁ ≠ t₂ → Nat.Coprime (m t₁) (m t₂))
    (hidem_re : P_re * P_re - P_im * P_im = scale • P_re)
    (hidem_im : P_re * P_im + P_im * P_re = scale • P_im)
    (hPre : ∀ t i k, P_re_res t i k ≡ P_re i k [ZMOD (m t : ℤ)])
    (hPim : ∀ t i k, P_im_res t i k ≡ P_im i k [ZMOD (m t : ℤ)])
    (hCre : ∀ t i j, C_re_res t i j ≡
      (P_re_res t * P_re_res t - P_im_res t * P_im_res t) i j [ZMOD (m t : ℤ)])
    (hCim : ∀ t i j, C_im_res t i j ≡
      (P_re_res t * P_im_res t + P_im_res t * P_re_res t) i j [ZMOD (m t : ℤ)])
    (hinv : ∀ t, M_cof t * y_inv t ≡ 1 [ZMOD (m t : ℤ)])
    (hdvd : ∀ t u, u ≠ t → (m t : ℤ) ∣ M_cof u)
    (i j : Fin n)
    (hre_lo : -(∏ t : Fin s, m t : ℤ) ≤ 2 * (scale * P_re i j))
    (hre_hi : 2 * (scale * P_re i j) < (∏ t : Fin s, m t : ℤ))
    (him_lo : -(∏ t : Fin s, m t : ℤ) ≤ 2 * (scale * P_im i j))
    (him_hi : 2 * (scale * P_im i j) < (∏ t : Fin s, m t : ℤ)) :
    OzakiIIModularGEMM.smod (∑ u : Fin s, C_re_res u i j * (M_cof u * y_inv u))
        (∏ t : Fin s, m t) = scale * P_re i j ∧
    OzakiIIModularGEMM.smod (∑ u : Fin s, C_im_res u i j * (M_cof u * y_inv u))
        (∏ t : Fin s, m t) = scale * P_im i j := by
  have hidem_re_ij : (P_re * P_re - P_im * P_im) i j = scale * P_re i j := by
    rw [hidem_re]
    rfl
  have hidem_im_ij : (P_re * P_im + P_im * P_re) i j = scale * P_im i j := by
    rw [hidem_im]
    rfl
  have hcrt := crt_complex_matrix_exact_smod P_re P_im P_re P_im
    P_re_res P_im_res P_re_res P_im_res C_re_res C_im_res
    m M_cof y_inv hm_pos hcop hPre hPim hPre hPim hCre hCim hinv hdvd i j
    (by simpa [hidem_re_ij] using hre_lo)
    (by simpa [hidem_re_ij] using hre_hi)
    (by simpa [hidem_im_ij] using him_lo)
    (by simpa [hidem_im_ij] using him_hi)
  simpa [hidem_re_ij, hidem_im_ij] using hcrt

end HarmonicMatricesAndHaar

/-! ## Section 2: Parameterized 3D Lie Bracket Contraction Family -/

section LieBracketContraction

/-- Parameterized 3D Lie bracket `[x, y]_Δ` on `Fin 3 → ℝ`. -/
def contractionBracket (Δ : ℝ) (x y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 1 * y 2 - x 2 * y 1,
    x 2 * y 0 - x 0 * y 2,
    Δ ^ 2 * (x 0 * y 1 - x 1 * y 0)]

/-- First canonical basis vector `e₁ = (1, 0, 0)`. -/
def basisE1 : Fin 3 → ℝ := ![1, 0, 0]

/-- Second canonical basis vector `e₂ = (0, 1, 0)`. -/
def basisE2 : Fin 3 → ℝ := ![0, 1, 0]

/-- Third canonical basis vector `e₃ = (0, 0, 1)`. -/
def basisE3 : Fin 3 → ℝ := ![0, 0, 1]

/-- Exact basis bracket `[e₁, e₂]_Δ = Δ² • e₃`. -/
theorem contraction_bracket_e1_e2 (Δ : ℝ) :
    contractionBracket Δ basisE1 basisE2 = (Δ ^ 2) • basisE3 := by
  ext i
  fin_cases i <;> simp [contractionBracket, basisE1, basisE2, basisE3]

/-- Exact basis bracket `[e₃, e₁]_Δ = e₂`. -/
theorem contraction_bracket_e3_e1 (Δ : ℝ) :
    contractionBracket Δ basisE3 basisE1 = basisE2 := by
  ext i
  fin_cases i <;> simp [contractionBracket, basisE1, basisE2, basisE3]

/-- Exact basis bracket `[e₃, e₂]_Δ = -e₁`. -/
theorem contraction_bracket_e3_e2 (Δ : ℝ) :
    contractionBracket Δ basisE3 basisE2 = -basisE1 := by
  ext i
  fin_cases i <;> simp [contractionBracket, basisE1, basisE2, basisE3]

/-- Skew-symmetry `[x, y]_Δ = -[y, x]_Δ` for all `Δ : ℝ`. -/
theorem contraction_bracket_skew (Δ : ℝ) (x y : Fin 3 → ℝ) :
    contractionBracket Δ x y = -contractionBracket Δ y x := by
  ext i
  fin_cases i <;> simp [contractionBracket] <;> ring

/-- Jacobi identity `[x, [y, z]_Δ]_Δ + [y, [z, x]_Δ]_Δ + [z, [x, y]_Δ]_Δ = 0` for all `Δ : ℝ`. -/
theorem contraction_bracket_jacobi (Δ : ℝ) (x y z : Fin 3 → ℝ) :
    contractionBracket Δ x (contractionBracket Δ y z) +
      contractionBracket Δ y (contractionBracket Δ z x) +
      contractionBracket Δ z (contractionBracket Δ x y) = 0 := by
  ext i
  fin_cases i <;> simp [contractionBracket] <;> ring

/-- Carrier for the parameterized Lie algebra `(ℝ³, [·, ·]_Δ)`. -/
@[ext]
structure ParamBracketVec (Δ : ℝ) where
  val : Fin 3 → ℝ

/-- Constructive zero-parameter inhabitant for `ParamBracketVec 0` (T17). -/
def paramBracketVecZero : ParamBracketVec 0 := ⟨0⟩

instance (Δ : ℝ) : Inhabited (ParamBracketVec Δ) := ⟨⟨0⟩⟩

instance (Δ : ℝ) : Add (ParamBracketVec Δ) := ⟨fun x y => ⟨x.val + y.val⟩⟩
instance (Δ : ℝ) : Zero (ParamBracketVec Δ) := ⟨⟨0⟩⟩
instance (Δ : ℝ) : Neg (ParamBracketVec Δ) := ⟨fun x => ⟨-x.val⟩⟩
instance (Δ : ℝ) : Sub (ParamBracketVec Δ) := ⟨fun x y => ⟨x.val - y.val⟩⟩
instance (Δ : ℝ) : SMul ℕ (ParamBracketVec Δ) := ⟨fun n x => ⟨n • x.val⟩⟩
instance (Δ : ℝ) : SMul ℤ (ParamBracketVec Δ) := ⟨fun n x => ⟨n • x.val⟩⟩
instance (Δ : ℝ) : SMul ℝ (ParamBracketVec Δ) := ⟨fun c x => ⟨c • x.val⟩⟩
instance (Δ : ℝ) : Bracket (ParamBracketVec Δ) (ParamBracketVec Δ) :=
  ⟨fun x y => ⟨contractionBracket Δ x.val y.val⟩⟩

instance (Δ : ℝ) : AddCommGroup (ParamBracketVec Δ) where
  add_assoc a b c := by ext i; exact add_assoc (a.val i) (b.val i) (c.val i)
  zero_add a := by ext i; exact zero_add (a.val i)
  add_zero a := by ext i; exact add_zero (a.val i)
  nsmul := fun n x => n • x
  nsmul_zero x := by ext i; exact zero_nsmul (x.val i)
  nsmul_succ n x := by ext i; exact succ_nsmul (x.val i) n
  zsmul := fun n x => n • x
  zsmul_zero' x := by ext i; exact zero_zsmul (x.val i)
  zsmul_succ' n x := by
    ext i
    change ((n.succ : ℤ) • x.val i) = ((n : ℤ) • x.val i) + x.val i
    simp [zsmul_eq_mul]
    ring
  zsmul_neg' n x := by
    ext i
    change (Int.negSucc n • x.val i) = -(((n.succ : ℤ) • x.val i))
    simp [zsmul_eq_mul]
    ring
  neg_add_cancel a := by ext i; exact neg_add_cancel (a.val i)
  add_comm a b := by ext i; exact add_comm (a.val i) (b.val i)

@[simp] private lemma ParamBracketVec.add_val {Δ : ℝ} (x y : ParamBracketVec Δ) :
    (x + y).val = x.val + y.val := rfl
@[simp] private lemma ParamBracketVec.zero_val {Δ : ℝ} :
    (0 : ParamBracketVec Δ).val = 0 := rfl
@[simp] private lemma ParamBracketVec.smul_val {Δ : ℝ} (c : ℝ) (x : ParamBracketVec Δ) :
    (c • x).val = c • x.val := rfl
@[simp] private lemma ParamBracketVec.bracket_val {Δ : ℝ} (x y : ParamBracketVec Δ) :
    ⁅x, y⁆.val = contractionBracket Δ x.val y.val := rfl

instance (Δ : ℝ) : Module ℝ (ParamBracketVec Δ) where
  one_smul a := by ext i; exact one_smul ℝ (a.val i)
  mul_smul r s a := by ext i; exact mul_smul r s (a.val i)
  smul_zero r := by ext i; exact smul_zero r
  smul_add r a b := by ext i; exact smul_add r (a.val i) (b.val i)
  add_smul r s a := by ext i; exact add_smul r s (a.val i)
  zero_smul a := by ext i; exact zero_smul ℝ (a.val i)

instance (Δ : ℝ) : LieRing (ParamBracketVec Δ) where
  add_lie x y z := by
    ext i
    fin_cases i <;>
      simp only [ParamBracketVec.add_val, ParamBracketVec.bracket_val, Pi.add_apply] <;>
      dsimp [contractionBracket] <;>
      ring
  lie_add x y z := by
    ext i
    fin_cases i <;>
      simp only [ParamBracketVec.add_val, ParamBracketVec.bracket_val, Pi.add_apply] <;>
      dsimp [contractionBracket] <;>
      ring
  lie_self x := by
    ext i
    fin_cases i <;>
      simp only [ParamBracketVec.zero_val, ParamBracketVec.bracket_val, Pi.zero_apply] <;>
      dsimp [contractionBracket] <;>
      ring
  leibniz_lie x y z := by
    have hj := contraction_bracket_jacobi Δ x.val y.val z.val
    ext i
    have hi := congrFun hj i
    fin_cases i <;>
      simp only [ParamBracketVec.add_val, ParamBracketVec.bracket_val, Pi.add_apply] at hi ⊢ <;>
      dsimp [contractionBracket] at hi ⊢ <;>
      linarith

instance (Δ : ℝ) : LieAlgebra ℝ (ParamBracketVec Δ) where
  lie_smul r x y := by
    ext i
    fin_cases i <;>
      simp only [ParamBracketVec.smul_val, ParamBracketVec.bracket_val, Pi.smul_apply,
        smul_eq_mul] <;>
      dsimp [contractionBracket] <;>
      ring

/-- Skew-symmetric generator `L₁` in `so(3)`. -/
def so3Mat1 : LieAlgebra.Orthogonal.so (Fin 3) ℝ :=
  ⟨!![0, 0, 0; 0, 0, -1; 0, 1, 0], by
    rw [LieAlgebra.Orthogonal.mem_so]
    ext i j
    fin_cases i <;> fin_cases j <;> simp⟩

/-- Skew-symmetric generator `L₂` in `so(3)`. -/
def so3Mat2 : LieAlgebra.Orthogonal.so (Fin 3) ℝ :=
  ⟨!![0, 0, 1; 0, 0, 0; -1, 0, 0], by
    rw [LieAlgebra.Orthogonal.mem_so]
    ext i j
    fin_cases i <;> fin_cases j <;> simp⟩

/-- Skew-symmetric generator `L₃` in `so(3)`. -/
def so3Mat3 : LieAlgebra.Orthogonal.so (Fin 3) ℝ :=
  ⟨!![0, -1, 0; 1, 0, 0; 0, 0, 0], by
    rw [LieAlgebra.Orthogonal.mem_so]
    ext i j
    fin_cases i <;> fin_cases j <;> simp⟩

/-- Explicit Lie algebra isomorphism `ParamBracketVec Δ ≃ₗ⁅ℝ⁆ so(3)` for `Δ ≠ 0`. -/
def contractionEquivSo3 (Δ : ℝ) (hΔ : Δ ≠ 0) :
    ParamBracketVec Δ ≃ₗ⁅ℝ⁆ LieAlgebra.Orthogonal.so (Fin 3) ℝ where
  toFun x := (x.val 0 * Δ) • so3Mat1 + (x.val 1 * Δ) • so3Mat2 + x.val 2 • so3Mat3
  invFun A := ⟨![A.1 2 1 / Δ, A.1 0 2 / Δ, A.1 1 0]⟩
  left_inv x := by
    ext i
    fin_cases i <;>
      simp [so3Mat1, so3Mat2, so3Mat3, hΔ]
  right_inv A := by
    have hskew : A.1ᵀ = -A.1 := (LieAlgebra.Orthogonal.mem_so (Fin 3) ℝ A.1).mp A.2
    have hentry : ∀ i j : Fin 3, A.1 j i = -A.1 i j := fun i j => by
      have h := congrFun (congrFun hskew i) j
      simpa [Matrix.transpose_apply] using h
    have h00 : A.1 0 0 = 0 := by linarith [hentry 0 0]
    have h11 : A.1 1 1 = 0 := by linarith [hentry 1 1]
    have h22 : A.1 2 2 = 0 := by linarith [hentry 2 2]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [so3Mat1, so3Mat2, so3Mat3, h00, h11, h22, hentry 0 1, hentry 1 2, hentry 2 0, hΔ]
  map_add' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [so3Mat1, so3Mat2, so3Mat3] <;> ring
  map_smul' r x := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [so3Mat1, so3Mat2, so3Mat3] <;> ring
  map_lie' {x y} := by
    ext i j
    change (((contractionBracket Δ x.val y.val 0 * Δ) • so3Mat1 +
        (contractionBracket Δ x.val y.val 1 * Δ) • so3Mat2 +
        contractionBracket Δ x.val y.val 2 • so3Mat3).1) i j =
      (((x.val 0 * Δ) • so3Mat1 + (x.val 1 * Δ) • so3Mat2 + x.val 2 • so3Mat3).1 *
        ((y.val 0 * Δ) • so3Mat1 + (y.val 1 * Δ) • so3Mat2 + y.val 2 • so3Mat3).1 -
        ((y.val 0 * Δ) • so3Mat1 + (y.val 1 * Δ) • so3Mat2 + y.val 2 • so3Mat3).1 *
        ((x.val 0 * Δ) • so3Mat1 + (x.val 1 * Δ) • so3Mat2 + x.val 2 • so3Mat3).1) i j
    fin_cases i <;> fin_cases j <;>
      simp [so3Mat1, so3Mat2, so3Mat3, contractionBracket] <;>
      ring

/-- Abelian 2D plane carrier `ℝ²` with zero Lie bracket. -/
@[ext]
structure AbelianPlane2 where
  vec : Fin 2 → ℝ

instance : Inhabited AbelianPlane2 := ⟨⟨0⟩⟩
instance : Add AbelianPlane2 := ⟨fun x y => ⟨x.vec + y.vec⟩⟩
instance : Zero AbelianPlane2 := ⟨⟨0⟩⟩
instance : Neg AbelianPlane2 := ⟨fun x => ⟨-x.vec⟩⟩
instance : Sub AbelianPlane2 := ⟨fun x y => ⟨x.vec - y.vec⟩⟩
instance : SMul ℕ AbelianPlane2 := ⟨fun n x => ⟨n • x.vec⟩⟩
instance : SMul ℤ AbelianPlane2 := ⟨fun n x => ⟨n • x.vec⟩⟩
instance : SMul ℝ AbelianPlane2 := ⟨fun c x => ⟨c • x.vec⟩⟩
instance : Bracket AbelianPlane2 AbelianPlane2 := ⟨fun _ _ => ⟨0⟩⟩

instance : AddCommGroup AbelianPlane2 where
  add_assoc a b c := by ext i; exact add_assoc (a.vec i) (b.vec i) (c.vec i)
  zero_add a := by ext i; exact zero_add (a.vec i)
  add_zero a := by ext i; exact add_zero (a.vec i)
  nsmul := fun n x => n • x
  nsmul_zero x := by ext i; exact zero_nsmul (x.vec i)
  nsmul_succ n x := by ext i; exact succ_nsmul (x.vec i) n
  zsmul := fun n x => n • x
  zsmul_zero' x := by ext i; exact zero_zsmul (x.vec i)
  zsmul_succ' n x := by
    ext i
    change ((n.succ : ℤ) • x.vec i) = ((n : ℤ) • x.vec i) + x.vec i
    simp [zsmul_eq_mul]
    ring
  zsmul_neg' n x := by
    ext i
    change (Int.negSucc n • x.vec i) = -(((n.succ : ℤ) • x.vec i))
    simp [zsmul_eq_mul]
    ring
  neg_add_cancel a := by ext i; exact neg_add_cancel (a.vec i)
  add_comm a b := by ext i; exact add_comm (a.vec i) (b.vec i)

@[simp] private lemma AbelianPlane2.add_vec (x y : AbelianPlane2) :
    (x + y).vec = x.vec + y.vec := rfl
@[simp] private lemma AbelianPlane2.sub_vec (x y : AbelianPlane2) :
    (x - y).vec = x.vec - y.vec := rfl
@[simp] private lemma AbelianPlane2.neg_vec (x : AbelianPlane2) :
    (-x).vec = -x.vec := rfl
@[simp] private lemma AbelianPlane2.zero_vec :
    (0 : AbelianPlane2).vec = 0 := rfl
@[simp] private lemma AbelianPlane2.smul_vec (c : ℝ) (x : AbelianPlane2) :
    (c • x).vec = c • x.vec := rfl
@[simp] private lemma AbelianPlane2.bracket_vec (x y : AbelianPlane2) :
    ⁅x, y⁆.vec = 0 := rfl

instance : Module ℝ AbelianPlane2 where
  one_smul a := by ext i; exact one_smul ℝ (a.vec i)
  mul_smul r s a := by ext i; exact mul_smul r s (a.vec i)
  smul_zero r := by ext i; exact smul_zero r
  smul_add r a b := by ext i; exact smul_add r (a.vec i) (b.vec i)
  add_smul r s a := by ext i; exact add_smul r s (a.vec i)
  zero_smul a := by ext i; exact zero_smul ℝ (a.vec i)

instance : LieRing AbelianPlane2 where
  add_lie _ _ _ := by ext i; exact (add_zero (0 : ℝ)).symm
  lie_add _ _ _ := by ext i; exact (add_zero (0 : ℝ)).symm
  lie_self _ := by ext i; rfl
  leibniz_lie _ _ _ := by ext i; simp

instance : LieAlgebra ℝ AbelianPlane2 where
  lie_smul _ _ _ := by ext i; simp

/-- Skew-symmetric generator of `so(2)`. -/
def so2Mat : LieAlgebra.Orthogonal.so (Fin 2) ℝ :=
  ⟨!![0, -1; 1, 0], by
    rw [LieAlgebra.Orthogonal.mem_so]
    ext i j
    fin_cases i <;> fin_cases j <;> simp⟩

/-- Derivation action of `so(2)` on `AbelianPlane2` by matrix-vector product. -/
def rotActionOnPlane :
    LieAlgebra.Orthogonal.so (Fin 2) ℝ →ₗ⁅ℝ⁆ LieDerivation ℝ AbelianPlane2 AbelianPlane2 where
  toFun A :=
    { toFun := fun u => ⟨A.1 *ᵥ u.vec⟩
      map_add' := fun u v => by
        ext i
        exact congrFun (Matrix.mulVec_add A.1 u.vec v.vec) i
      map_smul' := fun r u => by
        ext i
        exact congrFun (Matrix.mulVec_smul A.1 r u.vec) i
      leibniz' := fun u v => by
        ext i
        change (A.1 *ᵥ (0 : Fin 2 → ℝ)) i = (0 - 0 : Fin 2 → ℝ) i
        simp [Matrix.mulVec_zero] }
  map_add' A B := by
    ext u i
    exact congrFun (Matrix.add_mulVec A.1 B.1 u.vec) i
  map_smul' r A := by
    ext u i
    exact congrFun (Matrix.smul_mulVec r A.1 u.vec) i
  map_lie' {A B} := by
    ext u i
    change ((A.1 * B.1 - B.1 * A.1) *ᵥ u.vec) i =
      ((A.1 *ᵥ (B.1 *ᵥ u.vec)) - (B.1 *ᵥ (A.1 *ᵥ u.vec))) i
    simp [Matrix.sub_mulVec, Matrix.mulVec_mulVec]

/-- Explicit Lie algebra isomorphism `ParamBracketVec 0 ≃ₗ⁅ℝ⁆ AbelianPlane2 ⋊ so(2)`. -/
def contractionZeroEquivSemiDirect :
    ParamBracketVec 0 ≃ₗ⁅ℝ⁆
      AbelianPlane2 ⋊⁅rotActionOnPlane⁆ LieAlgebra.Orthogonal.so (Fin 2) ℝ where
  toFun x := ⟨⟨![x.val 0, x.val 1]⟩, x.val 2 • so2Mat⟩
  invFun p := ⟨![p.left.vec 0, p.left.vec 1, p.right.1 1 0]⟩
  left_inv x := by
    ext i
    fin_cases i <;> simp [so2Mat]
  right_inv p := by
    have hskew : p.right.1ᵀ = -p.right.1 :=
      (LieAlgebra.Orthogonal.mem_so (Fin 2) ℝ p.right.1).mp p.right.2
    have hentry : ∀ i j : Fin 2, p.right.1 j i = -p.right.1 i j := fun i j => by
      have h := congrFun (congrFun hskew i) j
      simpa [Matrix.transpose_apply] using h
    have h00 : p.right.1 0 0 = 0 := by linarith [hentry 0 0]
    have h11 : p.right.1 1 1 = 0 := by linarith [hentry 1 1]
    ext1
    · ext i
      fin_cases i <;> rfl
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [so2Mat, h00, h11, hentry 0 1]
  map_add' x y := by
    ext1
    · ext i
      fin_cases i <;> simp
    · ext i j
      (fin_cases i <;> fin_cases j <;> simp [so2Mat])
      ring
  map_smul' r x := by
    ext1
    · ext i
      fin_cases i <;> simp
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [so2Mat]
  map_lie' {x y} := by
    rw [LieAlgebra.SemiDirectSum.lie_eq_mk]
    ext1
    · ext i
      (fin_cases i <;> simp [rotActionOnPlane, so2Mat, contractionBracket])
      all_goals ring
    · ext i j
      change (contractionBracket 0 x.val y.val 2 • so2Mat).1 i j =
        (((x.val 2 • so2Mat).1 * (y.val 2 • so2Mat).1 -
          (y.val 2 • so2Mat).1 * (x.val 2 • so2Mat).1) i j)
      (fin_cases i <;> fin_cases j <;> simp [so2Mat, contractionBracket])
      all_goals ring

/-- Abelian ideal `I = {x | x₂ = 0}` inside `ParamBracketVec 0`. -/
def abelianPlaneIdeal : LieIdeal ℝ (ParamBracketVec 0) where
  carrier := {x : ParamBracketVec 0 | x.val 2 = 0}
  add_mem' {x y} hx hy := by
    change x.val 2 + y.val 2 = 0
    rw [hx, hy, add_zero]
  zero_mem' := rfl
  smul_mem' c {x} hx := by
    change c * x.val 2 = 0
    rw [hx, mul_zero]
  lie_mem {x y} _ := by
    change contractionBracket 0 x.val y.val 2 = 0
    simp [contractionBracket]

/-- The ideal `abelianPlaneIdeal` is strictly abelian (`[a, b] = 0` for all `a, b ∈ I`). -/
theorem abelian_plane_ideal_comm_zero (a b : ParamBracketVec 0)
    (ha : a ∈ abelianPlaneIdeal) (hb : b ∈ abelianPlaneIdeal) :
    ⁅a, b⁆ = 0 := by
  have ha2 : a.val 2 = 0 := ha
  have hb2 : b.val 2 = 0 := hb
  ext i
  fin_cases i <;> simp [contractionBracket, ha2, hb2]

/-- Analytic contraction limit `lim_{Δ → 0} [x, y]_Δ = [x, y]_0`. -/
theorem contraction_bracket_tendsto_zero (x y : Fin 3 → ℝ) :
    Filter.Tendsto (fun Δ : ℝ => contractionBracket Δ x y)
      (nhds 0) (nhds (contractionBracket 0 x y)) := by
  rw [tendsto_pi_nhds]
  intro i
  fin_cases i
  · exact tendsto_const_nhds
  · exact tendsto_const_nhds
  · have hcont : Continuous (fun Δ : ℝ => Δ ^ 2 * (x 0 * y 1 - x 1 * y 0)) :=
      (continuous_id.pow 2).mul continuous_const
    simpa [contractionBracket] using hcont.tendsto 0

end LieBracketContraction

/-! ## Section 3: 4D Antisymmetric Contraction Dual & Invariant Ratio -/

section AntisymmetricDualContraction

/-- Exact 4D Levi-Civita symbol `ε_{abcd} ∈ {-1, 0, 1}` with `ε_{0123} = 1`. -/
def leviCivita4Z (a b c d : Fin 4) : ℤ :=
  Int.sign (((b : ℤ) - a) * (c - a) * (d - a) * (c - b) * (d - b) * (d - c))

lemma leviCivita4Z_swap_01 (a b c d : Fin 4) :
    leviCivita4Z a b c d = -leviCivita4Z b a c d := by
  unfold leviCivita4Z
  have hneg : (((b : ℤ) - a) * (c - a) * (d - a) * (c - b) * (d - b) * (d - c)) =
      -(((a : ℤ) - b) * (c - b) * (d - b) * (c - a) * (d - a) * (d - c)) := by ring
  rw [hneg, Int.sign_neg]

/-- Covariant 4D dual contraction `W_μ = (1 / 2) ∑_{ν,ρ,σ} ε_{μνρσ} p^ν m^{ρσ}`. -/
def dualContractionCov (p : Fin 4 → ℝ) (m : Matrix (Fin 4) (Fin 4) ℝ) (μ : Fin 4) : ℝ :=
  (1 / 2 : ℝ) * ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
    (leviCivita4Z μ ν ρ σ : ℝ) * p ν * m ρ σ

/-- Diagonal signature-`(1,3)` metric `diag(1, -1, -1, -1)`. -/
def sig13Metric : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![1, -1, -1, -1]

/-- Indefinite signature-`(1,3)` bilinear pairing `u₀ v₀ - u₁ v₁ - u₂ v₂ - u₃ v₃`. -/
def sig13Inner (u v : Fin 4 → ℝ) : ℝ :=
  u 0 * v 0 - u 1 * v 1 - u 2 * v 2 - u 3 * v 3

/-- Contravariant raised-index dual `W^μ = η^{μν} W_ν`. -/
def dualContractionContra (p : Fin 4 → ℝ) (m : Matrix (Fin 4) (Fin 4) ℝ) (μ : Fin 4) : ℝ :=
  (if μ = 0 then 1 else -1) * dualContractionCov p m μ

/-- Exact all-frame orthogonality `p · W_cov = 0` for arbitrary `p` and `m`. -/
theorem dual_contraction_cov_orthogonal (p : Fin 4 → ℝ) (m : Matrix (Fin 4) (Fin 4) ℝ) :
    dotProduct p (dualContractionCov p m) = 0 := by
  unfold dotProduct dualContractionCov
  let S : ℝ := ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
    (leviCivita4Z μ ν ρ σ : ℝ) * p μ * p ν * m ρ σ
  have hS_eq :
      (∑ μ : Fin 4, p μ * ((1 / 2 : ℝ) * ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        (leviCivita4Z μ ν ρ σ : ℝ) * p ν * m ρ σ)) = (1 / 2 : ℝ) * S := by
    dsimp only [S]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
      Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ => by ring
  have hS_neg : S = -S := by
    calc
      S = ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
            -((leviCivita4Z ν μ ρ σ : ℝ) * p ν * p μ * m ρ σ) := by
          refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
            Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ => ?_
          rw [leviCivita4Z_swap_01 μ ν ρ σ]
          push_cast
          ring
      _ = -(∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
            (leviCivita4Z ν μ ρ σ : ℝ) * p ν * p μ * m ρ σ) := by
          simp only [Finset.sum_neg_distrib]
      _ = -(∑ ν : Fin 4, ∑ μ : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
            (leviCivita4Z ν μ ρ σ : ℝ) * p ν * p μ * m ρ σ) := by
          rw [Finset.sum_comm]
      _ = -S := rfl
  have hS0 : S = 0 := by linarith
  rw [hS_eq, hS0, mul_zero]

/-- Equivalent signature-`(1,3)` orthogonality `sig13Inner p (W^contra) = 0`. -/
theorem dual_contraction_sig13_orthogonal (p : Fin 4 → ℝ) (m : Matrix (Fin 4) (Fin 4) ℝ) :
    sig13Inner p (dualContractionContra p m) = 0 := by
  have hdot := dual_contraction_cov_orthogonal p m
  unfold dotProduct at hdot
  unfold sig13Inner dualContractionContra
  rw [Fin.sum_univ_four] at hdot
  simp only [Fin.isValue, ↓reduceIte, one_mul, Fin.reduceEq, neg_mul, mul_neg,
    sub_neg_eq_add]
  exact hdot

/-- Equivariant frame-transformed orthogonality for any linear transformation `Λ`. -/
theorem dual_contraction_equivariant_orthogonal (Λ : Matrix (Fin 4) (Fin 4) ℝ)
    (p : Fin 4 → ℝ) (m : Matrix (Fin 4) (Fin 4) ℝ) :
    dotProduct (Λ *ᵥ p) (dualContractionCov (Λ *ᵥ p) (Λ * m * Λᵀ)) = 0 :=
  dual_contraction_cov_orthogonal (Λ *ᵥ p) (Λ * m * Λᵀ)

/-- Signature-`(1,3)` isometries `Λᵀ η Λ = η` preserve `sig13Inner`. -/
theorem sig13_isometry_preserves_inner (Λ : Matrix (Fin 4) (Fin 4) ℝ)
    (hΛ : Λᵀ * sig13Metric * Λ = sig13Metric) (u v : Fin 4 → ℝ) :
    sig13Inner (Λ *ᵥ u) (Λ *ᵥ v) = sig13Inner u v := by
  have hinner_eq : ∀ a b : Fin 4 → ℝ, sig13Inner a b = dotProduct a (sig13Metric *ᵥ b) := by
    intro a b
    unfold sig13Inner sig13Metric dotProduct
    simp only [Matrix.mulVec_diagonal, Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    dsimp
    ring
  have h_adj : ∀ M : Matrix (Fin 4) (Fin 4) ℝ, ∀ a b : Fin 4 → ℝ,
      dotProduct (M *ᵥ a) b = dotProduct a (Mᵀ *ᵥ b) := by
    intro M a b
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ac_rfl
  rw [hinner_eq, hinner_eq]
  calc
    dotProduct (Λ *ᵥ u) (sig13Metric *ᵥ (Λ *ᵥ v))
        = dotProduct u (Λᵀ *ᵥ (sig13Metric *ᵥ (Λ *ᵥ v))) := h_adj Λ u _
    _ = dotProduct u ((Λᵀ * sig13Metric * Λ) *ᵥ v) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = dotProduct u (sig13Metric *ᵥ v) := by rw [hΛ]

/-- Explicit expansion of `dualContractionContra p m` for antisymmetric `m` (`mᵀ = -m`). -/
theorem dual_contraction_contra_components (p : Fin 4 → ℝ)
    (m : Matrix (Fin 4) (Fin 4) ℝ) (hm : mᵀ = -m) :
    dualContractionContra p m =
      ![p 1 * m 2 3 + p 2 * m 3 1 + p 3 * m 1 2,
        p 0 * m 2 3 - p 2 * m 0 3 + p 3 * m 0 2,
        p 0 * m 3 1 + p 1 * m 0 3 - p 3 * m 0 1,
        p 0 * m 1 2 - p 1 * m 0 2 + p 2 * m 0 1] := by
  have hentry : ∀ i j : Fin 4, m j i = -m i j := fun i j => by
    have h := congrFun (congrFun hm i) j
    simpa [Matrix.transpose_apply] using h
  have h10 : m 1 0 = -m 0 1 := hentry 0 1
  have h20 : m 2 0 = -m 0 2 := hentry 0 2
  have h30 : m 3 0 = -m 0 3 := hentry 0 3
  have h32 : m 3 2 = -m 2 3 := hentry 2 3
  have h13 : m 1 3 = -m 3 1 := hentry 3 1
  have h21 : m 2 1 = -m 1 2 := hentry 1 2
  have hs_pos12 : Int.sign 12 = 1 := rfl
  ext μ
  fin_cases μ
  · unfold dualContractionContra dualContractionCov
    simp_rw [Fin.sum_univ_four]
    dsimp only [leviCivita4Z]
    norm_num
    rw [h32, h13, h21]
    simp only [hs_pos12, Int.cast_one, one_mul]
    ring
  · unfold dualContractionContra dualContractionCov
    simp_rw [Fin.sum_univ_four]
    dsimp only [leviCivita4Z]
    norm_num
    rw [h32, h30, h20]
    simp only [hs_pos12, Int.cast_one, one_mul]
    ring
  · unfold dualContractionContra dualContractionCov
    simp_rw [Fin.sum_univ_four]
    dsimp only [leviCivita4Z]
    norm_num
    rw [h13, h30, h10]
    simp only [hs_pos12, Int.cast_one, one_mul]
    ring
  · unfold dualContractionContra dualContractionCov
    simp_rw [Fin.sum_univ_four]
    dsimp only [leviCivita4Z]
    norm_num
    rw [h21, h20, h10]
    simp only [hs_pos12, Int.cast_one, one_mul]
    ring

/-- Canonical-fiber reduction at `p = ![a * b, 0, 0, 0]`. -/
theorem dual_contraction_canonical_fiber (a b : ℝ) (m : Matrix (Fin 4) (Fin 4) ℝ)
    (hm : mᵀ = -m) :
    dualContractionContra ![a * b, 0, 0, 0] m =
      ![0, a * b * m 2 3, a * b * m 3 1, a * b * m 1 2] := by
  rw [dual_contraction_contra_components ![a * b, 0, 0, 0] m hm]
  ext μ
  fin_cases μ <;> simp

/-- First quadratic invariant `C₁ = sig13Inner p p`. -/
def quadInvariantOne (p : Fin 4 → ℝ) : ℝ :=
  sig13Inner p p

/-- Second quadratic invariant `C₂ = -sig13Inner W^contra W^contra`. -/
def quadInvariantTwo (p : Fin 4 → ℝ) (m : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  -sig13Inner (dualContractionContra p m) (dualContractionContra p m)

/-- Exact quadratic invariant ratio `C₂ / C₁ = m₂₃² + m₃₁² + m₁₂²` on the canonical fiber. -/
theorem quad_invariant_ratio_canonical_fiber (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
    (m : Matrix (Fin 4) (Fin 4) ℝ) (hm : mᵀ = -m) :
    quadInvariantTwo ![a * b, 0, 0, 0] m / quadInvariantOne ![a * b, 0, 0, 0] =
      m 2 3 ^ 2 + m 3 1 ^ 2 + m 1 2 ^ 2 := by
  unfold quadInvariantTwo quadInvariantOne
  rw [dual_contraction_canonical_fiber a b m hm]
  unfold sig13Inner
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, mul_zero, sub_zero, zero_sub]
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  field_simp [hab]
  ring

end AntisymmetricDualContraction

/-! ## Section 4: Explicit Non-Commutativity Witnesses (T16) -/

section NonCommutativityWitnesses

/-- Non-commutativity witness on `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem mat2_complex_noncomm :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A := by
  refine ⟨Matrix.of fun i j => if i = 0 ∧ j = 0 then 1 else 0,
          Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0, ?_⟩
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
  simp [Matrix.mul_apply] at h01

/-- Non-commutativity witness on `Matrix (Fin 3) (Fin 3) ℂ`. -/
theorem mat3_complex_noncomm :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℂ, A * B ≠ B * A := by
  refine ⟨Matrix.of fun i j => if i = 0 ∧ j = 0 then 1 else 0,
          Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0, ?_⟩
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M 0 1) h
  simp [Matrix.mul_apply] at h01

/-- Non-commutativity witness on `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem mat2_real_noncomm :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A := by
  refine ⟨Matrix.of fun i j => if i = 0 ∧ j = 0 then 1 else 0,
          Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0, ?_⟩
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h
  simp [Matrix.mul_apply] at h01

/-- Non-commutativity witness on `Matrix (Fin 3) (Fin 3) ℝ`. -/
theorem mat3_real_noncomm :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℝ, A * B ≠ B * A := by
  refine ⟨Matrix.of fun i j => if i = 0 ∧ j = 0 then 1 else 0,
          Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0, ?_⟩
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 1) h
  simp [Matrix.mul_apply] at h01

/-- Non-commutativity witness on `Matrix (Fin 4) (Fin 4) ℝ`. -/
theorem mat4_real_noncomm :
    ∃ A B : Matrix (Fin 4) (Fin 4) ℝ, A * B ≠ B * A := by
  refine ⟨Matrix.of fun i j => if i = 0 ∧ j = 0 then 1 else 0,
          Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0, ?_⟩
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 0 1) h
  simp [Matrix.mul_apply] at h01

end NonCommutativityWitnesses

/-! ## Section 5: Axiom Audit -/

#print axioms complex_weyl_character_int_eq
#print axioms complex_weyl_character_zero
#print axioms complex_weyl_character_int_zero
#print axioms complex_weyl_character_eq_real_at_zero
#print axioms complex_weyl_character_mul_denom
#print axioms complex_weyl_character_int_mul_denom
#print axioms complex_weyl_character_im_zero
#print axioms wigner_d0_unitary
#print axioms wigner_d1_half_unitary
#print axioms wigner_d1_unitary
#print axioms wigner_d1_half_trace_eq_character
#print axioms wigner_d1_trace_eq_character
#print axioms wigner_d1_half_add
#print axioms wigner_d1_add
#print axioms azimuthal_phase_integral_orthog
#print axioms azimuthal_double_cover_integral_orthog
#print axioms euler_haar_integral_one
#print axioms peter_weyl_haar_orthogonality
#print axioms project_onto_block_add
#print axioms project_onto_block_smul
#print axioms project_onto_block_idempotent
#print axioms project_onto_block_self_adjoint
#print axioms project_onto_block_basis_fixed
#print axioms project_onto_block_orthogonal_blocks
#print axioms gauss_euler_j0_j1_orthogonal
#print axioms gauss_euler_projectors_orthogonal
#print axioms crt_complex_matrix_entry_mod_eq
#print axioms crt_complex_matrix_exact_smod
#print axioms scaled_integer_projector_crt_idempotent
#print axioms contraction_bracket_e1_e2
#print axioms contraction_bracket_e3_e1
#print axioms contraction_bracket_e3_e2
#print axioms contraction_bracket_skew
#print axioms contraction_bracket_jacobi
#print axioms abelian_plane_ideal_comm_zero
#print axioms contraction_bracket_tendsto_zero
#print axioms dual_contraction_cov_orthogonal
#print axioms dual_contraction_sig13_orthogonal
#print axioms dual_contraction_equivariant_orthogonal
#print axioms sig13_isometry_preserves_inner
#print axioms dual_contraction_contra_components
#print axioms dual_contraction_canonical_fiber
#print axioms quad_invariant_ratio_canonical_fiber
#print axioms mat2_complex_noncomm
#print axioms mat3_complex_noncomm
#print axioms mat2_real_noncomm
#print axioms mat3_real_noncomm
#print axioms mat4_real_noncomm

end InfoGeometry.PureMath.WignerLittleGroupProjection
