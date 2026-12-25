/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weyl Character, Kirillov Orbit Integral, Chern–Todd Pairing, and Log-Partition Convexity

Pure-mathematics formalization of:
1. **Weyl Character & Kirillov Orbit Integral (`su2WeightCharacter`):**
   - Exact finite weight sum `χ_n(β) = ∑_{k=0}^n exp((k - n/2) β)` with `χ_n(0) = n + 1`,
     strict positivity, and evenness `χ_n(-β) = χ_n(β)`.
   - Exact telescoping identity `χ_n(β) * (2 sinh(β/2)) = 2 sinh(((n + 1)/2) β)`.
   - Exact interval integral `∫_{-r}^r exp(z β) dz = 2 sinh(r β) / β` via FTC.
   - Exact `ρ`-shifted Kirillov formula:
     `(sinh(β/2) / (β/2)) * χ_n(β) = ∫_{-((n+1)/2)}^{(n+1)/2} exp(z β) dz`.
   - Sharp separation showing the unshifted `n = 0` orbit integral (`r = 0`) fails to match.
2. **Truncated Cohomology Ring `ℝ[h]/(h²)` & Chern–Todd Dimension Pairing:**
   - Multiplicativity `ch(n₁) * ch(n₂) = ch(n₁ + n₂)`.
   - Dimension formula `eval(ch(n) * Td) = n + 1 = χ_n(0)`.
3. **Weighted Character Sums, Log-Partition Function, and Cauchy–Schwarz Variance Bound:**
   - Positivity, evenness, and `β = 0` evaluation matching the weighted Chern–Todd sum.
   - Nonnegativity of the exponential-family variance (Cauchy–Schwarz inequality).
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.PureMath.KirillovSouriauChernCharacter

open scoped BigOperators

section WeylCharacterAndKirillovFormula

/-- Weight-space character `χ_n(β) = ∑_{k=0}^n exp((k - n/2) * β)` for highest weight `n`. -/
def su2WeightCharacter (n : ℕ) (β : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), Real.exp (((k : ℝ) - (n : ℝ) / 2) * β)

/-- Dimension evaluation at `β = 0`: `χ_n(0) = n + 1`. -/
theorem su2_character_zero (n : ℕ) : su2WeightCharacter n 0 = (n : ℝ) + 1 := by
  unfold su2WeightCharacter
  simp

/-- Strict positivity of `χ_n(β)` for every real `β`. -/
theorem su2_character_pos (n : ℕ) (β : ℝ) : 0 < su2WeightCharacter n β := by
  unfold su2WeightCharacter
  refine Finset.sum_pos (fun k _ => Real.exp_pos _) ?_
  exact ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩

/-- Evenness `χ_n(-β) = χ_n(β)` by reflecting the weight index `k ↦ n - k`. -/
theorem su2_character_even (n : ℕ) (β : ℝ) :
    su2WeightCharacter n (-β) = su2WeightCharacter n β := by
  unfold su2WeightCharacter
  rw [← Finset.sum_range_reflect (fun k => Real.exp (((k : ℝ) - (n : ℝ) / 2) * β)) (n + 1)]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hcast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hle
  congr 1
  rw [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, hcast]
  ring

/-- Exact telescoping Weyl character identity:
`χ_n(β) * (2 sinh(β / 2)) = 2 sinh(((n + 1) / 2) * β)`. -/
theorem su2_weyl_character_mul_denom (n : ℕ) (β : ℝ) :
    su2WeightCharacter n β * (2 * Real.sinh (β / 2)) =
      2 * Real.sinh (((n : ℝ) + 1) / 2 * β) := by
  have hsinh_two : ∀ x : ℝ, 2 * Real.sinh x = Real.exp x - Real.exp (-x) := fun x => by
    rw [Real.sinh_eq]
    ring
  rw [hsinh_two (β / 2), hsinh_two (((n : ℝ) + 1) / 2 * β)]
  unfold su2WeightCharacter
  rw [Finset.sum_mul]
  let f : ℕ → ℝ := fun k => Real.exp (((k : ℝ) - ((n : ℝ) + 1) / 2) * β)
  have hterm : ∀ k ∈ Finset.range (n + 1),
      Real.exp (((k : ℝ) - (n : ℝ) / 2) * β) * (Real.exp (β / 2) - Real.exp (-(β / 2))) =
        f (k + 1) - f k := by
    intro k _
    rw [mul_sub, ← Real.exp_add, ← Real.exp_add]
    dsimp only [f]
    congr 2 <;> push_cast <;> ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub f (n + 1)]
  dsimp only [f]
  congr 2 <;> push_cast <;> ring

/-- Square root of the radial Jacobian factor `sinh(β / 2) / (β / 2)`. -/
def weylJacobianSqrt (β : ℝ) : ℝ :=
  Real.sinh (β / 2) / (β / 2)

/-- Exact evaluation of the symmetric exponential integral `∫_{-r}^r exp(z * β) dz`. -/
theorem kirillov_orbit_integral_eq (r β : ℝ) (hβ : β ≠ 0) :
    ∫ z in (-r)..r, Real.exp (z * β) = 2 * Real.sinh (r * β) / β := by
  let F : ℝ → ℝ := fun z => Real.exp (z * β) / β
  have hderiv : ∀ z ∈ Set.uIcc (-r) r, HasDerivAt F (Real.exp (z * β)) z := by
    intro z _
    have h1 : HasDerivAt (fun t : ℝ => t * β) β z := by
      simpa using (hasDerivAt_id z).mul_const β
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (t * β)) (Real.exp (z * β) * β) z :=
      h1.exp
    have h3 : HasDerivAt F (Real.exp (z * β) * β / β) z := h2.div_const β
    simpa [mul_div_cancel_right₀ _ hβ] using h3
  have hint : IntervalIntegrable (fun z : ℝ => Real.exp (z * β)) MeasureTheory.volume (-r) r :=
    (Real.continuous_exp.comp (continuous_id.mul continuous_const)).intervalIntegrable (-r) r
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  rw [← sub_div, Real.sinh_eq]
  have hneg : (-r) * β = -(r * β) := by ring
  rw [hneg]
  ring

/-- **Exact `ρ`-shifted Kirillov Character Formula:**
`(sinh(β / 2) / (β / 2)) * χ_n(β) = ∫_{-((n+1)/2)}^{(n+1)/2} exp(z * β) dz` for `β ≠ 0`. -/
theorem kirillov_character_formula_su2 (n : ℕ) (β : ℝ) (hβ : β ≠ 0) :
    weylJacobianSqrt β * su2WeightCharacter n β =
      ∫ z in (-(((n : ℝ) + 1) / 2))..(((n : ℝ) + 1) / 2), Real.exp (z * β) := by
  rw [kirillov_orbit_integral_eq (((n : ℝ) + 1) / 2) β hβ]
  unfold weylJacobianSqrt
  have hw := su2_weyl_character_mul_denom n β
  field_simp [hβ]
  have harg : β * ((n : ℝ) + 1) / 2 = ((n : ℝ) + 1) / 2 * β := by ring
  rw [harg]
  linarith [hw]

/-- Sharp separation: without the `ρ = 1/2` shift, the `n = 0` integral (`r = 0`) fails to match. -/
theorem kirillov_unshifted_zero_mismatch (β : ℝ) (hβ : β ≠ 0) :
    weylJacobianSqrt β * su2WeightCharacter 0 β ≠
      ∫ z in (-(0 : ℝ))..(0 : ℝ), Real.exp (z * β) := by
  have hrhs : ∫ z in (-(0 : ℝ))..(0 : ℝ), Real.exp (z * β) = 0 := by simp
  have h0 : su2WeightCharacter 0 β = 1 := by simp [su2WeightCharacter]
  rw [hrhs, h0]
  unfold weylJacobianSqrt
  have hsinh_ne : Real.sinh (β / 2) ≠ 0 := by
    intro hs
    rw [Real.sinh_eq] at hs
    have hexp : Real.exp (β / 2) = Real.exp (-(β / 2)) := by linarith
    have hzero : β / 2 = -(β / 2) := Real.exp_injective hexp
    exact hβ (by linarith)
  norm_num
  exact ⟨hsinh_ne, hβ⟩

end WeylCharacterAndKirillovFormula

section HirzebruchRiemannRochChernTodd

/-- Truncated cohomology ring `ℝ[h]/(h²)` represented as pairs `(c₀, c₁)`. -/
abbrev CohomCP1 : Type := ℝ × ℝ

/-- Multiplication in `ℝ[h]/(h²)`: `(a₀ + a₁ h)(b₀ + b₁ h) = a₀ b₀ + (a₀ b₁ + a₁ b₀) h`. -/
def cohomMul (x y : CohomCP1) : CohomCP1 :=
  (x.1 * y.1, x.1 * y.2 + x.2 * y.1)

/-- Fundamental-class evaluation extracting the `h`-coefficient. -/
def evalCP1 (x : CohomCP1) : ℝ := x.2

/-- Chern character `ch(L_n) = 1 + n h` in `ℝ[h]/(h²)`. -/
def chernCharacterLine (n : ℕ) : CohomCP1 := (1, (n : ℝ))

/-- Todd class `Td = 1 + h` in `ℝ[h]/(h²)`. -/
def toddClassCP1 : CohomCP1 := (1, 1)

/-- Multiplicativity of the Chern character: `ch(L_{n₁}) * ch(L_{n₂}) = ch(L_{n₁ + n₂})`. -/
theorem chern_character_multiplicative (n₁ n₂ : ℕ) :
    cohomMul (chernCharacterLine n₁) (chernCharacterLine n₂) =
      chernCharacterLine (n₁ + n₂) := by
  unfold cohomMul chernCharacterLine
  ext <;> push_cast <;> ring

/-- **Chern–Todd Dimension Pairing:** `eval(ch(L_n) * Td) = n + 1 = χ_n(0)`. -/
theorem hrr_chern_todd_eq_dim (n : ℕ) :
    evalCP1 (cohomMul (chernCharacterLine n) toddClassCP1) = su2WeightCharacter n 0 := by
  rw [su2_character_zero]
  unfold evalCP1 cohomMul chernCharacterLine toddClassCP1
  ring

end HirzebruchRiemannRochChernTodd

section SouriauPartitionAndFisherVariance

/-- Weighted character sum `Z(β) = ∑_i m_i χ_{n_i}(β)`. -/
def souriauPartitionZ {s : ℕ} (m : Fin s → ℝ) (n : Fin s → ℕ) (β : ℝ) : ℝ :=
  ∑ i : Fin s, m i * su2WeightCharacter (n i) β

/-- Log-partition potential `Φ(β) = log Z(β)`. -/
def massieuPotential {s : ℕ} (m : Fin s → ℝ) (n : Fin s → ℕ) (β : ℝ) : ℝ :=
  Real.log (souriauPartitionZ m n β)

/-- Strict positivity of `Z(β)` when multiplicities are nonnegative with at least one positive. -/
theorem souriau_partition_pos {s : ℕ} (m : Fin s → ℝ) (n : Fin s → ℕ) (β : ℝ)
    (hm : ∀ i : Fin s, 0 ≤ m i) (hpos : ∃ i₀ : Fin s, 0 < m i₀) :
    0 < souriauPartitionZ m n β := by
  unfold souriauPartitionZ
  rcases hpos with ⟨i₀, hi₀⟩
  refine Finset.sum_pos' (fun i _ => mul_nonneg (hm i) (su2_character_pos (n i) β).le) ?_
  exact ⟨i₀, Finset.mem_univ i₀, mul_pos hi₀ (su2_character_pos (n i₀) β)⟩

/-- Evenness `Z(-β) = Z(β)` of any weighted character sum. -/
theorem souriau_partition_even {s : ℕ} (m : Fin s → ℝ) (n : Fin s → ℕ) (β : ℝ) :
    souriauPartitionZ m n (-β) = souriauPartitionZ m n β := by
  unfold souriauPartitionZ
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [su2_character_even]

/-- Evaluation of `Z(0)` as the multiplicity-weighted sum of Chern–Todd pairings. -/
theorem souriau_partition_zero_eq_hrr_sum {s : ℕ} (m : Fin s → ℝ) (n : Fin s → ℕ) :
    souriauPartitionZ m n 0 =
      ∑ i : Fin s, m i * evalCP1 (cohomMul (chernCharacterLine (n i)) toddClassCP1) := by
  unfold souriauPartitionZ
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hrr_chern_todd_eq_dim]

/-- Exact Cauchy–Schwarz variance nonnegativity (positivity of `Φ''(β)`) for `χ_n(β)`. -/
theorem su2_fisher_variance_nonneg (n : ℕ) (β : ℝ) :
    (∑ k ∈ Finset.range (n + 1),
        Real.exp (((k : ℝ) - (n : ℝ) / 2) * β) * ((k : ℝ) - (n : ℝ) / 2)) ^ 2 ≤
      su2WeightCharacter n β *
        (∑ k ∈ Finset.range (n + 1),
          Real.exp (((k : ℝ) - (n : ℝ) / 2) * β) * (((k : ℝ) - (n : ℝ) / 2) ^ 2)) := by
  let w : ℕ → ℝ := fun k => Real.exp (((k : ℝ) - (n : ℝ) / 2) * β)
  let e : ℕ → ℝ := fun k => (k : ℝ) - (n : ℝ) / 2
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (n + 1))
    (fun k => Real.sqrt (w k))
    (fun k => Real.sqrt (w k) * e k)
  have hlhs :
      (∑ k ∈ Finset.range (n + 1), Real.sqrt (w k) * (Real.sqrt (w k) * e k)) =
        ∑ k ∈ Finset.range (n + 1), w k * e k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    have hsq : Real.sqrt (w k) * Real.sqrt (w k) = w k :=
      Real.mul_self_sqrt (Real.exp_pos _).le
    rw [← mul_assoc, hsq]
  have hrhs1 :
      (∑ k ∈ Finset.range (n + 1), Real.sqrt (w k) ^ 2) = su2WeightCharacter n β := by
    unfold su2WeightCharacter
    refine Finset.sum_congr rfl fun k _ => ?_
    exact Real.sq_sqrt (Real.exp_pos _).le
  have hrhs2 :
      (∑ k ∈ Finset.range (n + 1), (Real.sqrt (w k) * e k) ^ 2) =
        ∑ k ∈ Finset.range (n + 1), w k * (e k ^ 2) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_pow, Real.sq_sqrt (Real.exp_pos _).le]
  rw [hlhs, hrhs1, hrhs2] at hcs
  exact hcs

end SouriauPartitionAndFisherVariance

#print axioms su2_character_zero
#print axioms su2_character_pos
#print axioms su2_character_even
#print axioms su2_weyl_character_mul_denom
#print axioms kirillov_orbit_integral_eq
#print axioms kirillov_character_formula_su2
#print axioms kirillov_unshifted_zero_mismatch
#print axioms chern_character_multiplicative
#print axioms hrr_chern_todd_eq_dim
#print axioms souriau_partition_pos
#print axioms souriau_partition_even
#print axioms souriau_partition_zero_eq_hrr_sum
#print axioms su2_fisher_variance_nonneg

end InfoGeometry.PureMath.KirillovSouriauChernCharacter
