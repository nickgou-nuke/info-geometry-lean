/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Modular.ColimitFlowDerivation
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Tactic

/-!
# Noncommutative Exponential, Fractional-Root Generator, and Lie-Trotter Colimits over `(ℕ+, ∣)`

Lifts Euler's `(1 + X / n)^n` approximation, the fractional-root difference generator
`n • (R - 1)`, and the Lie-Trotter product formula from scalars to any noncommutative unital
Banach algebra `A` over `ℝ`, indexed by the filtered divisibility category `(ℕ+, ∣)`:

1. **Filtered divisibility category `PNatDiv := (ℕ+, ∣)` & factorial cofinality**:
   - `PartialOrder PNatDiv` (`a ≤ b ↔ (a.val : ℕ) ∣ (b.val : ℕ)`), `IsDirectedOrder PNatDiv`,
     and `CategoryTheory.IsFiltered PNatDiv`.
   - `factorialChain (k : ℕ)` is monotone and cofinal in `(PNatDiv, ∣)`, and coercion
     `PNatDiv → ℕ` tends to `Filter.atTop`.
2. **Noncommutative finite-stage operator algebra**:
   - On any unital ring and `ℝ`-algebra `A`, `opEuler n X := (1 + n⁻¹ • X) ^ n` and
     `opRootDiff n R := n • (R - 1)` satisfy the exact noncommutative inverse law
     `opEuler n (opRootDiff n R) = R ^ n`, the telescoping subdivision
     `opRootDiff n (S ^ k) = n • ((S - 1) * ∑ j < k, S ^ j)`, and the noncommutative
     multiplicative defect `opRootDiff n (R * S) = opRootDiff n R + opRootDiff n S + n⁻¹ • (opRootDiff n R * opRootDiff n S)`.
3. **Noncommutative Banach-algebra telescoping & remainder bounds**:
   - `norm_pow_sub_pow_le`: `‖a ^ n - b ^ n‖ ≤ n * M ^ (n - 1) * ‖a - b‖` without commutativity.
   - `norm_exp_le_real_exp_norm` and `norm_exp_sub_one_sub_le`: `‖exp x - (1 + x)‖ ≤ ‖x‖² * Real.exp ‖x‖`.
4. **Directed convergence along `(PNatDiv, ∣)`**:
   - `tendsto_opEuler_exp_divisibility`: `(1 + n⁻¹ • X) ^ n → NormedSpace.exp X`.
   - `tendsto_opRootDiff_exp_divisibility`: `n • (exp (n⁻¹ • X) - 1) → X`.
   - `tendsto_lie_trotter_divisibility`: `(exp (n⁻¹ • X) * exp (n⁻¹ • Y)) ^ n → NormedSpace.exp (X + Y)`.
   - `tendsto_opRootDiff_prod_noncomm`: `n • (exp (n⁻¹ • X) * exp (n⁻¹ • Y) - 1) → X + Y`.
5. **Inductive Colimit Tower Compatibility (`InfoGeometry.Modular.ColimitFlowDerivation`) & `[bucket_3_open_debt]`**:
   - `starAlgHom_opEuler`, `starAlgHom_opRootDiff`: functorial intertwining of finite-stage Euler and
     fractional-root operators under unital `⋆`-algebra homomorphisms.
   - `colimit_tower_opEuler_compat`, `colimit_tower_opRootDiff_compat`: exact transport of `opEuler`
     and `opRootDiff` along `iota_seq` and `psi` on the inductive colimit tower `A n →⋆ₐ[ℂ] A_inf`.
   - `[bucket_3_open_debt]`: unbounded Hilbert-space modular operators `Δ^{1/n}` and unbounded
     KMS spectral functional calculus lie outside bounded Banach algebras `[NormedRing A]`.
-/

noncomputable section

namespace InfoGeometry.Analysis.NoncommutativeDivisibilityExpLogColimit

open scoped BigOperators Topology

/-! ## Section 1: Filtered Divisibility Category `(ℕ+, ∣)` and Factorial Cofinality -/

/-- Positive natural numbers ordered by divisibility `(ℕ+, ∣)`. -/
@[ext]
structure PNatDiv where
  val : ℕ+

instance : Nonempty PNatDiv := ⟨⟨1⟩⟩

instance : PartialOrder PNatDiv where
  le a b := (a.val : ℕ) ∣ (b.val : ℕ)
  le_refl a := dvd_refl _
  le_trans _ _ _ := dvd_trans
  le_antisymm a b hab hba := PNatDiv.ext (PNat.coe_injective (Nat.dvd_antisymm hab hba))

theorem pnatDiv_le_iff {a b : PNatDiv} : a ≤ b ↔ (a.val : ℕ) ∣ (b.val : ℕ) := Iff.rfl

instance : IsDirectedOrder PNatDiv where
  directed a b := by
    refine ⟨⟨a.val * b.val⟩, ?_, ?_⟩
    · exact dvd_mul_right (a.val : ℕ) (b.val : ℕ)
    · exact dvd_mul_left (b.val : ℕ) (a.val : ℕ)

/-- `(ℕ+, ∣)` is a filtered category (`CategoryTheory.IsFiltered PNatDiv`). -/
instance : CategoryTheory.IsFiltered PNatDiv :=
  inferInstance

/-- Factorial chain `k ↦ (k + 1)!` in `(ℕ+, ∣)`. -/
def factorialChain (k : ℕ) : PNatDiv :=
  ⟨⟨(k + 1).factorial, Nat.factorial_pos (k + 1)⟩⟩

/-- The factorial chain is monotone in `(ℕ+, ∣)`. -/
theorem factorialChain_mono : Monotone factorialChain := by
  intro a b hab
  exact Nat.factorial_dvd_factorial (Nat.add_le_add_right hab 1)

/-- The factorial chain is cofinal in `(ℕ+, ∣)`. -/
theorem factorialChain_cofinal (n : PNatDiv) : ∃ k : ℕ, n ≤ factorialChain k := by
  refine ⟨(n.val : ℕ) - 1, ?_⟩
  rw [pnatDiv_le_iff, factorialChain]
  have hn_pos : 0 < (n.val : ℕ) := n.val.pos
  have hle : (n.val : ℕ) ≤ ((n.val : ℕ) - 1) + 1 := by omega
  exact Nat.dvd_factorial hn_pos hle

/-- Divisibility order implies standard order on `ℕ`, so `PNatDiv → ℕ` tends to `atTop`. -/
theorem pnatDivToNat_tendsto :
    Filter.Tendsto (fun n : PNatDiv => (n.val : ℕ)) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro N
  refine ⟨⟨⟨max N 1, by omega⟩⟩, ?_⟩
  intro n hn
  have hdvd : max N 1 ∣ (n.val : ℕ) := hn
  have hle : max N 1 ≤ (n.val : ℕ) := Nat.le_of_dvd n.val.pos hdvd
  exact le_trans (le_max_left N 1) hle

/-- Real reciprocal `(n.val : ℝ)⁻¹` tends to `0` along `(ℕ+, ∣)`. -/
theorem pnatDiv_inv_tendsto :
    Filter.Tendsto (fun n : PNatDiv => ((n.val : ℝ)⁻¹)) Filter.atTop (nhds 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp pnatDivToNat_tendsto)

/-! ## Section 2: Noncommutative Finite-Stage Algebra on Unital Rings -/

/-- Noncommutative Euler approximation `E_n(X) = (1 + n⁻¹ • X)^n`. -/
def opEuler {A : Type*} [Ring A] [Algebra ℝ A] (n : PNatDiv) (X : A) : A :=
  (1 + ((n.val : ℝ)⁻¹) • X) ^ (n.val : ℕ)

/-- Noncommutative fractional-root finite difference `F_n(R) = n • (R - 1)`. -/
def opRootDiff {A : Type*} [Ring A] [Algebra ℝ A] (n : PNatDiv) (R : A) : A :=
  (n.val : ℝ) • (R - 1)

private lemma pnat_coe_real_ne_zero (n : PNatDiv) : (n.val : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.mpr n.val.ne_zero

/-- Exact finite-stage noncommutative inverse identity: `E_n (F_n R) = R ^ n`. -/
theorem opEuler_opRootDiff {A : Type*} [Ring A] [Algebra ℝ A] (n : PNatDiv) (R : A) :
    opEuler n (opRootDiff n R) = R ^ (n.val : ℕ) := by
  rw [opEuler, opRootDiff, smul_smul, inv_mul_cancel₀ (pnat_coe_real_ne_zero n), one_smul,
    add_sub_cancel]

/-- Noncommutative telescoping subdivision along `n ∣ k * n`:
`F_n(S^k) = n • ((S - 1) * ∑_{j=0}^{k-1} S^j)`. -/
theorem opRootDiff_subdivision {A : Type*} [Ring A] [Algebra ℝ A]
    (n : PNatDiv) (k : ℕ) (S : A) :
    opRootDiff n (S ^ k) = (n.val : ℝ) • ((S - 1) * ∑ j ∈ Finset.range k, S ^ j) := by
  rw [opRootDiff]
  congr 1
  induction k with
  | zero =>
    simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ← ih, pow_succ']
    noncomm_ring

/-- Exact noncommutative multiplicative defect for `F_n` (no commutativity assumed):
`F_n(R * S) = F_n(R) + F_n(S) + n⁻¹ • (F_n(R) * F_n(S))`. -/
theorem opRootDiff_mul_noncomm {A : Type*} [Ring A] [Algebra ℝ A]
    (n : PNatDiv) (R S : A) :
    opRootDiff n (R * S) =
      opRootDiff n R + opRootDiff n S +
        ((n.val : ℝ)⁻¹) • (opRootDiff n R * opRootDiff n S) := by
  have hn : (n.val : ℝ) ≠ 0 := pnat_coe_real_ne_zero n
  simp only [opRootDiff]
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul, inv_mul_cancel₀ hn, one_mul]
  have h1 : (R - 1) * (S - 1) = R * S - R - S + 1 := by noncomm_ring
  rw [h1, ← smul_add, ← smul_add]
  congr 1
  abel

/-- Noncommutative commutator transfer under `F_n`:
`F_n(R * S) - F_n(S * R) = n⁻¹ • [F_n(R), F_n(S)]`. -/
theorem opRootDiff_commutator {A : Type*} [Ring A] [Algebra ℝ A]
    (n : PNatDiv) (R S : A) :
    opRootDiff n (R * S) - opRootDiff n (S * R) =
      ((n.val : ℝ)⁻¹) • (opRootDiff n R * opRootDiff n S - opRootDiff n S * opRootDiff n R) := by
  rw [opRootDiff_mul_noncomm n R S, opRootDiff_mul_noncomm n S R, smul_sub]
  abel

/-! ## Section 3: Noncommutative Banach-Algebra Telescoping & Remainder Bounds -/

section BanachAlgebra

variable {A : Type*} [NormedRing A] [NormOneClass A] [NormedAlgebra ℝ A] [CompleteSpace A]

omit [NormedAlgebra ℝ A] [CompleteSpace A] in
private lemma norm_pow_le' (x : A) (n : ℕ) : ‖x ^ n‖ ≤ ‖x‖ ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact le_trans (norm_mul_le _ _) (mul_le_mul_of_nonneg_right ih (norm_nonneg x))

omit [NormedAlgebra ℝ A] [CompleteSpace A] in
/-- Noncommutative power telescoping bound:
`‖a ^ n - b ^ n‖ ≤ n * M ^ (n - 1) * ‖a - b‖` whenever `‖a‖ ≤ M`, `‖b‖ ≤ M`, `0 ≤ M`. -/
theorem norm_pow_sub_pow_le {a b : A} {M : ℝ}
    (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) (hM : 0 ≤ M) (n : ℕ) :
    ‖a ^ n - b ^ n‖ ≤ (n : ℝ) * M ^ (n - 1) * ‖a - b‖ := by
  induction n with
  | zero =>
    simp
  | succ k ih =>
    have hid : a ^ (k + 1) - b ^ (k + 1) = a ^ k * (a - b) + (a ^ k - b ^ k) * b := by
      rw [pow_succ, pow_succ]
      noncomm_ring
    rw [hid]
    have h1 : ‖a ^ k * (a - b)‖ ≤ M ^ k * ‖a - b‖ := by
      refine le_trans (norm_mul_le _ _) ?_
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact le_trans (norm_pow_le' a k) (pow_le_pow_left₀ (norm_nonneg a) ha k)
    have h2 : ‖(a ^ k - b ^ k) * b‖ ≤ (k : ℝ) * M ^ (k - 1) * ‖a - b‖ * M := by
      exact le_trans (norm_mul_le _ _) (mul_le_mul ih hb (norm_nonneg b) (by positivity))
    have hsum : ‖a ^ k * (a - b) + (a ^ k - b ^ k) * b‖ ≤
        M ^ k * ‖a - b‖ + (k : ℝ) * M ^ (k - 1) * ‖a - b‖ * M :=
      le_trans (norm_add_le _ _) (add_le_add h1 h2)
    refine le_trans hsum ?_
    cases k with
    | zero =>
      simp
    | succ m =>
      have hpow : M ^ m * M = M ^ (m + 1) := by rw [pow_succ]
      refine le_of_eq ?_
      calc M ^ (m + 1) * ‖a - b‖ + (↑(m + 1) : ℝ) * M ^ m * ‖a - b‖ * M
          = M ^ (m + 1) * ‖a - b‖ + (↑(m + 1) : ℝ) * (M ^ m * M) * ‖a - b‖ := by ring
        _ = M ^ (m + 1) * ‖a - b‖ + (↑(m + 1) : ℝ) * M ^ (m + 1) * ‖a - b‖ := by rw [hpow]
        _ = (↑(m + 1 + 1) : ℝ) * M ^ (m + 1 + 1 - 1) * ‖a - b‖ := by push_cast; ring

omit [CompleteSpace A] in
/-- Standard Banach-algebra norm bound `‖NormedSpace.exp x‖ ≤ Real.exp ‖x‖`. -/
theorem norm_exp_le_real_exp_norm (x : A) :
    ‖NormedSpace.exp x‖ ≤ Real.exp ‖x‖ := by
  rw [NormedSpace.exp_eq_tsum ℝ, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
  have hsA : Summable fun n : ℕ => ‖((n.factorial : ℝ)⁻¹) • x ^ n‖ :=
    NormedSpace.norm_expSeries_summable' x
  have hsR : Summable fun n : ℕ => ((n.factorial : ℝ)⁻¹) • ‖x‖ ^ n := by
    refine (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) (𝔸 := ℝ) ‖x‖).congr fun n => ?_
    exact Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (pow_nonneg (norm_nonneg x) _))
  refine le_trans (norm_tsum_le_tsum_norm hsA) ?_
  refine Summable.tsum_le_tsum ?_ hsA hsR
  intro n
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ (n.factorial : ℝ))),
    smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (norm_pow_le' x n)
    (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ (n.factorial : ℝ)))

/-- Quadratic Taylor remainder bound in any Banach algebra:
`‖NormedSpace.exp x - (1 + x)‖ ≤ ‖x‖² * Real.exp ‖x‖`. -/
theorem norm_exp_sub_one_sub_le (x : A) :
    ‖NormedSpace.exp x - (1 + x)‖ ≤ ‖x‖ ^ 2 * Real.exp ‖x‖ := by
  have hsA : Summable fun n : ℕ => ((n.factorial : ℝ)⁻¹) • x ^ n :=
    (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) x).of_norm
  have hsplit : ∑' n : ℕ, ((n.factorial : ℝ)⁻¹) • x ^ n =
      (∑ i ∈ Finset.range 2, ((i.factorial : ℝ)⁻¹) • x ^ i) +
        ∑' k : ℕ, (((k + 2).factorial : ℝ)⁻¹) • x ^ (k + 2) :=
    (hsA.sum_add_tsum_nat_add 2).symm
  have hlin : (∑ i ∈ Finset.range 2, ((i.factorial : ℝ)⁻¹) • x ^ i) = 1 + x := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp
  have hrem : NormedSpace.exp x - (1 + x) =
      ∑' k : ℕ, (((k + 2).factorial : ℝ)⁻¹) • x ^ (k + 2) := by
    rw [NormedSpace.exp_eq_tsum ℝ]
    dsimp only
    rw [hsplit, hlin, add_sub_cancel_left]
  rw [hrem]
  have hs_tail : Summable fun k : ℕ => ‖(((k + 2).factorial : ℝ)⁻¹) • x ^ (k + 2)‖ := by
    have hnorm := NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) x
    exact (summable_nat_add_iff 2).mpr hnorm
  have hs_rhs : Summable fun k : ℕ => ‖x‖ ^ 2 * (((k.factorial : ℝ)⁻¹) * ‖x‖ ^ k) := by
    have hsR : Summable fun k : ℕ => ((k.factorial : ℝ)⁻¹) * ‖x‖ ^ k := by
      simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x)] using
        NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) (𝔸 := ℝ) ‖x‖
    exact hsR.mul_left (‖x‖ ^ 2)
  have htsum_le :
      ∑' k : ℕ, ‖(((k + 2).factorial : ℝ)⁻¹) • x ^ (k + 2)‖ ≤
        ∑' k : ℕ, ‖x‖ ^ 2 * (((k.factorial : ℝ)⁻¹) * ‖x‖ ^ k) := by
    refine Summable.tsum_le_tsum ?_ hs_tail hs_rhs
    intro k
    rw [norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ ((k + 2).factorial : ℝ)))]
    have hfact : (k.factorial : ℝ) ≤ ((k + 2).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega : k ≤ k + 2)
    have hinv : (((k + 2).factorial : ℝ)⁻¹) ≤ ((k.factorial : ℝ)⁻¹) :=
      inv_anti₀ (by exact_mod_cast Nat.factorial_pos k) hfact
    have hpow : ‖x ^ (k + 2)‖ ≤ ‖x‖ ^ 2 * ‖x‖ ^ k := by
      have hp : ‖x ^ (k + 2)‖ ≤ ‖x‖ ^ (k + 2) := norm_pow_le' x (k + 2)
      rw [pow_add ‖x‖ k 2, mul_comm (‖x‖ ^ k) (‖x‖ ^ 2)] at hp
      exact hp
    calc (((k + 2).factorial : ℝ)⁻¹) * ‖x ^ (k + 2)‖
        ≤ ((k.factorial : ℝ)⁻¹) * (‖x‖ ^ 2 * ‖x‖ ^ k) :=
          mul_le_mul hinv hpow (norm_nonneg _)
            (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ (k.factorial : ℝ)))
      _ = ‖x‖ ^ 2 * (((k.factorial : ℝ)⁻¹) * ‖x‖ ^ k) := by ring
  refine le_trans (norm_tsum_le_tsum_norm hs_tail) (le_trans htsum_le ?_)
  rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
  simp only [smul_eq_mul, le_refl]

/-! ## Section 4: Noncommutative Directed Convergence along `(PNatDiv, ∣)` -/

omit [NormOneClass A] in
private lemma exp_nat_smul (k : ℕ) (y : A) :
    NormedSpace.exp ((k : ℝ) • y) = NormedSpace.exp y ^ k := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul,
      NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ)
        ((Commute.refl y).smul_left (m : ℝ))
        ((NormedSpace.expSeries_radius_eq_top ℝ A).symm ▸ edist_lt_top _ _)
        ((NormedSpace.expSeries_radius_eq_top ℝ A).symm ▸ edist_lt_top _ _),
      ih, pow_succ]

omit [NormOneClass A] in
private lemma exp_div_pnat_pow (n : PNatDiv) (X : A) :
    (NormedSpace.exp (((n.val : ℝ)⁻¹) • X)) ^ (n.val : ℕ) = NormedSpace.exp X := by
  rw [← exp_nat_smul, smul_smul, mul_inv_cancel₀ (pnat_coe_real_ne_zero n), one_smul]

private lemma tendsto_const_div_pnat (C : ℝ) :
    Filter.Tendsto (fun n : PNatDiv => C / (n.val : ℝ)) Filter.atTop (nhds 0) := by
  simpa [div_eq_mul_inv, mul_zero] using pnatDiv_inv_tendsto.const_mul C

/-- Noncommutative Euler limit along the filtered divisibility poset `(ℕ+, ∣)`:
`(1 + n⁻¹ • X)^n → NormedSpace.exp X` in any unital Banach algebra. -/
theorem tendsto_opEuler_exp_divisibility (X : A) :
    Filter.Tendsto (fun n : PNatDiv => opEuler n X) Filter.atTop (nhds (NormedSpace.exp X)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) ?_
    (tendsto_const_div_pnat (‖X‖ ^ 2 * Real.exp (2 * ‖X‖)))
  intro n
  have hn_pos : (0 : ℝ) < (n.val : ℝ) := by exact_mod_cast n.val.pos
  have hn1 : (1 : ℝ) ≤ (n.val : ℝ) := Nat.one_le_cast.mpr n.val.pos
  let a : A := 1 + ((n.val : ℝ)⁻¹) • X
  let b : A := NormedSpace.exp (((n.val : ℝ)⁻¹) • X)
  let M : ℝ := Real.exp (‖X‖ / (n.val : ℝ))
  have hM_nonneg : 0 ≤ M := Real.exp_nonneg _
  have ha : ‖a‖ ≤ M := by
    have hnorm : ‖a‖ ≤ 1 + ‖X‖ / (n.val : ℝ) := by
      calc ‖(1 : A) + ((n.val : ℝ)⁻¹) • X‖
          ≤ ‖(1 : A)‖ + ‖((n.val : ℝ)⁻¹) • X‖ := norm_add_le _ _
        _ = 1 + ‖X‖ / (n.val : ℝ) := by
            rw [norm_one, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le),
              div_eq_inv_mul]
    rw [add_comm (1 : ℝ)] at hnorm
    exact le_trans hnorm (Real.add_one_le_exp _)
  have hb : ‖b‖ ≤ M := by
    refine le_trans (norm_exp_le_real_exp_norm _) ?_
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le), inv_mul_eq_div]
  have hpow := norm_pow_sub_pow_le ha hb hM_nonneg (n.val : ℕ)
  rw [show a ^ (n.val : ℕ) = opEuler n X from rfl, exp_div_pnat_pow] at hpow
  have hM_pow : M ^ ((n.val : ℕ) - 1) ≤ Real.exp ‖X‖ := by
    have hpow_eq : M ^ ((n.val : ℕ) - 1) =
        Real.exp (((n.val : ℕ) - 1 : ℕ) * (‖X‖ / (n.val : ℝ))) := by
      rw [← Real.exp_nat_mul]
    rw [hpow_eq, Real.exp_le_exp]
    have hfrac : (((n.val : ℕ) - 1 : ℕ) : ℝ) ≤ (n.val : ℝ) := by
      exact_mod_cast Nat.sub_le (n.val : ℕ) 1
    calc (((n.val : ℕ) - 1 : ℕ) : ℝ) * (‖X‖ / (n.val : ℝ))
        ≤ (n.val : ℝ) * (‖X‖ / (n.val : ℝ)) :=
          mul_le_mul_of_nonneg_right hfrac (div_nonneg (norm_nonneg X) hn_pos.le)
      _ = ‖X‖ := mul_div_cancel₀ _ hn_pos.ne'
  have hdiff : ‖a - b‖ ≤ (‖X‖ / (n.val : ℝ)) ^ 2 * Real.exp ‖X‖ := by
    rw [norm_sub_rev]
    have hrem := norm_exp_sub_one_sub_le (((n.val : ℝ)⁻¹) • X)
    have hnorm_smul : ‖((n.val : ℝ)⁻¹) • X‖ = ‖X‖ / (n.val : ℝ) := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le), inv_mul_eq_div]
    rw [hnorm_smul] at hrem
    have hexp_le : Real.exp (‖X‖ / (n.val : ℝ)) ≤ Real.exp ‖X‖ := by
      rw [Real.exp_le_exp]
      exact div_le_self (norm_nonneg X) hn1
    exact le_trans hrem (mul_le_mul_of_nonneg_left hexp_le (sq_nonneg _))
  refine le_trans hpow ?_
  calc (n.val : ℝ) * M ^ ((n.val : ℕ) - 1) * ‖a - b‖
      ≤ (n.val : ℝ) * Real.exp ‖X‖ * ((‖X‖ / (n.val : ℝ)) ^ 2 * Real.exp ‖X‖) := by
        refine mul_le_mul ?_ hdiff (norm_nonneg _) (by positivity)
        exact mul_le_mul_of_nonneg_left hM_pow hn_pos.le
    _ = (‖X‖ ^ 2 * Real.exp (2 * ‖X‖)) / (n.val : ℝ) := by
        rw [two_mul, Real.exp_add]
        field_simp [hn_pos.ne']

/-- Noncommutative fractional-root difference limit along `(ℕ+, ∣)`:
`n • (exp (n⁻¹ • X) - 1) → X` in any unital Banach algebra. -/
theorem tendsto_opRootDiff_exp_divisibility (X : A) :
    Filter.Tendsto (fun n : PNatDiv => opRootDiff n (NormedSpace.exp (((n.val : ℝ)⁻¹) • X)))
      Filter.atTop (nhds X) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) ?_
    (tendsto_const_div_pnat (‖X‖ ^ 2 * Real.exp ‖X‖))
  intro n
  have hn_pos : (0 : ℝ) < (n.val : ℝ) := by exact_mod_cast n.val.pos
  have hn1 : (1 : ℝ) ≤ (n.val : ℝ) := Nat.one_le_cast.mpr n.val.pos
  have hid :
      opRootDiff n (NormedSpace.exp (((n.val : ℝ)⁻¹) • X)) - X =
        (n.val : ℝ) • (NormedSpace.exp (((n.val : ℝ)⁻¹) • X) - (1 + ((n.val : ℝ)⁻¹) • X)) := by
    symm
    rw [opRootDiff, smul_sub, smul_sub, smul_add, smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul]
    abel
  rw [hid, norm_smul, Real.norm_of_nonneg hn_pos.le]
  have hrem := norm_exp_sub_one_sub_le (((n.val : ℝ)⁻¹) • X)
  have hnorm_smul : ‖((n.val : ℝ)⁻¹) • X‖ = ‖X‖ / (n.val : ℝ) := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le), inv_mul_eq_div]
  rw [hnorm_smul] at hrem
  have hexp_le : Real.exp (‖X‖ / (n.val : ℝ)) ≤ Real.exp ‖X‖ := by
    rw [Real.exp_le_exp]
    exact div_le_self (norm_nonneg X) hn1
  calc (n.val : ℝ) * ‖NormedSpace.exp (((n.val : ℝ)⁻¹) • X) - (1 + ((n.val : ℝ)⁻¹) • X)‖
      ≤ (n.val : ℝ) * ((‖X‖ / (n.val : ℝ)) ^ 2 * Real.exp ‖X‖) :=
        mul_le_mul_of_nonneg_left (le_trans hrem (mul_le_mul_of_nonneg_left hexp_le (sq_nonneg _)))
          hn_pos.le
    _ = ‖X‖ ^ 2 * Real.exp ‖X‖ / (n.val : ℝ) := by
        field_simp [hn_pos.ne']

/-- Noncommutative Lie-Trotter product formula along the filtered divisibility category `(ℕ+, ∣)`:
`(exp (n⁻¹ • X) * exp (n⁻¹ • Y)) ^ n → NormedSpace.exp (X + Y)`. -/
theorem tendsto_lie_trotter_divisibility (X Y : A) :
    Filter.Tendsto
      (fun n : PNatDiv =>
        (NormedSpace.exp (((n.val : ℝ)⁻¹) • X) * NormedSpace.exp (((n.val : ℝ)⁻¹) • Y)) ^
          (n.val : ℕ))
      Filter.atTop (nhds (NormedSpace.exp (X + Y))) := by
  let C1 : ℝ :=
    ‖X‖ * ‖Y‖ +
      (1 + ‖X‖) * (‖Y‖ ^ 2 * Real.exp ‖Y‖) +
      ‖X‖ ^ 2 * Real.exp ‖X‖ * (1 + ‖Y‖) +
      ‖X‖ ^ 2 * Real.exp ‖X‖ * (‖Y‖ ^ 2 * Real.exp ‖Y‖) +
      (‖X‖ + ‖Y‖) ^ 2 * Real.exp (‖X‖ + ‖Y‖)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) ?_
    (tendsto_const_div_pnat (Real.exp (‖X‖ + ‖Y‖) * C1))
  intro n
  have hn_pos : (0 : ℝ) < (n.val : ℝ) := by exact_mod_cast n.val.pos
  have hn1 : (1 : ℝ) ≤ (n.val : ℝ) := Nat.one_le_cast.mpr n.val.pos
  let t : ℝ := (n.val : ℝ)⁻¹
  have ht_nonneg : 0 ≤ t := inv_nonneg.mpr hn_pos.le
  have ht_le1 : t ≤ 1 := inv_le_one_of_one_le₀ hn1
  have ht4_le : t ^ 4 ≤ t ^ 2 := by
    have hsq1 : t ^ 2 ≤ 1 := by nlinarith
    calc t ^ 4 = t ^ 2 * t ^ 2 := by ring
      _ ≤ t ^ 2 * 1 := mul_le_mul_of_nonneg_left hsq1 (sq_nonneg t)
      _ = t ^ 2 := mul_one _
  let eX : A := NormedSpace.exp (t • X)
  let eY : A := NormedSpace.exp (t • Y)
  let eXY : A := NormedSpace.exp (t • (X + Y))
  let a : A := eX * eY
  let b : A := eXY
  let M : ℝ := Real.exp ((‖X‖ + ‖Y‖) * t)
  have hM_nonneg : 0 ≤ M := Real.exp_nonneg _
  have ha : ‖a‖ ≤ M := by
    have ha1 := norm_mul_le eX eY
    have hX := norm_exp_le_real_exp_norm (t • X)
    have hY := norm_exp_le_real_exp_norm (t • Y)
    rw [norm_smul, Real.norm_of_nonneg ht_nonneg, mul_comm t ‖X‖] at hX
    rw [norm_smul, Real.norm_of_nonneg ht_nonneg, mul_comm t ‖Y‖] at hY
    refine le_trans ha1 (le_trans (mul_le_mul hX hY (norm_nonneg _) (Real.exp_pos _).le) ?_)
    rw [← Real.exp_add, ← add_mul]
  have hb : ‖b‖ ≤ M := by
    refine le_trans (norm_exp_le_real_exp_norm (t • (X + Y))) ?_
    rw [norm_smul, Real.norm_of_nonneg ht_nonneg, Real.exp_le_exp, mul_comm t]
    exact mul_le_mul_of_nonneg_right (norm_add_le X Y) ht_nonneg
  have hpow := norm_pow_sub_pow_le ha hb hM_nonneg (n.val : ℕ)
  rw [exp_div_pnat_pow n (X + Y)] at hpow
  have hM_pow : M ^ ((n.val : ℕ) - 1) ≤ Real.exp (‖X‖ + ‖Y‖) := by
    have hpow_eq : M ^ ((n.val : ℕ) - 1) =
        Real.exp (((n.val : ℕ) - 1 : ℕ) * ((‖X‖ + ‖Y‖) * t)) := by
      rw [← Real.exp_nat_mul]
    rw [hpow_eq, Real.exp_le_exp]
    have hfrac : (((n.val : ℕ) - 1 : ℕ) : ℝ) ≤ (n.val : ℝ) := by
      exact_mod_cast Nat.sub_le (n.val : ℕ) 1
    calc (((n.val : ℕ) - 1 : ℕ) : ℝ) * ((‖X‖ + ‖Y‖) * t)
        ≤ (n.val : ℝ) * ((‖X‖ + ‖Y‖) * t) :=
          mul_le_mul_of_nonneg_right hfrac (by positivity)
      _ = ‖X‖ + ‖Y‖ := by dsimp [t]; field_simp [hn_pos.ne']
  let rX : A := eX - (1 + t • X)
  let rY : A := eY - (1 + t • Y)
  let rXY : A := eXY - (1 + t • (X + Y))
  have hexpand : a - b =
      (t • X) * (t • Y) + (1 + t • X) * rY + rX * (1 + t • Y) + rX * rY - rXY := by
    have heX : eX = 1 + t • X + rX := by dsimp [rX]; abel
    have heY : eY = 1 + t • Y + rY := by dsimp [rY]; abel
    have heXY : eXY = 1 + t • X + t • Y + rXY := by dsimp [rXY]; rw [smul_add]; abel
    change eX * eY - eXY = _
    rw [heX, heY, heXY]
    simp only [add_mul, mul_add, one_mul, mul_one, smul_add, smul_mul_assoc, mul_smul_comm]
    abel
  have hrX : ‖rX‖ ≤ ‖X‖ ^ 2 * Real.exp ‖X‖ * t ^ 2 := by
    have h := norm_exp_sub_one_sub_le (t • X)
    rw [norm_smul, Real.norm_of_nonneg ht_nonneg] at h
    have hexp_le : Real.exp (t * ‖X‖) ≤ Real.exp ‖X‖ := by
      rw [Real.exp_le_exp]
      exact mul_le_of_le_one_left (norm_nonneg X) ht_le1
    refine le_trans h ?_
    calc (t * ‖X‖) ^ 2 * Real.exp (t * ‖X‖)
        ≤ (t * ‖X‖) ^ 2 * Real.exp ‖X‖ := mul_le_mul_of_nonneg_left hexp_le (sq_nonneg _)
      _ = ‖X‖ ^ 2 * Real.exp ‖X‖ * t ^ 2 := by ring
  have hrY : ‖rY‖ ≤ ‖Y‖ ^ 2 * Real.exp ‖Y‖ * t ^ 2 := by
    have h := norm_exp_sub_one_sub_le (t • Y)
    rw [norm_smul, Real.norm_of_nonneg ht_nonneg] at h
    have hexp_le : Real.exp (t * ‖Y‖) ≤ Real.exp ‖Y‖ := by
      rw [Real.exp_le_exp]
      exact mul_le_of_le_one_left (norm_nonneg Y) ht_le1
    refine le_trans h ?_
    calc (t * ‖Y‖) ^ 2 * Real.exp (t * ‖Y‖)
        ≤ (t * ‖Y‖) ^ 2 * Real.exp ‖Y‖ := mul_le_mul_of_nonneg_left hexp_le (sq_nonneg _)
      _ = ‖Y‖ ^ 2 * Real.exp ‖Y‖ * t ^ 2 := by ring
  have hrXY : ‖rXY‖ ≤ (‖X‖ + ‖Y‖) ^ 2 * Real.exp (‖X‖ + ‖Y‖) * t ^ 2 := by
    have h := norm_exp_sub_one_sub_le (t • (X + Y))
    rw [norm_smul, Real.norm_of_nonneg ht_nonneg] at h
    have hsum_norm : t * ‖X + Y‖ ≤ ‖X‖ + ‖Y‖ := by
      calc t * ‖X + Y‖ ≤ 1 * (‖X‖ + ‖Y‖) :=
            mul_le_mul ht_le1 (norm_add_le X Y) (norm_nonneg _) (by norm_num)
        _ = ‖X‖ + ‖Y‖ := one_mul _
    have hexp_le : Real.exp (t * ‖X + Y‖) ≤ Real.exp (‖X‖ + ‖Y‖) :=
      Real.exp_le_exp.mpr hsum_norm
    have hsq_le : (t * ‖X + Y‖) ^ 2 ≤ (t * (‖X‖ + ‖Y‖)) ^ 2 := by
      gcongr
      exact norm_add_le X Y
    refine le_trans h ?_
    calc (t * ‖X + Y‖) ^ 2 * Real.exp (t * ‖X + Y‖)
        ≤ (t * (‖X‖ + ‖Y‖)) ^ 2 * Real.exp (‖X‖ + ‖Y‖) :=
          mul_le_mul hsq_le hexp_le (Real.exp_pos _).le (sq_nonneg _)
      _ = (‖X‖ + ‖Y‖) ^ 2 * Real.exp (‖X‖ + ‖Y‖) * t ^ 2 := by ring
  have h1X : ‖(1 : A) + t • X‖ ≤ 1 + ‖X‖ := by
    calc ‖(1 : A) + t • X‖ ≤ ‖(1 : A)‖ + ‖t • X‖ := norm_add_le _ _
      _ = 1 + t * ‖X‖ := by rw [norm_one, norm_smul, Real.norm_of_nonneg ht_nonneg]
      _ ≤ 1 + 1 * ‖X‖ := by gcongr
      _ = 1 + ‖X‖ := by rw [one_mul]
  have h1Y : ‖(1 : A) + t • Y‖ ≤ 1 + ‖Y‖ := by
    calc ‖(1 : A) + t • Y‖ ≤ ‖(1 : A)‖ + ‖t • Y‖ := norm_add_le _ _
      _ = 1 + t * ‖Y‖ := by rw [norm_one, norm_smul, Real.norm_of_nonneg ht_nonneg]
      _ ≤ 1 + 1 * ‖Y‖ := by gcongr
      _ = 1 + ‖Y‖ := by rw [one_mul]
  have hterm1 : ‖(t • X) * (t • Y)‖ ≤ ‖X‖ * ‖Y‖ * t ^ 2 := by
    calc ‖(t • X) * (t • Y)‖ ≤ ‖t • X‖ * ‖t • Y‖ := norm_mul_le _ _
      _ = (t * ‖X‖) * (t * ‖Y‖) := by rw [norm_smul, norm_smul, Real.norm_of_nonneg ht_nonneg]
      _ = ‖X‖ * ‖Y‖ * t ^ 2 := by ring
  have hterm2 : ‖(1 + t • X) * rY‖ ≤ (1 + ‖X‖) * (‖Y‖ ^ 2 * Real.exp ‖Y‖) * t ^ 2 := by
    calc ‖(1 + t • X) * rY‖ ≤ ‖1 + t • X‖ * ‖rY‖ := norm_mul_le _ _
      _ ≤ (1 + ‖X‖) * (‖Y‖ ^ 2 * Real.exp ‖Y‖ * t ^ 2) :=
          mul_le_mul h1X hrY (norm_nonneg _) (by positivity)
      _ = (1 + ‖X‖) * (‖Y‖ ^ 2 * Real.exp ‖Y‖) * t ^ 2 := by ring
  have hterm3 : ‖rX * (1 + t • Y)‖ ≤ ‖X‖ ^ 2 * Real.exp ‖X‖ * (1 + ‖Y‖) * t ^ 2 := by
    calc ‖rX * (1 + t • Y)‖ ≤ ‖rX‖ * ‖1 + t • Y‖ := norm_mul_le _ _
      _ ≤ (‖X‖ ^ 2 * Real.exp ‖X‖ * t ^ 2) * (1 + ‖Y‖) :=
          mul_le_mul hrX h1Y (norm_nonneg _) (by positivity)
      _ = ‖X‖ ^ 2 * Real.exp ‖X‖ * (1 + ‖Y‖) * t ^ 2 := by ring
  have hterm4 :
      ‖rX * rY‖ ≤ ‖X‖ ^ 2 * Real.exp ‖X‖ * (‖Y‖ ^ 2 * Real.exp ‖Y‖) * t ^ 2 := by
    calc ‖rX * rY‖ ≤ ‖rX‖ * ‖rY‖ := norm_mul_le _ _
      _ ≤ (‖X‖ ^ 2 * Real.exp ‖X‖ * t ^ 2) * (‖Y‖ ^ 2 * Real.exp ‖Y‖ * t ^ 2) :=
          mul_le_mul hrX hrY (norm_nonneg _) (by positivity)
      _ = ‖X‖ ^ 2 * Real.exp ‖X‖ * (‖Y‖ ^ 2 * Real.exp ‖Y‖) * t ^ 4 := by ring
      _ ≤ ‖X‖ ^ 2 * Real.exp ‖X‖ * (‖Y‖ ^ 2 * Real.exp ‖Y‖) * t ^ 2 := by
          gcongr
  have hdiff_le : ‖a - b‖ ≤ C1 * t ^ 2 := by
    rw [hexpand]
    have htri :
        ‖(t • X) * (t • Y) + (1 + t • X) * rY + rX * (1 + t • Y) + rX * rY - rXY‖ ≤
          ‖(t • X) * (t • Y)‖ + ‖(1 + t • X) * rY‖ + ‖rX * (1 + t • Y)‖ +
            ‖rX * rY‖ + ‖rXY‖ := by
      have s1 := norm_sub_le ((t • X) * (t • Y) + (1 + t • X) * rY + rX * (1 + t • Y) + rX * rY) rXY
      have s2 := norm_add_le ((t • X) * (t • Y) + (1 + t • X) * rY + rX * (1 + t • Y)) (rX * rY)
      have s3 := norm_add_le ((t • X) * (t • Y) + (1 + t • X) * rY) (rX * (1 + t • Y))
      have s4 := norm_add_le ((t • X) * (t • Y)) ((1 + t • X) * rY)
      linarith
    refine le_trans htri ?_
    have hsum_terms := add_le_add (add_le_add (add_le_add (add_le_add hterm1 hterm2) hterm3) hterm4) hrXY
    refine le_trans hsum_terms ?_
    dsimp [C1]
    ring_nf
    exact le_rfl
  refine le_trans hpow ?_
  calc (n.val : ℝ) * M ^ ((n.val : ℕ) - 1) * ‖a - b‖
      ≤ (n.val : ℝ) * Real.exp (‖X‖ + ‖Y‖) * (C1 * t ^ 2) := by
        refine mul_le_mul ?_ hdiff_le (norm_nonneg _) (by positivity)
        exact mul_le_mul_of_nonneg_left hM_pow hn_pos.le
    _ = Real.exp (‖X‖ + ‖Y‖) * C1 / (n.val : ℝ) := by
        dsimp [t]
        field_simp [hn_pos.ne']

/-- Directed noncommutative Lie-Trotter generator limit:
`n • (exp (n⁻¹ • X) * exp (n⁻¹ • Y) - 1) → X + Y`. -/
theorem tendsto_opRootDiff_prod_noncomm (X Y : A) :
    Filter.Tendsto
      (fun n : PNatDiv =>
        opRootDiff n (NormedSpace.exp (((n.val : ℝ)⁻¹) • X) * NormedSpace.exp (((n.val : ℝ)⁻¹) • Y)))
      Filter.atTop (nhds (X + Y)) := by
  have hrewrite :
      (fun n : PNatDiv =>
        opRootDiff n (NormedSpace.exp (((n.val : ℝ)⁻¹) • X) * NormedSpace.exp (((n.val : ℝ)⁻¹) • Y))) =
        fun n : PNatDiv =>
          opRootDiff n (NormedSpace.exp (((n.val : ℝ)⁻¹) • X)) +
            opRootDiff n (NormedSpace.exp (((n.val : ℝ)⁻¹) • Y)) +
            ((n.val : ℝ)⁻¹) •
              (opRootDiff n (NormedSpace.exp (((n.val : ℝ)⁻¹) • X)) *
                opRootDiff n (NormedSpace.exp (((n.val : ℝ)⁻¹) • Y))) := by
    funext n
    exact opRootDiff_mul_noncomm n _ _
  rw [hrewrite]
  have hX := tendsto_opRootDiff_exp_divisibility X
  have hY := tendsto_opRootDiff_exp_divisibility Y
  have hdef :
      Filter.Tendsto
        (fun n : PNatDiv =>
          ((n.val : ℝ)⁻¹) •
            (opRootDiff n (NormedSpace.exp (((n.val : ℝ)⁻¹) • X)) *
              opRootDiff n (NormedSpace.exp (((n.val : ℝ)⁻¹) • Y))))
        Filter.atTop (nhds 0) := by
    have hmul :
        Filter.Tendsto
          (fun n : PNatDiv =>
            opRootDiff n (NormedSpace.exp (((n.val : ℝ)⁻¹) • X)) *
              opRootDiff n (NormedSpace.exp (((n.val : ℝ)⁻¹) • Y)))
          Filter.atTop (nhds (X * Y)) :=
      hX.mul hY
    simpa [zero_smul] using pnatDiv_inv_tendsto.smul hmul
  simpa [add_zero] using (hX.add hY).add hdef

end BanachAlgebra

/-! ## Section 5: Inductive Colimit Tower Compatibility & `[bucket_3_open_debt]` -/

section ColimitTowerCompatibility

open InfoGeometry.Modular.ColimitFlowDerivation

private lemma starAlgHom_smul_real {B₁ B₂ : Type*}
    [Ring B₁] [Algebra ℂ B₁] [StarRing B₁] [Algebra ℝ B₁] [IsScalarTower ℝ ℂ B₁]
    [Ring B₂] [Algebra ℂ B₂] [StarRing B₂] [Algebra ℝ B₂] [IsScalarTower ℝ ℂ B₂]
    (φ : B₁ →⋆ₐ[ℂ] B₂) (r : ℝ) (x : B₁) :
    φ (r • x) = r • φ x := by
  calc φ (r • x)
      = φ (r • ((1 : ℂ) • x)) := by rw [one_smul]
    _ = φ ((r • (1 : ℂ)) • x) := by rw [smul_assoc]
    _ = (r • (1 : ℂ)) • φ x := map_smul φ (r • (1 : ℂ)) x
    _ = r • ((1 : ℂ) • φ x) := by rw [smul_assoc]
    _ = r • φ x := by rw [one_smul]

/-- Unital `⋆`-algebra homomorphisms intertwine `opEuler k` on `ℂ`-algebras with `[IsScalarTower ℝ ℂ _]`. -/
theorem starAlgHom_opEuler {B₁ B₂ : Type*}
    [Ring B₁] [Algebra ℂ B₁] [StarRing B₁] [Algebra ℝ B₁] [IsScalarTower ℝ ℂ B₁]
    [Ring B₂] [Algebra ℂ B₂] [StarRing B₂] [Algebra ℝ B₂] [IsScalarTower ℝ ℂ B₂]
    (φ : B₁ →⋆ₐ[ℂ] B₂) (k : PNatDiv) (X : B₁) :
    φ (opEuler k X) = opEuler k (φ X) := by
  simp only [opEuler, map_pow, map_add, map_one, starAlgHom_smul_real]

/-- Unital `⋆`-algebra homomorphisms intertwine `opRootDiff k` on `ℂ`-algebras with `[IsScalarTower ℝ ℂ _]`. -/
theorem starAlgHom_opRootDiff {B₁ B₂ : Type*}
    [Ring B₁] [Algebra ℂ B₁] [StarRing B₁] [Algebra ℝ B₁] [IsScalarTower ℝ ℂ B₁]
    [Ring B₂] [Algebra ℂ B₂] [StarRing B₂] [Algebra ℝ B₂] [IsScalarTower ℝ ℂ B₂]
    (φ : B₁ →⋆ₐ[ℂ] B₂) (k : PNatDiv) (R : B₁) :
    φ (opRootDiff k R) = opRootDiff k (φ R) := by
  simp only [opRootDiff, starAlgHom_smul_real, map_sub, map_one]

/-- Exact transport of finite-stage `opEuler k` along the inductive colimit tower
`iota_seq` and cocone `psi` from `InfoGeometry.Modular.ColimitFlowDerivation`. -/
theorem colimit_tower_opEuler_compat
    (A : ℕ → Type*) [∀ n, Ring (A n)] [∀ n, Algebra ℂ (A n)]
    [∀ n, StarRing (A n)] [∀ n, StarModule ℂ (A n)]
    [∀ n, Algebra ℝ (A n)] [∀ n, IsScalarTower ℝ ℂ (A n)]
    (iota : ∀ n, A n →⋆ₐ[ℂ] A (n + 1))
    (A_inf : Type*) [Ring A_inf] [Algebra ℂ A_inf]
    [StarRing A_inf] [StarModule ℂ A_inf]
    [Algebra ℝ A_inf] [IsScalarTower ℝ ℂ A_inf]
    (psi : ∀ n, A n →⋆ₐ[ℂ] A_inf)
    (psi_comm : ∀ n, (psi (n + 1)).comp (iota n) = psi n)
    (k : PNatDiv) (n m : ℕ) (X : A n) :
    psi (n + m) (opEuler k (iota_seq A iota n m X)) = opEuler k (psi n X) := by
  rw [starAlgHom_opEuler, ← StarAlgHom.comp_apply, psi_comp_iota_seq A iota A_inf psi psi_comm n m]

/-- Exact transport of finite-stage `opRootDiff k` along the inductive colimit tower
`iota_seq` and cocone `psi` from `InfoGeometry.Modular.ColimitFlowDerivation`. -/
theorem colimit_tower_opRootDiff_compat
    (A : ℕ → Type*) [∀ n, Ring (A n)] [∀ n, Algebra ℂ (A n)]
    [∀ n, StarRing (A n)] [∀ n, StarModule ℂ (A n)]
    [∀ n, Algebra ℝ (A n)] [∀ n, IsScalarTower ℝ ℂ (A n)]
    (iota : ∀ n, A n →⋆ₐ[ℂ] A (n + 1))
    (A_inf : Type*) [Ring A_inf] [Algebra ℂ A_inf]
    [StarRing A_inf] [StarModule ℂ A_inf]
    [Algebra ℝ A_inf] [IsScalarTower ℝ ℂ A_inf]
    (psi : ∀ n, A n →⋆ₐ[ℂ] A_inf)
    (psi_comm : ∀ n, (psi (n + 1)).comp (iota n) = psi n)
    (k : PNatDiv) (n m : ℕ) (R : A n) :
    psi (n + m) (opRootDiff k (iota_seq A iota n m R)) = opRootDiff k (psi n R) := by
  rw [starAlgHom_opRootDiff, ← StarAlgHom.comp_apply, psi_comp_iota_seq A iota A_inf psi psi_comm n m]

end ColimitTowerCompatibility

/-!
## Open Debt Boundary (`[bucket_3_open_debt]`)
- `[bucket_3_open_debt]`: Unbounded self-adjoint Hilbert-space fractional powers `Δ^{1/n}` and
  unbounded KMS modular Hamiltonians `-ln Δ` lie beyond bounded unital Banach algebras
  `[NormedRing A]`.
-/

end InfoGeometry.Analysis.NoncommutativeDivisibilityExpLogColimit
