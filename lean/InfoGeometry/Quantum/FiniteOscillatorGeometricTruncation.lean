/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib
import InfoGeometry.Quantum.BosonicTwoModeSqueezeCCR
import InfoGeometry.Quantum.MatrixBoundaryPurification
import InfoGeometry.Thermal.FiniteMatrix
import Mathlib.Order.Filter.AtTopBot.Basic

open scoped BigOperators

/-!
# Finite oscillator Gibbs weights as conditioned geometric weights

This module connects the finite-cutoff diagonal Gibbs carrier to the scalar
geometric weights already used in the two-mode squeeze analysis. The result is
only a finite probability distribution conditioned to the cutoff; it does not
construct an infinite-mode Fock state or a squeezed-state implementer.
-/

namespace InfoGeometry.Quantum.FiniteOscillatorGeometricTruncation

set_option autoImplicit false

open InfoGeometry.Quantum.BosonicTwoModeSqueezeCCR
open InfoGeometry.Quantum.MatrixBoundaryPurification
open InfoGeometry.Quantum.FiniteAttentionCanonicalBridges
open scoped ComplexOrder MatrixOrder

/-- Complex form of the finite oscillator's diagonal Gibbs density matrix.
The complexification makes it a native input to the repository's finite
matrix purification construction. -/
noncomputable def finiteOscillatorComplexDensity (cutoff : ℕ) (beta omega : ℝ) :
    Matrix (Fin (cutoff + 1)) (Fin (cutoff + 1)) ℂ :=
  Matrix.diagonal (fun i =>
    (((InfoGeometry.Thermal.finiteOscillatorHamiltonian cutoff omega).gibbsWeight
      beta i : ℝ) : ℂ))

/-- The finite oscillator Gibbs matrix remains positive semidefinite after
complexification. -/
theorem finiteOscillatorComplexDensity_posSemidef
    (cutoff : ℕ) (beta omega : ℝ) :
    (finiteOscillatorComplexDensity cutoff beta omega).PosSemidef := by
  apply Matrix.PosSemidef.diagonal
  intro i
  exact Complex.zero_le_real.mpr
    (InfoGeometry.Thermal.Hamiltonian.gibbsWeight_nonneg
      (InfoGeometry.Thermal.finiteOscillatorHamiltonian cutoff omega) beta i)

/-- Complexification preserves the trace-one normalization of the finite
oscillator Gibbs state. -/
theorem finiteOscillatorComplexDensity_trace
    (cutoff : ℕ) (beta omega : ℝ) :
    Matrix.trace (finiteOscillatorComplexDensity cutoff beta omega) = 1 := by
  rw [finiteOscillatorComplexDensity, Matrix.trace_diagonal]
  exact_mod_cast
    (InfoGeometry.Thermal.Hamiltonian.gibbsWeight_sum_one
      (InfoGeometry.Thermal.finiteOscillatorHamiltonian cutoff omega) beta)

/-- In every cutoff containing at least two levels, each individual Gibbs
weight is strictly below one. Positivity of the omitted level and total mass
one give the strict inequality. -/
theorem finiteOscillator_gibbsWeight_zero_lt_one
    (cutoff : ℕ) (beta omega : ℝ) (hcutoff : 0 < cutoff) :
    (InfoGeometry.Thermal.finiteOscillatorHamiltonian cutoff omega).gibbsWeight
      beta (0 : Fin (cutoff + 1)) < 1 := by
  let H := InfoGeometry.Thermal.finiteOscillatorHamiltonian cutoff omega
  let i₀ : Fin (cutoff + 1) := 0
  let i₁ : Fin (cutoff + 1) := ⟨1, Nat.succ_lt_succ hcutoff⟩
  let p := H.gibbsWeight beta
  have hi₀ : i₀ ∈ Finset.univ := Finset.mem_univ _
  have hi₁ : i₁ ∈ Finset.univ.erase i₀ := by
    apply Finset.mem_erase.mpr
    constructor
    · intro heq
      have : (1 : ℕ) = 0 := congrArg Fin.val heq
      omega
    · exact Finset.mem_univ _
  have hsplit : (∑ i ∈ Finset.univ.erase i₀, p i) + p i₀ = 1 := by
    have h := Finset.sum_erase_add (s := Finset.univ) (f := p) hi₀
    simp [p, H, InfoGeometry.Thermal.Hamiltonian.gibbsWeight_sum_one] at h ⊢
  have hle : p i₁ ≤ ∑ i ∈ Finset.univ.erase i₀, p i :=
    Finset.single_le_sum
      (fun i _ => InfoGeometry.Thermal.Hamiltonian.gibbsWeight_nonneg H beta i) hi₁
  have hpos : 0 < p i₁ :=
    InfoGeometry.Thermal.Hamiltonian.gibbsWeight_pos H beta i₁
  have hstrict : 0 < ∑ i ∈ Finset.univ.erase i₀, p i := lt_of_lt_of_le hpos hle
  have hresult : p i₀ < 1 := by linarith
  simpa [p, H, i₀] using hresult

/-- The finite thermal marginal is mixed as soon as its cutoff contains two
levels: its complex density matrix is not an idempotent. -/
theorem finiteOscillatorComplexDensity_not_idempotent
    (cutoff : ℕ) (beta omega : ℝ) (hcutoff : 0 < cutoff) :
    finiteOscillatorComplexDensity cutoff beta omega *
      finiteOscillatorComplexDensity cutoff beta omega ≠
        finiteOscillatorComplexDensity cutoff beta omega := by
  intro hIdem
  let p := (InfoGeometry.Thermal.finiteOscillatorHamiltonian cutoff omega).gibbsWeight beta
  have hentry := congrArg (fun M : Matrix (Fin (cutoff + 1)) (Fin (cutoff + 1)) ℂ =>
    M (0 : Fin (cutoff + 1)) 0) hIdem
  have hreal : p (0 : Fin (cutoff + 1)) ^ 2 = p 0 := by
    simpa [p, finiteOscillatorComplexDensity, Matrix.mul_apply, Matrix.diagonal, pow_two] using
      congrArg Complex.re hentry
  have hp0 : 0 < p (0 : Fin (cutoff + 1)) :=
    InfoGeometry.Thermal.Hamiltonian.gibbsWeight_pos
      (InfoGeometry.Thermal.finiteOscillatorHamiltonian cutoff omega) beta 0
  have hp1 : p (0 : Fin (cutoff + 1)) < 1 :=
    finiteOscillator_gibbsWeight_zero_lt_one cutoff beta omega hcutoff
  nlinarith

/-- The finite oscillator's thermal density matrix has strictly subunit
trace purity once at least two levels are retained. The bound is strict
because the ground and first excited Gibbs weights are both positive. -/
theorem finiteOscillator_densityMatrix_purity_lt_one
    (cutoff : ℕ) (beta omega : ℝ) (hcutoff : 0 < cutoff) :
    Matrix.trace
        ((InfoGeometry.Thermal.finiteOscillatorHamiltonian cutoff omega).densityMatrix beta *
          (InfoGeometry.Thermal.finiteOscillatorHamiltonian cutoff omega).densityMatrix beta) < 1 := by
  let H := InfoGeometry.Thermal.finiteOscillatorHamiltonian cutoff omega
  let p := H.gibbsWeight beta
  let i₀ : Fin (cutoff + 1) := 0
  have hmass : (∑ i ∈ Finset.univ.erase i₀, p i) = 1 - p i₀ := by
    have h := Finset.sum_erase_add (s := Finset.univ) (f := p)
      (Finset.mem_univ i₀)
    have hnorm : (∑ i, p i) = 1 := by
      exact H.gibbsWeight_sum_one beta
    linarith
  have hrestSq :
      (∑ i ∈ Finset.univ.erase i₀, p i ^ 2) ≤
        (∑ i ∈ Finset.univ.erase i₀, p i) ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ.erase i₀) (f := p)
      (fun i _ => H.gibbsWeight_nonneg beta i)
  have hsplit : p i₀ ^ 2 + (∑ i ∈ Finset.univ.erase i₀, p i ^ 2) =
      ∑ i, p i ^ 2 := by
    have h := Finset.sum_erase_add (s := Finset.univ) (f := fun i => p i ^ 2)
      (Finset.mem_univ i₀)
    nlinarith
  have hp0 : 0 < p i₀ := H.gibbsWeight_pos beta i₀
  have hp0lt : p i₀ < 1 := by
    simpa [p, H, i₀] using
      finiteOscillator_gibbsWeight_zero_lt_one cutoff beta omega hcutoff
  have hpurity : (∑ i, p i ^ 2) < 1 := by
    rw [← hsplit]
    calc
      p i₀ ^ 2 + (∑ i ∈ Finset.univ.erase i₀, p i ^ 2) ≤
          p i₀ ^ 2 + (1 - p i₀) ^ 2 := by
            calc
              p i₀ ^ 2 + (∑ i ∈ Finset.univ.erase i₀, p i ^ 2) ≤
                  p i₀ ^ 2 + (∑ i ∈ Finset.univ.erase i₀, p i) ^ 2 :=
                    by simpa [add_comm] using add_le_add_right hrestSq (p i₀ ^ 2)
              _ = p i₀ ^ 2 + (1 - p i₀) ^ 2 := by rw [hmass]
      _ < 1 := by nlinarith
  calc
    Matrix.trace (H.densityMatrix beta * H.densityMatrix beta) = ∑ i, p i ^ 2 := by
      simp [p, H, InfoGeometry.Thermal.Hamiltonian.densityMatrix,
        Matrix.trace, Matrix.diagonal, Matrix.mul_apply, pow_two]
    _ < 1 := hpurity

/-- Finite first moment of a geometric power sequence. -/
theorem sum_range_nat_mul_pow_eq (q : ℝ) (N : ℕ) (hq : q ≠ 1) :
    (∑ n ∈ Finset.range N, (n : ℝ) * q ^ n) =
      (q - (N : ℝ) * q ^ N + ((N : ℝ) - 1) * q ^ (N + 1)) / (1 - q) ^ 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      have hden : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq)
      field_simp [hden]
      push_cast
      ring

/-- The finite oscillator occupation mean is the ratio of its weighted and
unweighted finite Boltzmann sums. -/
theorem finiteOscillator_numberExpectation_eq_geometric_ratio
    (cutoff : ℕ) (beta omega : ℝ) (hβω : 0 < beta * omega) :
    (InfoGeometry.Thermal.finiteOscillatorHamiltonian cutoff omega).thermalState beta
        (InfoGeometry.Thermal.finiteOscillatorNumberObservable cutoff) =
      let q := Real.exp (-(beta * omega))
      (∑ n ∈ Finset.range (cutoff + 1), (n : ℝ) * q ^ n) /
        (∑ n ∈ Finset.range (cutoff + 1), q ^ n) := by
  let q := Real.exp (-(beta * omega))
  let Z := (1 - q ^ (cutoff + 1)) / (1 - q)
  have hq : q ≠ 1 := by
    apply ne_of_lt
    dsimp [q]
    rw [Real.exp_lt_one_iff]
    linarith
  have hZ : (∑ n ∈ Finset.range (cutoff + 1), q ^ n) = Z := by
    dsimp [Z]
    rw [geom_sum_eq hq (cutoff + 1)]
    have hden : q - 1 ≠ 0 := sub_ne_zero.mpr hq
    field_simp [hden]
    ring
  rw [InfoGeometry.Thermal.Hamiltonian.thermalState]
  change
    (∑ i : Fin (cutoff + 1),
        (InfoGeometry.Thermal.finiteOscillatorHamiltonian cutoff omega).gibbsWeight
          beta i * (i.val : ℝ)) = _
  simp_rw [InfoGeometry.Thermal.finiteOscillator_gibbsWeight_eq_geometric
    cutoff beta omega hβω]
  change
    (∑ i : Fin (cutoff + 1),
        (q ^ i.val / Z) * (i.val : ℝ)) = _
  have hsum :
      (∑ i : Fin (cutoff + 1), (q ^ i.val / Z) * (i.val : ℝ)) =
        ∑ n ∈ Finset.range (cutoff + 1), (q ^ n / Z) * (n : ℝ) :=
    Fin.sum_univ_eq_sum_range (fun n : ℕ => (q ^ n / Z) * (n : ℝ))
      (cutoff + 1)
  rw [hsum]
  have hmoment :
      (∑ n ∈ Finset.range (cutoff + 1), (q ^ n / Z) * (n : ℝ)) =
        (∑ n ∈ Finset.range (cutoff + 1), (n : ℝ) * q ^ n) / Z := by
    calc
      (∑ n ∈ Finset.range (cutoff + 1), (q ^ n / Z) * (n : ℝ)) =
          ∑ n ∈ Finset.range (cutoff + 1), ((n : ℝ) * q ^ n) / Z := by
        apply Finset.sum_congr rfl
        intro n hn
        ring
      _ = (∑ n ∈ Finset.range (cutoff + 1), (n : ℝ) * q ^ n) / Z :=
        by rw [← Finset.sum_div]
  rw [hmoment, hZ]

/-- As the cutoff grows, the finite oscillator occupation mean converges to
the first moment of the normalized geometric distribution. -/
theorem finiteOscillator_numberExpectation_tendsto_geometricMean
    (beta omega : ℝ) (hβω : 0 < beta * omega) :
    Filter.Tendsto
      (fun cutoff : ℕ =>
        (InfoGeometry.Thermal.finiteOscillatorHamiltonian cutoff omega).thermalState beta
          (InfoGeometry.Thermal.finiteOscillatorNumberObservable cutoff))
      Filter.atTop (nhds (Real.exp (-(beta * omega)) /
        (1 - Real.exp (-(beta * omega))))) := by
  let q := Real.exp (-(beta * omega))
  have hq0 : 0 ≤ q := le_of_lt (Real.exp_pos _)
  have hq1 : q < 1 := by
    dsimp [q]
    rw [Real.exp_lt_one_iff]
    linarith
  have hnorm : ‖q‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hq0]
    exact hq1
  have hnum := (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).tendsto_sum_nat
  have hnum' : Filter.Tendsto
      (fun cutoff : ℕ => ∑ n ∈ Finset.range (cutoff + 1), (n : ℝ) * q ^ n)
      Filter.atTop (nhds (q / (1 - q) ^ 2)) := by
    convert hnum.comp (Filter.tendsto_add_atTop_nat 1) using 1
    ext cutoff
    rfl
  have hden := (hasSum_geometric_of_lt_one hq0 hq1).tendsto_sum_nat
  have hden' : Filter.Tendsto
      (fun cutoff : ℕ => ∑ n ∈ Finset.range (cutoff + 1), q ^ n)
      Filter.atTop (nhds ((1 - q)⁻¹)) := by
    convert hden.comp (Filter.tendsto_add_atTop_nat 1) using 1
    ext cutoff
    rfl
  have hqden : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm (ne_of_lt hq1))
  have hden_ne : (1 - q)⁻¹ ≠ 0 := inv_ne_zero hqden
  have hratio := hnum'.div hden' hden_ne
  have hlimit : (q / (1 - q) ^ 2) / (1 - q)⁻¹ = q / (1 - q) := by
    field_simp [hqden]
  have hratio' : Filter.Tendsto
      (fun cutoff : ℕ =>
        (∑ n ∈ Finset.range (cutoff + 1), (n : ℝ) * q ^ n) /
          (∑ n ∈ Finset.range (cutoff + 1), q ^ n))
      Filter.atTop (nhds (q / (1 - q))) := by
    rw [← hlimit]
    convert hratio using 1
  apply Filter.Tendsto.congr' (Filter.Eventually.of_forall ?_) hratio'
  intro cutoff
  exact (finiteOscillator_numberExpectation_eq_geometric_ratio cutoff beta omega hβω).symm

/-- In the positive-temperature, positive-frequency regime, the cutoff
occupation mean converges to the repository's Bose--Einstein Planck factor. -/
theorem finiteOscillator_numberExpectation_tendsto_planckOccupationFactor
    (beta omega : ℝ) (hbeta : 0 < beta) (homega : 0 < omega) :
    Filter.Tendsto
      (fun cutoff : ℕ =>
        (InfoGeometry.Thermal.finiteOscillatorHamiltonian cutoff omega).thermalState beta
          (InfoGeometry.Thermal.finiteOscillatorNumberObservable cutoff))
      Filter.atTop (nhds (planckOccupationFactor beta omega)) := by
  have hβω : 0 < beta * omega := mul_pos hbeta homega
  have hgeom := finiteOscillator_numberExpectation_tendsto_geometricMean beta omega hβω
  let x := beta * omega
  have hcancel : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hden : 1 - Real.exp (-x) ≠ 0 := by
    have hlt : Real.exp (-x) < 1 := by
      rw [Real.exp_lt_one_iff]
      dsimp [x]
      linarith
    linarith
  have hden' : Real.exp x - 1 ≠ 0 := by
    have hgt : 1 < Real.exp x := by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.mpr (by dsimp [x]; linarith)
    linarith
  have hmean : Real.exp (-x) / (1 - Real.exp (-x)) =
      1 / (Real.exp x - 1) := by
    field_simp [hden, hden']
    nlinarith [hcancel]
  have htarget : Real.exp (-(beta * omega)) / (1 - Real.exp (-(beta * omega))) =
      planckOccupationFactor beta omega := by
    simpa [x, planckOccupationFactor] using hmean
  rw [← htarget]
  exact hgeom

/-- Restricting the scalar geometric weights to levels below the cutoff and
renormalizing gives exactly the finite oscillator Gibbs weights. -/
theorem finiteOscillator_gibbsWeight_eq_conditioned_geometric
    (cutoff : ℕ) (beta omega : ℝ) (hβω : 0 < beta * omega)
    (i : Fin (cutoff + 1)) :
    (InfoGeometry.Thermal.finiteOscillatorHamiltonian cutoff omega).gibbsWeight
        beta i =
      geometricLevelWeight (Real.exp (-(beta * omega))) i.val /
        (∑ j ∈ Finset.range (cutoff + 1),
          geometricLevelWeight (Real.exp (-(beta * omega))) j) := by
  let q := Real.exp (-(beta * omega))
  have hq0 : 0 ≤ q := le_of_lt (Real.exp_pos _)
  have hq1 : q < 1 := by
    dsimp [q]
    rw [Real.exp_lt_one_iff]
    linarith
  have hqne : q ≠ 1 := ne_of_lt hq1
  have hpow : q ^ (cutoff + 1) < 1 :=
    pow_lt_one₀ hq0 hq1 (Nat.succ_ne_zero cutoff)
  have hsum :
      (∑ j ∈ Finset.range (cutoff + 1), geometricLevelWeight q j) =
        1 - q ^ (cutoff + 1) := by
    change (∑ j ∈ Finset.range (cutoff + 1), (1 - q) * q ^ j) = _
    rw [← Finset.mul_sum, geom_sum_eq hqne (cutoff + 1)]
    have hden : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hqne)
    field_simp [hden]
    ring
  have hpowne : 1 - q ^ (cutoff + 1) ≠ 0 := ne_of_gt (by linarith)
  rw [InfoGeometry.Thermal.finiteOscillator_gibbsWeight_eq_geometric
    cutoff beta omega hβω i]
  change q ^ i.val / ((1 - q ^ (cutoff + 1)) / (1 - q)) =
    ((1 - q) * q ^ i.val) /
      (∑ j ∈ Finset.range (cutoff + 1), (1 - q) * q ^ j)
  have hden : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hqne)
  have hsum' :
      (∑ j ∈ Finset.range (cutoff + 1), (1 - q) * q ^ j) =
        1 - q ^ (cutoff + 1) := by
    simpa [geometricLevelWeight] using hsum
  rw [hsum']
  field_simp [hden, hpowne]

/-- The squared-weight sum of a finite oscillator Gibbs distribution is the
ratio of the squared geometric mass to the square of its normalizing mass. -/
theorem finiteOscillator_gibbsWeight_square_sum_eq_conditioned_geometric
    (cutoff : ℕ) (beta omega : ℝ) (hβω : 0 < beta * omega) :
    (∑ i : Fin (cutoff + 1),
      ((InfoGeometry.Thermal.finiteOscillatorHamiltonian cutoff omega).gibbsWeight
        beta i) ^ 2) =
      let q := Real.exp (-(beta * omega))
      (∑ n ∈ Finset.range (cutoff + 1), (geometricLevelWeight q n) ^ 2) /
        (∑ n ∈ Finset.range (cutoff + 1), geometricLevelWeight q n) ^ 2 := by
  let q := Real.exp (-(beta * omega))
  let Z := ∑ n ∈ Finset.range (cutoff + 1), geometricLevelWeight q n
  have hsum :
      (∑ i : Fin (cutoff + 1),
        ((InfoGeometry.Thermal.finiteOscillatorHamiltonian cutoff omega).gibbsWeight
          beta i) ^ 2) =
        ∑ n ∈ Finset.range (cutoff + 1),
          (geometricLevelWeight q n / Z) ^ 2 := by
    calc
      (∑ i : Fin (cutoff + 1),
          ((InfoGeometry.Thermal.finiteOscillatorHamiltonian cutoff omega).gibbsWeight
            beta i) ^ 2) =
          ∑ i : Fin (cutoff + 1),
            (geometricLevelWeight q i.val / Z) ^ 2 := by
              apply Finset.sum_congr rfl
              intro i hi
              rw [finiteOscillator_gibbsWeight_eq_conditioned_geometric
                cutoff beta omega hβω i]
      _ = ∑ n ∈ Finset.range (cutoff + 1),
            (geometricLevelWeight q n / Z) ^ 2 :=
          Fin.sum_univ_eq_sum_range
            (fun n : ℕ => (geometricLevelWeight q n / Z) ^ 2) (cutoff + 1)
  have hdiv :
      (∑ n ∈ Finset.range (cutoff + 1),
          (geometricLevelWeight q n / Z) ^ 2) =
        (∑ n ∈ Finset.range (cutoff + 1),
          (geometricLevelWeight q n) ^ 2) / Z ^ 2 := by
    calc
      (∑ n ∈ Finset.range (cutoff + 1),
          (geometricLevelWeight q n / Z) ^ 2) =
          ∑ n ∈ Finset.range (cutoff + 1),
            (geometricLevelWeight q n) ^ 2 / Z ^ 2 := by
              apply Finset.sum_congr rfl
              intro n hn
              rw [div_pow]
      _ = (∑ n ∈ Finset.range (cutoff + 1),
            (geometricLevelWeight q n) ^ 2) / Z ^ 2 := by
              rw [← Finset.sum_div]
  rw [hsum, hdiv]

/-- For the finite oscillator's diagonal density matrix, the squared Gibbs
weight sum is exactly the matrix trace of the density matrix square. -/
theorem finiteOscillator_densityMatrix_purity_eq_gibbsWeightSquares
    (cutoff : ℕ) (beta omega : ℝ) :
    (∑ i : Fin (cutoff + 1),
      ((InfoGeometry.Thermal.finiteOscillatorHamiltonian cutoff omega).gibbsWeight
        beta i) ^ 2) =
      Matrix.trace
        ((InfoGeometry.Thermal.finiteOscillatorHamiltonian cutoff omega).densityMatrix beta *
          (InfoGeometry.Thermal.finiteOscillatorHamiltonian cutoff omega).densityMatrix beta) := by
  simp [InfoGeometry.Thermal.Hamiltonian.densityMatrix, Matrix.trace, Matrix.diag,
    Matrix.diagonal, Matrix.mul_apply, pow_two]

/-- The diagonal Gibbs purity of the finite oscillator converges to the
scalar geometric purity already established for the untruncated weights. -/
theorem finiteOscillator_gibbsWeightPurity_tendsto_geometricPurity
    (beta omega : ℝ) (hβω : 0 < beta * omega) :
    Filter.Tendsto
      (fun cutoff : ℕ =>
        ∑ i : Fin (cutoff + 1),
          ((InfoGeometry.Thermal.finiteOscillatorHamiltonian cutoff omega).gibbsWeight
            beta i) ^ 2)
      Filter.atTop
      (nhds (∑' n : ℕ,
        (geometricLevelWeight (Real.exp (-(beta * omega))) n) ^ 2)) := by
  let q := Real.exp (-(beta * omega))
  have hq0 : 0 ≤ q := le_of_lt (Real.exp_pos _)
  have hq1 : q < 1 := by
    dsimp [q]
    rw [Real.exp_lt_one_iff]
    linarith
  have hqden : 1 - q ≠ 0 := by linarith
  have hmassHas : HasSum (fun n : ℕ => geometricLevelWeight q n) 1 := by
    have hgeom := hasSum_geometric_of_lt_one hq0 hq1
    convert hgeom.mul_left (1 - q) using 1
    · funext n
      rfl
    · field_simp [hqden]
  have hq2 : q ^ 2 < 1 := by nlinarith
  have hgeom2 := hasSum_geometric_of_lt_one (sq_nonneg q) hq2
  have hpow (n : ℕ) : (q ^ n) ^ 2 = (q ^ 2) ^ n := by
    rw [pow_two, ← mul_pow, pow_two]
  have hsqFun :
      (fun n : ℕ => (geometricLevelWeight q n) ^ 2) =
        fun n => (1 - q) ^ 2 * (q ^ 2) ^ n := by
    funext n
    simp only [geometricLevelWeight, mul_pow, hpow]
  have hden : 1 - q ^ 2 ≠ 0 := by nlinarith
  have hden' : 1 + q ≠ 0 := by positivity
  have hsqValue : (1 - q) ^ 2 * (1 - q ^ 2)⁻¹ = (1 - q) / (1 + q) := by
    field_simp [hden, hden']
    ring
  have hsqHas :
      HasSum (fun n : ℕ => (geometricLevelWeight q n) ^ 2)
        ((1 - q) / (1 + q)) := by
    rw [hsqFun, ← hsqValue]
    exact hgeom2.mul_left ((1 - q) ^ 2)
  have hmass := hmassHas.tendsto_sum_nat
  have hmass' : Filter.Tendsto
      (fun cutoff : ℕ =>
        ∑ n ∈ Finset.range (cutoff + 1), geometricLevelWeight q n)
      Filter.atTop (nhds 1) := by
    convert hmass.comp (Filter.tendsto_add_atTop_nat 1) using 1
    ext cutoff
    rfl
  have hsq := hsqHas.tendsto_sum_nat
  have hsq' : Filter.Tendsto
      (fun cutoff : ℕ =>
        ∑ n ∈ Finset.range (cutoff + 1), (geometricLevelWeight q n) ^ 2)
      Filter.atTop (nhds ((1 - q) / (1 + q))) := by
    convert hsq.comp (Filter.tendsto_add_atTop_nat 1) using 1
    ext cutoff
    rfl
  have hratio := hsq'.div (hmass'.pow 2) (by norm_num)
  have hratio' : Filter.Tendsto
      (fun cutoff : ℕ =>
        (∑ n ∈ Finset.range (cutoff + 1), (geometricLevelWeight q n) ^ 2) /
          (∑ n ∈ Finset.range (cutoff + 1), geometricLevelWeight q n) ^ 2)
      Filter.atTop (nhds ((1 - q) / (1 + q))) := by
    convert hratio using 1
    norm_num
  have hresult := Filter.Tendsto.congr'
    (Filter.Eventually.of_forall (fun cutoff =>
      (finiteOscillator_gibbsWeight_square_sum_eq_conditioned_geometric
        cutoff beta omega hβω).symm)) hratio'
  rw [← tsum_geometricLevelWeight_sq q hq0 hq1] at hresult
  simpa [q] using hresult

/-- At fixed occupation number, the Gibbs weight in a growing finite cutoff
converges to the corresponding scalar geometric weight. This is the precise
finite-cutoff limit; it does not assert convergence of density operators or
construct a limiting Fock representation. -/
theorem finiteOscillator_gibbsWeight_tendsto_geometricLevelWeight
    (i : ℕ) (beta omega : ℝ) (hβω : 0 < beta * omega) :
    Filter.Tendsto
      (fun N : ℕ =>
        (InfoGeometry.Thermal.finiteOscillatorHamiltonian (i + N) omega).gibbsWeight
          beta ⟨i, by omega⟩)
      Filter.atTop
      (nhds (geometricLevelWeight (Real.exp (-(beta * omega))) i)) := by
  let q := Real.exp (-(beta * omega))
  have hq0 : 0 ≤ q := le_of_lt (Real.exp_pos _)
  have hq1 : q < 1 := by
    dsimp [q]
    rw [Real.exp_lt_one_iff]
    linarith
  have hpow : Filter.Tendsto (fun N : ℕ => q ^ N) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
  have hshift_eq :
      (fun N : ℕ => q ^ (i + N + 1)) = fun N => q ^ i * (q ^ N * q) := by
    funext N
    rw [pow_add, pow_succ]
    ring
  have hshift :
      Filter.Tendsto (fun N : ℕ => q ^ (i + N + 1)) Filter.atTop (nhds 0) := by
    rw [hshift_eq]
    simpa using ((hpow.mul_const q).const_mul (q ^ i))
  have hden : Filter.Tendsto (fun N : ℕ => 1 - q ^ (i + N + 1))
      Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds.sub hshift)
  have hquot :
      Filter.Tendsto
        ((fun _ : ℕ => (1 - q) * q ^ i) /
          (fun N : ℕ => 1 - q ^ (i + N + 1)))
        Filter.atTop (nhds ((1 - q) * q ^ i)) := by
    have hconst :
        Filter.Tendsto (fun _ : ℕ => (1 - q) * q ^ i)
          Filter.atTop (nhds ((1 - q) * q ^ i)) := tendsto_const_nhds
    simpa using hconst.div hden one_ne_zero
  have heq : ∀ N : ℕ,
      (InfoGeometry.Thermal.finiteOscillatorHamiltonian (i + N) omega).gibbsWeight
          beta ⟨i, by omega⟩ =
        ((1 - q) * q ^ i) / (1 - q ^ (i + N + 1)) := by
    intro N
    rw [InfoGeometry.Thermal.finiteOscillator_gibbsWeight_eq_geometric
      (i + N) beta omega hβω ⟨i, by omega⟩]
    have hqne : q ≠ 1 := ne_of_lt hq1
    have hpowne : 1 - q ^ (i + N + 1) ≠ 0 := by
      apply ne_of_gt
      have hlt : q ^ (i + N + 1) < 1 :=
        pow_lt_one₀ hq0 hq1 (by omega)
      linarith
    have hqden : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hqne)
    have hqdenExp : 1 - Real.exp (-(beta * omega)) ≠ 0 := by
      simpa [q] using hqden
    have hpowneExp :
        1 - Real.exp (-(beta * omega)) ^ (i + N + 1) ≠ 0 := by
      simpa [q] using hpowne
    field_simp [hqdenExp, hpowneExp]
    ring
  have hlimit := Filter.Tendsto.congr'
    (Filter.Eventually.of_forall (fun N => (heq N).symm)) hquot
  simpa [geometricLevelWeight, q] using hlimit

/-! The finite cutoff trace result connects the finite density matrix to the
thermal rapidity formula, while retaining the finite-dimensional scope. -/

/-- The finite oscillator's matrix trace purity converges to the thermal
`sech (2r)` purity. This is a finite-dimensional density-matrix statement
followed by a scalar cutoff limit; it does not assert a continuum Fock
representation. -/
theorem finiteOscillator_densityMatrix_purity_tendsto_thermal
    (beta omega : ℝ) (hbeta : 0 < beta) (homega : 0 < omega) :
    Filter.Tendsto
      (fun cutoff : ℕ =>
        Matrix.trace
          ((InfoGeometry.Thermal.finiteOscillatorHamiltonian cutoff omega).densityMatrix beta *
            (InfoGeometry.Thermal.finiteOscillatorHamiltonian cutoff omega).densityMatrix beta))
      Filter.atTop
      (nhds ((Real.cosh
        (2 * thermalSqueezeRapidity beta omega))⁻¹)) := by
  have hβω : 0 < beta * omega := mul_pos hbeta homega
  have hlimit := finiteOscillator_gibbsWeightPurity_tendsto_geometricPurity
    beta omega hβω
  have htrace : Filter.Tendsto
      (fun cutoff : ℕ =>
        Matrix.trace
          ((InfoGeometry.Thermal.finiteOscillatorHamiltonian cutoff omega).densityMatrix beta *
            (InfoGeometry.Thermal.finiteOscillatorHamiltonian cutoff omega).densityMatrix beta))
      Filter.atTop
      (nhds (∑' n : ℕ,
        geometricLevelWeight (Real.exp (-(beta * omega))) n ^ 2)) :=
    Filter.Tendsto.congr'
      (Filter.Eventually.of_forall (fun cutoff =>
        (finiteOscillator_densityMatrix_purity_eq_gibbsWeightSquares
          cutoff beta omega))) hlimit
  rw [← thermalPairCreationAmplitude_sq_eq_boltzmann beta omega] at htrace
  rw [← thermalGeometricLevelWeight_purity beta omega hbeta homega]
  exact htrace

/-- Every finite oscillator Gibbs matrix has a positive, trace-one,
idempotent bipartite purification whose second-factor partial trace is the
original complexified Gibbs density. This applies the existing square-root
purification theorem to the concrete oscillator state. -/
theorem finiteOscillator_gibbs_has_purification
    (cutoff : ℕ) (beta omega : ℝ) :
    ∃ P : BipartiteOperator (cutoff + 1) (cutoff + 1),
      P.PosSemidef ∧ Matrix.trace P = 1 ∧ IsIdempotentElem P ∧
        partialTraceSecondOp P = finiteOscillatorComplexDensity cutoff beta omega := by
  let ρ := finiteOscillatorComplexDensity cutoff beta omega
  have hρ : ρ.PosSemidef := finiteOscillatorComplexDensity_posSemidef cutoff beta omega
  have htrace : Matrix.trace ρ = 1 := finiteOscillatorComplexDensity_trace cutoff beta omega
  refine ⟨amplitudeDensity (CFC.sqrt ρ), amplitudeDensity_posSemidef _, ?_, ?_, ?_⟩
  · exact (trace_sqrt_purification hρ).trans htrace
  · exact sqrt_purification_idempotent hρ htrace
  · exact partialTrace_sqrt_purification hρ

end InfoGeometry.Quantum.FiniteOscillatorGeometricTruncation
