/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Modular.ModularBernoulliTodd
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

set_option autoImplicit false

open scoped BigOperators Matrix

namespace InfoGeometry.Modular

noncomputable section

/-! ## 0. Scalar Algebraic Helpers & Non-Commutativity Witness -/

private lemma scalar_exprel_drazin {g : ℝ} (hg : g ≠ 0) :
    exprel g = g⁻¹ * (Real.exp g - 1) + (1 - g * g⁻¹) := by
  rw [exprel_of_ne_zero hg, mul_inv_cancel₀ hg]
  ring

private lemma scalar_dexpInv_drazin {g : ℝ} (hg : g ≠ 0) :
    dexpInv g = g * (Real.exp g - 1)⁻¹ + (1 - g * g⁻¹) := by
  simp only [dexpInv, exprel_of_ne_zero hg, inv_div, mul_inv_cancel₀ hg]
  ring

private lemma scalar_todd_drazin {g : ℝ} (hg : g ≠ 0) :
    todd g = Real.exp g * g * (Real.exp g - 1)⁻¹ + (1 - g * g⁻¹) := by
  simp only [todd, dexpInv, exprel_of_ne_zero hg, inv_div, mul_inv_cancel₀ hg]
  ring

private lemma scalar_bernoulli_eq_todd {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    dexpInv (Real.log p - Real.log q) * q⁻¹ =
      todd (Real.log p - Real.log q) * p⁻¹ := by
  unfold todd
  rw [Real.exp_sub, Real.exp_log hp, Real.exp_log hq]
  have hp_ne : p ≠ 0 := ne_of_gt hp
  have hq_ne : q ≠ 0 := ne_of_gt hq
  field_simp

private lemma scalar_kubo_mul_inv (q g : ℝ) (hq : q ≠ 0) :
    q * exprel g * (dexpInv g * q⁻¹) = 1 := by
  calc
    q * exprel g * (dexpInv g * q⁻¹)
        = (q * q⁻¹) * (exprel g * dexpInv g) := by ring
    _ = 1 := by rw [mul_inv_cancel₀ hq, exprel_mul_dexpInv, mul_one]

private lemma scalar_inv_mul_kubo (q g : ℝ) (hq : q ≠ 0) :
    (dexpInv g * q⁻¹) * (q * exprel g) = 1 := by
  calc
    (dexpInv g * q⁻¹) * (q * exprel g)
        = (q * q⁻¹) * (dexpInv g * exprel g) := by ring
    _ = 1 := by rw [mul_inv_cancel₀ hq, dexpInv_mul_exprel, mul_one]

/-- Concrete 2×2 real matrix witness confirming non-commutativity of the carrier. -/
def relModularWitnessA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0

/-- Second concrete 2×2 real matrix witness. -/
def relModularWitnessB : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => if i = 1 ∧ j = 0 then 1 else 0

theorem relModular_mat2_noncomm_witness :
    relModularWitnessA * relModularWitnessB ≠ relModularWitnessB * relModularWitnessA := by
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  simp [relModularWitnessA, relModularWitnessB, Matrix.mul_apply] at h00

/-! ## 1. Two-State Relative Modular Operators on `Mode ι = ι × ι` -/

/-- Superoperator mode index `ι × ι` representing left/right basis transitions `(i, j)`. -/
abbrev Mode (ι : Type*) := ι × ι

/-- Relative logarithmic modular gap `g_{ij} = log p_i - log q_j`. -/
def relGap {ι : Type*} (p q : ι → ℝ) (m : Mode ι) : ℝ :=
  Real.log (p m.1) - Real.log (q m.2)

/-- Diagonal relative modular generator `G = diag(log p_i - log q_j)`. -/
def relGenerator {ι : Type*} [DecidableEq ι] (p q : ι → ℝ) :
    Matrix (Mode ι) (Mode ι) ℝ :=
  Matrix.diagonal (relGap p q)

/-- Diagonal relative modular operator `Δ_{p|q} = diag(p_i / q_j) = exp(G)`. -/
def relDelta {ι : Type*} [DecidableEq ι] (p q : ι → ℝ) :
    Matrix (Mode ι) (Mode ι) ℝ :=
  Matrix.diagonal fun m => Real.exp (relGap p q m)

/-- Right multiplication state matrix `R_q = diag(q_j)` on `Mode ι`. -/
def rightWeightMatrix {ι : Type*} [DecidableEq ι] (q : ι → ℝ) :
    Matrix (Mode ι) (Mode ι) ℝ :=
  Matrix.diagonal fun m => q m.2

/-- Left multiplication state matrix `L_p = diag(p_i)` on `Mode ι`. -/
def leftWeightMatrix {ι : Type*} [DecidableEq ι] (p : ι → ℝ) :
    Matrix (Mode ι) (Mode ι) ℝ :=
  Matrix.diagonal fun m => p m.1

/-- Regularized modular response `exprel(G) = diag(exprel(g_{ij}))`. -/
def relExprelOperator {ι : Type*} [DecidableEq ι] (p q : ι → ℝ) :
    Matrix (Mode ι) (Mode ι) ℝ :=
  Matrix.diagonal fun m => exprel (relGap p q m)

/-- Inverse `dexp` / Bernoulli operator `exprel(G)⁻¹ = diag(dexpInv(g_{ij}))`. -/
def dexpInvOperator {ι : Type*} [DecidableEq ι] (p q : ι → ℝ) :
    Matrix (Mode ι) (Mode ι) ℝ :=
  Matrix.diagonal fun m => dexpInv (relGap p q m)

/-- Modular Todd operator `Td(G) = diag(todd(g_{ij}))`. -/
def toddOperator {ι : Type*} [DecidableEq ι] (p q : ι → ℝ) :
    Matrix (Mode ι) (Mode ι) ℝ :=
  Matrix.diagonal fun m => todd (relGap p q m)

/-- Relative Kubo–Mori susceptibility matrix `K_{p|q} = R_q * exprel(G)`. -/
def relKuboMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (p q : ι → ℝ) :
    Matrix (Mode ι) (Mode ι) ℝ :=
  rightWeightMatrix q * relExprelOperator p q

/-- Shared Drazin group-inverse of `relGenerator p q`. -/
def relGeneratorDrazin {ι : Type*} [DecidableEq ι] (p q : ι → ℝ) :
    Matrix (Mode ι) (Mode ι) ℝ :=
  Matrix.diagonal fun m => (relGap p q m)⁻¹

/-- Shared zero-frequency radical projector `Q = diag(if g_{ij} = 0 then 1 else 0)`. -/
def relRadProj {ι : Type*} [Fintype ι] [DecidableEq ι] (p q : ι → ℝ) :
    Matrix (Mode ι) (Mode ι) ℝ :=
  1 - relGenerator p q * relGeneratorDrazin p q

/-- Shared active-sector Drazin inverse `W = (Δ_{p|q} - I)^D`. -/
def relDeltaSubOneDrazin {ι : Type*} [DecidableEq ι] (p q : ι → ℝ) :
    Matrix (Mode ι) (Mode ι) ℝ :=
  Matrix.diagonal fun m => if relGap p q m = 0 then 0 else (Real.exp (relGap p q m) - 1)⁻¹

/-! ## 2. Exact Relative Drazin–Bernoulli–Todd Operator Identities -/

theorem relExprel_drazin {ι : Type*} [Fintype ι] [DecidableEq ι] (p q : ι → ℝ) :
    relExprelOperator p q =
      relGeneratorDrazin p q * (relDelta p q - 1) + relRadProj p q := by
  ext m₁ m₂
  by_cases hm : m₁ = m₂
  · subst hm
    simp only [relExprelOperator, relGeneratorDrazin, relDelta, relRadProj, relGenerator,
      Matrix.diagonal_apply_eq, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply_eq,
      Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hg : relGap p q m₁ = 0
    · simp [exprel, hg]
    · exact scalar_exprel_drazin hg
  · simp [relExprelOperator, relGeneratorDrazin, relDelta, relRadProj, relGenerator, hm]

theorem dexpInvOperator_drazin {ι : Type*} [Fintype ι] [DecidableEq ι] (p q : ι → ℝ) :
    dexpInvOperator p q =
      relGenerator p q * relDeltaSubOneDrazin p q + relRadProj p q := by
  ext m₁ m₂
  by_cases hm : m₁ = m₂
  · subst hm
    simp only [dexpInvOperator, relGenerator, relDeltaSubOneDrazin, relRadProj,
      relGeneratorDrazin, Matrix.diagonal_apply_eq, Matrix.add_apply, Matrix.sub_apply,
      Matrix.one_apply_eq, Matrix.diagonal_mul]
    by_cases hg : relGap p q m₁ = 0
    · simp [dexpInv, exprel, hg]
    · rw [ite_eq_right hg]
      exact scalar_dexpInv_drazin hg
  · simp [dexpInvOperator, relGenerator, relDeltaSubOneDrazin, relRadProj, relGeneratorDrazin, hm]

theorem toddOperator_drazin {ι : Type*} [Fintype ι] [DecidableEq ι] (p q : ι → ℝ) :
    toddOperator p q =
      relDelta p q * relGenerator p q * relDeltaSubOneDrazin p q + relRadProj p q := by
  ext m₁ m₂
  by_cases hm : m₁ = m₂
  · subst hm
    simp only [toddOperator, relDelta, relGenerator, relDeltaSubOneDrazin, relRadProj,
      relGeneratorDrazin, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq,
      Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply_eq]
    by_cases hg : relGap p q m₁ = 0
    · simp [todd, dexpInv, exprel, hg]
    · rw [ite_eq_right hg]
      exact scalar_todd_drazin hg
  · simp [toddOperator, relDelta, relGenerator, relDeltaSubOneDrazin, relRadProj,
      relGeneratorDrazin, hm]

/-- Certified two-sided inversion of `relKuboMatrix` via both right-Bernoulli (`dexpInv * R_q⁻¹`)
    and left-Todd (`Td * L_p⁻¹`) factorizations. -/
theorem relKuboMatrix_certified_inverses {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p q : ι → ℝ} (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) :
    let Rinv := Matrix.diagonal fun m : Mode ι => (q m.2)⁻¹
    let Linv := Matrix.diagonal fun m : Mode ι => (p m.1)⁻¹
    dexpInvOperator p q * Rinv = toddOperator p q * Linv ∧
      relKuboMatrix p q * (dexpInvOperator p q * Rinv) = 1 ∧
      (toddOperator p q * Linv) * relKuboMatrix p q = 1 := by
  dsimp only
  have heq :
      (dexpInvOperator p q * Matrix.diagonal fun m : Mode ι => (q m.2)⁻¹) =
        toddOperator p q * Matrix.diagonal fun m : Mode ι => (p m.1)⁻¹ := by
    ext m₁ m₂
    by_cases hm : m₁ = m₂
    · subst hm
      simp only [dexpInvOperator, toddOperator, Matrix.diagonal_mul, Matrix.diagonal_apply_eq]
      exact scalar_bernoulli_eq_todd (hp m₁.1) (hq m₁.2)
    · simp [dexpInvOperator, toddOperator, hm]
  refine ⟨heq, ?_, ?_⟩
  · ext m₁ m₂
    by_cases hm : m₁ = m₂
    · subst hm
      simp only [relKuboMatrix, rightWeightMatrix, relExprelOperator, dexpInvOperator,
        Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      exact scalar_kubo_mul_inv (q m₁.2) (relGap p q m₁) (ne_of_gt (hq m₁.2))
    · simp [relKuboMatrix, rightWeightMatrix, relExprelOperator, dexpInvOperator, hm]
  · rw [← heq]
    ext m₁ m₂
    by_cases hm : m₁ = m₂
    · subst hm
      simp only [relKuboMatrix, rightWeightMatrix, relExprelOperator, dexpInvOperator,
        Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      exact scalar_inv_mul_kubo (q m₁.2) (relGap p q m₁) (ne_of_gt (hq m₁.2))
    · simp [relKuboMatrix, rightWeightMatrix, relExprelOperator, dexpInvOperator, hm]

/-! ## 3. Arbitrary-Index Nonsemisimple Drazin–Bernoulli–Todd Splitting (`(G Q)^k = 0`) -/

/-- Certified arbitrary-index (`k ≥ 1`) Drazin modular splitting datum in any associative `ℚ`-algebra. -/
structure ArbitraryIndexDrazin (A : Type*) [Ring A] [Algebra ℚ A] where
  G : A
  GD : A
  expG : A
  W : A
  k : ℕ
  hk : 1 ≤ k
  comm_GD : G * GD = GD * G
  drazin_GD : GD * G * GD = GD
  nilpotent_rad : (G * (1 - G * GD)) ^ k = 0
  comm_exp : G * expG = expG * G
  comm_GD_exp : GD * expG = expG * GD
  active_W_left : (expG - 1) * W = G * GD
  active_W_right : W * (expG - 1) = G * GD
  W_ker_left : (1 - G * GD) * W = 0
  W_ker_right : W * (1 - G * GD) = 0
  exp_on_rad : expG * (1 - G * GD) = nilpotentExp (G * (1 - G * GD)) k

namespace ArbitraryIndexDrazin

variable {A : Type*} [Ring A] [Algebra ℚ A] (d : ArbitraryIndexDrazin A)

/-- Active-sector Drazin spectral projector `P = G G^D`. -/
def activeProj : A := d.G * d.GD

/-- Radical Drazin spectral projector `Q = 1 - G G^D`. -/
def radProj : A := 1 - d.activeProj

/-- Nilpotent radical generator `N = G Q` satisfying `N ^ k = 0`. -/
def radGen : A := d.G * d.radProj

theorem activeProj_idempotent : d.activeProj * d.activeProj = d.activeProj := by
  unfold activeProj
  calc
    (d.G * d.GD) * (d.G * d.GD)
        = d.G * ((d.GD * d.G) * d.GD) := by simp only [mul_assoc]
    _ = d.G * d.GD := by rw [d.drazin_GD]

theorem radProj_idempotent : d.radProj * d.radProj = d.radProj := by
  unfold radProj
  calc
    (1 - d.activeProj) * (1 - d.activeProj)
        = 1 - d.activeProj - d.activeProj + d.activeProj * d.activeProj := by noncomm_ring
    _ = 1 - d.activeProj := by rw [d.activeProj_idempotent]; noncomm_ring

theorem activeProj_mul_radProj : d.activeProj * d.radProj = 0 := by
  unfold radProj
  rw [mul_sub, mul_one, d.activeProj_idempotent, sub_self]

theorem radProj_mul_activeProj : d.radProj * d.activeProj = 0 := by
  unfold radProj
  rw [sub_mul, one_mul, d.activeProj_idempotent, sub_self]

theorem activeProj_add_radProj : d.activeProj + d.radProj = 1 :=
  add_sub_cancel _ _

theorem comm_G_activeProj : d.G * d.activeProj = d.activeProj * d.G := by
  unfold activeProj
  calc
    d.G * (d.G * d.GD) = d.G * (d.GD * d.G) := by rw [d.comm_GD]
    _ = (d.G * d.GD) * d.G := by rw [← mul_assoc]

theorem comm_G_radProj : d.G * d.radProj = d.radProj * d.G := by
  unfold radProj
  rw [mul_sub, sub_mul, mul_one, one_mul, d.comm_G_activeProj]

theorem comm_GD_activeProj : d.GD * d.activeProj = d.activeProj * d.GD := by
  unfold activeProj
  calc
    d.GD * (d.G * d.GD) = (d.GD * d.G) * d.GD := by rw [← mul_assoc]
    _ = (d.G * d.GD) * d.GD := by rw [← d.comm_GD]

theorem comm_GD_radProj : d.GD * d.radProj = d.radProj * d.GD := by
  unfold radProj
  rw [mul_sub, sub_mul, mul_one, one_mul, d.comm_GD_activeProj]

theorem GD_mul_radProj : d.GD * d.radProj = 0 := by
  unfold radProj activeProj
  calc
    d.GD * (1 - d.G * d.GD) = d.GD - d.GD * d.G * d.GD := by noncomm_ring
    _ = 0 := by rw [d.drazin_GD, sub_self]

theorem radProj_mul_GD : d.radProj * d.GD = 0 := by
  rw [← d.comm_GD_radProj, d.GD_mul_radProj]

theorem comm_activeProj_exp : d.activeProj * d.expG = d.expG * d.activeProj := by
  unfold activeProj
  calc
    (d.G * d.GD) * d.expG = d.G * (d.GD * d.expG) := by rw [mul_assoc]
    _ = d.G * (d.expG * d.GD) := by rw [d.comm_GD_exp]
    _ = (d.G * d.expG) * d.GD := by rw [← mul_assoc]
    _ = (d.expG * d.G) * d.GD := by rw [d.comm_exp]
    _ = d.expG * (d.G * d.GD) := by rw [mul_assoc]

theorem comm_radProj_exp : d.radProj * d.expG = d.expG * d.radProj := by
  unfold radProj
  rw [sub_mul, mul_sub, one_mul, mul_one, d.comm_activeProj_exp]

theorem radGen_nilpotent : d.radGen ^ d.k = 0 :=
  d.nilpotent_rad

theorem radGen_mul_radProj : d.radGen * d.radProj = d.radGen := by
  unfold radGen
  rw [mul_assoc, d.radProj_idempotent]

theorem radProj_mul_radGen : d.radProj * d.radGen = d.radGen := by
  unfold radGen
  rw [← mul_assoc, ← d.comm_G_radProj, mul_assoc, d.radProj_idempotent]

theorem radGen_mul_activeProj : d.radGen * d.activeProj = 0 := by
  unfold radGen
  rw [mul_assoc, d.radProj_mul_activeProj, mul_zero]

theorem activeProj_mul_radGen : d.activeProj * d.radGen = 0 := by
  unfold radGen
  rw [← mul_assoc, ← d.comm_G_activeProj, mul_assoc, d.activeProj_mul_radProj, mul_zero]

theorem radGen_pow_mul_radProj (j : ℕ) : d.radGen ^ j * d.radProj = d.radProj * d.radGen ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc
      d.radGen ^ (j + 1) * d.radProj = d.radGen ^ j * (d.radGen * d.radProj) := by
          rw [pow_succ, mul_assoc]
      _ = d.radGen ^ j * (d.radProj * d.radGen) := by
          rw [d.radGen_mul_radProj, d.radProj_mul_radGen]
      _ = (d.radGen ^ j * d.radProj) * d.radGen := by rw [← mul_assoc]
      _ = (d.radProj * d.radGen ^ j) * d.radGen := by rw [ih]
      _ = d.radProj * d.radGen ^ (j + 1) := by rw [mul_assoc, ← pow_succ]

lemma radProj_mul_nilpotentPoly (a : ℕ → ℚ) :
    d.radProj * (∑ j ∈ Finset.range d.k, algebraMap ℚ A (a j) * d.radGen ^ j) =
      (∑ j ∈ Finset.range d.k, algebraMap ℚ A (a j) * d.radGen ^ j) * d.radProj := by
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  calc
    d.radProj * (algebraMap ℚ A (a j) * d.radGen ^ j)
        = (d.radProj * algebraMap ℚ A (a j)) * d.radGen ^ j := by rw [← mul_assoc]
    _ = (algebraMap ℚ A (a j) * d.radProj) * d.radGen ^ j := by rw [Algebra.commutes]
    _ = algebraMap ℚ A (a j) * (d.radProj * d.radGen ^ j) := by rw [mul_assoc]
    _ = algebraMap ℚ A (a j) * (d.radGen ^ j * d.radProj) := by rw [← d.radGen_pow_mul_radProj j]
    _ = (algebraMap ℚ A (a j) * d.radGen ^ j) * d.radProj := by rw [← mul_assoc]

lemma activeProj_mul_nilpotentPoly_eq_zero (a : ℕ → ℚ) :
    d.activeProj * (∑ j ∈ Finset.range d.k, algebraMap ℚ A (a j) * d.radGen ^ j) * d.radProj = 0 := by
  rw [mul_assoc, ← d.radProj_mul_nilpotentPoly a]
  calc
    d.activeProj * (d.radProj * (∑ j ∈ Finset.range d.k, algebraMap ℚ A (a j) * d.radGen ^ j))
        = (d.activeProj * d.radProj) * (∑ j ∈ Finset.range d.k, algebraMap ℚ A (a j) * d.radGen ^ j) := by
            rw [← mul_assoc]
    _ = 0 := by rw [d.activeProj_mul_radProj, zero_mul]

/-- Total arbitrary-index regularized response `exprel(G) = G^D (e^G - 1) + exprel(N) Q`. -/
def totalExprel : A :=
  d.GD * (d.expG - 1) + nilpotentExprel d.radGen d.k * d.radProj

/-- Total arbitrary-index Bernoulli operator `dexp⁻¹(G) = G W + dexp⁻¹(N) Q`. -/
def totalBernoulli : A :=
  d.G * d.W + nilpotentBernoulli d.radGen d.k * d.radProj

/-- Total arbitrary-index Todd operator `Td(G) = e^G G W + Td(N) Q`. -/
def totalTodd : A :=
  d.expG * d.G * d.W + nilpotentTodd d.radGen d.k * d.radProj

/-- Fundamental arbitrary-index generator equation `G * exprel(G) = e^G - 1`. -/
theorem mul_totalExprel : d.G * d.totalExprel = d.expG - 1 := by
  unfold totalExprel
  have hcommP : d.activeProj * (d.expG - 1) = (d.expG - 1) * d.activeProj := by
    rw [mul_sub, sub_mul, d.comm_activeProj_exp, mul_one, one_mul]
  have hact : d.G * (d.GD * (d.expG - 1)) = (d.expG - 1) * d.activeProj := by
    rw [← mul_assoc]
    exact hcommP
  have hrad : d.G * (nilpotentExprel d.radGen d.k * d.radProj) =
      (d.expG - 1) * d.radProj := by
    have hG_poly :
        d.G * (nilpotentExprel d.radGen d.k * d.radProj) =
          d.radGen * nilpotentExprel d.radGen d.k * d.radProj := by
      have hcomm : d.radProj * nilpotentExprel d.radGen d.k =
          nilpotentExprel d.radGen d.k * d.radProj :=
        d.radProj_mul_nilpotentPoly (fun j => 1 / ((j + 1).factorial : ℚ))
      calc
        d.G * (nilpotentExprel d.radGen d.k * d.radProj)
            = d.G * (d.radProj * nilpotentExprel d.radGen d.k) := by rw [← hcomm]
        _ = d.radGen * nilpotentExprel d.radGen d.k := by unfold radGen; rw [← mul_assoc]
        _ = d.radGen * (nilpotentExprel d.radGen d.k * d.radProj) := by
              rw [← hcomm, ← mul_assoc, d.radGen_mul_radProj]
        _ = d.radGen * nilpotentExprel d.radGen d.k * d.radProj := by rw [mul_assoc]
    rw [hG_poly, nilpotent_mul_exprel d.radGen d.hk d.radGen_nilpotent, sub_mul, one_mul]
    have hexp_rad : d.expG * d.radProj = nilpotentExp d.radGen d.k := d.exp_on_rad
    calc
      nilpotentExp d.radGen d.k * d.radProj - d.radProj
          = (d.expG * d.radProj) * d.radProj - d.radProj := by rw [← hexp_rad]
      _ = d.expG * d.radProj - d.radProj := by rw [mul_assoc, d.radProj_idempotent]
      _ = (d.expG - 1) * d.radProj := by rw [sub_mul, one_mul]
  rw [mul_add, hact, hrad, ← mul_add, d.activeProj_add_radProj, mul_one]

/-- Exact two-sided inversion `totalExprel * totalBernoulli = 1` for arbitrary index `k ≥ 1`. -/
theorem totalExprel_mul_totalBernoulli : d.totalExprel * d.totalBernoulli = 1 := by
  unfold totalExprel totalBernoulli
  have hcomm1 : (d.expG - 1) * d.G = d.G * (d.expG - 1) := by
    rw [sub_mul, mul_sub, d.comm_exp, one_mul, mul_one]
  have hAA : (d.GD * (d.expG - 1)) * (d.G * d.W) = d.activeProj := by
    calc
      (d.GD * (d.expG - 1)) * (d.G * d.W)
          = d.GD * ((d.expG - 1) * d.G) * d.W := by simp only [mul_assoc]
      _ = (d.GD * d.G) * ((d.expG - 1) * d.W) := by rw [hcomm1]; simp only [mul_assoc]
      _ = d.activeProj * d.activeProj := by rw [← d.comm_GD, d.active_W_left]; rfl
      _ = d.activeProj := d.activeProj_idempotent
  have hAR : (d.GD * (d.expG - 1)) * (nilpotentBernoulli d.radGen d.k * d.radProj) = 0 := by
    have hcommB : d.radProj * nilpotentBernoulli d.radGen d.k =
        nilpotentBernoulli d.radGen d.k * d.radProj :=
      d.radProj_mul_nilpotentPoly (fun j => bernoulli j / (j.factorial : ℚ))
    calc
      (d.GD * (d.expG - 1)) * (nilpotentBernoulli d.radGen d.k * d.radProj)
          = (d.GD * (d.expG - 1)) * (d.radProj * nilpotentBernoulli d.radGen d.k) := by
              rw [← hcommB]
      _ = ((d.GD * (d.expG - 1)) * d.radProj) * nilpotentBernoulli d.radGen d.k := by
              rw [← mul_assoc]
      _ = (d.GD * (d.radProj * (d.expG - 1))) * nilpotentBernoulli d.radGen d.k := by
              have hc : (d.expG - 1) * d.radProj = d.radProj * (d.expG - 1) := by
                rw [sub_mul, mul_sub, d.comm_radProj_exp, one_mul, mul_one]
              rw [mul_assoc d.GD (d.expG - 1) d.radProj, hc]
      _ = ((d.GD * d.radProj) * (d.expG - 1)) * nilpotentBernoulli d.radGen d.k := by
              rw [← mul_assoc]
      _ = 0 := by rw [d.GD_mul_radProj, zero_mul, zero_mul]
  have hRA : (nilpotentExprel d.radGen d.k * d.radProj) * (d.G * d.W) = 0 := by
    have hQW : d.radProj * d.W = 0 := d.W_ker_left
    calc
      (nilpotentExprel d.radGen d.k * d.radProj) * (d.G * d.W)
          = nilpotentExprel d.radGen d.k * ((d.radProj * d.G) * d.W) := by simp only [mul_assoc]
      _ = nilpotentExprel d.radGen d.k * (d.G * (d.radProj * d.W)) := by
            rw [← d.comm_G_radProj]; simp only [mul_assoc]
      _ = 0 := by rw [hQW, mul_zero, mul_zero]
  have hRR :
      (nilpotentExprel d.radGen d.k * d.radProj) *
          (nilpotentBernoulli d.radGen d.k * d.radProj) = d.radProj := by
    have hcommB : d.radProj * nilpotentBernoulli d.radGen d.k =
        nilpotentBernoulli d.radGen d.k * d.radProj :=
      d.radProj_mul_nilpotentPoly (fun j => bernoulli j / (j.factorial : ℚ))
    calc
      (nilpotentExprel d.radGen d.k * d.radProj) *
          (nilpotentBernoulli d.radGen d.k * d.radProj)
          = nilpotentExprel d.radGen d.k *
              ((d.radProj * nilpotentBernoulli d.radGen d.k) * d.radProj) := by
                simp only [mul_assoc]
      _ = nilpotentExprel d.radGen d.k *
              (nilpotentBernoulli d.radGen d.k * (d.radProj * d.radProj)) := by
                rw [hcommB, mul_assoc]
      _ = (nilpotentExprel d.radGen d.k * nilpotentBernoulli d.radGen d.k) * d.radProj := by
                rw [d.radProj_idempotent, ← mul_assoc]
      _ = d.radProj := by
                rw [nilpotentExprel_mul_bernoulli d.radGen d.hk d.radGen_nilpotent, one_mul]
  rw [add_mul, mul_add, mul_add, hAA, hAR, hRA, hRR, add_zero, zero_add, d.activeProj_add_radProj]

/-- Exact two-sided inversion `totalBernoulli * totalExprel = 1` for arbitrary index `k ≥ 1`. -/
theorem totalBernoulli_mul_totalExprel : d.totalBernoulli * d.totalExprel = 1 := by
  unfold totalExprel totalBernoulli
  have hcomm2 : d.GD * (d.expG - 1) = (d.expG - 1) * d.GD := by
    rw [mul_sub, sub_mul, d.comm_GD_exp, mul_one, one_mul]
  have hAA : (d.G * d.W) * (d.GD * (d.expG - 1)) = d.activeProj := by
    calc
      (d.G * d.W) * (d.GD * (d.expG - 1))
          = (d.G * d.W) * ((d.expG - 1) * d.GD) := by rw [hcomm2]
      _ = (d.G * (d.W * (d.expG - 1))) * d.GD := by simp only [mul_assoc]
      _ = (d.G * d.activeProj) * d.GD := by rw [d.active_W_right]; rfl
      _ = (d.activeProj * d.G) * d.GD := by rw [d.comm_G_activeProj]
      _ = d.activeProj * d.activeProj := by simp only [mul_assoc]; rfl
      _ = d.activeProj := d.activeProj_idempotent
  have hAR : (d.G * d.W) * (nilpotentExprel d.radGen d.k * d.radProj) = 0 := by
    have hWQ : d.W * d.radProj = 0 := d.W_ker_right
    have hcommE : d.radProj * nilpotentExprel d.radGen d.k =
        nilpotentExprel d.radGen d.k * d.radProj :=
      d.radProj_mul_nilpotentPoly (fun j => 1 / ((j + 1).factorial : ℚ))
    calc
      (d.G * d.W) * (nilpotentExprel d.radGen d.k * d.radProj)
          = (d.G * d.W) * (d.radProj * nilpotentExprel d.radGen d.k) := by rw [← hcommE]
      _ = (d.G * (d.W * d.radProj)) * nilpotentExprel d.radGen d.k := by simp only [mul_assoc]
      _ = 0 := by rw [hWQ, mul_zero, zero_mul]
  have hRA : (nilpotentBernoulli d.radGen d.k * d.radProj) * (d.GD * (d.expG - 1)) = 0 := by
    calc
      (nilpotentBernoulli d.radGen d.k * d.radProj) * (d.GD * (d.expG - 1))
          = nilpotentBernoulli d.radGen d.k * ((d.radProj * d.GD) * (d.expG - 1)) := by
              simp only [mul_assoc]
      _ = 0 := by rw [d.radProj_mul_GD, zero_mul, mul_zero]
  have hRR :
      (nilpotentBernoulli d.radGen d.k * d.radProj) *
          (nilpotentExprel d.radGen d.k * d.radProj) = d.radProj := by
    have hcommE : d.radProj * nilpotentExprel d.radGen d.k =
        nilpotentExprel d.radGen d.k * d.radProj :=
      d.radProj_mul_nilpotentPoly (fun j => 1 / ((j + 1).factorial : ℚ))
    calc
      (nilpotentBernoulli d.radGen d.k * d.radProj) *
          (nilpotentExprel d.radGen d.k * d.radProj)
          = nilpotentBernoulli d.radGen d.k *
              ((d.radProj * nilpotentExprel d.radGen d.k) * d.radProj) := by
                simp only [mul_assoc]
      _ = nilpotentBernoulli d.radGen d.k *
              (nilpotentExprel d.radGen d.k * (d.radProj * d.radProj)) := by
                rw [hcommE, mul_assoc]
      _ = (nilpotentBernoulli d.radGen d.k * nilpotentExprel d.radGen d.k) * d.radProj := by
                rw [d.radProj_idempotent, ← mul_assoc]
      _ = d.radProj := by
                rw [nilpotentBernoulli_mul_exprel d.radGen d.hk d.radGen_nilpotent, one_mul]
  rw [add_mul, mul_add, mul_add, hAA, hAR, hRA, hRR, add_zero, zero_add, d.activeProj_add_radProj]

/-- Arbitrary-index Todd–Bernoulli defect `totalTodd - totalBernoulli = G` (`k ≥ 2`). -/
theorem totalTodd_sub_totalBernoulli (hk2 : 2 ≤ d.k) :
    d.totalTodd - d.totalBernoulli = d.G := by
  unfold totalTodd totalBernoulli
  have hcomm1 : (d.expG - 1) * d.G = d.G * (d.expG - 1) := by
    rw [sub_mul, mul_sub, d.comm_exp, one_mul, mul_one]
  have hact : d.expG * d.G * d.W - d.G * d.W = d.G * d.activeProj := by
    calc
      d.expG * d.G * d.W - d.G * d.W = ((d.expG - 1) * d.G) * d.W := by noncomm_ring
      _ = (d.G * (d.expG - 1)) * d.W := by rw [hcomm1]
      _ = d.G * ((d.expG - 1) * d.W) := by rw [mul_assoc]
      _ = d.G * d.activeProj := by rw [d.active_W_left]; rfl
  have hrad :
      nilpotentTodd d.radGen d.k * d.radProj -
          nilpotentBernoulli d.radGen d.k * d.radProj = d.G * d.radProj := by
    rw [← sub_mul, nilpotentTodd_sub_bernoulli d.radGen hk2, d.radGen_mul_radProj]
    rfl
  calc
    (d.expG * d.G * d.W + nilpotentTodd d.radGen d.k * d.radProj) -
        (d.G * d.W + nilpotentBernoulli d.radGen d.k * d.radProj)
        = (d.expG * d.G * d.W - d.G * d.W) +
            (nilpotentTodd d.radGen d.k * d.radProj -
              nilpotentBernoulli d.radGen d.k * d.radProj) := by abel
    _ = d.G * d.activeProj + d.G * d.radProj := by rw [hact, hrad]
    _ = d.G * (d.activeProj + d.radProj) := by rw [← mul_add]
    _ = d.G := by rw [d.activeProj_add_radProj, mul_one]

end ArbitraryIndexDrazin

end

end InfoGeometry.Modular
