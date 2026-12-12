/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Core.PeirceCompressionDefect
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-!
# Equitable Pairing Quotients, Four-Way Peirce Defect Closure, and Variational Bounds

Formalizes adaptive invariant cell quotients for finite pairing Hamiltonians and connects
their closure directly to `PeirceCompressionDefect` and full-space Rayleigh certificates:

1. `cellSize`, `liftMat`, `avgMat`, `cellProj`, `redMat`: cell lifting/averaging operators
   satisfying `L U = 1`, `P^2 = P`, and `Pᵀ = P`.
2. `equitable_pow`, `equitable_eigenvector_lift`, `forced_split`: exact invariance
   `H^k U = U B^k`, eigenvector lifting, and forced transition-signature cell refinement.
3. Four-way Peirce equivalence for symmetric `H`:
   `equitable_iff_leakage_zero`, `leakage_zero_iff_peirce_defect_zero`, `leakage_zero_iff_commute`
   (`H U = U (L H U) ↔ (1 - P) H P = 0 ↔ P H^2 P - (P H P)^2 = 0 ↔ P H = H P`).
4. `weighted_square_identity`, `rayleigh_lower_bound`, `rayleigh_upper_bound`,
   `reduced_energy_certificate`: full-space Perron–Frobenius variational ground-energy
   bounds lifted from positive reduced cell vectors.
-/

noncomputable section

namespace InfoGeometry.Nuclear.EquitablePairingCertificate

open scoped BigOperators Matrix
open InfoGeometry.Core.PeirceCompressionDefect

set_option autoImplicit false

section EquitableReduction

variable {X C : Type*} [Fintype X] [DecidableEq X] [Fintype C] [DecidableEq C]

/-- Cardinality of microscopic configurations in collective cell `a`. -/
def cellSize (f : X → C) (a : C) : ℝ :=
  ∑ i : X, if f i = a then 1 else 0

/-- Cell lifting matrix `U_{i a} = 1_{f(i) = a}`. -/
def liftMat (f : X → C) : Matrix X C ℝ :=
  fun i a => if f i = a then 1 else 0

/-- Cell averaging matrix `L_{a i} = 1_{f(i) = a} / |cell a|`. -/
def avgMat (f : X → C) : Matrix C X ℝ :=
  fun a i => if f i = a then (cellSize f a)⁻¹ else 0

/-- Orthogonal Peirce cell projection `P = U L`. -/
def cellProj (f : X → C) : Matrix X X ℝ :=
  liftMat f * avgMat f

/-- Reduced collective operator `B = L H U`. -/
def redMat (f : X → C) (H : Matrix X X ℝ) : Matrix C C ℝ :=
  avgMat f * H * liftMat f

omit [Fintype X] [DecidableEq X] in
theorem liftMat_mulVec_apply (f : X → C) (w : C → ℝ) (i : X) :
    (liftMat f).mulVec w i = w (f i) := by
  simp [Matrix.mulVec, dotProduct, liftMat]

omit [Fintype X] [DecidableEq X] in
theorem liftMat_mulVec_injective (f : X → C) (hne : ∀ a : C, ∃ i : X, f i = a) :
    Function.Injective (liftMat f).mulVec := by
  intro w₁ w₂ h
  ext a
  obtain ⟨i, rfl⟩ := hne a
  have hi := congrFun h i
  simpa [liftMat_mulVec_apply] using hi

omit [DecidableEq X] [Fintype C] in
theorem nonempty_cell_pos (f : X → C) (hne : ∀ a : C, ∃ i : X, f i = a) (a : C) :
    0 < cellSize f a := by
  obtain ⟨i, hi⟩ := hne a
  unfold cellSize
  have h1 : (0 : ℝ) < if f i = a then 1 else 0 := by simp [hi]
  have hle : (if f i = a then (1 : ℝ) else 0) ≤
      ∑ j : X, if f j = a then (1 : ℝ) else 0 :=
    Finset.single_le_sum (f := fun j : X => if f j = a then (1 : ℝ) else 0)
      (fun j _ => by split_ifs <;> norm_num) (Finset.mem_univ i)
  linarith

omit [DecidableEq X] [Fintype C] in
theorem avgMat_mul_liftMat (f : X → C) (hne : ∀ a : C, 0 < cellSize f a) :
    avgMat f * liftMat f = 1 := by
  ext a b
  simp only [Matrix.mul_apply, avgMat, liftMat, Matrix.one_apply]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    have hsum : (∑ i : X, (if f i = a then (cellSize f a)⁻¹ else 0) * if f i = a then 1 else 0) =
        (∑ i : X, if f i = a then (1 : ℝ) else 0) * (cellSize f a)⁻¹ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : f i = a <;> simp [hi]
    rw [hsum]
    change cellSize f a * (cellSize f a)⁻¹ = 1
    exact mul_inv_cancel₀ (hne a).ne'
  · simp only [hab, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hia : f i = a
    · simp only [hia, hab, ↓reduceIte, mul_zero]
    · simp only [hia, ↓reduceIte, zero_mul]

omit [DecidableEq X] in
theorem cellProj_apply (f : X → C) (i j : X) :
    cellProj f i j = if f i = f j then (cellSize f (f i))⁻¹ else 0 := by
  simp only [cellProj, Matrix.mul_apply, liftMat, avgMat]
  by_cases hij : f i = f j
  · simp only [hij, ↓reduceIte]
    rw [Finset.sum_eq_single (f j)]
    · simp
    · intro a _ hne
      have ha : f j ≠ a := Ne.symm hne
      simp [ha]
    · simp
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases hi : f i = a
    · have hj : f j ≠ a := fun h => hij (hi.trans h.symm)
      simp [hi, hj]
    · simp [hi]

omit [DecidableEq X] in
theorem cellProj_isSymm (f : X → C) : (cellProj f)ᵀ = cellProj f := by
  ext i j
  rw [Matrix.transpose_apply, cellProj_apply, cellProj_apply]
  by_cases hij : f i = f j
  · simp only [hij, ↓reduceIte]
  · simp only [hij, Ne.symm hij, ↓reduceIte]

omit [DecidableEq X] in
theorem cellProj_idempotent (f : X → C) (hne : ∀ a : C, 0 < cellSize f a) :
    cellProj f * cellProj f = cellProj f := by
  calc
    cellProj f * cellProj f = liftMat f * (avgMat f * liftMat f) * avgMat f := by
      simp only [cellProj, Matrix.mul_assoc]
    _ = liftMat f * avgMat f := by rw [avgMat_mul_liftMat f hne, Matrix.mul_one]
    _ = cellProj f := rfl

theorem equitable_pow (f : X → C) (H : Matrix X X ℝ) (B : Matrix C C ℝ)
    (heq : H * liftMat f = liftMat f * B) (k : ℕ) :
    H ^ k * liftMat f = liftMat f * B ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      H ^ (k + 1) * liftMat f = H ^ k * (H * liftMat f) := by
          rw [pow_succ, Matrix.mul_assoc]
      _ = (H ^ k * liftMat f) * B := by rw [heq, Matrix.mul_assoc]
      _ = liftMat f * (B ^ k * B) := by rw [ih, Matrix.mul_assoc]
      _ = liftMat f * B ^ (k + 1) := by rw [← pow_succ]

omit [DecidableEq X] in
theorem equitable_eigenvector_lift (f : X → C) (H : Matrix X X ℝ) (B : Matrix C C ℝ)
    (heq : H * liftMat f = liftMat f * B) (w : C → ℝ) (lam : ℝ)
    (hw : B.mulVec w = lam • w) :
    H.mulVec ((liftMat f).mulVec w) = lam • ((liftMat f).mulVec w) := by
  calc
    H.mulVec ((liftMat f).mulVec w) = (H * liftMat f).mulVec w := by
        rw [Matrix.mulVec_mulVec]
    _ = (liftMat f * B).mulVec w := by rw [heq]
    _ = (liftMat f).mulVec (B.mulVec w) := by rw [Matrix.mulVec_mulVec]
    _ = (liftMat f).mulVec (lam • w) := by rw [hw]
    _ = lam • ((liftMat f).mulVec w) := by rw [Matrix.mulVec_smul]

omit [DecidableEq X] in
/-- Row-sum transition invariance forced on every cell of an exact equitable partition. -/
theorem forced_split (f : X → C) (H : Matrix X X ℝ) (B : Matrix C C ℝ)
    (heq : H * liftMat f = liftMat f * B) {i j : X} (hij : f i = f j) (b : C) :
    (∑ k : X, if f k = b then H i k else 0) = ∑ k : X, if f k = b then H j k else 0 := by
  have rowSum : ∀ x : X,
      (H * liftMat f) x b = ∑ k : X, if f k = b then H x k else 0 := by
    intro x
    simp only [Matrix.mul_apply, liftMat]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : f k = b <;> simp [hk]
  have colPick : ∀ x : X, (liftMat f * B) x b = B (f x) b := by
    intro x
    simp only [Matrix.mul_apply, liftMat]
    rw [Finset.sum_eq_single (f x)]
    · simp
    · intro a _ ha
      simp [ha.symm]
    · simp
  have hi := congrFun (congrFun heq i) b
  have hj := congrFun (congrFun heq j) b
  rw [rowSum i, colPick i] at hi
  rw [rowSum j, colPick j] at hj
  rw [hi, hij, ← hj]

end EquitableReduction

section FourWayPeirceEquivalence

variable {X C : Type*} [Fintype X] [DecidableEq X] [Fintype C] [DecidableEq C]

private theorem matrix_transpose_mul_self_eq_zero_iff {n m : Type*} [Fintype n] [Fintype m]
    (A : Matrix n m ℝ) : Aᵀ * A = 0 ↔ A = 0 := by
  constructor
  · intro h
    have htr : Matrix.trace (Aᵀ * A) = 0 := by rw [h, Matrix.trace_zero]
    have hsum : Matrix.trace (Aᵀ * A) = ∑ j : m, ∑ i : n, A i j * A i j := by
      simp [Matrix.trace, Matrix.mul_apply]
    rw [hsum] at htr
    have hj : ∀ j ∈ (Finset.univ : Finset m), ∑ i : n, A i j * A i j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
        Finset.sum_nonneg fun i _ => mul_self_nonneg (A i j)).mp htr
    ext i j
    have hi : ∀ i ∈ (Finset.univ : Finset n), A i j * A i j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (A i j)).mp
        (hj j (Finset.mem_univ j))
    exact mul_self_eq_zero.mp (hi i (Finset.mem_univ i))
  · rintro rfl
    simp

theorem equitable_iff_leakage_zero (f : X → C) (H : Matrix X X ℝ)
    (hne : ∀ a : C, 0 < cellSize f a) :
    H * liftMat f = liftMat f * redMat f H ↔
      (1 - cellProj f) * H * cellProj f = 0 := by
  constructor
  · intro heq
    have hHP : H * cellProj f = cellProj f * H * cellProj f := by
      calc
        H * cellProj f = (H * liftMat f) * avgMat f := by
            simp only [cellProj, Matrix.mul_assoc]
        _ = (liftMat f * redMat f H) * avgMat f := by rw [heq]
        _ = (liftMat f * avgMat f) * H * (liftMat f * avgMat f) := by
            simp only [redMat, Matrix.mul_assoc]
        _ = cellProj f * H * cellProj f := rfl
    calc
      (1 - cellProj f) * H * cellProj f
        = H * cellProj f - cellProj f * H * cellProj f := by noncomm_ring
      _ = 0 := sub_eq_zero.mpr hHP
  · intro hleak
    have hHP : H * cellProj f = cellProj f * H * cellProj f := by
      calc
        H * cellProj f = cellProj f * H * cellProj f + (1 - cellProj f) * H * cellProj f := by
            noncomm_ring
        _ = cellProj f * H * cellProj f := by rw [hleak, add_zero]
    have hPU : cellProj f * liftMat f = liftMat f := by
      calc
        cellProj f * liftMat f = liftMat f * (avgMat f * liftMat f) := by
            simp only [cellProj, Matrix.mul_assoc]
        _ = liftMat f := by rw [avgMat_mul_liftMat f hne, Matrix.mul_one]
    calc
      H * liftMat f = H * (cellProj f * liftMat f) := by rw [hPU]
      _ = (H * cellProj f) * liftMat f := by rw [Matrix.mul_assoc]
      _ = (cellProj f * H * cellProj f) * liftMat f := by rw [hHP]
      _ = liftMat f * redMat f H := by
          simp only [cellProj, redMat, Matrix.mul_assoc]
          rw [avgMat_mul_liftMat f hne, Matrix.mul_one]

theorem leakage_zero_iff_peirce_defect_zero (f : X → C) (H : Matrix X X ℝ)
    (hne : ∀ a : C, 0 < cellSize f a) (hH : Hᵀ = H) :
    (1 - cellProj f) * H * cellProj f = 0 ↔
      cellProj f * (H * H) * cellProj f -
        (cellProj f * H * cellProj f) * (cellProj f * H * cellProj f) = 0 := by
  have hP := cellProj_idempotent f hne
  have hPstar : star (cellProj f) = cellProj f := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact cellProj_isSymm f
  have hHstar : star H = H := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hH
  have hgram := compression_square_defect_eq_star_gram (cellProj f) H hP hPstar hHstar
  rw [hgram, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (matrix_transpose_mul_self_eq_zero_iff ((1 - cellProj f) * H * cellProj f)).symm

theorem leakage_zero_iff_commute (f : X → C) (H : Matrix X X ℝ)
    (hne : ∀ a : C, 0 < cellSize f a) (hH : Hᵀ = H) :
    (1 - cellProj f) * H * cellProj f = 0 ↔ cellProj f * H = H * cellProj f := by
  have hPsym := cellProj_isSymm f
  have hP := cellProj_idempotent f hne
  constructor
  · intro hleak
    have hother : cellProj f * H * (1 - cellProj f) = 0 := by
      have ht := congrArg Matrix.transpose hleak
      simp only [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one,
        Matrix.transpose_zero, hPsym, hH] at ht
      rw [Matrix.mul_assoc]
      exact ht
    calc
      cellProj f * H = cellProj f * H * cellProj f + cellProj f * H * (1 - cellProj f) := by
          noncomm_ring
      _ = cellProj f * H * cellProj f := by rw [hother, add_zero]
      _ = cellProj f * H * cellProj f + (1 - cellProj f) * H * cellProj f := by
          rw [hleak, add_zero]
      _ = H * cellProj f := by noncomm_ring
  · intro hcomm
    calc
      (1 - cellProj f) * H * cellProj f
        = (1 - cellProj f) * (H * cellProj f) := by rw [Matrix.mul_assoc]
      _ = (1 - cellProj f) * (cellProj f * H) := by rw [hcomm]
      _ = (cellProj f - cellProj f * cellProj f) * H := by noncomm_ring
      _ = 0 := by rw [hP, sub_self, zero_mul]

end FourWayPeirceEquivalence

section VariationalBounds

/-- Exact weighted-square identity for a real symmetric matrix `H` and everywhere nonzero
trial vector `u`. -/
theorem weighted_square_identity {X : Type*} [Fintype X]
    (H : Matrix X X ℝ) (hH : Hᵀ = H) (u : X → ℝ)
    (hu : ∀ i : X, u i ≠ 0) (x : X → ℝ) :
    dotProduct x (H.mulVec x) =
      ∑ i : X, (H.mulVec u i / u i) * x i ^ 2 +
        (1 / 2 : ℝ) * ∑ i : X, ∑ j : X, (-H i j) * u i * u j * (x i / u i - x j / u j) ^ 2 := by
  have hpt : ∀ i j : X,
      (-H i j) * u i * u j * (x i / u i - x j / u j) ^ 2 =
        (-H i j * u j / u i) * x i ^ 2 +
          (-H i j * u i / u j) * x j ^ 2 +
          2 * (H i j * (x i * x j)) := by
    intro i j
    field_simp [hu i, hu j]
    ring
  have hsum1 :
      (∑ i : X, ∑ j : X, (-H i j) * u i * u j * (x i / u i - x j / u j) ^ 2) =
        (∑ i : X, ∑ j : X, (-H i j * u j / u i) * x i ^ 2) +
          (∑ i : X, ∑ j : X, (-H i j * u i / u j) * x j ^ 2) +
          2 * ∑ i : X, ∑ j : X, H i j * (x i * x j) := by
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hterm1 :
      (∑ i : X, ∑ j : X, (-H i j * u j / u i) * x i ^ 2) =
        -∑ i : X, (H.mulVec u i / u i) * x i ^ 2 := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hpull :
        (∑ j : X, (-H i j * u j / u i) * x i ^ 2) =
          -((∑ j : X, H i j * u j) / u i * x i ^ 2) := by
      have hfactor :
          ∀ j : X, (-H i j * u j / u i) * x i ^ 2 = -(H i j * u j) * (x i ^ 2 / u i) := by
        intro j
        ring
      simp_rw [hfactor, ← Finset.sum_mul, Finset.sum_neg_distrib]
      ring
    simpa [Matrix.mulVec, dotProduct] using hpull
  have hterm2 :
      (∑ i : X, ∑ j : X, (-H i j * u i / u j) * x j ^ 2) =
        -∑ i : X, (H.mulVec u i / u i) * x i ^ 2 := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsym : ∀ i : X, H i j = H j i := fun i => by
      have ht := congrFun (congrFun hH j) i
      simpa [Matrix.transpose_apply] using ht
    have hfactor :
        ∀ i : X, (-H i j * u i / u j) * x j ^ 2 = -(H j i * u i) * (x j ^ 2 / u j) := by
      intro i
      rw [hsym i]
      ring
    simp_rw [hfactor, ← Finset.sum_mul, Finset.sum_neg_distrib]
    simp only [Matrix.mulVec, dotProduct]
    ring
  have hdot : dotProduct x (H.mulVec x) = ∑ i : X, ∑ j : X, H i j * (x i * x j) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hsum1, hterm1, hterm2, ← hdot]
  ring

/-- Full-space variational lower bound: for any off-diagonally nonpositive symmetric
matrix `H` and strictly positive witness `u` with `lam_lo • u ≤ H *ᵥ u`,
every ambient vector `x : X → ℝ` satisfies `lam_lo * ‖x‖² ≤ ⟨x, H x⟩`. -/
theorem rayleigh_lower_bound {X : Type*} [Fintype X] [DecidableEq X]
    (H : Matrix X X ℝ) (hH : Hᵀ = H)
    (hoff : ∀ i j : X, i ≠ j → H i j ≤ 0) (u : X → ℝ) (hu_pos : ∀ i : X, 0 < u i)
    (lam_lo : ℝ) (hlo : ∀ i : X, lam_lo * u i ≤ H.mulVec u i) (x : X → ℝ) :
    lam_lo * dotProduct x x ≤ dotProduct x (H.mulVec x) := by
  have hu_ne : ∀ i : X, u i ≠ 0 := fun i => (hu_pos i).ne'
  rw [weighted_square_identity H hH u hu_ne x]
  have hdiag :
      lam_lo * dotProduct x x ≤ ∑ i : X, (H.mulVec u i / u i) * x i ^ 2 := by
    rw [dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hdiv : lam_lo ≤ H.mulVec u i / u i := (le_div_iff₀ (hu_pos i)).mpr (hlo i)
    have hsq : 0 ≤ x i ^ 2 := sq_nonneg (x i)
    rw [show lam_lo * (x i * x i) = lam_lo * x i ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right hdiv hsq
  have hnonneg :
      0 ≤ (1 / 2 : ℝ) * ∑ i : X, ∑ j : X, (-H i j) * u i * u j * (x i / u i - x j / u j) ^ 2 := by
    refine mul_nonneg (by norm_num) ?_
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    by_cases hij : i = j
    · subst hij; simp
    · have hHneg : 0 ≤ -H i j := neg_nonneg.mpr (hoff i j hij)
      exact mul_nonneg
        (mul_nonneg (mul_nonneg hHneg (hu_pos i).le) (hu_pos j).le)
        (sq_nonneg _)
  linarith

/-- Variational upper bound from pointwise `H *ᵥ u ≤ lam_hi • u` and `0 ≤ u`. -/
theorem rayleigh_upper_bound {X : Type*} [Fintype X] (H : Matrix X X ℝ) (u : X → ℝ)
    (hu_nn : ∀ i : X, 0 ≤ u i) (lam_hi : ℝ) (hhi : ∀ i : X, H.mulVec u i ≤ lam_hi * u i) :
    dotProduct u (H.mulVec u) ≤ lam_hi * dotProduct u u := by
  rw [dotProduct, dotProduct, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hmul : u i * H.mulVec u i ≤ u i * (lam_hi * u i) :=
    mul_le_mul_of_nonneg_left (hhi i) (hu_nn i)
  linarith

/-- Full-space energy certificate lifted directly from a positive trial vector on an
exact equitable quotient `H U = U B`. -/
theorem reduced_energy_certificate {X C : Type*} [Fintype X] [DecidableEq X]
    [Fintype C] [DecidableEq C]
    (f : X → C) (H : Matrix X X ℝ) (B : Matrix C C ℝ)
    (heq : H * liftMat f = liftMat f * B) (hH : Hᵀ = H)
    (hoff : ∀ i j : X, i ≠ j → H i j ≤ 0) (w : C → ℝ) (hw_pos : ∀ a : C, 0 < w a)
    (lam_lo lam_hi : ℝ)
    (hlo : ∀ a : C, lam_lo * w a ≤ B.mulVec w a)
    (hhi : ∀ a : C, B.mulVec w a ≤ lam_hi * w a) :
    let u := (liftMat f).mulVec w
    (∀ i : X, 0 < u i) ∧
      (∀ x : X → ℝ, lam_lo * dotProduct x x ≤ dotProduct x (H.mulVec x)) ∧
      dotProduct u (H.mulVec u) ≤ lam_hi * dotProduct u u := by
  intro u
  have hu_pos : ∀ i : X, 0 < u i := fun i => by
    change 0 < (liftMat f).mulVec w i
    rw [liftMat_mulVec_apply]
    exact hw_pos (f i)
  have hHu : ∀ i : X, H.mulVec u i = (B.mulVec w) (f i) := fun i => by
    change H.mulVec ((liftMat f).mulVec w) i = _
    rw [Matrix.mulVec_mulVec, heq, ← Matrix.mulVec_mulVec, liftMat_mulVec_apply]
  refine ⟨hu_pos, ?_, ?_⟩
  · refine rayleigh_lower_bound H hH hoff u hu_pos lam_lo ?_
    intro i
    rw [hHu i]
    change lam_lo * (liftMat f).mulVec w i ≤ B.mulVec w (f i)
    rw [liftMat_mulVec_apply]
    exact hlo (f i)
  · refine rayleigh_upper_bound H u (fun i => (hu_pos i).le) lam_hi ?_
    intro i
    rw [hHu i]
    change B.mulVec w (f i) ≤ lam_hi * (liftMat f).mulVec w i
    rw [liftMat_mulVec_apply]
    exact hhi (f i)

end VariationalBounds

end InfoGeometry.Nuclear.EquitablePairingCertificate
