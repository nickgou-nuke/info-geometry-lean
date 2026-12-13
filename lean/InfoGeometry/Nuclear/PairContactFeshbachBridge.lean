/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Core.PeirceCompressionDefect
import InfoGeometry.Physics.NuclearFeshbachReduction
import InfoGeometry.Physics.NuclearFeshbachSymmetry
import InfoGeometry.Canonical.KnillLaflammeQEC
import InfoGeometry.Nuclear.PairContactOperator
import Mathlib.Tactic

set_option autoImplicit false

/-!
# Peirce Compression Defect, Feshbach Reduction, Symmetry Breaking `H + δ N_k`, and BKK Bridge

This module unifies projector compression defects, Feshbach elimination, the parametric
`792`-case `(S₀, k)` symmetry-breaking analysis of `H' = H + δ N_k` on `PairConfig 12 2`,
and the Bény–Kempf–Kribs / Knill–Laflamme QEC criterion:
1. **Peirce Compression Defect & Feshbach Memory Kernel**:
   - `compressionDefect P H = P H² P - (P H P)² = P H (1 - P) H P = ((1 - P) H P)ᵀ ((1 - P) H P)`.
   - Positive semidefiniteness `0 ≤ ⟨v, D_P(H) v⟩` and commutation criterion `D_P(H) = 0 ↔ [P, H] = 0`.
   - Exact Feshbach first-moment resolvent identity connecting `NuclearFeshbachReduction.effectiveHamiltonian`
     to `P H (1 - P) H P`.
2. **Parametric 792-Case `H' = H + δ N_k` Symmetry Breaking on `PairConfig 12 2`**:
   - Proved parametrically for ALL `S₀ : PairConfig 12 2` and ALL `k : Fin 12` via equitable
     `Finset.card` shell partitions (without brute-force `792`-case enumeration).
   - Unperturbed `collectiveProj3 S₀` commutes with `pairingHamiltonian 12 2 G`.
   - Occupied (`k ∈ S₀.1`): diagonal of `compressionDefect (collectiveProj3 S₀) (H + δ N_k)` is
     `(0, δ² / 4, 0)`, with exact `4`-dimensional invariant refinement `refinedProj4 S₀ k`.
   - Empty (`k ∉ S₀.1`): diagonal of `compressionDefect (collectiveProj3 S₀) (H + δ N_k)` is
     `(0, 9 δ² / 100, 4 δ² / 25)`, with exact `5`-dimensional invariant refinement `refinedProj5 S₀ k`.
3. **Bény–Kempf–Kribs / Knill–Laflamme Bridge**:
   - `knillLaflammeCondition` implies `bkkAlgebraCondition` on code states.
   - Commutation with compressed error operators is equivalent to vanishing compression defect
     and eliminates off-diagonal Peirce leakage corners.
-/

noncomputable section

namespace InfoGeometry.Nuclear.PairContactFeshbachBridge

open scoped BigOperators Matrix
open InfoGeometry.Core.PeirceCompressionDefect
open InfoGeometry.Physics.NuclearFeshbachReduction
open InfoGeometry.Physics.NuclearFeshbachSymmetry
open InfoGeometry.Canonical.KnillLaflammeQEC
open InfoGeometry.Nuclear.PairContactOperator

/-! ## 1. Peirce Compression Defect & Feshbach Memory Kernel -/

section PeirceAndFeshbach

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Peirce square-compression defect `D_P(H) = P H² P - (P H P)²` for real matrices. -/
def compressionDefect (P H : Matrix n n ℝ) : Matrix n n ℝ :=
  P * (H * H) * P - (P * H * P) * (P * H * P)

private lemma real_matrix_proper {n : Type*} [Fintype n] (M : Matrix n n ℝ)
    (h : Mᴴ * M = 0) : M = 0 := by
  ext i j
  have hdiag : (Mᴴ * M) j j = 0 := by rw [h]; simp
  rw [Matrix.mul_apply] at hdiag
  have hnonneg : ∀ k ∈ Finset.univ, 0 ≤ Mᴴ j k * M k j := by
    intro k _
    simp [Matrix.conjTranspose_apply, mul_self_nonneg]
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hdiag i (Finset.mem_univ i)
  simp only [Matrix.conjTranspose_apply, star_trivial] at hterm
  exact mul_self_eq_zero.mp hterm

/-- Factorization of `compressionDefect P H` into the Peirce excursion `P H (1 - P) H P`
and the transpose Gram operator `((1 - P) H P)ᵀ ((1 - P) H P)`. -/
theorem compressionDefect_eq_peirce_gram (P H : Matrix n n ℝ)
    (hP : P * P = P) (hPs : Pᵀ = P) (hHs : Hᵀ = H) :
    compressionDefect P H = P * H * (1 - P) * H * P ∧
      compressionDefect P H = ((1 - P) * H * P)ᵀ * ((1 - P) * H * P) := by
  have h1 : compressionDefect P H = P * H * (1 - P) * H * P :=
    compression_mul_defect P H H hP
  have hPstar : star P = P := by
    change Pᴴ = P
    ext i j
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hPs i) j
  have hHstar : star H = H := by
    change Hᴴ = H
    ext i j
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hHs i) j
  have h2 := compression_square_defect_eq_star_gram P H hP hPstar hHstar
  have hstar_tr : ∀ M : Matrix n n ℝ, star M = Mᵀ := fun M => by
    change Mᴴ = Mᵀ
    ext i j
    simp [Matrix.conjTranspose_apply]
  rw [hstar_tr] at h2
  exact ⟨h1, h2⟩

/-- Positive semidefiniteness of `compressionDefect P H`: `0 ≤ ⟨v, D_P(H) v⟩`. -/
theorem compressionDefect_quad_nonneg (P H : Matrix n n ℝ)
    (hP : P * P = P) (hPs : Pᵀ = P) (hHs : Hᵀ = H) (v : n → ℝ) :
    0 ≤ dotProduct v ((compressionDefect P H).mulVec v) := by
  rw [(compressionDefect_eq_peirce_gram P H hP hPs hHs).2]
  let M := (1 - P) * H * P
  have hdot : dotProduct v ((Mᵀ * M).mulVec v) =
      dotProduct (M.mulVec v) (M.mulVec v) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [hdot]
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

/-- Exact commutation criterion: `D_P(H) = 0 ↔ P H = H P`. -/
theorem compressionDefect_eq_zero_iff_commute (P H : Matrix n n ℝ)
    (hP : P * P = P) (hPs : Pᵀ = P) (hHs : Hᵀ = H) :
    compressionDefect P H = 0 ↔ P * H = H * P := by
  have hPstar : star P = P := by
    change Pᴴ = P
    ext i j
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hPs i) j
  have hHstar : star H = H := by
    change Hᴴ = H
    ext i j
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hHs i) j
  have hiff := compression_square_eq_iff_commute real_matrix_proper P H hP hPstar hHstar
  unfold compressionDefect
  rw [sub_eq_zero]
  exact hiff

/-- First-moment Feshbach resolvent identity connecting `effectiveHamiltonian P H R`
to the Peirce excursion `P H (1 - P) H P`. -/
theorem compressionDefect_eq_feshbach_firstMoment
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (P_lin H_lin R : Module.End K V) (E : K)
    (hQR : (1 - P_lin) * R = R) (hDR : denominator P_lin H_lin E * R = 1 - P_lin) :
    E • (effectiveHamiltonian P_lin H_lin R - P_lin * H_lin * P_lin) =
      P_lin * H_lin * (1 - P_lin) * H_lin * P_lin +
        P_lin * H_lin * (1 - P_lin) * H_lin * R * H_lin * P_lin := by
  have hdiff : effectiveHamiltonian P_lin H_lin R - P_lin * H_lin * P_lin =
      P_lin * H_lin * R * H_lin * P_lin := by
    unfold effectiveHamiltonian
    abel
  have hcol := complementary_column P_lin H_lin R E hQR hDR
  have hER : E • R = (1 - P_lin) + (1 - P_lin) * H_lin * R := by
    rw [hcol]
    abel
  rw [hdiff]
  calc
    E • (P_lin * H_lin * R * H_lin * P_lin)
        = P_lin * H_lin * (E • R) * H_lin * P_lin := by
            simp only [mul_smul_comm, smul_mul_assoc]
    _ = P_lin * H_lin * ((1 - P_lin) + (1 - P_lin) * H_lin * R) * H_lin * P_lin := by
            rw [hER]
    _ = P_lin * H_lin * (1 - P_lin) * H_lin * P_lin +
          P_lin * H_lin * (1 - P_lin) * H_lin * R * H_lin * P_lin := by
            noncomm_ring

/-- Algebraic specialization at `R = 1 - P_lin`: the Feshbach self-energy equals
the Peirce excursion `P_lin H_lin (1 - P_lin) H_lin P_lin`. -/
theorem effectiveHamiltonian_unit_complement
    {K V : Type*} [Ring K] [AddCommGroup V] [Module K V]
    (P_lin H_lin : Module.End K V) :
    effectiveHamiltonian P_lin H_lin (1 - P_lin) - P_lin * H_lin * P_lin =
      P_lin * H_lin * (1 - P_lin) * H_lin * P_lin := by
  unfold effectiveHamiltonian
  noncomm_ring

end PeirceAndFeshbach

/-! ## 2. General Equitable-Partition Machinery & 792-Case `H' = H + δ N_k` Symmetry Breaking -/

section EquitablePartitions

private def partIndicatorVec {α : Type*} [Fintype α] [DecidableEq α]
    (C : Finset α) : α → ℝ :=
  fun x => if x ∈ C then 1 / Real.sqrt (C.card : ℝ) else 0

private lemma partIndicatorVec_dot_eq {α : Type*} [Fintype α] [DecidableEq α]
    {m : ℕ} (cell : Fin m → Finset α)
    (hdisj : Pairwise fun r s => Disjoint (cell r) (cell s))
    (hne : ∀ r : Fin m, (cell r).Nonempty) (r s : Fin m) :
    dotProduct (partIndicatorVec (cell r)) (partIndicatorVec (cell s)) =
      if r = s then 1 else 0 := by
  by_cases hrs : r = s
  · subst hrs
    simp only [dotProduct, partIndicatorVec, ↓reduceIte]
    have hpt : ∀ x : α,
        (if x ∈ cell r then 1 / Real.sqrt (cell r).card else 0) *
          (if x ∈ cell r then 1 / Real.sqrt (cell r).card else 0) =
          if x ∈ cell r then (1 / ((cell r).card : ℝ)) else 0 := by
      intro x
      by_cases hx : x ∈ cell r
      · simp only [hx, ↓reduceIte, one_div, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
      · simp [hx]
    simp_rw [hpt, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    have hpos : ((cell r).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr (hne r))
    field_simp [hpos]
  · simp only [hrs, ↓reduceIte, dotProduct, partIndicatorVec]
    refine Finset.sum_eq_zero fun x _ => ?_
    have hd := Finset.disjoint_left.mp (hdisj hrs)
    by_cases hxr : x ∈ cell r
    · have hxs : x ∉ cell s := hd hxr
      simp [hxr, hxs]
    · simp [hxr]

private def projOfPartition {α : Type*} [Fintype α] [DecidableEq α]
    {m : ℕ} (cell : Fin m → Finset α) : Matrix α α ℝ :=
  fun x y => ∑ r : Fin m, partIndicatorVec (cell r) x * partIndicatorVec (cell r) y

private lemma projOfPartition_symm {α : Type*} [Fintype α] [DecidableEq α]
    {m : ℕ} (cell : Fin m → Finset α) :
    (projOfPartition cell)ᵀ = projOfPartition cell := by
  ext x y
  simp only [Matrix.transpose_apply, projOfPartition, mul_comm]

private lemma projOfPartition_mulVec_indicator {α : Type*} [Fintype α] [DecidableEq α]
    {m : ℕ} (cell : Fin m → Finset α)
    (hdisj : Pairwise fun r s => Disjoint (cell r) (cell s))
    (hne : ∀ r : Fin m, (cell r).Nonempty) (r : Fin m) :
    (projOfPartition cell).mulVec (partIndicatorVec (cell r)) = partIndicatorVec (cell r) := by
  ext x
  simp only [Matrix.mulVec, dotProduct, projOfPartition]
  have hswap :
      (∑ y : α, (∑ s : Fin m, partIndicatorVec (cell s) x * partIndicatorVec (cell s) y) *
          partIndicatorVec (cell r) y) =
        ∑ s : Fin m, partIndicatorVec (cell s) x *
          dotProduct (partIndicatorVec (cell s)) (partIndicatorVec (cell r)) := by
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.mul_sum]
    rfl
  rw [hswap]
  have hdot : ∀ s : Fin m,
      partIndicatorVec (cell s) x *
        dotProduct (partIndicatorVec (cell s)) (partIndicatorVec (cell r)) =
        if s = r then partIndicatorVec (cell r) x else 0 := by
    intro s
    rw [partIndicatorVec_dot_eq cell hdisj hne s r]
    by_cases hsr : s = r
    · subst hsr; simp
    · simp [hsr]
  simp_rw [hdot]
  simp

private lemma projOfPartition_idem {α : Type*} [Fintype α] [DecidableEq α]
    {m : ℕ} (cell : Fin m → Finset α)
    (hdisj : Pairwise fun r s => Disjoint (cell r) (cell s))
    (hne : ∀ r : Fin m, (cell r).Nonempty) :
    projOfPartition cell * projOfPartition cell = projOfPartition cell := by
  ext x y
  simp only [Matrix.mul_apply, projOfPartition]
  have h1 :
      (∑ z : α,
          (∑ r : Fin m, partIndicatorVec (cell r) x * partIndicatorVec (cell r) z) *
          (∑ s : Fin m, partIndicatorVec (cell s) z * partIndicatorVec (cell s) y)) =
        ∑ r : Fin m, ∑ s : Fin m,
          partIndicatorVec (cell r) x *
            (dotProduct (partIndicatorVec (cell r)) (partIndicatorVec (cell s))) *
            partIndicatorVec (cell s) y := by
    have hpt : ∀ z : α,
        (∑ r : Fin m, partIndicatorVec (cell r) x * partIndicatorVec (cell r) z) *
          (∑ s : Fin m, partIndicatorVec (cell s) z * partIndicatorVec (cell s) y) =
          ∑ r : Fin m, ∑ s : Fin m,
            partIndicatorVec (cell r) x * (partIndicatorVec (cell r) z * partIndicatorVec (cell s) z) *
              partIndicatorVec (cell s) y := by
      intro z
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => by ring
    simp_rw [hpt]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [dotProduct]
    rw [← Finset.sum_mul, ← Finset.mul_sum]
  rw [h1]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hinner : ∀ s : Fin m,
      partIndicatorVec (cell r) x *
          dotProduct (partIndicatorVec (cell r)) (partIndicatorVec (cell s)) *
          partIndicatorVec (cell s) y =
        if s = r then partIndicatorVec (cell r) x * partIndicatorVec (cell r) y else 0 := by
    intro s
    rw [partIndicatorVec_dot_eq cell hdisj hne r s]
    by_cases hrs : r = s
    · subst hrs; simp
    · simp [hrs, Ne.symm hrs]
  simp_rw [hinner]
  simp

private lemma projOfPartition_trace {α : Type*} [Fintype α] [DecidableEq α]
    {m : ℕ} (cell : Fin m → Finset α) (hne : ∀ r : Fin m, (cell r).Nonempty) :
    Matrix.trace (projOfPartition cell) = (m : ℝ) := by
  simp only [Matrix.trace, Matrix.diag, projOfPartition]
  rw [Finset.sum_comm]
  have hterm : ∀ r : Fin m,
      (∑ x : α, partIndicatorVec (cell r) x * partIndicatorVec (cell r) x) = 1 := by
    intro r
    have hpt : ∀ x : α,
        partIndicatorVec (cell r) x * partIndicatorVec (cell r) x =
          if x ∈ cell r then (1 / ((cell r).card : ℝ)) else 0 := by
      intro x
      unfold partIndicatorVec
      by_cases hx : x ∈ cell r
      · simp only [hx, ↓reduceIte, one_div, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
      · simp [hx]
    simp_rw [hpt, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    have hpos : ((cell r).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr (hne r))
    field_simp [hpos]
  simp [hterm]

private lemma projOfPartition_comm_of_equitable {α : Type*} [Fintype α] [DecidableEq α]
    {m : ℕ} (cell : Fin m → Finset α)
    (hcov : ∀ x : α, ∃ r : Fin m, x ∈ cell r)
    (hdisj : Pairwise fun r s => Disjoint (cell r) (cell s))
    (hne : ∀ r : Fin m, (cell r).Nonempty)
    (A : Matrix α α ℝ) (hAsymm : Aᵀ = A)
    (deg : Fin m → Fin m → ℝ)
    (heq : ∀ r s : Fin m, ∀ x ∈ cell r, (∑ y ∈ cell s, A x y) = deg r s) :
    projOfPartition cell * A = A * projOfPartition cell := by
  have hcell_uniq : ∀ x : α, ∀ r s : Fin m, x ∈ cell r → x ∈ cell s → r = s := by
    intro x r s hr hs
    by_contra hne_rs
    exact (Finset.disjoint_left.mp (hdisj hne_rs)) hr hs
  have hAP_eq_PAP : A * projOfPartition cell = projOfPartition cell * A * projOfPartition cell := by
    have hvec : ∀ r : Fin m,
        A.mulVec (partIndicatorVec (cell r)) =
          ∑ s : Fin m,
            (deg s r * Real.sqrt ((cell s).card : ℝ) / Real.sqrt ((cell r).card : ℝ)) •
              partIndicatorVec (cell s) := by
      intro r
      ext x
      obtain ⟨s₀, hxs₀⟩ := hcov x
      have hcol : (A.mulVec (partIndicatorVec (cell r))) x =
          (∑ y ∈ cell r, A x y) / Real.sqrt ((cell r).card : ℝ) := by
        simp only [Matrix.mulVec, dotProduct, partIndicatorVec]
        have hpt : ∀ y : α,
            A x y * (if y ∈ cell r then 1 / Real.sqrt ((cell r).card : ℝ) else 0) =
              if y ∈ cell r then A x y / Real.sqrt ((cell r).card : ℝ) else 0 := by
          intro y
          by_cases hy : y ∈ cell r <;> simp [hy, div_eq_mul_inv]
        simp_rw [hpt, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_div]
      rw [hcol, heq s₀ r x hxs₀]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have huniq_term : ∀ s : Fin m,
          (deg s r * Real.sqrt ((cell s).card : ℝ) / Real.sqrt ((cell r).card : ℝ)) *
              partIndicatorVec (cell s) x =
            if s = s₀ then deg s₀ r / Real.sqrt ((cell r).card : ℝ) else 0 := by
        intro s
        by_cases hss₀ : s = s₀
        · subst hss₀
          simp only [partIndicatorVec, hxs₀, ↓reduceIte]
          have hpos : Real.sqrt ((cell s).card : ℝ) ≠ 0 := by
            apply ne_of_gt
            rw [Real.sqrt_pos]
            exact Nat.cast_pos.mpr (Finset.card_pos.mpr (hne s))
          field_simp [hpos]
        · have hxns : x ∉ cell s := fun h => hss₀ (hcell_uniq x s s₀ h hxs₀)
          simp [partIndicatorVec, hxns, hss₀]
      simp_rw [huniq_term]
      simp
    have hmul_col : ∀ y : α,
        (fun x => (A * projOfPartition cell) x y) =
          (fun x => (projOfPartition cell * A * projOfPartition cell) x y) := by
      intro y
      have hAy : (fun x => (A * projOfPartition cell) x y) =
          A.mulVec (fun z => projOfPartition cell z y) := by
        ext x; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
      have hPAy : (fun x => (projOfPartition cell * A * projOfPartition cell) x y) =
          (projOfPartition cell).mulVec (A.mulVec (fun z => projOfPartition cell z y)) := by
        ext x
        rw [Matrix.mul_assoc]
        simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
      rw [hAy, hPAy]
      have hcol_y : (fun z => projOfPartition cell z y) =
          ∑ r : Fin m, partIndicatorVec (cell r) y • partIndicatorVec (cell r) := by
        ext z
        simp [projOfPartition, Finset.sum_apply, mul_comm]
      rw [hcol_y, Matrix.mulVec_sum, Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Matrix.mulVec_smul, Matrix.mulVec_smul]
      congr 1
      rw [hvec r, Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Matrix.mulVec_smul, projOfPartition_mulVec_indicator cell hdisj hne s]
    ext x y
    exact congrFun (hmul_col y) x
  have hPA_eq_PAP : projOfPartition cell * A = projOfPartition cell * A * projOfPartition cell := by
    have ht := congrArg Matrix.transpose hAP_eq_PAP
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
      projOfPartition_symm cell, hAsymm, ← Matrix.mul_assoc] at ht
    exact ht
  exact hPA_eq_PAP.trans hAP_eq_PAP.symm

private lemma projOfPartition_comm_diag_of_const {α : Type*} [Fintype α] [DecidableEq α]
    {m : ℕ} (cell : Fin m → Finset α)
    (f : α → ℝ) (val : Fin m → ℝ)
    (hconst : ∀ r : Fin m, ∀ x ∈ cell r, f x = val r) :
    projOfPartition cell * Matrix.diagonal f = Matrix.diagonal f * projOfPartition cell := by
  ext x y
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, projOfPartition, Finset.sum_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hxr : x ∈ cell r <;> by_cases hyr : y ∈ cell r
  · rw [hconst r x hxr, hconst r y hyr]
    ring
  · have : partIndicatorVec (cell r) y = 0 := by simp [partIndicatorVec, hyr]
    simp [this]
  · have : partIndicatorVec (cell r) x = 0 := by simp [partIndicatorVec, hxr]
    simp [this]
  · have : partIndicatorVec (cell r) x = 0 := by simp [partIndicatorVec, hxr]
    simp [this]

end EquitablePartitions

section SymmetryBreaking792

/-- Site number operator `N_k = diag(S ↦ if k ∈ S then 1 else 0)` on `PairConfig 12 2`. -/
def slotNumberOp (k : Fin 12) : Matrix (PairConfig 12 2) (PairConfig 12 2) ℝ :=
  Matrix.diagonal (fun S => if k ∈ S.1 then (1 : ℝ) else 0)

theorem slotNumberOp_symm (k : Fin 12) : (slotNumberOp k)ᵀ = slotNumberOp k := by
  ext S T
  by_cases h : S = T <;> simp [slotNumberOp, h, eq_comm]

theorem slotNumberOp_sq (k : Fin 12) : slotNumberOp k * slotNumberOp k = slotNumberOp k := by
  ext S T
  simp only [slotNumberOp, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
  split_ifs <;> norm_num

/-- Perturbed pairing Hamiltonian `H' = H + δ N_k` breaking slot symmetry at site `k`. -/
def perturbedPairHam (G δ : ℝ) (k : Fin 12) : Matrix (PairConfig 12 2) (PairConfig 12 2) ℝ :=
  pairingHamiltonian 12 2 G + δ • slotNumberOp k

theorem perturbedPairHam_symm (G δ : ℝ) (k : Fin 12) :
    (perturbedPairHam G δ k)ᵀ = perturbedPairHam G δ k := by
  simp [perturbedPairHam, pairingHamiltonian_symm, slotNumberOp_symm]

private def shellCells3 (S₀ : PairConfig 12 2) : Fin 3 → Finset (PairConfig 12 2)
  | 0 => Finset.univ.filter fun S => (S.1 ∩ S₀.1).card = 2
  | 1 => Finset.univ.filter fun S => (S.1 ∩ S₀.1).card = 1
  | 2 => Finset.univ.filter fun S => (S.1 ∩ S₀.1).card = 0

/-- Three orthonormal collective shell basis vectors around `S₀ : PairConfig 12 2`. -/
def collectiveBasis3 (S₀ : PairConfig 12 2) : Fin 3 → (PairConfig 12 2 → ℝ) :=
  fun r => partIndicatorVec (shellCells3 S₀ r)

/-- Rank-3 orthogonal projector onto `span (collectiveBasis3 S₀)`. -/
def collectiveProj3 (S₀ : PairConfig 12 2) : Matrix (PairConfig 12 2) (PairConfig 12 2) ℝ :=
  projOfPartition (shellCells3 S₀)

private lemma pairConfig_inter_le_two (S S₀ : PairConfig 12 2) : (S.1 ∩ S₀.1).card ≤ 2 :=
  (Finset.card_le_card Finset.inter_subset_left).trans_eq (PairConfig.card_eq S)

private lemma pairConfig_inter_eq_two_iff (S S₀ : PairConfig 12 2) :
    (S.1 ∩ S₀.1).card = 2 ↔ S = S₀ := by
  constructor
  · intro h2
    apply PairConfig.ext
    have hsub1 : S.1 ∩ S₀.1 ⊆ S.1 := Finset.inter_subset_left
    have hsub2 : S.1 ∩ S₀.1 ⊆ S₀.1 := Finset.inter_subset_right
    have heq1 := Finset.eq_of_subset_of_card_le hsub1 (by rw [PairConfig.card_eq S, h2])
    have heq2 := Finset.eq_of_subset_of_card_le hsub2 (by rw [PairConfig.card_eq S₀, h2])
    exact heq1.symm.trans heq2
  · rintro rfl
    rw [Finset.inter_self]
    exact PairConfig.card_eq S

private lemma shellCells3_cover (S₀ : PairConfig 12 2) (S : PairConfig 12 2) :
    ∃ r : Fin 3, S ∈ shellCells3 S₀ r := by
  have hle := pairConfig_inter_le_two S S₀
  interval_cases h : (S.1 ∩ S₀.1).card
  · exact ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
  · exact ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
  · exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩

private lemma shellCells3_disj (S₀ : PairConfig 12 2) :
    Pairwise fun r s => Disjoint (shellCells3 S₀ r) (shellCells3 S₀ s) := by
  intro r s hrs
  rw [Finset.disjoint_left]
  intro S hr hs
  fin_cases r <;> fin_cases s <;>
    simp only [shellCells3, Finset.mem_filter, Finset.mem_univ, true_and] at hr hs <;>
    first | exact hrs rfl | omega

private lemma shellCells3_card (S₀ : PairConfig 12 2) :
    (shellCells3 S₀ 0).card = 1 ∧
      (shellCells3 S₀ 1).card = 20 ∧
      (shellCells3 S₀ 2).card = 45 := by
  classical
  have h0 : (shellCells3 S₀ 0).card = 1 := by
    have hset : shellCells3 S₀ 0 = {S₀} := by
      ext S
      simp [shellCells3, pairConfig_inter_eq_two_iff]
    rw [hset, Finset.card_singleton]
  have h1 : (shellCells3 S₀ 1).card = 20 := by
    have hbij : (shellCells3 S₀ 1).card =
        ((S₀.1 ×ˢ (Finset.univ \ S₀.1)).card) := by
      let interPick : ∀ S : PairConfig 12 2, (S.1 ∩ S₀.1).card = 1 → Fin 12 :=
        fun S h => Classical.choose (Finset.card_eq_one.mp h)
      have hinterPick : ∀ (S : PairConfig 12 2) (h : (S.1 ∩ S₀.1).card = 1),
          S.1 ∩ S₀.1 = {interPick S h} :=
        fun S h => Classical.choose_spec (Finset.card_eq_one.mp h)
      have hdiff_one : ∀ (S : PairConfig 12 2), (S.1 ∩ S₀.1).card = 1 →
          (S.1 \ S₀.1).card = 1 := by
        intro S h
        have hs := Finset.card_sdiff_add_card_inter S.1 S₀.1
        rw [PairConfig.card_eq S, h] at hs
        omega
      let diffPick : ∀ S : PairConfig 12 2, (S.1 ∩ S₀.1).card = 1 → Fin 12 :=
        fun S h => Classical.choose (Finset.card_eq_one.mp (hdiff_one S h))
      have hdiffPick : ∀ (S : PairConfig 12 2) (h : (S.1 ∩ S₀.1).card = 1),
          S.1 \ S₀.1 = {diffPick S h} :=
        fun S h => Classical.choose_spec (Finset.card_eq_one.mp (hdiff_one S h))
      refine Finset.card_bij
        (fun S hS =>
          (interPick S (Finset.mem_filter.mp hS).2,
           diffPick S (Finset.mem_filter.mp hS).2))
        ?_ ?_ ?_
      · intro S hS
        have h1' : (S.1 ∩ S₀.1).card = 1 := (Finset.mem_filter.mp hS).2
        have ha_mem : interPick S h1' ∈ S.1 ∩ S₀.1 := by
          rw [hinterPick S h1']; simp
        have hb_mem : diffPick S h1' ∈ S.1 \ S₀.1 := by
          rw [hdiffPick S h1']; simp
        exact Finset.mem_product.mpr ⟨(Finset.mem_inter.mp ha_mem).2,
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hb_mem).2⟩⟩
      · intro S hS T hT hEq
        have h1S := (Finset.mem_filter.mp hS).2
        have h1T := (Finset.mem_filter.mp hT).2
        have haEq : interPick S h1S = interPick T h1T := congrArg Prod.fst hEq
        have hbEq : diffPick S h1S = diffPick T h1T := congrArg Prod.snd hEq
        have hInt : S.1 ∩ S₀.1 = T.1 ∩ S₀.1 := by
          rw [hinterPick S h1S, hinterPick T h1T, haEq]
        have hDiff : S.1 \ S₀.1 = T.1 \ S₀.1 := by
          rw [hdiffPick S h1S, hdiffPick T h1T, hbEq]
        apply PairConfig.ext
        rw [← Finset.sdiff_union_inter S.1 S₀.1, ← Finset.sdiff_union_inter T.1 S₀.1,
          hDiff, hInt]
      · rintro ⟨a, b⟩ hab
        rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
        have hb_not : b ∉ S₀.1 := (Finset.mem_sdiff.mp hb).2
        have hab_ne : a ≠ b := fun h => hb_not (h ▸ ha)
        let S : PairConfig 12 2 := pairOf hab_ne
        have hInt : S.1 ∩ S₀.1 = {a} := by
          ext x
          simp only [S, pairOf, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hx⟩
            · rfl
            · exact False.elim (hb_not hx)
          · rintro rfl
            exact ⟨Or.inl rfl, ha⟩
        have hDiff : S.1 \ S₀.1 = {b} := by
          ext x
          simp only [S, pairOf, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hx⟩
            · exact False.elim (hx ha)
            · rfl
          · rintro rfl
            exact ⟨Or.inr rfl, hb_not⟩
        have h1' : (S.1 ∩ S₀.1).card = 1 := by rw [hInt, Finset.card_singleton]
        refine ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1'⟩, ?_⟩
        refine Prod.ext ?_ ?_
        · have hspec := hinterPick S h1'
          rw [hInt] at hspec
          exact (Finset.singleton_inj.mp hspec).symm
        · have hspec := hdiffPick S h1'
          rw [hDiff] at hspec
          exact (Finset.singleton_inj.mp hspec).symm
    rw [hbij, Finset.card_product, PairConfig.card_eq S₀,
      Finset.card_sdiff_of_subset (Finset.subset_univ S₀.1),
      Finset.card_univ, Fintype.card_fin, PairConfig.card_eq S₀]
  have h2 : (shellCells3 S₀ 2).card = 45 := by
    have hbij : (shellCells3 S₀ 2).card =
        ((Finset.univ \ S₀.1).powersetCard 2).card := by
      refine Finset.card_bij (fun S _ => S.1) ?_ ?_ ?_
      · intro S hS
        rw [Finset.mem_powersetCard]
        refine ⟨?_, PairConfig.card_eq S⟩
        intro x hx
        have h0' : (S.1 ∩ S₀.1).card = 0 := (Finset.mem_filter.mp hS).2
        have hdisj : Disjoint S.1 S₀.1 := Finset.disjoint_iff_inter_eq_empty.mpr
          (Finset.card_eq_zero.mp h0')
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp hdisj hx⟩
      · intro S _ T _ hEq
        exact PairConfig.ext hEq
      · intro s hs
        rw [Finset.mem_powersetCard] at hs
        let S : PairConfig 12 2 := ⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hs.2⟩⟩
        have h0' : (S.1 ∩ S₀.1).card = 0 := by
          rw [Finset.card_eq_zero, ← Finset.disjoint_iff_inter_eq_empty, Finset.disjoint_left]
          intro x hx hxS₀
          exact (Finset.mem_sdiff.mp (hs.1 hx)).2 hxS₀
        exact ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0'⟩, rfl⟩
    rw [hbij, Finset.card_powersetCard,
      Finset.card_sdiff_of_subset (Finset.subset_univ S₀.1),
      Finset.card_univ, Fintype.card_fin, PairConfig.card_eq S₀]
    decide
  exact ⟨h0, h1, h2⟩

private def singlePick {α : Type*} (s : Finset α) (hs : s.card = 1) : α :=
  Classical.choose (Finset.card_eq_one.mp hs)

private lemma singlePick_spec {α : Type*} (s : Finset α) (hs : s.card = 1) :
    s = {singlePick s hs} :=
  Classical.choose_spec (Finset.card_eq_one.mp hs)

private lemma singlePick_mem {α : Type*} (s : Finset α) (hs : s.card = 1) :
    singlePick s hs ∈ s :=
  (Finset.ext_iff.mp (singlePick_spec s hs) (singlePick s hs)).mpr (Finset.mem_singleton_self _)

private lemma singlePick_eq_of_eq_singleton {α : Type*} {s : Finset α} (hs : s.card = 1)
    {a : α} (ha : s = {a}) : singlePick s hs = a :=
  Finset.mem_singleton.mp ((Finset.ext_iff.mp ha (singlePick s hs)).mp (singlePick_mem s hs))

@[elab_as_elim]
private lemma fin3_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (s : Fin 3) : P s := by
  fin_cases s
  · exact h0
  · exact h1
  · exact h2

@[elab_as_elim]
private lemma fin4_cases {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (s : Fin 4) : P s := by
  fin_cases s
  · exact h0
  · exact h1
  · exact h2
  · exact h3

@[elab_as_elim]
private lemma fin5_cases {P : Fin 5 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) (s : Fin 5) : P s := by
  fin_cases s
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4

private lemma shellCells3_nonempty (S₀ : PairConfig 12 2) (r : Fin 3) :
    (shellCells3 S₀ r).Nonempty := by
  obtain ⟨h0, h1, h2⟩ := shellCells3_card S₀
  induction r using fin3_cases
  · exact Finset.card_pos.mp (by omega)
  · exact Finset.card_pos.mp (by omega)
  · exact Finset.card_pos.mp (by omega)

theorem collectiveBasis3_orthonormal (S₀ : PairConfig 12 2) (r s : Fin 3) :
    dotProduct (collectiveBasis3 S₀ r) (collectiveBasis3 S₀ s) = if r = s then 1 else 0 :=
  partIndicatorVec_dot_eq (shellCells3 S₀) (shellCells3_disj S₀) (shellCells3_nonempty S₀) r s

theorem collectiveProj3_idem (S₀ : PairConfig 12 2) :
    collectiveProj3 S₀ * collectiveProj3 S₀ = collectiveProj3 S₀ :=
  projOfPartition_idem (shellCells3 S₀) (shellCells3_disj S₀) (shellCells3_nonempty S₀)

theorem collectiveProj3_symm (S₀ : PairConfig 12 2) :
    (collectiveProj3 S₀)ᵀ = collectiveProj3 S₀ :=
  projOfPartition_symm (shellCells3 S₀)

theorem collectiveProj3_trace (S₀ : PairConfig 12 2) :
    Matrix.trace (collectiveProj3 S₀) = 3 := by
  unfold collectiveProj3
  exact projOfPartition_trace (shellCells3 S₀) (shellCells3_nonempty S₀)

/-- Helper: decompose any `S : PairConfig Ω 2` into two distinct slots `a ≠ b` with `S = pairOf hab`. -/
private lemma exists_pairOf {Ω : ℕ} (S : PairConfig Ω 2) :
    ∃ (a b : Fin Ω) (hab : a ≠ b), S = pairOf hab := by
  obtain ⟨a, b, hab, hS⟩ := Finset.card_eq_two.mp (PairConfig.card_eq S)
  exact ⟨a, b, hab, PairConfig.ext hS⟩

/-- Helper: sum of `pairAdjacency 12 2 S T` over `T ∈ C` equals the sum over the two
half-neighborhoods `{ {a, w} | w ∉ {a, b} }` and `{ {b, w} | w ∉ {a, b} }`. -/
private lemma sum_pairAdjacency_filter {a b : Fin 12} (hab : a ≠ b)
    (C : Finset (PairConfig 12 2)) :
    (∑ T ∈ C, pairAdjacency 12 2 (pairOf hab) T) =
      ((Finset.univ.filter fun w : Fin 12 =>
          ∃ hw : a ≠ w, w ≠ b ∧ pairOf hw ∈ C).card : ℝ) +
        ((Finset.univ.filter fun w : Fin 12 =>
          ∃ hw : b ≠ w, w ≠ a ∧ pairOf hw ∈ C).card : ℝ) := by
  classical
  let S := pairOf hab
  let adjC := C.filter fun T => pairAdjacency 12 2 S T = 1
  have hsum : (∑ T ∈ C, pairAdjacency 12 2 S T) = (adjC.card : ℝ) := by
    have hpt : ∀ T ∈ C,
        pairAdjacency 12 2 S T = if T ∈ adjC then (1 : ℝ) else 0 := by
      intro T hTC
      unfold pairAdjacency
      by_cases hadj : (S.1 \ T.1).card = 1 ∧ (T.1 \ S.1).card = 1
      · have hTadj : T ∈ adjC := Finset.mem_filter.mpr ⟨hTC, by simp [pairAdjacency, hadj]⟩
        simp [hadj, hTadj]
      · have hTadj : T ∉ adjC := by
          intro hmem
          have h1 := (Finset.mem_filter.mp hmem).2
          simp [pairAdjacency, hadj] at h1
        simp [hadj, hTadj]
    have hsumC : (∑ T ∈ C, pairAdjacency 12 2 S T) = ∑ T ∈ C, if T ∈ adjC then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl hpt
    rw [hsumC, Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.filter_subset _ _),
      Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsum]
  let Wa := Finset.univ.filter fun w : Fin 12 => ∃ hw : a ≠ w, w ≠ b ∧ pairOf hw ∈ C
  let Wb := Finset.univ.filter fun w : Fin 12 => ∃ hw : b ≠ w, w ≠ a ∧ pairOf hw ∈ C
  have hcard : adjC.card = Wa.card + Wb.card := by
    let f : Fin 12 ⊕ Fin 12 → PairConfig 12 2 := fun x =>
      match x with
      | Sum.inl w => if hw : a ≠ w then pairOf hw else S
      | Sum.inr w => if hw : b ≠ w then pairOf hw else S
    rw [← Finset.card_disjSum Wa Wb]
    refine (Finset.card_bij (s := Wa.disjSum Wb) (t := adjC) (fun x _ => f x) ?_ ?_ ?_).symm
    · rintro (w | w) hx
      · rw [Finset.inl_mem_disjSum] at hx
        simp only [Wa, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        rcases hx with ⟨haw, hwb, hmem⟩
        have hfw : f (Sum.inl w) = pairOf haw := by
          dsimp only [f]
          (split_ifs; rfl)
        rw [hfw]
        refine Finset.mem_filter.mpr ⟨hmem, ?_⟩
        have hdiff1 : S.1 \ (pairOf haw).1 = {b} := by
          ext z
          simp only [S, pairOf, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hnot⟩
            · exact False.elim (hnot (Or.inl rfl))
            · rfl
          · rintro rfl
            exact ⟨Or.inr rfl, fun h => by rcases h with rfl | rfl; exact hab rfl; exact hwb rfl⟩
        have hdiff2 : (pairOf haw).1 \ S.1 = {w} := by
          ext z
          simp only [S, pairOf, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hnot⟩
            · exact False.elim (hnot (Or.inl rfl))
            · rfl
          · rintro rfl
            exact ⟨Or.inr rfl, fun h => by rcases h with rfl | rfl; exact haw rfl; exact hwb rfl⟩
        simp [pairAdjacency, hdiff1, hdiff2]
      · rw [Finset.inr_mem_disjSum] at hx
        simp only [Wb, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        rcases hx with ⟨hbw, hwa, hmem⟩
        have hfw : f (Sum.inr w) = pairOf hbw := by
          dsimp only [f]
          (split_ifs; rfl)
        rw [hfw]
        refine Finset.mem_filter.mpr ⟨hmem, ?_⟩
        have hdiff1 : S.1 \ (pairOf hbw).1 = {a} := by
          ext z
          simp only [S, pairOf, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hnot⟩
            · rfl
            · exact False.elim (hnot (Or.inl rfl))
          · rintro rfl
            exact ⟨Or.inl rfl, fun h => by rcases h with rfl | rfl; exact hab rfl; exact hwa rfl⟩
        have hdiff2 : (pairOf hbw).1 \ S.1 = {w} := by
          ext z
          simp only [S, pairOf, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hnot⟩
            · exact False.elim (hnot (Or.inr rfl))
            · rfl
          · rintro rfl
            exact ⟨Or.inr rfl, fun h => by rcases h with rfl | rfl; exact hwa rfl; exact hbw rfl⟩
        simp [pairAdjacency, hdiff1, hdiff2]
    · rintro (w₁ | w₁) h₁ (w₂ | w₂) h₂ hEq
      · rw [Finset.inl_mem_disjSum] at h₁ h₂
        simp only [Wa, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
        rcases h₁ with ⟨hw₁, hwb₁, _⟩
        rcases h₂ with ⟨hw₂, hwb₂, _⟩
        have hfw1 : f (Sum.inl w₁) = pairOf hw₁ := by
          dsimp only [f]; (split_ifs; rfl)
        have hfw2 : f (Sum.inl w₂) = pairOf hw₂ := by
          dsimp only [f]; (split_ifs; rfl)
        rw [hfw1, hfw2] at hEq
        have h12 : ({a, w₁} : Finset (Fin 12)) = {a, w₂} := congrArg Subtype.val hEq
        have hw12 : w₁ ∈ ({a, w₂} : Finset (Fin 12)) := h12 ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw12
        rcases hw12 with rfl | rfl
        · exact False.elim (hw₁ rfl)
        · rfl
      · rw [Finset.inl_mem_disjSum] at h₁
        rw [Finset.inr_mem_disjSum] at h₂
        simp only [Wa, Finset.mem_filter, Finset.mem_univ, true_and] at h₁
        simp only [Wb, Finset.mem_filter, Finset.mem_univ, true_and] at h₂
        rcases h₁ with ⟨hw₁, hwb₁, _⟩
        rcases h₂ with ⟨hw₂, hwa₂, _⟩
        have hfw1 : f (Sum.inl w₁) = pairOf hw₁ := by
          dsimp only [f]; (split_ifs; rfl)
        have hfw2 : f (Sum.inr w₂) = pairOf hw₂ := by
          dsimp only [f]; (split_ifs; rfl)
        rw [hfw1, hfw2] at hEq
        have h12 : ({a, w₁} : Finset (Fin 12)) = {b, w₂} := congrArg Subtype.val hEq
        have hb : b ∈ ({a, w₁} : Finset (Fin 12)) := h12.symm ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with hba | rfl
        · exact False.elim (hab hba.symm)
        · exact False.elim (hwb₁ rfl)
      · rw [Finset.inr_mem_disjSum] at h₁
        rw [Finset.inl_mem_disjSum] at h₂
        simp only [Wb, Finset.mem_filter, Finset.mem_univ, true_and] at h₁
        simp only [Wa, Finset.mem_filter, Finset.mem_univ, true_and] at h₂
        rcases h₁ with ⟨hw₁, hwa₁, _⟩
        rcases h₂ with ⟨hw₂, hwb₂, _⟩
        have hfw1 : f (Sum.inr w₁) = pairOf hw₁ := by
          dsimp only [f]; (split_ifs; rfl)
        have hfw2 : f (Sum.inl w₂) = pairOf hw₂ := by
          dsimp only [f]; (split_ifs; rfl)
        rw [hfw1, hfw2] at hEq
        have h12 : ({b, w₁} : Finset (Fin 12)) = {a, w₂} := congrArg Subtype.val hEq
        have ha : a ∈ ({b, w₁} : Finset (Fin 12)) := h12.symm ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with hab' | rfl
        · exact False.elim (hab hab')
        · exact False.elim (hwa₁ rfl)
      · rw [Finset.inr_mem_disjSum] at h₁ h₂
        simp only [Wb, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
        rcases h₁ with ⟨hw₁, _, _⟩
        rcases h₂ with ⟨hw₂, _, _⟩
        have hfw1 : f (Sum.inr w₁) = pairOf hw₁ := by
          dsimp only [f]; (split_ifs; rfl)
        have hfw2 : f (Sum.inr w₂) = pairOf hw₂ := by
          dsimp only [f]; (split_ifs; rfl)
        rw [hfw1, hfw2] at hEq
        have h12 : ({b, w₁} : Finset (Fin 12)) = {b, w₂} := congrArg Subtype.val hEq
        have hw12 : w₁ ∈ ({b, w₂} : Finset (Fin 12)) := h12 ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw12
        rcases hw12 with rfl | rfl
        · exact False.elim (hw₁ rfl)
        · rfl
    · intro T hT
      rcases Finset.mem_filter.mp hT with ⟨hTC, hA⟩
      have hpair : (S.1 \ T.1).card = 1 ∧ (T.1 \ S.1).card = 1 := by
        unfold pairAdjacency at hA
        split_ifs at hA with h
        · exact h
        · norm_num at hA
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hpair.1
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hpair.2
      have hx_mem : x ∈ S.1 \ T.1 := by rw [hx]; simp
      have hw_mem : w ∈ T.1 \ S.1 := by rw [hw]; simp
      have hxS : x ∈ S.1 := (Finset.mem_sdiff.mp hx_mem).1
      have hxT : x ∉ T.1 := (Finset.mem_sdiff.mp hx_mem).2
      have hwT : w ∈ T.1 := (Finset.mem_sdiff.mp hw_mem).1
      have hwS : w ∉ S.1 := (Finset.mem_sdiff.mp hw_mem).2
      have hwa : w ≠ a := fun h => hwS (by simp [S, pairOf, h])
      have hwb : w ≠ b := fun h => hwS (by simp [S, pairOf, h])
      have hx_ab : x = a ∨ x = b := by simpa [S, pairOf] using hxS
      have hT_eq : ∀ {u : Fin 12} (hu : u ∈ S.1) (huT : u ∈ T.1) (huw : u ≠ w),
          pairOf huw = T := by
        intro u _ huT huw
        apply PairConfig.ext
        have hsub : (pairOf huw).1 ⊆ T.1 := by
          intro z hz
          simp only [pairOf, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        exact Finset.eq_of_subset_of_card_le hsub
          (by rw [PairConfig.card_eq T, PairConfig.card_eq (pairOf huw)])
      rcases hx_ab with rfl | rfl
      · have hbT : b ∈ T.1 := by
          by_contra hbT
          have hb_sdiff : b ∈ S.1 \ T.1 := Finset.mem_sdiff.mpr ⟨by simp [S, pairOf], hbT⟩
          rw [hx, Finset.mem_singleton] at hb_sdiff
          exact hab hb_sdiff.symm
        have hTbw := hT_eq (by simp [S, pairOf]) hbT hwb.symm
        refine ⟨Sum.inr w, Finset.inr_mem_disjSum.mpr ?_, ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwb.symm, hwa, hTbw ▸ hTC⟩
        · dsimp only [f]
          split_ifs with h'
          · exact hTbw
          · exact False.elim (h' hwb.symm)
      · have haT : a ∈ T.1 := by
          by_contra haT
          have ha_sdiff : a ∈ S.1 \ T.1 := Finset.mem_sdiff.mpr ⟨by simp [S, pairOf], haT⟩
          rw [hx, Finset.mem_singleton] at ha_sdiff
          exact hab ha_sdiff
        have hTaw := hT_eq (by simp [S, pairOf]) haT hwa.symm
        refine ⟨Sum.inl w, Finset.inl_mem_disjSum.mpr ?_, ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwa.symm, hwb, hTaw ▸ hTC⟩
        · dsimp only [f]
          split_ifs with h'
          · exact hTaw
          · exact False.elim (h' hwa.symm)
  rw [hcard, Nat.cast_add]

private lemma card_pairOf_inter_S0 {u w : Fin 12} (huw : u ≠ w) (S₀ : Finset (Fin 12)) :
    ((pairOf huw).1 ∩ S₀).card = (if u ∈ S₀ then 1 else 0) + (if w ∈ S₀ then 1 else 0) := by
  have hinter : (pairOf huw).1 ∩ S₀ =
      (if u ∈ S₀ then {u} else ∅) ∪ (if w ∈ S₀ then {w} else ∅) := by
    ext z
    simp only [pairOf, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
    by_cases hu : u ∈ S₀ <;> by_cases hw : w ∈ S₀ <;> simp [hu, hw] <;> aesop
  rw [hinter]
  have hdisj : Disjoint (if u ∈ S₀ then ({u} : Finset (Fin 12)) else ∅)
      (if w ∈ S₀ then {w} else ∅) := by
    by_cases hu : u ∈ S₀ <;> by_cases hw : w ∈ S₀ <;> simp [hu, hw, huw]
  rw [Finset.card_union_of_disjoint hdisj]
  by_cases hu : u ∈ S₀ <;> by_cases hw : w ∈ S₀ <;> simp [hu, hw]

private lemma pair_nbhd_card_congr {u v : Fin 12} {C : Finset (PairConfig 12 2)}
    {inst : DecidablePred fun w : Fin 12 => ∃ hw : u ≠ w, w ≠ v ∧ pairOf hw ∈ C}
    {p : Fin 12 → Prop} [DecidablePred p]
    (hp : ∀ w : Fin 12, (∃ hw : u ≠ w, w ≠ v ∧ pairOf hw ∈ C) ↔ p w) :
    ((@Finset.filter (Fin 12) (fun w : Fin 12 => ∃ hw : u ≠ w, w ≠ v ∧ pairOf hw ∈ C) inst
      Finset.univ).card : ℝ) = ((Finset.univ.filter p).card : ℝ) := by
  classical
  congr 2
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact hp w

private lemma vecHead_cons_val {n : ℕ} {α : Type*} (a : α) (u : Fin n → α) :
    Matrix.vecHead (Matrix.vecCons a u) = a := rfl

private lemma vecTail_cons_val {n : ℕ} {α : Type*} (a : α) (u : Fin n → α) :
    Matrix.vecTail (Matrix.vecCons a u) = u := rfl

private lemma shellCells3_equitable (S₀ : PairConfig 12 2) :
    ∀ r s : Fin 3, ∀ S ∈ shellCells3 S₀ r,
      (∑ T ∈ shellCells3 S₀ s, pairAdjacency 12 2 S T) =
        ![![0, 20, 0], ![1, 10, 9], ![0, 4, 16]] r s := by
  have hS0card : S₀.1.card = 2 := PairConfig.card_eq S₀
  have hcomp_card : (Finset.univ \ S₀.1).card = 10 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      hS0card]
  intro r
  induction r using fin3_cases <;> intro s S hS <;>
    obtain ⟨a, b, hab, rfl⟩ := exists_pairOf S <;>
    rw [sum_pairAdjacency_filter hab (shellCells3 S₀ s)]
  · have hinterS : ((pairOf hab).1 ∩ S₀.1).card = 2 := (Finset.mem_filter.mp hS).2
    have ha : a ∈ S₀.1 := by
      have := card_pairOf_inter_S0 hab S₀.1
      rw [hinterS] at this
      by_cases ha' : a ∈ S₀.1 <;> by_cases hb' : b ∈ S₀.1 <;> simp [ha', hb'] at this
      exact ha'
    have hb : b ∈ S₀.1 := by
      have := card_pairOf_inter_S0 hab S₀.1
      rw [hinterS] at this
      by_cases ha' : a ∈ S₀.1 <;> by_cases hb' : b ∈ S₀.1 <;> simp [ha', hb'] at this
      exact hb'
    rw [show (![![0, 20, 0], ![1, 10, 9], ![0, 4, 16]] : Matrix (Fin 3) (Fin 3) ℝ) 0 s =
      (![0, 20, 0] : Fin 3 → ℝ) s by simp]
    induction s using fin3_cases <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, vecHead_cons_val, vecTail_cons_val]
    · rw [pair_nbhd_card_congr (p := fun w => ∃ hw : a ≠ w, w ≠ b ∧ ((pairOf hw).1 ∩ S₀.1).card = 2)
          (by simp [shellCells3]),
        pair_nbhd_card_congr (p := fun w => ∃ hw : b ≠ w, w ≠ a ∧ ((pairOf hw).1 ∩ S₀.1).card = 2)
          (by simp [shellCells3])]
      have hwa : (Finset.univ.filter fun w : Fin 12 =>
          ∃ hw : a ≠ w, w ≠ b ∧ ((pairOf hw).1 ∩ S₀.1).card = 2) = ∅ := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨haw, hwb, hw2⟩
        rw [card_pairOf_inter_S0 haw S₀.1] at hw2
        by_cases hw0 : w ∈ S₀.1
        · have hsub : ({a, b, w} : Finset (Fin 12)) ⊆ S₀.1 := by
            intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> assumption
          have h3 : ({a, b, w} : Finset (Fin 12)).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hab, haw]),
              Finset.card_insert_of_notMem (by simp [hwb.symm]), Finset.card_singleton]
          have hle := Finset.card_le_card hsub
          omega
        · simp [ha, hw0] at hw2
      have hwb : (Finset.univ.filter fun w : Fin 12 =>
          ∃ hw : b ≠ w, w ≠ a ∧ ((pairOf hw).1 ∩ S₀.1).card = 2) = ∅ := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨hbw, hwa, hw2⟩
        rw [card_pairOf_inter_S0 hbw S₀.1] at hw2
        by_cases hw0 : w ∈ S₀.1
        · have hsub : ({a, b, w} : Finset (Fin 12)) ⊆ S₀.1 := by
            intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> assumption
          have h3 : ({a, b, w} : Finset (Fin 12)).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hab, hwa.symm]),
              Finset.card_insert_of_notMem (by simp [hbw]), Finset.card_singleton]
          have hle := Finset.card_le_card hsub
          omega
        · simp [hb, hw0] at hw2
      rw [hwa, hwb, Finset.card_empty]
      norm_num
    · rw [pair_nbhd_card_congr (p := fun w => ∃ hw : a ≠ w, w ≠ b ∧ ((pairOf hw).1 ∩ S₀.1).card = 1)
          (by simp [shellCells3]),
        pair_nbhd_card_congr (p := fun w => ∃ hw : b ≠ w, w ≠ a ∧ ((pairOf hw).1 ∩ S₀.1).card = 1)
          (by simp [shellCells3])]
      have hwa : (Finset.univ.filter fun w : Fin 12 =>
          ∃ hw : a ≠ w, w ≠ b ∧ ((pairOf hw).1 ∩ S₀.1).card = 1) = Finset.univ \ S₀.1 := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
        constructor
        · rintro ⟨haw, hwb, hw1⟩
          rw [card_pairOf_inter_S0 haw S₀.1] at hw1
          by_cases hw0 : w ∈ S₀.1
          · simp [ha, hw0] at hw1
          · exact hw0
        · intro hw0
          have haw : a ≠ w := fun h => hw0 (h ▸ ha)
          have hwb : w ≠ b := fun h => hw0 (h ▸ hb)
          exact ⟨haw, hwb, by rw [card_pairOf_inter_S0 haw S₀.1]; simp [ha, hw0]⟩
      have hwb : (Finset.univ.filter fun w : Fin 12 =>
          ∃ hw : b ≠ w, w ≠ a ∧ ((pairOf hw).1 ∩ S₀.1).card = 1) = Finset.univ \ S₀.1 := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
        constructor
        · rintro ⟨hbw, hwa, hw1⟩
          rw [card_pairOf_inter_S0 hbw S₀.1] at hw1
          by_cases hw0 : w ∈ S₀.1
          · simp [hb, hw0] at hw1
          · exact hw0
        · intro hw0
          have hbw : b ≠ w := fun h => hw0 (h ▸ hb)
          have hwa : w ≠ a := fun h => hw0 (h ▸ ha)
          exact ⟨hbw, hwa, by rw [card_pairOf_inter_S0 hbw S₀.1]; simp [hb, hw0]⟩
      rw [hwa, hwb, hcomp_card]
      norm_num
    · rw [pair_nbhd_card_congr (p := fun w => ∃ hw : a ≠ w, w ≠ b ∧ ((pairOf hw).1 ∩ S₀.1).card = 0)
          (by simp [shellCells3]),
        pair_nbhd_card_congr (p := fun w => ∃ hw : b ≠ w, w ≠ a ∧ ((pairOf hw).1 ∩ S₀.1).card = 0)
          (by simp [shellCells3])]
      have hwa : (Finset.univ.filter fun w : Fin 12 =>
          ∃ hw : a ≠ w, w ≠ b ∧ ((pairOf hw).1 ∩ S₀.1).card = 0) = ∅ := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨haw, _, hw0⟩
        rw [card_pairOf_inter_S0 haw S₀.1] at hw0
        simp [ha] at hw0
      have hwb : (Finset.univ.filter fun w : Fin 12 =>
          ∃ hw : b ≠ w, w ≠ a ∧ ((pairOf hw).1 ∩ S₀.1).card = 0) = ∅ := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨hbw, _, hw0⟩
        rw [card_pairOf_inter_S0 hbw S₀.1] at hw0
        simp [hb] at hw0
      rw [hwa, hwb, Finset.card_empty]
      norm_num
  · -- shell 1: one of {a, b} in S₀, one outside S₀; without loss check both cases
    have hinterS : ((pairOf hab).1 ∩ S₀.1).card = 1 := (Finset.mem_filter.mp hS).2
    have hab_cases : (a ∈ S₀.1 ∧ b ∉ S₀.1) ∨ (b ∈ S₀.1 ∧ a ∉ S₀.1) := by
      have := card_pairOf_inter_S0 hab S₀.1
      rw [hinterS] at this
      by_cases ha' : a ∈ S₀.1 <;> by_cases hb' : b ∈ S₀.1 <;> simp [ha', hb'] at this ⊢
    have hbranch : ∀ {u v : Fin 12} (huv : u ≠ v) (hu : u ∈ S₀.1) (hv : v ∉ S₀.1),
        (Finset.univ.filter fun w : Fin 12 =>
          ∃ hw : u ≠ w, w ≠ v ∧ ((pairOf hw).1 ∩ S₀.1).card = 2).card +
        (Finset.univ.filter fun w : Fin 12 =>
          ∃ hw : v ≠ w, w ≠ u ∧ ((pairOf hw).1 ∩ S₀.1).card = 2).card = 1 ∧
        (Finset.univ.filter fun w : Fin 12 =>
          ∃ hw : u ≠ w, w ≠ v ∧ ((pairOf hw).1 ∩ S₀.1).card = 1).card +
        (Finset.univ.filter fun w : Fin 12 =>
          ∃ hw : v ≠ w, w ≠ u ∧ ((pairOf hw).1 ∩ S₀.1).card = 1).card = 10 ∧
        (Finset.univ.filter fun w : Fin 12 =>
          ∃ hw : u ≠ w, w ≠ v ∧ ((pairOf hw).1 ∩ S₀.1).card = 0).card +
        (Finset.univ.filter fun w : Fin 12 =>
          ∃ hw : v ≠ w, w ≠ u ∧ ((pairOf hw).1 ∩ S₀.1).card = 0).card = 9 := by
      intro u v huv hu hv
      have hu_other_card : (S₀.1.erase u).card = 1 := by
        rw [Finset.card_erase_of_mem hu, hS0card]
      obtain ⟨u', hu'⟩ := Finset.card_eq_one.mp hu_other_card
      have hu'_mem : u' ∈ S₀.1.erase u := by rw [hu']; simp
      have hu'S₀ : u' ∈ S₀.1 := (Finset.mem_erase.mp hu'_mem).2
      have hu'u : u' ≠ u := (Finset.mem_erase.mp hu'_mem).1
      have hS₀_eq : S₀.1 = {u, u'} := by
        ext x
        have := Finset.insert_erase hu
        rw [← this, hu']
      have hu'v : u' ≠ v := fun h => hv (h ▸ hu'S₀)
      have h2u : (Finset.univ.filter fun w : Fin 12 =>
          ∃ hw : u ≠ w, w ≠ v ∧ ((pairOf hw).1 ∩ S₀.1).card = 2) = {u'} := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨huw, _, hw2⟩
          rw [card_pairOf_inter_S0 huw S₀.1] at hw2
          have hwS₀ : w ∈ S₀.1 := by by_contra h; simp [hu, h] at hw2
          rw [hS₀_eq] at hwS₀
          simp only [Finset.mem_insert, Finset.mem_singleton] at hwS₀
          exact hwS₀.resolve_left huw.symm
        · rintro rfl
          exact ⟨hu'u.symm, hu'v, by rw [card_pairOf_inter_S0 hu'u.symm S₀.1]; simp [hu, hu'S₀]⟩
      have h2v : (Finset.univ.filter fun w : Fin 12 =>
          ∃ hw : v ≠ w, w ≠ u ∧ ((pairOf hw).1 ∩ S₀.1).card = 2) = ∅ := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨hvw, _, hw2⟩
        rw [card_pairOf_inter_S0 hvw S₀.1] at hw2
        by_cases hw0 : w ∈ S₀.1 <;> simp [hv, hw0] at hw2
      have h1u : (Finset.univ.filter fun w : Fin 12 =>
          ∃ hw : u ≠ w, w ≠ v ∧ ((pairOf hw).1 ∩ S₀.1).card = 1) = (Finset.univ \ S₀.1).erase v := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, Finset.mem_sdiff]
        constructor
        · rintro ⟨huw, hwv, hw1⟩
          rw [card_pairOf_inter_S0 huw S₀.1] at hw1
          have hw0 : w ∉ S₀.1 := by by_contra h; simp [hu, h] at hw1
          exact ⟨hwv, hw0⟩
        · rintro ⟨hwv, hw0⟩
          have huw : u ≠ w := fun h => hw0 (h ▸ hu)
          exact ⟨huw, hwv, by rw [card_pairOf_inter_S0 huw S₀.1]; simp [hu, hw0]⟩
      have h1v : (Finset.univ.filter fun w : Fin 12 =>
          ∃ hw : v ≠ w, w ≠ u ∧ ((pairOf hw).1 ∩ S₀.1).card = 1) = {u'} := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨hvw, hwu, hw1⟩
          rw [card_pairOf_inter_S0 hvw S₀.1] at hw1
          have hwS₀ : w ∈ S₀.1 := by by_contra h; simp [hv, h] at hw1
          rw [hS₀_eq] at hwS₀
          simp only [Finset.mem_insert, Finset.mem_singleton] at hwS₀
          exact hwS₀.resolve_left hwu
        · rintro rfl
          exact ⟨hu'v.symm, hu'u, by rw [card_pairOf_inter_S0 hu'v.symm S₀.1]; simp [hv, hu'S₀]⟩
      have h0u : (Finset.univ.filter fun w : Fin 12 =>
          ∃ hw : u ≠ w, w ≠ v ∧ ((pairOf hw).1 ∩ S₀.1).card = 0) = ∅ := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨huw, _, hw0⟩
        rw [card_pairOf_inter_S0 huw S₀.1] at hw0
        simp [hu] at hw0
      have h0v : (Finset.univ.filter fun w : Fin 12 =>
          ∃ hw : v ≠ w, w ≠ u ∧ ((pairOf hw).1 ∩ S₀.1).card = 0) = (Finset.univ \ S₀.1).erase v := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, Finset.mem_sdiff]
        constructor
        · rintro ⟨hvw, _, hw0⟩
          rw [card_pairOf_inter_S0 hvw S₀.1] at hw0
          have hwS₀ : w ∉ S₀.1 := by by_contra h; simp [hv, h] at hw0
          exact ⟨hvw.symm, hwS₀⟩
        · rintro ⟨hwv, hw0⟩
          have hvw : v ≠ w := hwv.symm
          have hwu : w ≠ u := fun h => hw0 (h ▸ hu)
          exact ⟨hvw, hwu, by rw [card_pairOf_inter_S0 hvw S₀.1]; simp [hv, hw0]⟩
      have hv_in : v ∈ Finset.univ \ S₀.1 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩
      have herase_card : ((Finset.univ \ S₀.1).erase v).card = 9 := by
        rw [Finset.card_erase_of_mem hv_in, hcomp_card]
      rw [h2u, h2v, h1u, h1v, h0u, h0v, Finset.card_singleton, Finset.card_empty, herase_card]
      exact ⟨rfl, rfl, rfl⟩
    rcases hab_cases with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · obtain ⟨hb2, hb1, hb0⟩ := hbranch hab ha hb
      rw [show (![![0, 20, 0], ![1, 10, 9], ![0, 4, 16]] : Matrix (Fin 3) (Fin 3) ℝ) 1 s =
        (![1, 10, 9] : Fin 3 → ℝ) s by simp]
      induction s using fin3_cases <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, vecHead_cons_val, vecTail_cons_val]
      · rw [pair_nbhd_card_congr (p := fun w => ∃ hw : a ≠ w, w ≠ b ∧ ((pairOf hw).1 ∩ S₀.1).card = 2)
            (by simp [shellCells3]),
          pair_nbhd_card_congr (p := fun w => ∃ hw : b ≠ w, w ≠ a ∧ ((pairOf hw).1 ∩ S₀.1).card = 2)
            (by simp [shellCells3])]
        exact_mod_cast hb2
      · rw [pair_nbhd_card_congr (p := fun w => ∃ hw : a ≠ w, w ≠ b ∧ ((pairOf hw).1 ∩ S₀.1).card = 1)
            (by simp [shellCells3]),
          pair_nbhd_card_congr (p := fun w => ∃ hw : b ≠ w, w ≠ a ∧ ((pairOf hw).1 ∩ S₀.1).card = 1)
            (by simp [shellCells3])]
        exact_mod_cast hb1
      · rw [pair_nbhd_card_congr (p := fun w => ∃ hw : a ≠ w, w ≠ b ∧ ((pairOf hw).1 ∩ S₀.1).card = 0)
            (by simp [shellCells3]),
          pair_nbhd_card_congr (p := fun w => ∃ hw : b ≠ w, w ≠ a ∧ ((pairOf hw).1 ∩ S₀.1).card = 0)
            (by simp [shellCells3])]
        exact_mod_cast hb0
    · obtain ⟨hb2, hb1, hb0⟩ := hbranch hab.symm hb ha
      rw [show (![![0, 20, 0], ![1, 10, 9], ![0, 4, 16]] : Matrix (Fin 3) (Fin 3) ℝ) 1 s =
        (![1, 10, 9] : Fin 3 → ℝ) s by simp]
      induction s using fin3_cases <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, vecHead_cons_val, vecTail_cons_val]
      · rw [pair_nbhd_card_congr (p := fun w => ∃ hw : a ≠ w, w ≠ b ∧ ((pairOf hw).1 ∩ S₀.1).card = 2)
            (by simp [shellCells3]),
          pair_nbhd_card_congr (p := fun w => ∃ hw : b ≠ w, w ≠ a ∧ ((pairOf hw).1 ∩ S₀.1).card = 2)
            (by simp [shellCells3]), add_comm]
        exact_mod_cast hb2
      · rw [pair_nbhd_card_congr (p := fun w => ∃ hw : a ≠ w, w ≠ b ∧ ((pairOf hw).1 ∩ S₀.1).card = 1)
            (by simp [shellCells3]),
          pair_nbhd_card_congr (p := fun w => ∃ hw : b ≠ w, w ≠ a ∧ ((pairOf hw).1 ∩ S₀.1).card = 1)
            (by simp [shellCells3]), add_comm]
        exact_mod_cast hb1
      · rw [pair_nbhd_card_congr (p := fun w => ∃ hw : a ≠ w, w ≠ b ∧ ((pairOf hw).1 ∩ S₀.1).card = 0)
            (by simp [shellCells3]),
          pair_nbhd_card_congr (p := fun w => ∃ hw : b ≠ w, w ≠ a ∧ ((pairOf hw).1 ∩ S₀.1).card = 0)
            (by simp [shellCells3]), add_comm]
        exact_mod_cast hb0
  · -- shell 2: a ∉ S₀ and b ∉ S₀
    have hinterS : ((pairOf hab).1 ∩ S₀.1).card = 0 := (Finset.mem_filter.mp hS).2
    have ha : a ∉ S₀.1 := by
      have := card_pairOf_inter_S0 hab S₀.1
      rw [hinterS] at this
      by_contra ha'; simp [ha'] at this; omega
    have hb : b ∉ S₀.1 := by
      have := card_pairOf_inter_S0 hab S₀.1
      rw [hinterS] at this
      by_contra hb'; simp [ha, hb'] at this
    have ha_in : a ∈ Finset.univ \ S₀.1 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ha⟩
    have hb_in : b ∈ (Finset.univ \ S₀.1).erase a := Finset.mem_erase.mpr
      ⟨hab.symm, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hb⟩⟩
    have herase_card : (((Finset.univ \ S₀.1).erase a).erase b).card = 8 := by
      rw [Finset.card_erase_of_mem hb_in, Finset.card_erase_of_mem ha_in, hcomp_card]
    rw [show (![![0, 20, 0], ![1, 10, 9], ![0, 4, 16]] : Matrix (Fin 3) (Fin 3) ℝ) 2 s =
      (![0, 4, 16] : Fin 3 → ℝ) s by simp]
    induction s using fin3_cases <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, vecHead_cons_val, vecTail_cons_val]
    · rw [pair_nbhd_card_congr (p := fun w => ∃ hw : a ≠ w, w ≠ b ∧ ((pairOf hw).1 ∩ S₀.1).card = 2)
          (by simp [shellCells3]),
        pair_nbhd_card_congr (p := fun w => ∃ hw : b ≠ w, w ≠ a ∧ ((pairOf hw).1 ∩ S₀.1).card = 2)
          (by simp [shellCells3])]
      have hwa : (Finset.univ.filter fun w : Fin 12 =>
          ∃ hw : a ≠ w, w ≠ b ∧ ((pairOf hw).1 ∩ S₀.1).card = 2) = ∅ := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨haw, _, hw2⟩
        rw [card_pairOf_inter_S0 haw S₀.1] at hw2
        by_cases hw0 : w ∈ S₀.1 <;> simp [ha, hw0] at hw2
      have hwb : (Finset.univ.filter fun w : Fin 12 =>
          ∃ hw : b ≠ w, w ≠ a ∧ ((pairOf hw).1 ∩ S₀.1).card = 2) = ∅ := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨hbw, _, hw2⟩
        rw [card_pairOf_inter_S0 hbw S₀.1] at hw2
        by_cases hw0 : w ∈ S₀.1 <;> simp [hb, hw0] at hw2
      rw [hwa, hwb, Finset.card_empty]
      norm_num
    · rw [pair_nbhd_card_congr (p := fun w => ∃ hw : a ≠ w, w ≠ b ∧ ((pairOf hw).1 ∩ S₀.1).card = 1)
          (by simp [shellCells3]),
        pair_nbhd_card_congr (p := fun w => ∃ hw : b ≠ w, w ≠ a ∧ ((pairOf hw).1 ∩ S₀.1).card = 1)
          (by simp [shellCells3])]
      have hwa : (Finset.univ.filter fun w : Fin 12 =>
          ∃ hw : a ≠ w, w ≠ b ∧ ((pairOf hw).1 ∩ S₀.1).card = 1) = S₀.1 := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨haw, _, hw1⟩
          rw [card_pairOf_inter_S0 haw S₀.1] at hw1
          by_contra h; simp [ha, h] at hw1
        · intro hw0
          have haw : a ≠ w := fun h => ha (h ▸ hw0)
          have hwb : w ≠ b := fun h => hb (h ▸ hw0)
          exact ⟨haw, hwb, by rw [card_pairOf_inter_S0 haw S₀.1]; simp [ha, hw0]⟩
      have hwb : (Finset.univ.filter fun w : Fin 12 =>
          ∃ hw : b ≠ w, w ≠ a ∧ ((pairOf hw).1 ∩ S₀.1).card = 1) = S₀.1 := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hbw, _, hw1⟩
          rw [card_pairOf_inter_S0 hbw S₀.1] at hw1
          by_contra h; simp [hb, h] at hw1
        · intro hw0
          have hbw : b ≠ w := fun h => hb (h ▸ hw0)
          have hwa : w ≠ a := fun h => ha (h ▸ hw0)
          exact ⟨hbw, hwa, by rw [card_pairOf_inter_S0 hbw S₀.1]; simp [hb, hw0]⟩
      rw [hwa, hwb, hS0card]
      norm_num
    · rw [pair_nbhd_card_congr (p := fun w => ∃ hw : a ≠ w, w ≠ b ∧ ((pairOf hw).1 ∩ S₀.1).card = 0)
          (by simp [shellCells3]),
        pair_nbhd_card_congr (p := fun w => ∃ hw : b ≠ w, w ≠ a ∧ ((pairOf hw).1 ∩ S₀.1).card = 0)
          (by simp [shellCells3])]
      have hwa : (Finset.univ.filter fun w : Fin 12 =>
          ∃ hw : a ≠ w, w ≠ b ∧ ((pairOf hw).1 ∩ S₀.1).card = 0) =
          ((Finset.univ \ S₀.1).erase a).erase b := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, Finset.mem_sdiff]
        constructor
        · rintro ⟨haw, hwb, hw0⟩
          rw [card_pairOf_inter_S0 haw S₀.1] at hw0
          have hwS₀ : w ∉ S₀.1 := by by_contra h; simp [ha, h] at hw0
          exact ⟨hwb, haw.symm, hwS₀⟩
        · rintro ⟨hwb, hwa, hwS₀⟩
          exact ⟨hwa.symm, hwb, by rw [card_pairOf_inter_S0 hwa.symm S₀.1]; simp [ha, hwS₀]⟩
      have hwb : (Finset.univ.filter fun w : Fin 12 =>
          ∃ hw : b ≠ w, w ≠ a ∧ ((pairOf hw).1 ∩ S₀.1).card = 0) =
          ((Finset.univ \ S₀.1).erase a).erase b := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, Finset.mem_sdiff]
        constructor
        · rintro ⟨hbw, hwa, hw0⟩
          rw [card_pairOf_inter_S0 hbw S₀.1] at hw0
          have hwS₀ : w ∉ S₀.1 := by by_contra h; simp [hb, h] at hw0
          exact ⟨hbw.symm, hwa, hwS₀⟩
        · rintro ⟨hwb, hwa, hwS₀⟩
          exact ⟨hwb.symm, hwa, by rw [card_pairOf_inter_S0 hwb.symm S₀.1]; simp [hb, hwS₀]⟩
      rw [hwa, hwb, herase_card]
      norm_num

/-- Exact dynamical closure of the 3-dimensional collective subspace around ANY `S₀ : PairConfig 12 2`
for the unperturbed uniform pairing Hamiltonian: `[P₃(S₀), H] = 0`. -/
theorem collectiveProj3_comm_pairingHamiltonian (S₀ : PairConfig 12 2) (G : ℝ) :
    collectiveProj3 S₀ * pairingHamiltonian 12 2 G =
      pairingHamiltonian 12 2 G * collectiveProj3 S₀ := by
  have hA : collectiveProj3 S₀ * pairAdjacency 12 2 = pairAdjacency 12 2 * collectiveProj3 S₀ :=
    projOfPartition_comm_of_equitable (shellCells3 S₀) (shellCells3_cover S₀)
      (shellCells3_disj S₀) (shellCells3_nonempty S₀) (pairAdjacency 12 2)
      (pairAdjacency_symm 12 2) ![![0, 20, 0], ![1, 10, 9], ![0, 4, 16]]
      (shellCells3_equitable S₀)
  unfold pairingHamiltonian
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, hA]

/-- Exact variance decomposition for `compressionDefect (collectiveProj3 S₀) (perturbedPairHam G δ k)`
along the collective shell frame `e_r` (`r = 0, 1, 2`). -/
private lemma collectiveProj3_defect_diag_formula (S₀ : PairConfig 12 2) (G δ : ℝ) (k : Fin 12)
    (r : Fin 3) :
    dotProduct (collectiveBasis3 S₀ r)
        ((compressionDefect (collectiveProj3 S₀) (perturbedPairHam G δ k)).mulVec
          (collectiveBasis3 S₀ r)) =
      δ ^ 2 *
        (dotProduct (collectiveBasis3 S₀ r) ((slotNumberOp k).mulVec (collectiveBasis3 S₀ r)) -
          dotProduct (collectiveBasis3 S₀ r) ((slotNumberOp k).mulVec (collectiveBasis3 S₀ r)) ^ 2) := by
  let P := collectiveProj3 S₀
  let H' := perturbedPairHam G δ k
  let e := collectiveBasis3 S₀
  have hP : P * P = P := collectiveProj3_idem S₀
  have hPs : Pᵀ = P := collectiveProj3_symm S₀
  have hHs : H'ᵀ = H' := perturbedPairHam_symm G δ k
  have hcomp := (compressionDefect_eq_peirce_gram P H' hP hPs hHs).2
  have hcommH : P * pairingHamiltonian 12 2 G = pairingHamiltonian 12 2 G * P :=
    collectiveProj3_comm_pairingHamiltonian S₀ G
  have hcorner : (1 - P) * H' * P = δ • ((1 - P) * slotNumberOp k * P) := by
    have hH0 : (1 - P) * pairingHamiltonian 12 2 G * P = 0 := by
      calc
        (1 - P) * pairingHamiltonian 12 2 G * P
            = pairingHamiltonian 12 2 G * P - P * pairingHamiltonian 12 2 G * P := by noncomm_ring
        _ = pairingHamiltonian 12 2 G * P - pairingHamiltonian 12 2 G * P * P := by rw [hcommH]
        _ = pairingHamiltonian 12 2 G * P - pairingHamiltonian 12 2 G * (P * P) := by
            simp only [mul_assoc]
        _ = 0 := by rw [hP, sub_self]
    calc
      (1 - P) * H' * P
          = (1 - P) * pairingHamiltonian 12 2 G * P +
              δ • ((1 - P) * slotNumberOp k * P) := by
                simp only [H', perturbedPairHam, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul]
      _ = δ • ((1 - P) * slotNumberOp k * P) := by rw [hH0, zero_add]
  have hdef : compressionDefect P H' =
      δ ^ 2 • ((P * slotNumberOp k * (1 - P)) * ((1 - P) * slotNumberOp k * P)) := by
    rw [hcomp, hcorner, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq]
    refine congrArg (fun M : Matrix (PairConfig 12 2) (PairConfig 12 2) ℝ => δ ^ 2 • M) ?_
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one,
      hPs, slotNumberOp_symm]
    simp only [mul_assoc]
  rw [hdef, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  refine congrArg (fun x : ℝ => δ ^ 2 * x) ?_
  have h1mP : (1 - P) * (1 - P) = 1 - P := by noncomm_ring [hP]
  have hmid : (P * slotNumberOp k * (1 - P)) * ((1 - P) * slotNumberOp k * P) =
      P * slotNumberOp k * P - P * slotNumberOp k * P * slotNumberOp k * P := by
    calc
      (P * slotNumberOp k * (1 - P)) * ((1 - P) * slotNumberOp k * P)
          = P * slotNumberOp k * ((1 - P) * (1 - P)) * slotNumberOp k * P := by
              simp only [mul_assoc]
      _ = P * slotNumberOp k * (1 - P) * slotNumberOp k * P := by rw [h1mP]
      _ = P * (slotNumberOp k * slotNumberOp k) * P - P * slotNumberOp k * P * slotNumberOp k * P := by
              noncomm_ring
      _ = P * slotNumberOp k * P - P * slotNumberOp k * P * slotNumberOp k * P := by
              rw [slotNumberOp_sq k]
  rw [hmid, Matrix.sub_mulVec, dotProduct_sub]
  have he_fix : P.mulVec (e r) = e r :=
    projOfPartition_mulVec_indicator (shellCells3 S₀) (shellCells3_disj S₀)
      (shellCells3_nonempty S₀) r
  have hterm1 : dotProduct (e r) ((P * slotNumberOp k * P).mulVec (e r)) =
      dotProduct (e r) ((slotNumberOp k).mulVec (e r)) := by
    calc
      dotProduct (e r) ((P * slotNumberOp k * P).mulVec (e r))
          = dotProduct (e r) (P.mulVec ((slotNumberOp k).mulVec (P.mulVec (e r)))) := by
              rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      _ = dotProduct (e r) (P.mulVec ((slotNumberOp k).mulVec (e r))) := by rw [he_fix]
      _ = dotProduct (P.mulVec (e r)) ((slotNumberOp k).mulVec (e r)) := by
              rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hPs, dotProduct_comm]
      _ = dotProduct (e r) ((slotNumberOp k).mulVec (e r)) := by rw [he_fix]
  have hN_orth : ∀ s : Fin 3, s ≠ r →
      dotProduct (e s) ((slotNumberOp k).mulVec (e r)) = 0 := by
    intro s hsr
    simp only [dotProduct, slotNumberOp, Matrix.mulVec_diagonal]
    refine Finset.sum_eq_zero fun S _ => ?_
    have hd := Finset.disjoint_left.mp (shellCells3_disj S₀ hsr)
    by_cases hSs : S ∈ shellCells3 S₀ s
    · have hSr : S ∉ shellCells3 S₀ r := hd hSs
      simp [e, collectiveBasis3, partIndicatorVec, hSr]
    · simp [e, collectiveBasis3, partIndicatorVec, hSs]
  have hP_Ne : P.mulVec ((slotNumberOp k).mulVec (e r)) =
      dotProduct (e r) ((slotNumberOp k).mulVec (e r)) • e r := by
    ext S
    have hLHS : (P.mulVec ((slotNumberOp k).mulVec (e r))) S =
        ∑ T : PairConfig 12 2,
          (∑ s : Fin 3, e s S * e s T) * ((slotNumberOp k).mulVec (e r)) T := by
      simp only [Matrix.mulVec, dotProduct, P, collectiveProj3, projOfPartition, e,
        collectiveBasis3]
    have hswap :
        (∑ T : PairConfig 12 2,
            (∑ s : Fin 3, e s S * e s T) * ((slotNumberOp k).mulVec (e r)) T) =
          ∑ s : Fin 3, e s S * dotProduct (e s) ((slotNumberOp k).mulVec (e r)) := by
      simp_rw [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← Finset.mul_sum]
      rfl
    rw [hLHS, hswap]
    have hterm_s : ∀ s : Fin 3,
        e s S * dotProduct (e s) ((slotNumberOp k).mulVec (e r)) =
          if s = r then dotProduct (e r) ((slotNumberOp k).mulVec (e r)) * e r S else 0 := by
      intro s
      by_cases hsr : s = r
      · subst hsr; simp [mul_comm]
      · simp [hsr, hN_orth s hsr]
    simp_rw [hterm_s]
    simp [Pi.smul_apply, smul_eq_mul]
  have hterm2 : dotProduct (e r) ((P * slotNumberOp k * P * slotNumberOp k * P).mulVec (e r)) =
      dotProduct (e r) ((slotNumberOp k).mulVec (e r)) ^ 2 := by
    calc
      dotProduct (e r) ((P * slotNumberOp k * P * slotNumberOp k * P).mulVec (e r))
          = dotProduct (e r) (P.mulVec ((slotNumberOp k).mulVec (P.mulVec ((slotNumberOp k).mulVec (P.mulVec (e r)))))) := by
              rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
                Matrix.mulVec_mulVec]
      _ = dotProduct (e r) (P.mulVec ((slotNumberOp k).mulVec (P.mulVec ((slotNumberOp k).mulVec (e r))))) := by
              rw [he_fix]
      _ = dotProduct (P.mulVec (e r)) ((slotNumberOp k).mulVec (P.mulVec ((slotNumberOp k).mulVec (e r)))) := by
              rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hPs, dotProduct_comm]
      _ = dotProduct (e r) ((slotNumberOp k).mulVec (dotProduct (e r) ((slotNumberOp k).mulVec (e r)) • e r)) := by
              rw [he_fix, hP_Ne]
      _ = dotProduct (e r) ((slotNumberOp k).mulVec (e r)) ^ 2 := by
              rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, sq]
  dsimp only [e] at hterm1 hterm2
  rw [hterm1, hterm2]

private lemma shellCells3_slot_counts_occupied (S₀ : PairConfig 12 2) {k : Fin 12}
    (hk : k ∈ S₀.1) :
    (shellCells3 S₀ 0 |>.filter fun S => k ∈ S.1).card = 1 ∧
      (shellCells3 S₀ 1 |>.filter fun S => k ∈ S.1).card = 10 ∧
      (shellCells3 S₀ 2 |>.filter fun S => k ∈ S.1).card = 0 := by
  have hc0 : (shellCells3 S₀ 0 |>.filter fun S => k ∈ S.1).card = 1 := by
    have hset : (shellCells3 S₀ 0).filter (fun S => k ∈ S.1) = {S₀} := by
      ext S
      simp only [shellCells3, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        pairConfig_inter_eq_two_iff]
      exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hk⟩⟩
    rw [hset, Finset.card_singleton]
  have hc1 : (shellCells3 S₀ 1 |>.filter fun S => k ∈ S.1).card = 10 := by
    have hbij : ((shellCells3 S₀ 1).filter fun S => k ∈ S.1).card =
        (Finset.univ \ S₀.1).card := by
      have hd1_proof : ∀ (S : PairConfig 12 2), S ∈ (shellCells3 S₀ 1).filter (fun S => k ∈ S.1) →
          (S.1 \ S₀.1).card = 1 := by
        intro S hS
        have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).2
        have hs := Finset.card_sdiff_add_card_inter S.1 S₀.1
        rw [PairConfig.card_eq S] at hs
        omega
      let diffPick : ∀ (S : PairConfig 12 2), S ∈ (shellCells3 S₀ 1).filter (fun S => k ∈ S.1) →
          Fin 12 := fun S hS => Classical.choose (Finset.card_eq_one.mp (hd1_proof S hS))
      have hdiffPick : ∀ (S : PairConfig 12 2)
          (hS : S ∈ (shellCells3 S₀ 1).filter (fun S => k ∈ S.1)),
          S.1 \ S₀.1 = {diffPick S hS} :=
        fun S hS => Classical.choose_spec (Finset.card_eq_one.mp (hd1_proof S hS))
      refine Finset.card_bij diffPick ?_ ?_ ?_
      · intro S hS
        have hb_mem : diffPick S hS ∈ S.1 \ S₀.1 := by
          rw [hdiffPick S hS]; simp
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hb_mem).2⟩
      · intro S hS T hT hEq
        have hS1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).2
        have hT1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hT).1).2
        have hSk : k ∈ S.1 := (Finset.mem_filter.mp hS).2
        have hTk : k ∈ T.1 := (Finset.mem_filter.mp hT).2
        have hIntS : S.1 ∩ S₀.1 = {k} :=
          (Finset.eq_of_subset_of_card_le
            (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hSk, hk⟩))
            (by rw [Finset.card_singleton, hS1])).symm
        have hIntT : T.1 ∩ S₀.1 = {k} :=
          (Finset.eq_of_subset_of_card_le
            (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hTk, hk⟩))
            (by rw [Finset.card_singleton, hT1])).symm
        have hDiff : S.1 \ S₀.1 = T.1 \ S₀.1 := by
          rw [hdiffPick S hS, hdiffPick T hT, hEq]
        apply PairConfig.ext
        rw [← Finset.sdiff_union_inter S.1 S₀.1, ← Finset.sdiff_union_inter T.1 S₀.1,
          hDiff, hIntS, hIntT]
      · intro w hw
        have hw0 : w ∉ S₀.1 := (Finset.mem_sdiff.mp hw).2
        have hkw : k ≠ w := fun h => hw0 (h ▸ hk)
        let S : PairConfig 12 2 := pairOf hkw
        have hInt : S.1 ∩ S₀.1 = {k} := by
          ext x
          simp only [S, pairOf, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hx⟩
            · rfl
            · exact False.elim (hw0 hx)
          · rintro rfl; exact ⟨Or.inl rfl, hk⟩
        have hDiff : S.1 \ S₀.1 = {w} := by
          ext x
          simp only [S, pairOf, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hx⟩
            · exact False.elim (hx hk)
            · rfl
          · rintro rfl; exact ⟨Or.inr rfl, hw0⟩
        have hSmem : S ∈ (shellCells3 S₀ 1).filter (fun S => k ∈ S.1) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · rw [hInt, Finset.card_singleton]
          · simp [S, pairOf]
        refine ⟨S, hSmem, ?_⟩
        have hspec := hdiffPick S hSmem
        rw [hDiff] at hspec
        exact (Finset.singleton_inj.mp hspec).symm
    rw [hbij, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, PairConfig.card_eq S₀]
  have hc2 : (shellCells3 S₀ 2 |>.filter fun S => k ∈ S.1).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro S hS hkS
    have h0' : (S.1 ∩ S₀.1).card = 0 := (Finset.mem_filter.mp hS).2
    have hmem : k ∈ S.1 ∩ S₀.1 := Finset.mem_inter.mpr ⟨hkS, hk⟩
    have hpos : 0 < (S.1 ∩ S₀.1).card := Finset.card_pos.mpr ⟨k, hmem⟩
    omega
  exact ⟨hc0, hc1, hc2⟩

private lemma shellCells3_slot_counts_empty (S₀ : PairConfig 12 2) {k : Fin 12}
    (hk : k ∉ S₀.1) :
    (shellCells3 S₀ 0 |>.filter fun S => k ∈ S.1).card = 0 ∧
      (shellCells3 S₀ 1 |>.filter fun S => k ∈ S.1).card = 2 ∧
      (shellCells3 S₀ 2 |>.filter fun S => k ∈ S.1).card = 9 := by
  have hc0 : (shellCells3 S₀ 0 |>.filter fun S => k ∈ S.1).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro S hS hkS
    have hS₀ : S = S₀ := (pairConfig_inter_eq_two_iff S S₀).mp (Finset.mem_filter.mp hS).2
    exact hk (hS₀ ▸ hkS)
  have hc1 : (shellCells3 S₀ 1 |>.filter fun S => k ∈ S.1).card = 2 := by
    have hbij : ((shellCells3 S₀ 1).filter fun S => k ∈ S.1).card = S₀.1.card := by
      refine Finset.card_bij
        (fun S hS => singlePick (S.1 ∩ S₀.1)
          (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).2)
        ?_ ?_ ?_
      · intro S hS
        have ha_mem : singlePick (S.1 ∩ S₀.1)
            (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).2 ∈ S.1 ∩ S₀.1 :=
          singlePick_mem (S.1 ∩ S₀.1) (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).2
        exact (Finset.mem_inter.mp ha_mem).2
      · intro S hS T hT hEq
        have hS1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).2
        have hT1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hT).1).2
        have hSk : k ∈ S.1 := (Finset.mem_filter.mp hS).2
        have hTk : k ∈ T.1 := (Finset.mem_filter.mp hT).2
        have hIntS : S.1 ∩ S₀.1 = T.1 ∩ S₀.1 := by
          rw [singlePick_spec (S.1 ∩ S₀.1) hS1, singlePick_spec (T.1 ∩ S₀.1) hT1, hEq]
        have hdS : (S.1 \ S₀.1).card = 1 := by
          have hs := Finset.card_sdiff_add_card_inter S.1 S₀.1
          rw [PairConfig.card_eq S] at hs; omega
        have hdT : (T.1 \ S₀.1).card = 1 := by
          have hs := Finset.card_sdiff_add_card_inter T.1 S₀.1
          rw [PairConfig.card_eq T] at hs; omega
        have hDiffS : S.1 \ S₀.1 = {k} :=
          (Finset.eq_of_subset_of_card_le
            (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨hSk, hk⟩))
            (by rw [Finset.card_singleton, hdS])).symm
        have hDiffT : T.1 \ S₀.1 = {k} :=
          (Finset.eq_of_subset_of_card_le
            (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨hTk, hk⟩))
            (by rw [Finset.card_singleton, hdT])).symm
        apply PairConfig.ext
        rw [← Finset.sdiff_union_inter S.1 S₀.1, ← Finset.sdiff_union_inter T.1 S₀.1,
          hDiffS, hDiffT, hIntS]
      · intro a ha
        have hak : a ≠ k := fun h => hk (h ▸ ha)
        let S : PairConfig 12 2 := pairOf hak
        have hInt : S.1 ∩ S₀.1 = {a} := by
          ext x
          simp only [S, pairOf, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hx⟩
            · rfl
            · exact False.elim (hk hx)
          · rintro rfl; exact ⟨Or.inl rfl, ha⟩
        have h1 : (S.1 ∩ S₀.1).card = 1 := by rw [hInt, Finset.card_singleton]
        have hSmem : S ∈ (shellCells3 S₀ 1).filter (fun S => k ∈ S.1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, by simp [S, pairOf]⟩
        refine ⟨S, hSmem, ?_⟩
        exact singlePick_eq_of_eq_singleton h1 hInt
    rw [hbij, PairConfig.card_eq S₀]
  have hc2 : (shellCells3 S₀ 2 |>.filter fun S => k ∈ S.1).card = 9 := by
    have hbij : ((shellCells3 S₀ 2).filter fun S => k ∈ S.1).card =
        ((Finset.univ \ S₀.1).erase k).card := by
      refine Finset.card_bij
        (fun S hS => singlePick (S.1.erase k) (by
          have hSk := (Finset.mem_filter.mp hS).2
          rw [Finset.card_erase_of_mem hSk, PairConfig.card_eq S]))
        ?_ ?_ ?_
      · intro S hS
        have h0' := (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).2
        have hSk := (Finset.mem_filter.mp hS).2
        have hc1S : (S.1.erase k).card = 1 := by
          rw [Finset.card_erase_of_mem hSk, PairConfig.card_eq S]
        have hw_mem : singlePick (S.1.erase k) hc1S ∈ S.1.erase k :=
          singlePick_mem (S.1.erase k) hc1S
        have hwk : singlePick (S.1.erase k) hc1S ≠ k := (Finset.mem_erase.mp hw_mem).1
        have hwS : singlePick (S.1.erase k) hc1S ∈ S.1 := (Finset.mem_erase.mp hw_mem).2
        have hwS₀ : singlePick (S.1.erase k) hc1S ∉ S₀.1 := by
          intro h
          have hinter := Finset.mem_inter.mpr ⟨hwS, h⟩
          have hpos := Finset.card_pos.mpr ⟨_, hinter⟩
          omega
        exact Finset.mem_erase.mpr ⟨hwk, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwS₀⟩⟩
      · intro S hS T hT hEq
        have hSk := (Finset.mem_filter.mp hS).2
        have hTk := (Finset.mem_filter.mp hT).2
        have hc1S : (S.1.erase k).card = 1 := by
          rw [Finset.card_erase_of_mem hSk, PairConfig.card_eq S]
        have hc1T : (T.1.erase k).card = 1 := by
          rw [Finset.card_erase_of_mem hTk, PairConfig.card_eq T]
        apply PairConfig.ext
        rw [← Finset.insert_erase hSk, ← Finset.insert_erase hTk,
          singlePick_spec (S.1.erase k) hc1S, singlePick_spec (T.1.erase k) hc1T, hEq]
      · intro w hw
        have hwk : w ≠ k := (Finset.mem_erase.mp hw).1
        have hwS₀ : w ∉ S₀.1 := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hw).2).2
        let S : PairConfig 12 2 := pairOf hwk.symm
        have h0' : (S.1 ∩ S₀.1).card = 0 := by
          rw [Finset.card_eq_zero, ← Finset.disjoint_iff_inter_eq_empty, Finset.disjoint_left]
          intro x hx hxS₀
          simp only [S, pairOf, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact hk hxS₀
          · exact hwS₀ hxS₀
        have hSk : k ∈ S.1 := by simp [S, pairOf]
        have hSmem : S ∈ (shellCells3 S₀ 2).filter (fun S => k ∈ S.1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0'⟩, hSk⟩
        refine ⟨S, hSmem, ?_⟩
        have hc1S : (S.1.erase k).card = 1 := by
          rw [Finset.card_erase_of_mem hSk, PairConfig.card_eq S]
        have hSerase : S.1.erase k = {w} := by
          ext x
          simp only [S, pairOf, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hxk, rfl | rfl⟩
            · exact False.elim (hxk rfl)
            · rfl
          · rintro rfl
            exact ⟨hwk, Or.inr rfl⟩
        exact singlePick_eq_of_eq_singleton hc1S hSerase
    have hk_in : k ∈ Finset.univ \ S₀.1 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hk⟩
    change ((shellCells3 S₀ 2).filter fun S => k ∈ S.1).card = 9
    rw [hbij, Finset.card_erase_of_mem hk_in,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      PairConfig.card_eq S₀]
  exact ⟨hc0, hc1, hc2⟩

private lemma slotNumberOp_diag_expectation (S₀ : PairConfig 12 2) (k : Fin 12) (r : Fin 3) :
    dotProduct (collectiveBasis3 S₀ r) ((slotNumberOp k).mulVec (collectiveBasis3 S₀ r)) =
      ((shellCells3 S₀ r |>.filter fun S => k ∈ S.1).card : ℝ) / ((shellCells3 S₀ r).card : ℝ) := by
  simp only [dotProduct, slotNumberOp, Matrix.mulVec_diagonal, collectiveBasis3, partIndicatorVec]
  have hpt : ∀ S : PairConfig 12 2,
      (if S ∈ shellCells3 S₀ r then 1 / Real.sqrt ((shellCells3 S₀ r).card : ℝ) else 0) *
          ((if k ∈ S.1 then (1 : ℝ) else 0) *
            (if S ∈ shellCells3 S₀ r then 1 / Real.sqrt ((shellCells3 S₀ r).card : ℝ) else 0)) =
        if S ∈ (shellCells3 S₀ r).filter (fun S => k ∈ S.1) then
          1 / ((shellCells3 S₀ r).card : ℝ) else 0 := by
    intro S
    by_cases hSr : S ∈ shellCells3 S₀ r <;> by_cases hkS : k ∈ S.1 <;>
      simp [hSr, hkS, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  simp_rw [hpt, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  ring

/-- Parametric occupied-site defect theorem (`2 * 66 = 132` cases):
for ALL `S₀ : PairConfig 12 2` and `k ∈ S₀.1`, the compression defect diagonal of
`H + δ N_k` in the `collectiveBasis3 S₀` frame is `(0, δ² / 4, 0)`. -/
theorem perturbed_compressionDefect_diag_occupied (S₀ : PairConfig 12 2) {k : Fin 12}
    (hk : k ∈ S₀.1) (G δ : ℝ) :
    let D := compressionDefect (collectiveProj3 S₀) (perturbedPairHam G δ k)
    let e := collectiveBasis3 S₀
    dotProduct (e 0) (D.mulVec (e 0)) = 0 ∧
      dotProduct (e 1) (D.mulVec (e 1)) = δ ^ 2 * (1 / 4) ∧
      dotProduct (e 2) (D.mulVec (e 2)) = 0 := by
  obtain ⟨hc0, hc1, hc2⟩ := shellCells3_card S₀
  obtain ⟨hk0, hk1, hk2⟩ := shellCells3_slot_counts_occupied S₀ hk
  refine ⟨?_, ?_, ?_⟩
  · rw [collectiveProj3_defect_diag_formula, slotNumberOp_diag_expectation, hc0, hk0]
    norm_num
  · rw [collectiveProj3_defect_diag_formula, slotNumberOp_diag_expectation, hc1, hk1]
    norm_num
  · rw [collectiveProj3_defect_diag_formula, slotNumberOp_diag_expectation, hc2, hk2]
    norm_num

/-- Parametric empty-site defect theorem (`10 * 66 = 660` cases):
for ALL `S₀ : PairConfig 12 2` and `k ∉ S₀.1`, the compression defect diagonal of
`H + δ N_k` in the `collectiveBasis3 S₀` frame is `(0, 9 δ² / 100, 4 δ² / 25)`. -/
theorem perturbed_compressionDefect_diag_empty (S₀ : PairConfig 12 2) {k : Fin 12}
    (hk : k ∉ S₀.1) (G δ : ℝ) :
    let D := compressionDefect (collectiveProj3 S₀) (perturbedPairHam G δ k)
    let e := collectiveBasis3 S₀
    dotProduct (e 0) (D.mulVec (e 0)) = 0 ∧
      dotProduct (e 1) (D.mulVec (e 1)) = δ ^ 2 * (9 / 100) ∧
      dotProduct (e 2) (D.mulVec (e 2)) = δ ^ 2 * (4 / 25) := by
  obtain ⟨hc0, hc1, hc2⟩ := shellCells3_card S₀
  obtain ⟨hk0, hk1, hk2⟩ := shellCells3_slot_counts_empty S₀ hk
  refine ⟨?_, ?_, ?_⟩
  · rw [collectiveProj3_defect_diag_formula, slotNumberOp_diag_expectation, hc0, hk0]
    norm_num
  · rw [collectiveProj3_defect_diag_formula, slotNumberOp_diag_expectation, hc1, hk1]
    norm_num
  · rw [collectiveProj3_defect_diag_formula, slotNumberOp_diag_expectation, hc2, hk2]
    norm_num

/-! ### Refined 4D (Occupied) & 5D (Empty) Invariant Projections for All 792 Pairs -/

private def refinedCells4 (S₀ : PairConfig 12 2) (k : Fin 12) : Fin 4 → Finset (PairConfig 12 2)
  | 0 => Finset.univ.filter fun S => (S.1 ∩ S₀.1).card = 2
  | 1 => Finset.univ.filter fun S => (S.1 ∩ S₀.1).card = 1 ∧ k ∈ S.1
  | 2 => Finset.univ.filter fun S => (S.1 ∩ S₀.1).card = 1 ∧ k ∉ S.1
  | 3 => Finset.univ.filter fun S => (S.1 ∩ S₀.1).card = 0

/-- Rank-4 orthogonal projector refining `collectiveProj3 S₀` when `k ∈ S₀.1`. -/
def refinedProj4 (S₀ : PairConfig 12 2) (k : Fin 12) :
    Matrix (PairConfig 12 2) (PairConfig 12 2) ℝ :=
  projOfPartition (refinedCells4 S₀ k)

private def refinedCells5 (S₀ : PairConfig 12 2) (k : Fin 12) : Fin 5 → Finset (PairConfig 12 2)
  | 0 => Finset.univ.filter fun S => (S.1 ∩ S₀.1).card = 2
  | 1 => Finset.univ.filter fun S => (S.1 ∩ S₀.1).card = 1 ∧ k ∈ S.1
  | 2 => Finset.univ.filter fun S => (S.1 ∩ S₀.1).card = 1 ∧ k ∉ S.1
  | 3 => Finset.univ.filter fun S => (S.1 ∩ S₀.1).card = 0 ∧ k ∈ S.1
  | 4 => Finset.univ.filter fun S => (S.1 ∩ S₀.1).card = 0 ∧ k ∉ S.1

/-- Rank-5 orthogonal projector refining `collectiveProj3 S₀` when `k ∉ S₀.1`. -/
def refinedProj5 (S₀ : PairConfig 12 2) (k : Fin 12) :
    Matrix (PairConfig 12 2) (PairConfig 12 2) ℝ :=
  projOfPartition (refinedCells5 S₀ k)

private lemma refinedCells4_cover (S₀ : PairConfig 12 2) (k : Fin 12) (S : PairConfig 12 2) :
    ∃ r : Fin 4, S ∈ refinedCells4 S₀ k r := by
  have hle := pairConfig_inter_le_two S S₀
  interval_cases h : (S.1 ∩ S₀.1).card
  · exact ⟨3, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
  · by_cases hk : k ∈ S.1
    · exact ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hk⟩⟩
    · exact ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hk⟩⟩
  · exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩

private lemma refinedCells4_disj (S₀ : PairConfig 12 2) (k : Fin 12) :
    Pairwise fun r s => Disjoint (refinedCells4 S₀ k r) (refinedCells4 S₀ k s) := by
  intro r s hrs
  rw [Finset.disjoint_left]
  intro S hr hs
  fin_cases r <;> fin_cases s <;>
    simp only [refinedCells4, Finset.mem_filter, Finset.mem_univ, true_and] at hr hs <;>
    first | exact hrs rfl | omega | (rcases hr with ⟨_, hrk⟩; rcases hs with ⟨_, hsk⟩; contradiction)

private lemma refinedCells4_nonempty (S₀ : PairConfig 12 2) {k : Fin 12} (hk : k ∈ S₀.1)
    (r : Fin 4) : (refinedCells4 S₀ k r).Nonempty := by
  obtain ⟨hc0, hc1, hc2⟩ := shellCells3_card S₀
  obtain ⟨hk0, hk1, hk2⟩ := shellCells3_slot_counts_occupied S₀ hk
  induction r using fin4_cases
  · rw [← Finset.card_pos]
    change 0 < (shellCells3 S₀ 0).card
    omega
  · rw [← Finset.card_pos]
    have hset : refinedCells4 S₀ k 1 = (shellCells3 S₀ 1).filter (fun S => k ∈ S.1) := by
      ext S; simp [refinedCells4, shellCells3]
    rw [hset]; omega
  · rw [← Finset.card_pos]
    have hset : refinedCells4 S₀ k 2 = (shellCells3 S₀ 1).filter (fun S => k ∉ S.1) := by
      ext S; simp [refinedCells4, shellCells3]
    have hpart := Finset.card_filter_add_card_filter_not (s := shellCells3 S₀ 1) (p := fun S => k ∈ S.1)
    rw [hset]; omega
  · rw [← Finset.card_pos]
    change 0 < (shellCells3 S₀ 2).card
    omega

private lemma refinedCells5_cover (S₀ : PairConfig 12 2) (k : Fin 12) (S : PairConfig 12 2) :
    ∃ r : Fin 5, S ∈ refinedCells5 S₀ k r := by
  have hle := pairConfig_inter_le_two S S₀
  interval_cases h : (S.1 ∩ S₀.1).card
  · by_cases hk : k ∈ S.1
    · exact ⟨3, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hk⟩⟩
    · exact ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hk⟩⟩
  · by_cases hk : k ∈ S.1
    · exact ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hk⟩⟩
    · exact ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hk⟩⟩
  · exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩

private lemma refinedCells5_disj (S₀ : PairConfig 12 2) (k : Fin 12) :
    Pairwise fun r s => Disjoint (refinedCells5 S₀ k r) (refinedCells5 S₀ k s) := by
  intro r s hrs
  rw [Finset.disjoint_left]
  intro S hr hs
  fin_cases r <;> fin_cases s <;>
    simp only [refinedCells5, Finset.mem_filter, Finset.mem_univ, true_and] at hr hs <;>
    first | exact hrs rfl | omega | (rcases hr with ⟨_, hrk⟩; rcases hs with ⟨_, hsk⟩; contradiction)

private lemma refinedCells5_nonempty (S₀ : PairConfig 12 2) {k : Fin 12} (hk : k ∉ S₀.1)
    (r : Fin 5) : (refinedCells5 S₀ k r).Nonempty := by
  obtain ⟨hc0, hc1, hc2⟩ := shellCells3_card S₀
  obtain ⟨hk0, hk1, hk2⟩ := shellCells3_slot_counts_empty S₀ hk
  induction r using fin5_cases
  · rw [← Finset.card_pos]
    change 0 < (shellCells3 S₀ 0).card
    omega
  · rw [← Finset.card_pos]
    have hset : refinedCells5 S₀ k 1 = (shellCells3 S₀ 1).filter (fun S => k ∈ S.1) := by
      ext S; simp [refinedCells5, shellCells3]
    rw [hset]; omega
  · rw [← Finset.card_pos]
    have hset : refinedCells5 S₀ k 2 = (shellCells3 S₀ 1).filter (fun S => k ∉ S.1) := by
      ext S; simp [refinedCells5, shellCells3]
    have hpart := Finset.card_filter_add_card_filter_not (s := shellCells3 S₀ 1) (p := fun S => k ∈ S.1)
    rw [hset]; omega
  · rw [← Finset.card_pos]
    have hset : refinedCells5 S₀ k 3 = (shellCells3 S₀ 2).filter (fun S => k ∈ S.1) := by
      ext S; simp [refinedCells5, shellCells3]
    rw [hset]; omega
  · rw [← Finset.card_pos]
    have hset : refinedCells5 S₀ k 4 = (shellCells3 S₀ 2).filter (fun S => k ∉ S.1) := by
      ext S; simp [refinedCells5, shellCells3]
    have hpart := Finset.card_filter_add_card_filter_not (s := shellCells3 S₀ 2) (p := fun S => k ∈ S.1)
    rw [hset]; omega

private lemma mem_pairOf_slot_iff {u w k : Fin 12} (huw : u ≠ w) :
    k ∈ (pairOf huw).1 ↔ k = u ∨ k = w := by
  simp [pairOf]

private lemma refinedCells4_equitable (S₀ : PairConfig 12 2) {k : Fin 12} (hk : k ∈ S₀.1) :
    ∀ r s : Fin 4, ∀ S ∈ refinedCells4 S₀ k r,
      (∑ T ∈ refinedCells4 S₀ k s, pairAdjacency 12 2 S T) =
        ![![0, 10, 10, 0],
          ![1, 9, 1, 9],
          ![1, 1, 9, 9],
          ![0, 2, 2, 16]] r s := by
  have hS0card : S₀.1.card = 2 := PairConfig.card_eq S₀
  have hk'_card : (S₀.1.erase k).card = 1 := by rw [Finset.card_erase_of_mem hk, hS0card]
  obtain ⟨k', hk'⟩ := Finset.card_eq_one.mp hk'_card
  have hk'_mem : k' ∈ S₀.1.erase k := by rw [hk']; simp
  have hk'k : k' ≠ k := (Finset.mem_erase.mp hk'_mem).1
  have hk'S₀ : k' ∈ S₀.1 := (Finset.mem_erase.mp hk'_mem).2
  have hS₀_eq : S₀.1 = {k, k'} := by
    ext x
    have := Finset.insert_erase hk
    rw [← this, hk']
  have hcomp_card : (Finset.univ \ S₀.1).card = 10 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      hS0card]
  intro r
  induction r using fin4_cases <;> intro s S hS <;>
    obtain ⟨a, b, hab, rfl⟩ := exists_pairOf S <;>
    rw [sum_pairAdjacency_filter hab (refinedCells4 S₀ k s)]
  · have hmem : pairOf hab = S₀ := (pairConfig_inter_eq_two_iff _ S₀).mp (Finset.mem_filter.mp hS).2
    have haS₀ : a ∈ S₀.1 := hmem ▸ by simp [pairOf]
    have hbS₀ : b ∈ S₀.1 := hmem ▸ by simp [pairOf]
    have hsum3 := shellCells3_equitable S₀ 0
    have hcount_k : ∀ (u v : Fin 12) (huv : u ≠ v) (hu : u ∈ S₀.1) (hv : v ∈ S₀.1),
        (Finset.univ.filter fun w : Fin 12 =>
            ∃ hw : u ≠ w, w ≠ v ∧ ((pairOf hw).1 ∩ S₀.1).card = 1 ∧ k ∈ (pairOf hw).1) =
          if u = k then Finset.univ \ S₀.1 else ∅ := by
      intro u v huv hu hv
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases huk : u = k
      · subst huk
        simp only [↓reduceIte, Finset.mem_sdiff, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨huw, _, hw1, _⟩
          rw [card_pairOf_inter_S0 huw S₀.1] at hw1
          by_contra hw0; simp [hu, hw0] at hw1
        · intro hw0
          have huw : u ≠ w := fun h => hw0 (h ▸ hu)
          have hwv : w ≠ v := fun h => hw0 (h ▸ hv)
          exact ⟨huw, hwv, by rw [card_pairOf_inter_S0 huw S₀.1]; simp [hu, hw0], by simp [pairOf]⟩
      · simp only [huk, ↓reduceIte, Finset.notMem_empty, iff_false]
        rintro ⟨huw, hwv, hw1, hkw⟩
        rw [mem_pairOf_slot_iff huw] at hkw
        rcases hkw with rfl | rfl
        · exact huk rfl
        · rw [card_pairOf_inter_S0 huw S₀.1] at hw1
          simp [hu, hk] at hw1
    have hcount_nk : ∀ (u v : Fin 12) (huv : u ≠ v) (hu : u ∈ S₀.1) (hv : v ∈ S₀.1),
        (Finset.univ.filter fun w : Fin 12 =>
            ∃ hw : u ≠ w, w ≠ v ∧ ((pairOf hw).1 ∩ S₀.1).card = 1 ∧ k ∉ (pairOf hw).1) =
          if u = k then ∅ else Finset.univ \ S₀.1 := by
      intro u v huv hu hv
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases huk : u = k
      · subst huk
        simp only [↓reduceIte, Finset.notMem_empty, iff_false]
        rintro ⟨huw, _, _, hkn⟩
        exact hkn (by simp [pairOf])
      · simp only [huk, ↓reduceIte, Finset.mem_sdiff, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨huw, _, hw1, _⟩
          rw [card_pairOf_inter_S0 huw S₀.1] at hw1
          by_contra hw0; simp [hu, hw0] at hw1
        · intro hw0
          have huw : u ≠ w := fun h => hw0 (h ▸ hu)
          have hwv : w ≠ v := fun h => hw0 (h ▸ hv)
          refine ⟨huw, hwv, by rw [card_pairOf_inter_S0 huw S₀.1]; simp [hu, hw0], ?_⟩
          rw [mem_pairOf_slot_iff huw]
          rintro (rfl | rfl)
          · exact huk rfl
          · exact hw0 hk
    have hab_or : (a = k ∧ b = k') ∨ (a = k' ∧ b = k) := by
      rw [hS₀_eq] at haS₀ hbS₀
      simp only [Finset.mem_insert, Finset.mem_singleton] at haS₀ hbS₀
      rcases haS₀ with rfl | rfl <;> rcases hbS₀ with rfl | rfl
      · exact False.elim (hab rfl)
      · left; exact ⟨rfl, rfl⟩
      · right; exact ⟨rfl, rfl⟩
      · exact False.elim (hab rfl)
    rw [show (![![0, 10, 10, 0], ![1, 9, 1, 9], ![1, 1, 9, 9], ![0, 2, 2, 16]] : Matrix (Fin 4) (Fin 4) ℝ) 0 s =
      (![0, 10, 10, 0] : Fin 4 → ℝ) s by simp]
    induction s using fin4_cases <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, vecHead_cons_val, vecTail_cons_val]
    · have := hsum3 0 (pairOf hab) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hS).2⟩)
      rw [sum_pairAdjacency_filter hab (shellCells3 S₀ 0)] at this
      rw [pair_nbhd_card_congr (p := fun w => ∃ hw : a ≠ w, w ≠ b ∧ ((pairOf hw).1 ∩ S₀.1).card = 2)
          (by simp [refinedCells4]),
        pair_nbhd_card_congr (p := fun w => ∃ hw : b ≠ w, w ≠ a ∧ ((pairOf hw).1 ∩ S₀.1).card = 2)
          (by simp [refinedCells4])]
      rw [pair_nbhd_card_congr (p := fun w => ∃ hw : a ≠ w, w ≠ b ∧ ((pairOf hw).1 ∩ S₀.1).card = 2)
          (by simp [shellCells3]),
        pair_nbhd_card_congr (p := fun w => ∃ hw : b ≠ w, w ≠ a ∧ ((pairOf hw).1 ∩ S₀.1).card = 2)
          (by simp [shellCells3])] at this
      simpa using this
    · rw [pair_nbhd_card_congr (p := fun w => ∃ hw : a ≠ w, w ≠ b ∧ ((pairOf hw).1 ∩ S₀.1).card = 1 ∧ k ∈ (pairOf hw).1)
          (by simp [refinedCells4]),
        pair_nbhd_card_congr (p := fun w => ∃ hw : b ≠ w, w ≠ a ∧ ((pairOf hw).1 ∩ S₀.1).card = 1 ∧ k ∈ (pairOf hw).1)
          (by simp [refinedCells4])]
      rw [hcount_k a b hab haS₀ hbS₀, hcount_k b a hab.symm hbS₀ haS₀]
      rcases hab_or with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hk'k, hcomp_card]
    · rw [pair_nbhd_card_congr (p := fun w => ∃ hw : a ≠ w, w ≠ b ∧ ((pairOf hw).1 ∩ S₀.1).card = 1 ∧ k ∉ (pairOf hw).1)
          (by simp [refinedCells4]),
        pair_nbhd_card_congr (p := fun w => ∃ hw : b ≠ w, w ≠ a ∧ ((pairOf hw).1 ∩ S₀.1).card = 1 ∧ k ∉ (pairOf hw).1)
          (by simp [refinedCells4])]
      rw [hcount_nk a b hab haS₀ hbS₀, hcount_nk b a hab.symm hbS₀ haS₀]
      rcases hab_or with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hk'k, hcomp_card]
    · have := hsum3 2 (pairOf hab) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hS).2⟩)
      rw [sum_pairAdjacency_filter hab (shellCells3 S₀ 2)] at this
      rw [pair_nbhd_card_congr (p := fun w => ∃ hw : a ≠ w, w ≠ b ∧ ((pairOf hw).1 ∩ S₀.1).card = 0)
          (by simp [refinedCells4]),
        pair_nbhd_card_congr (p := fun w => ∃ hw : b ≠ w, w ≠ a ∧ ((pairOf hw).1 ∩ S₀.1).card = 0)
          (by simp [refinedCells4])]
      rw [pair_nbhd_card_congr (p := fun w => ∃ hw : a ≠ w, w ≠ b ∧ ((pairOf hw).1 ∩ S₀.1).card = 0)
          (by simp [shellCells3]),
        pair_nbhd_card_congr (p := fun w => ∃ hw : b ≠ w, w ≠ a ∧ ((pairOf hw).1 ∩ S₀.1).card = 0)
          (by simp [shellCells3])] at this
      simpa using this
  · -- r = 1: |S ∩ S₀| = 1 and k ∈ S
    rcases (Finset.mem_filter.mp hS).2 with ⟨h1, hkS⟩
    have hkx : (a = k ∧ b ∉ S₀.1) ∨ (b = k ∧ a ∉ S₀.1) := by
      simp only [pairOf, Finset.mem_insert, Finset.mem_singleton] at hkS
      rcases hkS with rfl | rfl
      · left; refine ⟨rfl, fun hbS₀ => ?_⟩
        have := card_pairOf_inter_S0 hab S₀.1
        simp [hk, hbS₀] at this
        omega
      · right; refine ⟨rfl, fun haS₀ => ?_⟩
        have := card_pairOf_inter_S0 hab S₀.1
        simp [haS₀, hk] at this
        omega
    have hbranch1 : ∀ {x : Fin 12} (hxk : k ≠ x) (hxS₀ : x ∉ S₀.1),
        (Finset.univ.filter fun w : Fin 12 =>
            ∃ hw : k ≠ w, w ≠ x ∧ ((pairOf hw).1 ∩ S₀.1).card = 2).card +
          (Finset.univ.filter fun w : Fin 12 =>
            ∃ hw : x ≠ w, w ≠ k ∧ ((pairOf hw).1 ∩ S₀.1).card = 2).card = 1 ∧
        (Finset.univ.filter fun w : Fin 12 =>
            ∃ hw : k ≠ w, w ≠ x ∧ ((pairOf hw).1 ∩ S₀.1).card = 1 ∧ k ∈ (pairOf hw).1).card +
          (Finset.univ.filter fun w : Fin 12 =>
            ∃ hw : x ≠ w, w ≠ k ∧ ((pairOf hw).1 ∩ S₀.1).card = 1 ∧ k ∈ (pairOf hw).1).card = 9 ∧
        (Finset.univ.filter fun w : Fin 12 =>
            ∃ hw : k ≠ w, w ≠ x ∧ ((pairOf hw).1 ∩ S₀.1).card = 1 ∧ k ∉ (pairOf hw).1).card +
          (Finset.univ.filter fun w : Fin 12 =>
            ∃ hw : x ≠ w, w ≠ k ∧ ((pairOf hw).1 ∩ S₀.1).card = 1 ∧ k ∉ (pairOf hw).1).card = 1 ∧
        (Finset.univ.filter fun w : Fin 12 =>
            ∃ hw : k ≠ w, w ≠ x ∧ ((pairOf hw).1 ∩ S₀.1).card = 0).card +
          (Finset.univ.filter fun w : Fin 12 =>
            ∃ hw : x ≠ w, w ≠ k ∧ ((pairOf hw).1 ∩ S₀.1).card = 0).card = 9 := by
      intro x hxk hxS₀
      have hx_in : x ∈ Finset.univ \ S₀.1 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxS₀⟩
      have herase : ((Finset.univ \ S₀.1).erase x).card = 9 := by
        rw [Finset.card_erase_of_mem hx_in, hcomp_card]
      have hxk' : k' ≠ x := fun h => hxS₀ (h ▸ hk'S₀)
      have h0_k : (Finset.univ.filter fun w : Fin 12 =>
          ∃ hw : k ≠ w, w ≠ x ∧ ((pairOf hw).1 ∩ S₀.1).card = 2) = {k'} := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨hkw, _, hw2⟩
          rw [card_pairOf_inter_S0 hkw S₀.1] at hw2
          have hwS₀ : w ∈ S₀.1 := by by_contra h; simp [hk, h] at hw2
          rw [hS₀_eq] at hwS₀; simp at hwS₀
          exact hwS₀.resolve_left hkw.symm
        · rintro rfl
          exact ⟨hk'k.symm, hxk', by rw [card_pairOf_inter_S0 hk'k.symm S₀.1]; simp [hk, hk'S₀]⟩
      have h0_x : (Finset.univ.filter fun w : Fin 12 =>
          ∃ hw : x ≠ w, w ≠ k ∧ ((pairOf hw).1 ∩ S₀.1).card = 2) = ∅ := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨hxw, _, hw2⟩
        rw [card_pairOf_inter_S0 hxw S₀.1] at hw2
        by_cases hw0 : w ∈ S₀.1 <;> simp [hxS₀, hw0] at hw2
      have h1_k : (Finset.univ.filter fun w : Fin 12 =>
          ∃ hw : k ≠ w, w ≠ x ∧ ((pairOf hw).1 ∩ S₀.1).card = 1 ∧ k ∈ (pairOf hw).1) =
          (Finset.univ \ S₀.1).erase x := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, Finset.mem_sdiff]
        constructor
        · rintro ⟨hkw, hwx, hw1, _⟩
          rw [card_pairOf_inter_S0 hkw S₀.1] at hw1
          have hw0 : w ∉ S₀.1 := by by_contra h; simp [hk, h] at hw1
          exact ⟨hwx, hw0⟩
        · rintro ⟨hwx, hw0⟩
          have hkw : k ≠ w := fun h => hw0 (h ▸ hk)
          exact ⟨hkw, hwx, by rw [card_pairOf_inter_S0 hkw S₀.1]; simp [hk, hw0], by simp [pairOf]⟩
      have h1_x : (Finset.univ.filter fun w : Fin 12 =>
          ∃ hw : x ≠ w, w ≠ k ∧ ((pairOf hw).1 ∩ S₀.1).card = 1 ∧ k ∈ (pairOf hw).1) = ∅ := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨hxw, hwk, hw1, hkw⟩
        rw [mem_pairOf_slot_iff hxw] at hkw
        rcases hkw with rfl | rfl
        · exact hxk rfl
        · exact hwk rfl
      have h2_k : (Finset.univ.filter fun w : Fin 12 =>
          ∃ hw : k ≠ w, w ≠ x ∧ ((pairOf hw).1 ∩ S₀.1).card = 1 ∧ k ∉ (pairOf hw).1) = ∅ := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨_, _, _, hkn⟩; exact hkn (by simp [pairOf])
      have h2_x : (Finset.univ.filter fun w : Fin 12 =>
          ∃ hw : x ≠ w, w ≠ k ∧ ((pairOf hw).1 ∩ S₀.1).card = 1 ∧ k ∉ (pairOf hw).1) = {k'} := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨hxw, hwk, hw1, _⟩
          rw [card_pairOf_inter_S0 hxw S₀.1] at hw1
          have hwS₀ : w ∈ S₀.1 := by by_contra h; simp [hxS₀, h] at hw1
          rw [hS₀_eq] at hwS₀; simp at hwS₀
          exact hwS₀.resolve_left hwk
        · rintro rfl
          refine ⟨hxk'.symm, hk'k, by rw [card_pairOf_inter_S0 hxk'.symm S₀.1]; simp [hxS₀, hk'S₀], ?_⟩
          rw [mem_pairOf_slot_iff hxk'.symm]
          rintro (rfl | rfl)
          · exact hxS₀ hk
          · exact hk'k rfl
      have h3_k : (Finset.univ.filter fun w : Fin 12 =>
          ∃ hw : k ≠ w, w ≠ x ∧ ((pairOf hw).1 ∩ S₀.1).card = 0) = ∅ := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨hkw, _, hw0⟩
        rw [card_pairOf_inter_S0 hkw S₀.1] at hw0; simp [hk] at hw0
      have h3_x : (Finset.univ.filter fun w : Fin 12 =>
          ∃ hw : x ≠ w, w ≠ k ∧ ((pairOf hw).1 ∩ S₀.1).card = 0) = (Finset.univ \ S₀.1).erase x := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, Finset.mem_sdiff]
        constructor
        · rintro ⟨hxw, _, hw0⟩
          rw [card_pairOf_inter_S0 hxw S₀.1] at hw0
          have hwS₀ : w ∉ S₀.1 := by by_contra h; simp [hxS₀, h] at hw0
          exact ⟨hxw.symm, hwS₀⟩
        · rintro ⟨hwx, hwS₀⟩
          have hwk : w ≠ k := fun h => hwS₀ (h ▸ hk)
          exact ⟨hwx.symm, hwk, by rw [card_pairOf_inter_S0 hwx.symm S₀.1]; simp [hxS₀, hwS₀]⟩
      rw [h0_k, h0_x, h1_k, h1_x, h2_k, h2_x, h3_k, h3_x,
        Finset.card_singleton, Finset.card_empty, herase]
      exact ⟨rfl, rfl, rfl, rfl⟩
    rcases hkx with ⟨rfl, hbS₀⟩ | ⟨rfl, haS₀⟩
    · obtain ⟨c0, c1, c2, c3⟩ := hbranch1 hab hbS₀
      rw [show (![![0, 10, 10, 0], ![1, 9, 1, 9], ![1, 1, 9, 9], ![0, 2, 2, 16]] : Matrix (Fin 4) (Fin 4) ℝ) 1 s =
        (![1, 9, 1, 9] : Fin 4 → ℝ) s by simp]
      induction s using fin4_cases <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, vecHead_cons_val, vecTail_cons_val]
      · rw [pair_nbhd_card_congr (p := fun w => ∃ hw : a ≠ w, w ≠ b ∧ ((pairOf hw).1 ∩ S₀.1).card = 2)
            (by simp [refinedCells4]),
          pair_nbhd_card_congr (p := fun w => ∃ hw : b ≠ w, w ≠ a ∧ ((pairOf hw).1 ∩ S₀.1).card = 2)
            (by simp [refinedCells4])]
        exact_mod_cast c0
      · rw [pair_nbhd_card_congr (p := fun w => ∃ hw : a ≠ w, w ≠ b ∧ ((pairOf hw).1 ∩ S₀.1).card = 1 ∧ a ∈ (pairOf hw).1)
            (by simp [refinedCells4]),
          pair_nbhd_card_congr (p := fun w => ∃ hw : b ≠ w, w ≠ a ∧ ((pairOf hw).1 ∩ S₀.1).card = 1 ∧ a ∈ (pairOf hw).1)
            (by simp [refinedCells4])]
        exact_mod_cast c1
      · rw [pair_nbhd_card_congr (p := fun w => ∃ hw : a ≠ w, w ≠ b ∧ ((pairOf hw).1 ∩ S₀.1).card = 1 ∧ a ∉ (pairOf hw).1)
            (by simp [refinedCells4]),
          pair_nbhd_card_congr (p := fun w => ∃ hw : b ≠ w, w ≠ a ∧ ((pairOf hw).1 ∩ S₀.1).card = 1 ∧ a ∉ (pairOf hw).1)
            (by simp [refinedCells4])]
        exact_mod_cast c2
      · rw [pair_nbhd_card_congr (p := fun w => ∃ hw : a ≠ w, w ≠ b ∧ ((pairOf hw).1 ∩ S₀.1).card = 0)
            (by simp [refinedCells4]),
          pair_nbhd_card_congr (p := fun w => ∃ hw : b ≠ w, w ≠ a ∧ ((pairOf hw).1 ∩ S₀.1).card = 0)
            (by simp [refinedCells4])]
        exact_mod_cast c3
    · obtain ⟨c0, c1, c2, c3⟩ := hbranch1 hab.symm haS₀
      rw [show (![![0, 10, 10, 0], ![1, 9, 1, 9], ![1, 1, 9, 9], ![0, 2, 2, 16]] : Matrix (Fin 4) (Fin 4) ℝ) 1 s =
        (![1, 9, 1, 9] : Fin 4 → ℝ) s by simp]
      induction s using fin4_cases <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, vecHead_cons_val, vecTail_cons_val]
      · rw [pair_nbhd_card_congr (p := fun w => ∃ hw : a ≠ w, w ≠ b ∧ ((pairOf hw).1 ∩ S₀.1).card = 2)
            (by simp [refinedCells4]),
          pair_nbhd_card_congr (p := fun w => ∃ hw : b ≠ w, w ≠ a ∧ ((pairOf hw).1 ∩ S₀.1).card = 2)
            (by simp [refinedCells4]), add_comm]
        exact_mod_cast c0
      · rw [pair_nbhd_card_congr (p := fun w => ∃ hw : a ≠ w, w ≠ b ∧ ((pairOf hw).1 ∩ S₀.1).card = 1 ∧ b ∈ (pairOf hw).1)
            (by simp [refinedCells4]),
          pair_nbhd_card_congr (p := fun w => ∃ hw : b ≠ w, w ≠ a ∧ ((pairOf hw).1 ∩ S₀.1).card = 1 ∧ b ∈ (pairOf hw).1)
            (by simp [refinedCells4]), add_comm]
        exact_mod_cast c1
      · rw [pair_nbhd_card_congr (p := fun w => ∃ hw : a ≠ w, w ≠ b ∧ ((pairOf hw).1 ∩ S₀.1).card = 1 ∧ b ∉ (pairOf hw).1)
            (by simp [refinedCells4]),
          pair_nbhd_card_congr (p := fun w => ∃ hw : b ≠ w, w ≠ a ∧ ((pairOf hw).1 ∩ S₀.1).card = 1 ∧ b ∉ (pairOf hw).1)
            (by simp [refinedCells4]), add_comm]
        exact_mod_cast c2
      · rw [pair_nbhd_card_congr (p := fun w => ∃ hw : a ≠ w, w ≠ b ∧ ((pairOf hw).1 ∩ S₀.1).card = 0)
            (by simp [refinedCells4]),
          pair_nbhd_card_congr (p := fun w => ∃ hw : b ≠ w, w ≠ a ∧ ((pairOf hw).1 ∩ S₀.1).card = 0)
            (by simp [refinedCells4]), add_comm]
        exact_mod_cast c3
  · -- r = 2: |S ∩ S₀| = 1 and k ∉ S (so k' ∈ S)
    rcases (Finset.mem_filter.mp hS).2 with ⟨h1, hknS⟩
    have hk'x : (a = k' ∧ b ∉ S₀.1) ∨ (b = k' ∧ a ∉ S₀.1) := by
      have hcardS := card_pairOf_inter_S0 hab S₀.1
      rw [h1] at hcardS
      have hak : a ≠ k := fun h => hknS (by simp [pairOf, h])
      have hbk : b ≠ k := fun h => hknS (by simp [pairOf, h])
      by_cases haS₀ : a ∈ S₀.1 <;> by_cases hbS₀ : b ∈ S₀.1 <;> simp [haS₀, hbS₀] at hcardS
      · left
        rw [hS₀_eq] at haS₀; simp [hak] at haS₀
        exact ⟨haS₀, hbS₀⟩
      · right
        rw [hS₀_eq] at hbS₀; simp [hbk] at hbS₀
        exact ⟨hbS₀, haS₀⟩
    have hbranch2 : ∀ {x : Fin 12} (hxk' : k' ≠ x) (hxS₀ : x ∉ S₀.1),
        (Finset.univ.filter fun w : Fin 12 =>
            ∃ hw : k' ≠ w, w ≠ x ∧ ((pairOf hw).1 ∩ S₀.1).card = 2).card +
          (Finset.univ.filter fun w : Fin 12 =>
            ∃ hw : x ≠ w, w ≠ k' ∧ ((pairOf hw).1 ∩ S₀.1).card = 2).card = 1 ∧
        (Finset.univ.filter fun w : Fin 12 =>
            ∃ hw : k' ≠ w, w ≠ x ∧ ((pairOf hw).1 ∩ S₀.1).card = 1 ∧ k ∈ (pairOf hw).1).card +
          (Finset.univ.filter fun w : Fin 12 =>
            ∃ hw : x ≠ w, w ≠ k' ∧ ((pairOf hw).1 ∩ S₀.1).card = 1 ∧ k ∈ (pairOf hw).1).card = 1 ∧
        (Finset.univ.filter fun w : Fin 12 =>
            ∃ hw : k' ≠ w, w ≠ x ∧ ((pairOf hw).1 ∩ S₀.1).card = 1 ∧ k ∉ (pairOf hw).1).card +
          (Finset.univ.filter fun w : Fin 12 =>
            ∃ hw : x ≠ w, w ≠ k' ∧ ((pairOf hw).1 ∩ S₀.1).card = 1 ∧ k ∉ (pairOf hw).1).card = 9 ∧
        (Finset.univ.filter fun w : Fin 12 =>
            ∃ hw : k' ≠ w, w ≠ x ∧ ((pairOf hw).1 ∩ S₀.1).card = 0).card +
          (Finset.univ.filter fun w : Fin 12 =>
            ∃ hw : x ≠ w, w ≠ k' ∧ ((pairOf hw).1 ∩ S₀.1).card = 0).card = 9 := by
      intro x hxk' hxS₀
      have hx_in : x ∈ Finset.univ \ S₀.1 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxS₀⟩
      have herase : ((Finset.univ \ S₀.1).erase x).card = 9 := by
        rw [Finset.card_erase_of_mem hx_in, hcomp_card]
      have hxk : k ≠ x := fun h => hxS₀ (h ▸ hk)
      have h0_k' : (Finset.univ.filter fun w : Fin 12 =>
          ∃ hw : k' ≠ w, w ≠ x ∧ ((pairOf hw).1 ∩ S₀.1).card = 2) = {k} := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨hk'w, _, hw2⟩
          rw [card_pairOf_inter_S0 hk'w S₀.1] at hw2
          have hwS₀ : w ∈ S₀.1 := by by_contra h; simp [hk'S₀, h] at hw2
          rw [hS₀_eq] at hwS₀; simp at hwS₀
          exact hwS₀.resolve_right hk'w.symm
        · rintro rfl
          exact ⟨hk'k, hxk, by rw [card_pairOf_inter_S0 hk'k S₀.1]; simp [hk'S₀, hk]⟩
      have h0_x : (Finset.univ.filter fun w : Fin 12 =>
          ∃ hw : x ≠ w, w ≠ k' ∧ ((pairOf hw).1 ∩ S₀.1).card = 2) = ∅ := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨hxw, _, hw2⟩
        rw [card_pairOf_inter_S0 hxw S₀.1] at hw2
        by_cases hw0 : w ∈ S₀.1 <;> simp [hxS₀, hw0] at hw2
      have h1_k' : (Finset.univ.filter fun w : Fin 12 =>
          ∃ hw : k' ≠ w, w ≠ x ∧ ((pairOf hw).1 ∩ S₀.1).card = 1 ∧ k ∈ (pairOf hw).1) = ∅ := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨hk'w, _, hw1, hkw⟩
        rw [mem_pairOf_slot_iff hk'w] at hkw
        rcases hkw with rfl | rfl
        · exact hk'k rfl
        · rw [card_pairOf_inter_S0 hk'w S₀.1] at hw1
          simp [hk'S₀, hk] at hw1
      have h1_x : (Finset.univ.filter fun w : Fin 12 =>
          ∃ hw : x ≠ w, w ≠ k' ∧ ((pairOf hw).1 ∩ S₀.1).card = 1 ∧ k ∈ (pairOf hw).1) = {k} := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨hxw, _, _, hkw⟩
          rw [mem_pairOf_slot_iff hxw] at hkw
          rcases hkw with rfl | rfl
          · exact False.elim (hxS₀ hk)
          · rfl
        · rintro rfl
          exact ⟨hxk.symm, hk'k.symm, by rw [card_pairOf_inter_S0 hxk.symm S₀.1]; simp [hxS₀, hk],
            by simp [pairOf]⟩
      have h2_k' : (Finset.univ.filter fun w : Fin 12 =>
          ∃ hw : k' ≠ w, w ≠ x ∧ ((pairOf hw).1 ∩ S₀.1).card = 1 ∧ k ∉ (pairOf hw).1) =
          (Finset.univ \ S₀.1).erase x := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, Finset.mem_sdiff]
        constructor
        · rintro ⟨hk'w, hwx, hw1, _⟩
          rw [card_pairOf_inter_S0 hk'w S₀.1] at hw1
          have hw0 : w ∉ S₀.1 := by by_contra h; simp [hk'S₀, h] at hw1
          exact ⟨hwx, hw0⟩
        · rintro ⟨hwx, hw0⟩
          have hk'w : k' ≠ w := fun h => hw0 (h ▸ hk'S₀)
          refine ⟨hk'w, hwx, by rw [card_pairOf_inter_S0 hk'w S₀.1]; simp [hk'S₀, hw0], ?_⟩
          rw [mem_pairOf_slot_iff hk'w]
          rintro (rfl | rfl)
          · exact hk'k rfl
          · exact hw0 hk
      have h2_x : (Finset.univ.filter fun w : Fin 12 =>
          ∃ hw : x ≠ w, w ≠ k' ∧ ((pairOf hw).1 ∩ S₀.1).card = 1 ∧ k ∉ (pairOf hw).1) = ∅ := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨hxw, hwk', hw1, hkn⟩
        rw [card_pairOf_inter_S0 hxw S₀.1] at hw1
        have hwS₀ : w ∈ S₀.1 := by by_contra h; simp [hxS₀, h] at hw1
        rw [hS₀_eq] at hwS₀; simp at hwS₀
        rcases hwS₀ with rfl | rfl
        · exact hkn (by simp [pairOf])
        · exact hwk' rfl
      have h3_k' : (Finset.univ.filter fun w : Fin 12 =>
          ∃ hw : k' ≠ w, w ≠ x ∧ ((pairOf hw).1 ∩ S₀.1).card = 0) = ∅ := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨hk'w, _, hw0⟩
        rw [card_pairOf_inter_S0 hk'w S₀.1] at hw0; simp [hk'S₀] at hw0
      have h3_x : (Finset.univ.filter fun w : Fin 12 =>
          ∃ hw : x ≠ w, w ≠ k' ∧ ((pairOf hw).1 ∩ S₀.1).card = 0) = (Finset.univ \ S₀.1).erase x := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, Finset.mem_sdiff]
        constructor
        · rintro ⟨hxw, _, hw0⟩
          rw [card_pairOf_inter_S0 hxw S₀.1] at hw0
          have hwS₀ : w ∉ S₀.1 := by by_contra h; simp [hxS₀, h] at hw0
          exact ⟨hxw.symm, hwS₀⟩
        · rintro ⟨hwx, hwS₀⟩
          have hwk' : w ≠ k' := fun h => hwS₀ (h ▸ hk'S₀)
          exact ⟨hwx.symm, hwk', by rw [card_pairOf_inter_S0 hwx.symm S₀.1]; simp [hxS₀, hwS₀]⟩
      rw [h0_k', h0_x, h1_k', h1_x, h2_k', h2_x, h3_k', h3_x,
        Finset.card_singleton, Finset.card_empty, herase]
      exact ⟨rfl, rfl, rfl, rfl⟩
    rcases hk'x with ⟨rfl, hbS₀⟩ | ⟨rfl, haS₀⟩
    · obtain ⟨c0, c1, c2, c3⟩ := hbranch2 hab hbS₀
      rw [show (![![0, 10, 10, 0], ![1, 9, 1, 9], ![1, 1, 9, 9], ![0, 2, 2, 16]] : Matrix (Fin 4) (Fin 4) ℝ) 2 s =
        (![1, 1, 9, 9] : Fin 4 → ℝ) s by simp]
      induction s using fin4_cases <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, vecHead_cons_val, vecTail_cons_val]
      · rw [pair_nbhd_card_congr (p := fun w => ∃ hw : a ≠ w, w ≠ b ∧ ((pairOf hw).1 ∩ S₀.1).card = 2)
            (by simp [refinedCells4]),
          pair_nbhd_card_congr (p := fun w => ∃ hw : b ≠ w, w ≠ a ∧ ((pairOf hw).1 ∩ S₀.1).card = 2)
            (by simp [refinedCells4])]
        exact_mod_cast c0
      · rw [pair_nbhd_card_congr (p := fun w => ∃ hw : a ≠ w, w ≠ b ∧ ((pairOf hw).1 ∩ S₀.1).card = 1 ∧ k ∈ (pairOf hw).1)
            (by simp [refinedCells4]),
          pair_nbhd_card_congr (p := fun w => ∃ hw : b ≠ w, w ≠ a ∧ ((pairOf hw).1 ∩ S₀.1).card = 1 ∧ k ∈ (pairOf hw).1)
            (by simp [refinedCells4])]
        exact_mod_cast c1
      · rw [pair_nbhd_card_congr (p := fun w => ∃ hw : a ≠ w, w ≠ b ∧ ((pairOf hw).1 ∩ S₀.1).card = 1 ∧ k ∉ (pairOf hw).1)
            (by simp [refinedCells4]),
          pair_nbhd_card_congr (p := fun w => ∃ hw : b ≠ w, w ≠ a ∧ ((pairOf hw).1 ∩ S₀.1).card = 1 ∧ k ∉ (pairOf hw).1)
            (by simp [refinedCells4])]
        exact_mod_cast c2
      · rw [pair_nbhd_card_congr (p := fun w => ∃ hw : a ≠ w, w ≠ b ∧ ((pairOf hw).1 ∩ S₀.1).card = 0)
            (by simp [refinedCells4]),
          pair_nbhd_card_congr (p := fun w => ∃ hw : b ≠ w, w ≠ a ∧ ((pairOf hw).1 ∩ S₀.1).card = 0)
            (by simp [refinedCells4])]
        exact_mod_cast c3
    · obtain ⟨c0, c1, c2, c3⟩ := hbranch2 hab.symm haS₀
      rw [show (![![0, 10, 10, 0], ![1, 9, 1, 9], ![1, 1, 9, 9], ![0, 2, 2, 16]] : Matrix (Fin 4) (Fin 4) ℝ) 2 s =
        (![1, 1, 9, 9] : Fin 4 → ℝ) s by simp]
      induction s using fin4_cases <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, vecHead_cons_val, vecTail_cons_val]
      · rw [pair_nbhd_card_congr (p := fun w => ∃ hw : a ≠ w, w ≠ b ∧ ((pairOf hw).1 ∩ S₀.1).card = 2)
            (by simp [refinedCells4]),
          pair_nbhd_card_congr (p := fun w => ∃ hw : b ≠ w, w ≠ a ∧ ((pairOf hw).1 ∩ S₀.1).card = 2)
            (by simp [refinedCells4]), add_comm]
        exact_mod_cast c0
      · rw [pair_nbhd_card_congr (p := fun w => ∃ hw : a ≠ w, w ≠ b ∧ ((pairOf hw).1 ∩ S₀.1).card = 1 ∧ k ∈ (pairOf hw).1)
            (by simp [refinedCells4]),
          pair_nbhd_card_congr (p := fun w => ∃ hw : b ≠ w, w ≠ a ∧ ((pairOf hw).1 ∩ S₀.1).card = 1 ∧ k ∈ (pairOf hw).1)
            (by simp [refinedCells4]), add_comm]
        exact_mod_cast c1
      · rw [pair_nbhd_card_congr (p := fun w => ∃ hw : a ≠ w, w ≠ b ∧ ((pairOf hw).1 ∩ S₀.1).card = 1 ∧ k ∉ (pairOf hw).1)
            (by simp [refinedCells4]),
          pair_nbhd_card_congr (p := fun w => ∃ hw : b ≠ w, w ≠ a ∧ ((pairOf hw).1 ∩ S₀.1).card = 1 ∧ k ∉ (pairOf hw).1)
            (by simp [refinedCells4]), add_comm]
        exact_mod_cast c2
      · rw [pair_nbhd_card_congr (p := fun w => ∃ hw : a ≠ w, w ≠ b ∧ ((pairOf hw).1 ∩ S₀.1).card = 0)
            (by simp [refinedCells4]),
          pair_nbhd_card_congr (p := fun w => ∃ hw : b ≠ w, w ≠ a ∧ ((pairOf hw).1 ∩ S₀.1).card = 0)
            (by simp [refinedCells4]), add_comm]
        exact_mod_cast c3
  · -- r = 3: |S ∩ S₀| = 0
    have ha : a ∉ S₀.1 := by
      have := card_pairOf_inter_S0 hab S₀.1
      rw [(Finset.mem_filter.mp hS).2] at this
      by_contra ha'; simp [ha'] at this; omega
    have hb : b ∉ S₀.1 := by
      have := card_pairOf_inter_S0 hab S₀.1
      rw [(Finset.mem_filter.mp hS).2] at this
      by_contra hb'; simp [ha, hb'] at this
    have hsum3 := shellCells3_equitable S₀ 2
    have hcount_k : ∀ (u v : Fin 12) (huv : u ≠ v) (hu : u ∉ S₀.1) (hv : v ∉ S₀.1),
        (Finset.univ.filter fun w : Fin 12 =>
            ∃ hw : u ≠ w, w ≠ v ∧ ((pairOf hw).1 ∩ S₀.1).card = 1 ∧ k ∈ (pairOf hw).1) = {k} := by
      intro u v huv hu hv
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨huw, _, _, hkw⟩
        rw [mem_pairOf_slot_iff huw] at hkw
        rcases hkw with rfl | rfl
        · exact False.elim (hu hk)
        · rfl
      · intro hw; rw [hw]
        have huk : u ≠ k := fun h => hu (h ▸ hk)
        have hkv : k ≠ v := fun h => hv (h ▸ hk)
        exact ⟨huk, hkv, by rw [card_pairOf_inter_S0 huk S₀.1]; simp [hu, hk], by simp [pairOf]⟩
    have hcount_nk : ∀ (u v : Fin 12) (huv : u ≠ v) (hu : u ∉ S₀.1) (hv : v ∉ S₀.1),
        (Finset.univ.filter fun w : Fin 12 =>
            ∃ hw : u ≠ w, w ≠ v ∧ ((pairOf hw).1 ∩ S₀.1).card = 1 ∧ k ∉ (pairOf hw).1) = {k'} := by
      intro u v huv hu hv
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨huw, _, hw1, hkn⟩
        rw [card_pairOf_inter_S0 huw S₀.1] at hw1
        have hwS₀ : w ∈ S₀.1 := by by_contra h; simp [hu, h] at hw1
        rw [hS₀_eq] at hwS₀; simp at hwS₀
        rcases hwS₀ with rfl | rfl
        · exact False.elim (hkn (by simp [pairOf]))
        · rfl
      · intro hw; rw [hw]
        have huk' : u ≠ k' := fun h => hu (h ▸ hk'S₀)
        have hk'v : k' ≠ v := fun h => hv (h ▸ hk'S₀)
        refine ⟨huk', hk'v, by rw [card_pairOf_inter_S0 huk' S₀.1]; simp [hu, hk'S₀], ?_⟩
        rw [mem_pairOf_slot_iff huk']
        rintro (rfl | rfl)
        · exact hu hk
        · exact hk'k rfl
    rw [show (![![0, 10, 10, 0], ![1, 9, 1, 9], ![1, 1, 9, 9], ![0, 2, 2, 16]] : Matrix (Fin 4) (Fin 4) ℝ) 3 s =
      (![0, 2, 2, 16] : Fin 4 → ℝ) s by simp]
    induction s using fin4_cases <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, vecHead_cons_val, vecTail_cons_val]
    · have := hsum3 0 (pairOf hab) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hS).2⟩)
      rw [sum_pairAdjacency_filter hab (shellCells3 S₀ 0)] at this
      rw [pair_nbhd_card_congr (p := fun w => ∃ hw : a ≠ w, w ≠ b ∧ ((pairOf hw).1 ∩ S₀.1).card = 2)
          (by simp [refinedCells4]),
        pair_nbhd_card_congr (p := fun w => ∃ hw : b ≠ w, w ≠ a ∧ ((pairOf hw).1 ∩ S₀.1).card = 2)
          (by simp [refinedCells4])]
      rw [pair_nbhd_card_congr (p := fun w => ∃ hw : a ≠ w, w ≠ b ∧ ((pairOf hw).1 ∩ S₀.1).card = 2)
          (by simp [shellCells3]),
        pair_nbhd_card_congr (p := fun w => ∃ hw : b ≠ w, w ≠ a ∧ ((pairOf hw).1 ∩ S₀.1).card = 2)
          (by simp [shellCells3])] at this
      simpa using this
    · rw [pair_nbhd_card_congr (p := fun w => ∃ hw : a ≠ w, w ≠ b ∧ ((pairOf hw).1 ∩ S₀.1).card = 1 ∧ k ∈ (pairOf hw).1)
          (by simp [refinedCells4]),
        pair_nbhd_card_congr (p := fun w => ∃ hw : b ≠ w, w ≠ a ∧ ((pairOf hw).1 ∩ S₀.1).card = 1 ∧ k ∈ (pairOf hw).1)
          (by simp [refinedCells4])]
      rw [hcount_k a b hab ha hb, hcount_k b a hab.symm hb ha, Finset.card_singleton]
      norm_num
    · rw [pair_nbhd_card_congr (p := fun w => ∃ hw : a ≠ w, w ≠ b ∧ ((pairOf hw).1 ∩ S₀.1).card = 1 ∧ k ∉ (pairOf hw).1)
          (by simp [refinedCells4]),
        pair_nbhd_card_congr (p := fun w => ∃ hw : b ≠ w, w ≠ a ∧ ((pairOf hw).1 ∩ S₀.1).card = 1 ∧ k ∉ (pairOf hw).1)
          (by simp [refinedCells4])]
      rw [hcount_nk a b hab ha hb, hcount_nk b a hab.symm hb ha, Finset.card_singleton]
      norm_num
    · have := hsum3 2 (pairOf hab) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hS).2⟩)
      rw [sum_pairAdjacency_filter hab (shellCells3 S₀ 2)] at this
      rw [pair_nbhd_card_congr (p := fun w => ∃ hw : a ≠ w, w ≠ b ∧ ((pairOf hw).1 ∩ S₀.1).card = 0)
          (by simp [refinedCells4]),
        pair_nbhd_card_congr (p := fun w => ∃ hw : b ≠ w, w ≠ a ∧ ((pairOf hw).1 ∩ S₀.1).card = 0)
          (by simp [refinedCells4])]
      rw [pair_nbhd_card_congr (p := fun w => ∃ hw : a ≠ w, w ≠ b ∧ ((pairOf hw).1 ∩ S₀.1).card = 0)
          (by simp [shellCells3]),
        pair_nbhd_card_congr (p := fun w => ∃ hw : b ≠ w, w ≠ a ∧ ((pairOf hw).1 ∩ S₀.1).card = 0)
          (by simp [shellCells3])] at this
      simpa using this

private lemma refinedCells5_equitable (S₀ : PairConfig 12 2) {k : Fin 12} (hk : k ∉ S₀.1) :
    ∀ r s : Fin 5, ∀ S ∈ refinedCells5 S₀ k r,
      (∑ T ∈ refinedCells5 S₀ k s, pairAdjacency 12 2 S T) =
        ![![0, 2, 18, 0, 0],
          ![1, 1, 9, 9, 0],
          ![1, 1, 9, 1, 8],
          ![0, 2, 2, 8, 8],
          ![0, 0, 4, 2, 14]] r s := by
  have hS0card : S₀.1.card = 2 := PairConfig.card_eq S₀
  have hcomp_card : (Finset.univ \ S₀.1).card = 10 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      hS0card]
  have hk_in : k ∈ Finset.univ \ S₀.1 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hk⟩
  have hcomp_nk_card : ((Finset.univ \ S₀.1).erase k).card = 9 := by
    rw [Finset.card_erase_of_mem hk_in, hcomp_card]
  intro r
  induction r using fin5_cases <;> intro s S hS <;>
    obtain ⟨a, b, hab, rfl⟩ := exists_pairOf S <;>
    rw [sum_pairAdjacency_filter hab (refinedCells5 S₀ k s)]
  · -- r = 0: S = S₀
    have hmem : pairOf hab = S₀ := (pairConfig_inter_eq_two_iff _ S₀).mp (Finset.mem_filter.mp hS).2
    have haS₀ : a ∈ S₀.1 := hmem ▸ by simp [pairOf]
    have hbS₀ : b ∈ S₀.1 := hmem ▸ by simp [pairOf]
    have hsum3 := shellCells3_equitable S₀ 0
    have hcount_k : ∀ (u v : Fin 12) (huv : u ≠ v) (hu : u ∈ S₀.1) (hv : v ∈ S₀.1),
        (Finset.univ.filter fun w : Fin 12 =>
            ∃ hw : u ≠ w, w ≠ v ∧ ((pairOf hw).1 ∩ S₀.1).card = 1 ∧ k ∈ (pairOf hw).1) = {k} := by
      intro u v huv hu hv
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨huw, _, _, hkw⟩
        rw [mem_pairOf_slot_iff huw] at hkw
        rcases hkw with rfl | rfl
        · exact False.elim (hk hu)
        · rfl
      · intro hw; rw [hw]
        have huk : u ≠ k := fun h => hk (h ▸ hu)
        have hkv : k ≠ v := fun h => hk (h ▸ hv)
        exact ⟨huk, hkv, by rw [card_pairOf_inter_S0 huk S₀.1]; simp [hu, hk], by simp [pairOf]⟩
    have hcount_nk : ∀ (u v : Fin 12) (huv : u ≠ v) (hu : u ∈ S₀.1) (hv : v ∈ S₀.1),
        (Finset.univ.filter fun w : Fin 12 =>
            ∃ hw : u ≠ w, w ≠ v ∧ ((pairOf hw).1 ∩ S₀.1).card = 1 ∧ k ∉ (pairOf hw).1) =
          (Finset.univ \ S₀.1).erase k := by
      intro u v huv hu hv
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, Finset.mem_sdiff]
      constructor
      · rintro ⟨huw, _, hw1, hkn⟩
        rw [card_pairOf_inter_S0 huw S₀.1] at hw1
        have hw0 : w ∉ S₀.1 := by by_contra h; simp [hu, h] at hw1
        have hwk : w ≠ k := fun h => hkn (h ▸ by simp [pairOf])
        exact ⟨hwk, hw0⟩
      · rintro ⟨hwk, hw0⟩
        have huw : u ≠ w := fun h => hw0 (h ▸ hu)
        have hwv : w ≠ v := fun h => hw0 (h ▸ hv)
        refine ⟨huw, hwv, by rw [card_pairOf_inter_S0 huw S₀.1]; simp [hu, hw0], ?_⟩
        rw [mem_pairOf_slot_iff huw]
        rintro (rfl | rfl)
        · exact hk hu
        · exact hwk rfl
    rw [show (![![0, 2, 18, 0, 0], ![1, 1, 9, 9, 0], ![1, 1, 9, 1, 8], ![0, 2, 2, 8, 8],
        ![0, 0, 4, 2, 14]] : Matrix (Fin 5) (Fin 5) ℝ) 0 s =
      (![0, 2, 18, 0, 0] : Fin 5 → ℝ) s by simp]
    induction s using fin5_cases <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, vecHead_cons_val,
      vecTail_cons_val]
    · have := hsum3 0 (pairOf hab) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hS).2⟩)
      rw [sum_pairAdjacency_filter hab (shellCells3 S₀ 0)] at this
      rw [pair_nbhd_card_congr (p := fun w => ∃ hw : a ≠ w, w ≠ b ∧ ((pairOf hw).1 ∩ S₀.1).card = 2)
          (by simp [refinedCells5]),
        pair_nbhd_card_congr (p := fun w => ∃ hw : b ≠ w, w ≠ a ∧ ((pairOf hw).1 ∩ S₀.1).card = 2)
          (by simp [refinedCells5])]
      rw [pair_nbhd_card_congr (p := fun w => ∃ hw : a ≠ w, w ≠ b ∧ ((pairOf hw).1 ∩ S₀.1).card = 2)
          (by simp [shellCells3]),
        pair_nbhd_card_congr (p := fun w => ∃ hw : b ≠ w, w ≠ a ∧ ((pairOf hw).1 ∩ S₀.1).card = 2)
          (by simp [shellCells3])] at this
      simpa using this
    · rw [pair_nbhd_card_congr (p := fun w => ∃ hw : a ≠ w, w ≠ b ∧ ((pairOf hw).1 ∩ S₀.1).card = 1 ∧ k ∈ (pairOf hw).1)
          (by simp [refinedCells5]),
        pair_nbhd_card_congr (p := fun w => ∃ hw : b ≠ w, w ≠ a ∧ ((pairOf hw).1 ∩ S₀.1).card = 1 ∧ k ∈ (pairOf hw).1)
          (by simp [refinedCells5])]
      rw [hcount_k a b hab haS₀ hbS₀, hcount_k b a hab.symm hbS₀ haS₀, Finset.card_singleton]
      norm_num
    · rw [pair_nbhd_card_congr (p := fun w => ∃ hw : a ≠ w, w ≠ b ∧ ((pairOf hw).1 ∩ S₀.1).card = 1 ∧ k ∉ (pairOf hw).1)
          (by simp [refinedCells5]),
        pair_nbhd_card_congr (p := fun w => ∃ hw : b ≠ w, w ≠ a ∧ ((pairOf hw).1 ∩ S₀.1).card = 1 ∧ k ∉ (pairOf hw).1)
          (by simp [refinedCells5])]
      rw [hcount_nk a b hab haS₀ hbS₀, hcount_nk b a hab.symm hbS₀ haS₀, hcomp_nk_card]
      norm_num
    · rw [pair_nbhd_card_congr (p := fun w => ∃ hw : a ≠ w, w ≠ b ∧ ((pairOf hw).1 ∩ S₀.1).card = 0 ∧ k ∈ (pairOf hw).1)
          (by simp [refinedCells5]),
        pair_nbhd_card_congr (p := fun w => ∃ hw : b ≠ w, w ≠ a ∧ ((pairOf hw).1 ∩ S₀.1).card = 0 ∧ k ∈ (pairOf hw).1)
          (by simp [refinedCells5])]
      have h0 : ∀ u v : Fin 12, ∀ huv : u ≠ v,
          (Finset.univ.filter fun w : Fin 12 =>
            ∃ hw : u ≠ w, w ≠ v ∧ ((pairOf hw).1 ∩ S₀.1).card = 0 ∧ k ∈ (pairOf hw).1) ⊆
          Finset.univ.filter fun w : Fin 12 =>
            ∃ hw : u ≠ w, w ≠ v ∧ ((pairOf hw).1 ∩ S₀.1).card = 0 := by
        intro u v _ w hw
        rcases Finset.mem_filter.mp hw with ⟨_, h⟩
        rcases h with ⟨hw', hne, h0, _⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw', hne, h0⟩
      have ha0 : (Finset.univ.filter fun w : Fin 12 =>
          ∃ hw : a ≠ w, w ≠ b ∧ ((pairOf hw).1 ∩ S₀.1).card = 0) = ∅ := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨haw, _, hw0⟩; rw [card_pairOf_inter_S0 haw S₀.1] at hw0; simp [haS₀] at hw0
      have hb0 : (Finset.univ.filter fun w : Fin 12 =>
          ∃ hw : b ≠ w, w ≠ a ∧ ((pairOf hw).1 ∩ S₀.1).card = 0) = ∅ := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨hbw, _, hw0⟩; rw [card_pairOf_inter_S0 hbw S₀.1] at hw0; simp [hbS₀] at hw0
      have hfa := Finset.subset_empty.mp (ha0 ▸ h0 a b hab)
      have hfb := Finset.subset_empty.mp (hb0 ▸ h0 b a hab.symm)
      rw [hfa, hfb, Finset.card_empty]
      norm_num
    · rw [pair_nbhd_card_congr (p := fun w => ∃ hw : a ≠ w, w ≠ b ∧ ((pairOf hw).1 ∩ S₀.1).card = 0 ∧ k ∉ (pairOf hw).1)
          (by simp [refinedCells5]),
        pair_nbhd_card_congr (p := fun w => ∃ hw : b ≠ w, w ≠ a ∧ ((pairOf hw).1 ∩ S₀.1).card = 0 ∧ k ∉ (pairOf hw).1)
          (by simp [refinedCells5])]
      have ha0 : (Finset.univ.filter fun w : Fin 12 =>
          ∃ hw : a ≠ w, w ≠ b ∧ ((pairOf hw).1 ∩ S₀.1).card = 0 ∧ k ∉ (pairOf hw).1) = ∅ := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨haw, _, hw0, _⟩; rw [card_pairOf_inter_S0 haw S₀.1] at hw0; simp [haS₀] at hw0
      have hb0 : (Finset.univ.filter fun w : Fin 12 =>
          ∃ hw : b ≠ w, w ≠ a ∧ ((pairOf hw).1 ∩ S₀.1).card = 0 ∧ k ∉ (pairOf hw).1) = ∅ := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨hbw, _, hw0, _⟩; rw [card_pairOf_inter_S0 hbw S₀.1] at hw0; simp [hbS₀] at hw0
      rw [ha0, hb0, Finset.card_empty]
      norm_num
  · -- r = 1: |S ∩ S₀| = 1 and k ∈ S (so S = {u, k} with u ∈ S₀)
    rcases (Finset.mem_filter.mp hS).2 with ⟨h1, hkS⟩
    have huk_or : (a ∈ S₀.1 ∧ b = k) ∨ (b ∈ S₀.1 ∧ a = k) := by
      rw [mem_pairOf_slot_iff hab] at hkS
      rcases hkS with rfl | rfl
      · right; refine ⟨?_, rfl⟩
        have := card_pairOf_inter_S0 hab S₀.1
        rw [h1] at this; by_cases hb' : b ∈ S₀.1 <;> simp [hk, hb'] at this; exact hb'
      · left; refine ⟨?_, rfl⟩
        have := card_pairOf_inter_S0 hab S₀.1
        rw [h1] at this; by_cases ha' : a ∈ S₀.1 <;> simp [ha', hk] at this; exact ha'
    have hbranch1 : ∀ {u : Fin 12} (huk : u ≠ k) (hu : u ∈ S₀.1),
        let f0 := fun s : Fin 5 =>
          (Finset.univ.filter fun w : Fin 12 =>
            ∃ hw : u ≠ w, w ≠ k ∧ pairOf hw ∈ refinedCells5 S₀ k s).card +
          (Finset.univ.filter fun w : Fin 12 =>
            ∃ hw : k ≠ w, w ≠ u ∧ pairOf hw ∈ refinedCells5 S₀ k s).card
        f0 0 = 1 ∧ f0 1 = 1 ∧ f0 2 = 9 ∧ f0 3 = 9 ∧ f0 4 = 0 := by
      intro u huk hu
      have hu_other_card : (S₀.1.erase u).card = 1 := by
        rw [Finset.card_erase_of_mem hu, hS0card]
      obtain ⟨u', hu'⟩ := Finset.card_eq_one.mp hu_other_card
      have hu'_mem : u' ∈ S₀.1.erase u := by rw [hu']; simp
      have hu'u : u' ≠ u := (Finset.mem_erase.mp hu'_mem).1
      have hu'S₀ : u' ∈ S₀.1 := (Finset.mem_erase.mp hu'_mem).2
      have hS₀_eq : S₀.1 = {u, u'} := by
        ext x; have := Finset.insert_erase hu; rw [← this, hu']
      have hu'k : u' ≠ k := fun h => hk (h ▸ hu'S₀)
      dsimp only
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · have hA : (Finset.univ.filter fun w : Fin 12 =>
            ∃ hw : u ≠ w, w ≠ k ∧ pairOf hw ∈ refinedCells5 S₀ k 0) = {u'} := by
          ext w; simp only [refinedCells5, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨huw, _, hw2⟩
            rw [card_pairOf_inter_S0 huw S₀.1] at hw2
            have hwS₀ : w ∈ S₀.1 := by by_contra h; simp [hu, h] at hw2
            rw [hS₀_eq] at hwS₀; simp at hwS₀
            exact hwS₀.resolve_left huw.symm
          · intro hw; subst hw
            exact ⟨hu'u.symm, hu'k, by rw [card_pairOf_inter_S0 hu'u.symm S₀.1]; simp [hu, hu'S₀]⟩
        have hB : (Finset.univ.filter fun w : Fin 12 =>
            ∃ hw : k ≠ w, w ≠ u ∧ pairOf hw ∈ refinedCells5 S₀ k 0) = ∅ := by
          ext w; simp only [refinedCells5, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rintro ⟨hkw, _, hw2⟩; rw [card_pairOf_inter_S0 hkw S₀.1] at hw2
          by_cases hw0 : w ∈ S₀.1 <;> simp [hk, hw0] at hw2
        rw [hA, hB, Finset.card_singleton, Finset.card_empty]
      · have hA : (Finset.univ.filter fun w : Fin 12 =>
            ∃ hw : u ≠ w, w ≠ k ∧ pairOf hw ∈ refinedCells5 S₀ k 1) = ∅ := by
          ext w; simp only [refinedCells5, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rintro ⟨huw, hwk, _, hkw⟩
          rw [mem_pairOf_slot_iff huw] at hkw
          rcases hkw with rfl | rfl
          · exact huk rfl
          · exact hwk rfl
        have hB : (Finset.univ.filter fun w : Fin 12 =>
            ∃ hw : k ≠ w, w ≠ u ∧ pairOf hw ∈ refinedCells5 S₀ k 1) = {u'} := by
          ext w; simp only [refinedCells5, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨hkw, hwu, hw1, _⟩
            rw [card_pairOf_inter_S0 hkw S₀.1] at hw1
            have hwS₀ : w ∈ S₀.1 := by by_contra h; simp [hk, h] at hw1
            rw [hS₀_eq] at hwS₀; simp at hwS₀
            exact hwS₀.resolve_left hwu
          · intro hw; subst hw
            exact ⟨hu'k.symm, hu'u, by rw [card_pairOf_inter_S0 hu'k.symm S₀.1]; simp [hk, hu'S₀],
              by simp [pairOf]⟩
        rw [hA, hB, Finset.card_empty, Finset.card_singleton]
      · have hA : (Finset.univ.filter fun w : Fin 12 =>
            ∃ hw : u ≠ w, w ≠ k ∧ pairOf hw ∈ refinedCells5 S₀ k 2) = (Finset.univ \ S₀.1).erase k := by
          ext w; simp only [refinedCells5, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, Finset.mem_sdiff]
          constructor
          · rintro ⟨huw, hwk, hw1, _⟩
            rw [card_pairOf_inter_S0 huw S₀.1] at hw1
            have hw0 : w ∉ S₀.1 := by by_contra h; simp [hu, h] at hw1
            exact ⟨hwk, hw0⟩
          · rintro ⟨hwk, hw0⟩
            have huw : u ≠ w := fun h => hw0 (h ▸ hu)
            refine ⟨huw, hwk, by rw [card_pairOf_inter_S0 huw S₀.1]; simp [hu, hw0], ?_⟩
            rw [mem_pairOf_slot_iff huw]; rintro (rfl | rfl); exact huk rfl; exact hwk rfl
        have hB : (Finset.univ.filter fun w : Fin 12 =>
            ∃ hw : k ≠ w, w ≠ u ∧ pairOf hw ∈ refinedCells5 S₀ k 2) = ∅ := by
          ext w; simp only [refinedCells5, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rintro ⟨_, _, _, hkn⟩; exact hkn (by simp [pairOf])
        rw [hA, hB, hcomp_nk_card, Finset.card_empty]
      · have hA : (Finset.univ.filter fun w : Fin 12 =>
            ∃ hw : u ≠ w, w ≠ k ∧ pairOf hw ∈ refinedCells5 S₀ k 3) = ∅ := by
          ext w; simp only [refinedCells5, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rintro ⟨huw, _, hw0, _⟩; rw [card_pairOf_inter_S0 huw S₀.1] at hw0; simp [hu] at hw0
        have hB : (Finset.univ.filter fun w : Fin 12 =>
            ∃ hw : k ≠ w, w ≠ u ∧ pairOf hw ∈ refinedCells5 S₀ k 3) = (Finset.univ \ S₀.1).erase k := by
          ext w; simp only [refinedCells5, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, Finset.mem_sdiff]
          constructor
          · rintro ⟨hkw, _, hw0, _⟩
            rw [card_pairOf_inter_S0 hkw S₀.1] at hw0
            have h0 : w ∉ S₀.1 := by by_contra h; simp [hk, h] at hw0
            exact ⟨hkw.symm, h0⟩
          · rintro ⟨hwk, hw0⟩
            have hwu : w ≠ u := fun h => hw0 (h ▸ hu)
            exact ⟨hwk.symm, hwu, by rw [card_pairOf_inter_S0 hwk.symm S₀.1]; simp [hk, hw0],
              by simp [pairOf]⟩
        rw [hA, hB, Finset.card_empty, hcomp_nk_card]
      · have hA : (Finset.univ.filter fun w : Fin 12 =>
            ∃ hw : u ≠ w, w ≠ k ∧ pairOf hw ∈ refinedCells5 S₀ k 4) = ∅ := by
          ext w; simp only [refinedCells5, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rintro ⟨huw, _, hw0, _⟩; rw [card_pairOf_inter_S0 huw S₀.1] at hw0; simp [hu] at hw0
        have hB : (Finset.univ.filter fun w : Fin 12 =>
            ∃ hw : k ≠ w, w ≠ u ∧ pairOf hw ∈ refinedCells5 S₀ k 4) = ∅ := by
          ext w; simp only [refinedCells5, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rintro ⟨_, _, _, hkn⟩; exact hkn (by simp [pairOf])
        rw [hA, hB, Finset.card_empty]
    rcases huk_or with ⟨haS₀, rfl⟩ | ⟨hbS₀, rfl⟩
    · obtain ⟨c0, c1, c2, c3, c4⟩ := hbranch1 hab haS₀
      rw [show (![![0, 2, 18, 0, 0], ![1, 1, 9, 9, 0], ![1, 1, 9, 1, 8], ![0, 2, 2, 8, 8],
          ![0, 0, 4, 2, 14]] : Matrix (Fin 5) (Fin 5) ℝ) 1 s =
        (![1, 1, 9, 9, 0] : Fin 5 → ℝ) s by simp]
      induction s using fin5_cases <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, vecHead_cons_val,
        vecTail_cons_val]
      · rw [pair_nbhd_card_congr (p := fun w => ∃ hw : a ≠ w, w ≠ b ∧ pairOf hw ∈ refinedCells5 S₀ b 0) (fun _ => Iff.rfl),
          pair_nbhd_card_congr (p := fun w => ∃ hw : b ≠ w, w ≠ a ∧ pairOf hw ∈ refinedCells5 S₀ b 0) (fun _ => Iff.rfl)]
        exact_mod_cast c0
      · rw [pair_nbhd_card_congr (p := fun w => ∃ hw : a ≠ w, w ≠ b ∧ pairOf hw ∈ refinedCells5 S₀ b 1) (fun _ => Iff.rfl),
          pair_nbhd_card_congr (p := fun w => ∃ hw : b ≠ w, w ≠ a ∧ pairOf hw ∈ refinedCells5 S₀ b 1) (fun _ => Iff.rfl)]
        exact_mod_cast c1
      · rw [pair_nbhd_card_congr (p := fun w => ∃ hw : a ≠ w, w ≠ b ∧ pairOf hw ∈ refinedCells5 S₀ b 2) (fun _ => Iff.rfl),
          pair_nbhd_card_congr (p := fun w => ∃ hw : b ≠ w, w ≠ a ∧ pairOf hw ∈ refinedCells5 S₀ b 2) (fun _ => Iff.rfl)]
        exact_mod_cast c2
      · rw [pair_nbhd_card_congr (p := fun w => ∃ hw : a ≠ w, w ≠ b ∧ pairOf hw ∈ refinedCells5 S₀ b 3) (fun _ => Iff.rfl),
          pair_nbhd_card_congr (p := fun w => ∃ hw : b ≠ w, w ≠ a ∧ pairOf hw ∈ refinedCells5 S₀ b 3) (fun _ => Iff.rfl)]
        exact_mod_cast c3
      · rw [pair_nbhd_card_congr (p := fun w => ∃ hw : a ≠ w, w ≠ b ∧ pairOf hw ∈ refinedCells5 S₀ b 4) (fun _ => Iff.rfl),
          pair_nbhd_card_congr (p := fun w => ∃ hw : b ≠ w, w ≠ a ∧ pairOf hw ∈ refinedCells5 S₀ b 4) (fun _ => Iff.rfl)]
        exact_mod_cast c4
    · obtain ⟨c0, c1, c2, c3, c4⟩ := hbranch1 hab.symm hbS₀
      rw [show (![![0, 2, 18, 0, 0], ![1, 1, 9, 9, 0], ![1, 1, 9, 1, 8], ![0, 2, 2, 8, 8],
          ![0, 0, 4, 2, 14]] : Matrix (Fin 5) (Fin 5) ℝ) 1 s =
        (![1, 1, 9, 9, 0] : Fin 5 → ℝ) s by simp]
      induction s using fin5_cases <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, vecHead_cons_val,
        vecTail_cons_val]
      · rw [pair_nbhd_card_congr (p := fun w => ∃ hw : a ≠ w, w ≠ b ∧ pairOf hw ∈ refinedCells5 S₀ a 0) (fun _ => Iff.rfl),
          pair_nbhd_card_congr (p := fun w => ∃ hw : b ≠ w, w ≠ a ∧ pairOf hw ∈ refinedCells5 S₀ a 0) (fun _ => Iff.rfl),
          add_comm]
        exact_mod_cast c0
      · rw [pair_nbhd_card_congr (p := fun w => ∃ hw : a ≠ w, w ≠ b ∧ pairOf hw ∈ refinedCells5 S₀ a 1) (fun _ => Iff.rfl),
          pair_nbhd_card_congr (p := fun w => ∃ hw : b ≠ w, w ≠ a ∧ pairOf hw ∈ refinedCells5 S₀ a 1) (fun _ => Iff.rfl),
          add_comm]
        exact_mod_cast c1
      · rw [pair_nbhd_card_congr (p := fun w => ∃ hw : a ≠ w, w ≠ b ∧ pairOf hw ∈ refinedCells5 S₀ a 2) (fun _ => Iff.rfl),
          pair_nbhd_card_congr (p := fun w => ∃ hw : b ≠ w, w ≠ a ∧ pairOf hw ∈ refinedCells5 S₀ a 2) (fun _ => Iff.rfl),
          add_comm]
        exact_mod_cast c2
      · rw [pair_nbhd_card_congr (p := fun w => ∃ hw : a ≠ w, w ≠ b ∧ pairOf hw ∈ refinedCells5 S₀ a 3) (fun _ => Iff.rfl),
          pair_nbhd_card_congr (p := fun w => ∃ hw : b ≠ w, w ≠ a ∧ pairOf hw ∈ refinedCells5 S₀ a 3) (fun _ => Iff.rfl),
          add_comm]
        exact_mod_cast c3
      · rw [pair_nbhd_card_congr (p := fun w => ∃ hw : a ≠ w, w ≠ b ∧ pairOf hw ∈ refinedCells5 S₀ a 4) (fun _ => Iff.rfl),
          pair_nbhd_card_congr (p := fun w => ∃ hw : b ≠ w, w ≠ a ∧ pairOf hw ∈ refinedCells5 S₀ a 4) (fun _ => Iff.rfl),
          add_comm]
        exact_mod_cast c4
  · -- r = 2: |S ∩ S₀| = 1 and k ∉ S (so S = {u, x} with u ∈ S₀, x ∉ S₀ ∪ {k})
    rcases (Finset.mem_filter.mp hS).2 with ⟨h1, hknS⟩
    have hux_or : (a ∈ S₀.1 ∧ b ∉ S₀.1 ∧ b ≠ k) ∨ (b ∈ S₀.1 ∧ a ∉ S₀.1 ∧ a ≠ k) := by
      have hbk : b ≠ k := fun h => hknS (by simp [pairOf, h])
      have hak : a ≠ k := fun h => hknS (by simp [pairOf, h])
      have := card_pairOf_inter_S0 hab S₀.1
      rw [h1] at this
      by_cases ha' : a ∈ S₀.1 <;> by_cases hb' : b ∈ S₀.1 <;> simp [ha', hb'] at this
      · left; exact ⟨ha', hb', hbk⟩
      · right; exact ⟨hb', ha', hak⟩
    have hbranch2 : ∀ {u x : Fin 12} (hux : u ≠ x) (hu : u ∈ S₀.1) (hx : x ∉ S₀.1) (hxk : x ≠ k),
        let f0 := fun s : Fin 5 =>
          (Finset.univ.filter fun w : Fin 12 =>
            ∃ hw : u ≠ w, w ≠ x ∧ pairOf hw ∈ refinedCells5 S₀ k s).card +
          (Finset.univ.filter fun w : Fin 12 =>
            ∃ hw : x ≠ w, w ≠ u ∧ pairOf hw ∈ refinedCells5 S₀ k s).card
        f0 0 = 1 ∧ f0 1 = 1 ∧ f0 2 = 9 ∧ f0 3 = 1 ∧ f0 4 = 8 := by
      intro u x hux hu hx hxk
      have hu_other_card : (S₀.1.erase u).card = 1 := by
        rw [Finset.card_erase_of_mem hu, hS0card]
      obtain ⟨u', hu'⟩ := Finset.card_eq_one.mp hu_other_card
      have hu'_mem : u' ∈ S₀.1.erase u := by rw [hu']; simp
      have hu'u : u' ≠ u := (Finset.mem_erase.mp hu'_mem).1
      have hu'S₀ : u' ∈ S₀.1 := (Finset.mem_erase.mp hu'_mem).2
      have hS₀_eq : S₀.1 = {u, u'} := by
        ext z; have := Finset.insert_erase hu; rw [← this, hu']
      have hu'x : u' ≠ x := fun h => hx (h ▸ hu'S₀)
      have huk : u ≠ k := fun h => hk (h ▸ hu)
      have hx_in : x ∈ (Finset.univ \ S₀.1).erase k :=
        Finset.mem_erase.mpr ⟨hxk, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩
      have herase_kx : (((Finset.univ \ S₀.1).erase k).erase x).card = 8 := by
        rw [Finset.card_erase_of_mem hx_in, hcomp_nk_card]
      dsimp only
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · have hA : (Finset.univ.filter fun w : Fin 12 =>
            ∃ hw : u ≠ w, w ≠ x ∧ pairOf hw ∈ refinedCells5 S₀ k 0) = {u'} := by
          ext w; simp only [refinedCells5, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨huw, _, hw2⟩
            rw [card_pairOf_inter_S0 huw S₀.1] at hw2
            have hwS₀ : w ∈ S₀.1 := by by_contra h; simp [hu, h] at hw2
            rw [hS₀_eq] at hwS₀; simp at hwS₀; exact hwS₀.resolve_left huw.symm
          · intro hw; subst hw
            exact ⟨hu'u.symm, hu'x, by rw [card_pairOf_inter_S0 hu'u.symm S₀.1]; simp [hu, hu'S₀]⟩
        have hB : (Finset.univ.filter fun w : Fin 12 =>
            ∃ hw : x ≠ w, w ≠ u ∧ pairOf hw ∈ refinedCells5 S₀ k 0) = ∅ := by
          ext w; simp only [refinedCells5, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rintro ⟨hxw, _, hw2⟩; rw [card_pairOf_inter_S0 hxw S₀.1] at hw2
          by_cases hw0 : w ∈ S₀.1 <;> simp [hx, hw0] at hw2
        rw [hA, hB, Finset.card_singleton, Finset.card_empty]
      · have hA : (Finset.univ.filter fun w : Fin 12 =>
            ∃ hw : u ≠ w, w ≠ x ∧ pairOf hw ∈ refinedCells5 S₀ k 1) = {k} := by
          ext w; simp only [refinedCells5, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨huw, _, _, hkw⟩
            rw [mem_pairOf_slot_iff huw] at hkw
            rcases hkw with rfl | rfl
            · exact False.elim (hk hu)
            · rfl
          · intro hw; rw [hw]
            exact ⟨huk, hxk.symm, by rw [card_pairOf_inter_S0 huk S₀.1]; simp [hu, hk], by simp [pairOf]⟩
        have hB : (Finset.univ.filter fun w : Fin 12 =>
            ∃ hw : x ≠ w, w ≠ u ∧ pairOf hw ∈ refinedCells5 S₀ k 1) = ∅ := by
          ext w; simp only [refinedCells5, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rintro ⟨hxw, _, hw1, hkw⟩
          rw [mem_pairOf_slot_iff hxw] at hkw
          rcases hkw with rfl | rfl
          · exact hxk rfl
          · rw [card_pairOf_inter_S0 hxw S₀.1] at hw1; simp [hx, hk] at hw1
        rw [hA, hB, Finset.card_singleton, Finset.card_empty]
      · have hA : (Finset.univ.filter fun w : Fin 12 =>
            ∃ hw : u ≠ w, w ≠ x ∧ pairOf hw ∈ refinedCells5 S₀ k 2) =
            ((Finset.univ \ S₀.1).erase k).erase x := by
          ext w; simp only [refinedCells5, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, Finset.mem_sdiff]
          constructor
          · rintro ⟨huw, hwx, hw1, hkn⟩
            rw [card_pairOf_inter_S0 huw S₀.1] at hw1
            have hw0 : w ∉ S₀.1 := by by_contra h; simp [hu, h] at hw1
            have hwk : w ≠ k := fun h => hkn (h ▸ by simp [pairOf])
            exact ⟨hwx, hwk, hw0⟩
          · rintro ⟨hwx, hwk, hw0⟩
            have huw : u ≠ w := fun h => hw0 (h ▸ hu)
            refine ⟨huw, hwx, by rw [card_pairOf_inter_S0 huw S₀.1]; simp [hu, hw0], ?_⟩
            rw [mem_pairOf_slot_iff huw]; rintro (rfl | rfl); exact huk rfl; exact hwk rfl
        have hB : (Finset.univ.filter fun w : Fin 12 =>
            ∃ hw : x ≠ w, w ≠ u ∧ pairOf hw ∈ refinedCells5 S₀ k 2) = {u'} := by
          ext w; simp only [refinedCells5, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨hxw, hwu, hw1, _⟩
            rw [card_pairOf_inter_S0 hxw S₀.1] at hw1
            have hwS₀ : w ∈ S₀.1 := by by_contra h; simp [hx, h] at hw1
            rw [hS₀_eq] at hwS₀; simp at hwS₀; exact hwS₀.resolve_left hwu
          · intro hw; subst hw
            refine ⟨hu'x.symm, hu'u, by rw [card_pairOf_inter_S0 hu'x.symm S₀.1]; simp [hx, hu'S₀], ?_⟩
            rw [mem_pairOf_slot_iff hu'x.symm]; rintro (rfl | rfl); exact hxk rfl; exact hk hu'S₀
        rw [hA, hB, herase_kx, Finset.card_singleton]
      · have hA : (Finset.univ.filter fun w : Fin 12 =>
            ∃ hw : u ≠ w, w ≠ x ∧ pairOf hw ∈ refinedCells5 S₀ k 3) = ∅ := by
          ext w; simp only [refinedCells5, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rintro ⟨huw, _, hw0, _⟩; rw [card_pairOf_inter_S0 huw S₀.1] at hw0; simp [hu] at hw0
        have hB : (Finset.univ.filter fun w : Fin 12 =>
            ∃ hw : x ≠ w, w ≠ u ∧ pairOf hw ∈ refinedCells5 S₀ k 3) = {k} := by
          ext w; simp only [refinedCells5, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨hxw, _, _, hkw⟩
            rw [mem_pairOf_slot_iff hxw] at hkw
            rcases hkw with rfl | rfl; exact False.elim (hxk rfl); rfl
          · intro hw; rw [hw]
            exact ⟨hxk, huk.symm, by rw [card_pairOf_inter_S0 hxk S₀.1]; simp [hx, hk], by simp [pairOf]⟩
        rw [hA, hB, Finset.card_empty, Finset.card_singleton]
      · have hA : (Finset.univ.filter fun w : Fin 12 =>
            ∃ hw : u ≠ w, w ≠ x ∧ pairOf hw ∈ refinedCells5 S₀ k 4) = ∅ := by
          ext w; simp only [refinedCells5, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rintro ⟨huw, _, hw0, _⟩; rw [card_pairOf_inter_S0 huw S₀.1] at hw0; simp [hu] at hw0
        have hB : (Finset.univ.filter fun w : Fin 12 =>
            ∃ hw : x ≠ w, w ≠ u ∧ pairOf hw ∈ refinedCells5 S₀ k 4) =
            ((Finset.univ \ S₀.1).erase k).erase x := by
          ext w; simp only [refinedCells5, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, Finset.mem_sdiff]
          constructor
          · rintro ⟨hxw, _, hw0, hkn⟩
            rw [card_pairOf_inter_S0 hxw S₀.1] at hw0
            have hwS₀ : w ∉ S₀.1 := by by_contra h; simp [hx, h] at hw0
            have hwk : w ≠ k := fun h => hkn (h ▸ by simp [pairOf])
            exact ⟨hxw.symm, hwk, hwS₀⟩
          · rintro ⟨hwx, hwk, hwS₀⟩
            have hwu : w ≠ u := fun h => hwS₀ (h ▸ hu)
            refine ⟨hwx.symm, hwu, by rw [card_pairOf_inter_S0 hwx.symm S₀.1]; simp [hx, hwS₀], ?_⟩
            rw [mem_pairOf_slot_iff hwx.symm]; rintro (rfl | rfl); exact hxk rfl; exact hwk rfl
        rw [hA, hB, Finset.card_empty, herase_kx]
    rcases hux_or with ⟨haS₀, hbS₀, hbk⟩ | ⟨hbS₀, haS₀, hak⟩
    · obtain ⟨c0, c1, c2, c3, c4⟩ := hbranch2 hab haS₀ hbS₀ hbk
      rw [show (![![0, 2, 18, 0, 0], ![1, 1, 9, 9, 0], ![1, 1, 9, 1, 8], ![0, 2, 2, 8, 8],
          ![0, 0, 4, 2, 14]] : Matrix (Fin 5) (Fin 5) ℝ) 2 s =
        (![1, 1, 9, 1, 8] : Fin 5 → ℝ) s by simp]
      induction s using fin5_cases <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, vecHead_cons_val,
        vecTail_cons_val]
      · rw [pair_nbhd_card_congr (p := fun w => ∃ hw : a ≠ w, w ≠ b ∧ pairOf hw ∈ refinedCells5 S₀ k 0) (fun _ => Iff.rfl),
          pair_nbhd_card_congr (p := fun w => ∃ hw : b ≠ w, w ≠ a ∧ pairOf hw ∈ refinedCells5 S₀ k 0) (fun _ => Iff.rfl)]
        exact_mod_cast c0
      · rw [pair_nbhd_card_congr (p := fun w => ∃ hw : a ≠ w, w ≠ b ∧ pairOf hw ∈ refinedCells5 S₀ k 1) (fun _ => Iff.rfl),
          pair_nbhd_card_congr (p := fun w => ∃ hw : b ≠ w, w ≠ a ∧ pairOf hw ∈ refinedCells5 S₀ k 1) (fun _ => Iff.rfl)]
        exact_mod_cast c1
      · rw [pair_nbhd_card_congr (p := fun w => ∃ hw : a ≠ w, w ≠ b ∧ pairOf hw ∈ refinedCells5 S₀ k 2) (fun _ => Iff.rfl),
          pair_nbhd_card_congr (p := fun w => ∃ hw : b ≠ w, w ≠ a ∧ pairOf hw ∈ refinedCells5 S₀ k 2) (fun _ => Iff.rfl)]
        exact_mod_cast c2
      · rw [pair_nbhd_card_congr (p := fun w => ∃ hw : a ≠ w, w ≠ b ∧ pairOf hw ∈ refinedCells5 S₀ k 3) (fun _ => Iff.rfl),
          pair_nbhd_card_congr (p := fun w => ∃ hw : b ≠ w, w ≠ a ∧ pairOf hw ∈ refinedCells5 S₀ k 3) (fun _ => Iff.rfl)]
        exact_mod_cast c3
      · rw [pair_nbhd_card_congr (p := fun w => ∃ hw : a ≠ w, w ≠ b ∧ pairOf hw ∈ refinedCells5 S₀ k 4) (fun _ => Iff.rfl),
          pair_nbhd_card_congr (p := fun w => ∃ hw : b ≠ w, w ≠ a ∧ pairOf hw ∈ refinedCells5 S₀ k 4) (fun _ => Iff.rfl)]
        exact_mod_cast c4
    · obtain ⟨c0, c1, c2, c3, c4⟩ := hbranch2 hab.symm hbS₀ haS₀ hak
      rw [show (![![0, 2, 18, 0, 0], ![1, 1, 9, 9, 0], ![1, 1, 9, 1, 8], ![0, 2, 2, 8, 8],
          ![0, 0, 4, 2, 14]] : Matrix (Fin 5) (Fin 5) ℝ) 2 s =
        (![1, 1, 9, 1, 8] : Fin 5 → ℝ) s by simp]
      induction s using fin5_cases <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, vecHead_cons_val,
        vecTail_cons_val]
      · rw [pair_nbhd_card_congr (p := fun w => ∃ hw : a ≠ w, w ≠ b ∧ pairOf hw ∈ refinedCells5 S₀ k 0) (fun _ => Iff.rfl),
          pair_nbhd_card_congr (p := fun w => ∃ hw : b ≠ w, w ≠ a ∧ pairOf hw ∈ refinedCells5 S₀ k 0) (fun _ => Iff.rfl),
          add_comm]
        exact_mod_cast c0
      · rw [pair_nbhd_card_congr (p := fun w => ∃ hw : a ≠ w, w ≠ b ∧ pairOf hw ∈ refinedCells5 S₀ k 1) (fun _ => Iff.rfl),
          pair_nbhd_card_congr (p := fun w => ∃ hw : b ≠ w, w ≠ a ∧ pairOf hw ∈ refinedCells5 S₀ k 1) (fun _ => Iff.rfl),
          add_comm]
        exact_mod_cast c1
      · rw [pair_nbhd_card_congr (p := fun w => ∃ hw : a ≠ w, w ≠ b ∧ pairOf hw ∈ refinedCells5 S₀ k 2) (fun _ => Iff.rfl),
          pair_nbhd_card_congr (p := fun w => ∃ hw : b ≠ w, w ≠ a ∧ pairOf hw ∈ refinedCells5 S₀ k 2) (fun _ => Iff.rfl),
          add_comm]
        exact_mod_cast c2
      · rw [pair_nbhd_card_congr (p := fun w => ∃ hw : a ≠ w, w ≠ b ∧ pairOf hw ∈ refinedCells5 S₀ k 3) (fun _ => Iff.rfl),
          pair_nbhd_card_congr (p := fun w => ∃ hw : b ≠ w, w ≠ a ∧ pairOf hw ∈ refinedCells5 S₀ k 3) (fun _ => Iff.rfl),
          add_comm]
        exact_mod_cast c3
      · rw [pair_nbhd_card_congr (p := fun w => ∃ hw : a ≠ w, w ≠ b ∧ pairOf hw ∈ refinedCells5 S₀ k 4) (fun _ => Iff.rfl),
          pair_nbhd_card_congr (p := fun w => ∃ hw : b ≠ w, w ≠ a ∧ pairOf hw ∈ refinedCells5 S₀ k 4) (fun _ => Iff.rfl),
          add_comm]
        exact_mod_cast c4
  · -- r = 3: |S ∩ S₀| = 0 and k ∈ S (so S = {k, x} with x ∉ S₀ ∪ {k})
    rcases (Finset.mem_filter.mp hS).2 with ⟨h0', hkS⟩
    have hkx_or : (a = k ∧ b ∉ S₀.1) ∨ (b = k ∧ a ∉ S₀.1) := by
      have haS₀ : a ∉ S₀.1 := by
        have := card_pairOf_inter_S0 hab S₀.1; rw [h0'] at this
        by_contra ha'; simp [ha'] at this; omega
      have hbS₀ : b ∉ S₀.1 := by
        have := card_pairOf_inter_S0 hab S₀.1; rw [h0'] at this
        by_contra hb'; simp [haS₀, hb'] at this
      rw [mem_pairOf_slot_iff hab] at hkS
      rcases hkS with rfl | rfl
      · exact Or.inl ⟨rfl, hbS₀⟩
      · exact Or.inr ⟨rfl, haS₀⟩
    have hbranch3 : ∀ {x : Fin 12} (hkx : k ≠ x) (hx : x ∉ S₀.1),
        let f0 := fun s : Fin 5 =>
          (Finset.univ.filter fun w : Fin 12 =>
            ∃ hw : k ≠ w, w ≠ x ∧ pairOf hw ∈ refinedCells5 S₀ k s).card +
          (Finset.univ.filter fun w : Fin 12 =>
            ∃ hw : x ≠ w, w ≠ k ∧ pairOf hw ∈ refinedCells5 S₀ k s).card
        f0 0 = 0 ∧ f0 1 = 2 ∧ f0 2 = 2 ∧ f0 3 = 8 ∧ f0 4 = 8 := by
      intro x hkx hx
      have hx_in : x ∈ (Finset.univ \ S₀.1).erase k :=
        Finset.mem_erase.mpr ⟨hkx.symm, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩
      have herase_kx : (((Finset.univ \ S₀.1).erase k).erase x).card = 8 := by
        rw [Finset.card_erase_of_mem hx_in, hcomp_nk_card]
      dsimp only
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · have hA : (Finset.univ.filter fun w : Fin 12 =>
            ∃ hw : k ≠ w, w ≠ x ∧ pairOf hw ∈ refinedCells5 S₀ k 0) = ∅ := by
          ext w; simp only [refinedCells5, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rintro ⟨hkw, _, hw2⟩; rw [card_pairOf_inter_S0 hkw S₀.1] at hw2
          by_cases hw0 : w ∈ S₀.1 <;> simp [hk, hw0] at hw2
        have hB : (Finset.univ.filter fun w : Fin 12 =>
            ∃ hw : x ≠ w, w ≠ k ∧ pairOf hw ∈ refinedCells5 S₀ k 0) = ∅ := by
          ext w; simp only [refinedCells5, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rintro ⟨hxw, _, hw2⟩; rw [card_pairOf_inter_S0 hxw S₀.1] at hw2
          by_cases hw0 : w ∈ S₀.1 <;> simp [hx, hw0] at hw2
        rw [hA, hB, Finset.card_empty]
      · have hA : (Finset.univ.filter fun w : Fin 12 =>
            ∃ hw : k ≠ w, w ≠ x ∧ pairOf hw ∈ refinedCells5 S₀ k 1) = S₀.1 := by
          ext w; simp only [refinedCells5, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hkw, _, hw1, _⟩
            rw [card_pairOf_inter_S0 hkw S₀.1] at hw1
            by_contra h; simp [hk, h] at hw1
          · intro hwS₀
            have hkw : k ≠ w := fun h => hk (h ▸ hwS₀)
            have hwx : w ≠ x := fun h => hx (h ▸ hwS₀)
            exact ⟨hkw, hwx, by rw [card_pairOf_inter_S0 hkw S₀.1]; simp [hk, hwS₀], by simp [pairOf]⟩
        have hB : (Finset.univ.filter fun w : Fin 12 =>
            ∃ hw : x ≠ w, w ≠ k ∧ pairOf hw ∈ refinedCells5 S₀ k 1) = ∅ := by
          ext w; simp only [refinedCells5, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rintro ⟨hxw, hwk, _, hkw⟩
          rw [mem_pairOf_slot_iff hxw] at hkw
          rcases hkw with rfl | rfl; exact hkx rfl; exact hwk rfl
        rw [hA, hB, hS0card, Finset.card_empty]
      · have hA : (Finset.univ.filter fun w : Fin 12 =>
            ∃ hw : k ≠ w, w ≠ x ∧ pairOf hw ∈ refinedCells5 S₀ k 2) = ∅ := by
          ext w; simp only [refinedCells5, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rintro ⟨_, _, _, hkn⟩; exact hkn (by simp [pairOf])
        have hB : (Finset.univ.filter fun w : Fin 12 =>
            ∃ hw : x ≠ w, w ≠ k ∧ pairOf hw ∈ refinedCells5 S₀ k 2) = S₀.1 := by
          ext w; simp only [refinedCells5, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hxw, _, hw1, _⟩
            rw [card_pairOf_inter_S0 hxw S₀.1] at hw1
            by_contra h; simp [hx, h] at hw1
          · intro hwS₀
            have hxw : x ≠ w := fun h => hx (h ▸ hwS₀)
            have hwk : w ≠ k := fun h => hk (h ▸ hwS₀)
            refine ⟨hxw, hwk, by rw [card_pairOf_inter_S0 hxw S₀.1]; simp [hx, hwS₀], ?_⟩
            rw [mem_pairOf_slot_iff hxw]; rintro (rfl | rfl); exact hkx rfl; exact hwk rfl
        rw [hA, hB, Finset.card_empty, hS0card]
      · have hA : (Finset.univ.filter fun w : Fin 12 =>
            ∃ hw : k ≠ w, w ≠ x ∧ pairOf hw ∈ refinedCells5 S₀ k 3) =
            ((Finset.univ \ S₀.1).erase k).erase x := by
          ext w; simp only [refinedCells5, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, Finset.mem_sdiff]
          constructor
          · rintro ⟨hkw, hwx, hw0, _⟩
            rw [card_pairOf_inter_S0 hkw S₀.1] at hw0
            have hwS₀ : w ∉ S₀.1 := by by_contra h; simp [hk, h] at hw0
            exact ⟨hwx, hkw.symm, hwS₀⟩
          · rintro ⟨hwx, hwk, hwS₀⟩
            exact ⟨hwk.symm, hwx, by rw [card_pairOf_inter_S0 hwk.symm S₀.1]; simp [hk, hwS₀],
              by simp [pairOf]⟩
        have hB : (Finset.univ.filter fun w : Fin 12 =>
            ∃ hw : x ≠ w, w ≠ k ∧ pairOf hw ∈ refinedCells5 S₀ k 3) = ∅ := by
          ext w; simp only [refinedCells5, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rintro ⟨hxw, hwk, _, hkw⟩
          rw [mem_pairOf_slot_iff hxw] at hkw
          rcases hkw with rfl | rfl; exact hkx rfl; exact hwk rfl
        rw [hA, hB, herase_kx, Finset.card_empty]
      · have hA : (Finset.univ.filter fun w : Fin 12 =>
            ∃ hw : k ≠ w, w ≠ x ∧ pairOf hw ∈ refinedCells5 S₀ k 4) = ∅ := by
          ext w; simp only [refinedCells5, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rintro ⟨_, _, _, hkn⟩; exact hkn (by simp [pairOf])
        have hB : (Finset.univ.filter fun w : Fin 12 =>
            ∃ hw : x ≠ w, w ≠ k ∧ pairOf hw ∈ refinedCells5 S₀ k 4) =
            ((Finset.univ \ S₀.1).erase k).erase x := by
          ext w; simp only [refinedCells5, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, Finset.mem_sdiff]
          constructor
          · rintro ⟨hxw, hwk, hw0, hkn⟩
            rw [card_pairOf_inter_S0 hxw S₀.1] at hw0
            have hwS₀ : w ∉ S₀.1 := by by_contra h; simp [hx, h] at hw0
            exact ⟨hxw.symm, hwk, hwS₀⟩
          · rintro ⟨hwx, hwk, hwS₀⟩
            refine ⟨hwx.symm, hwk, by rw [card_pairOf_inter_S0 hwx.symm S₀.1]; simp [hx, hwS₀], ?_⟩
            rw [mem_pairOf_slot_iff hwx.symm]; rintro (rfl | rfl); exact hkx rfl; exact hwk rfl
        rw [hA, hB, Finset.card_empty, herase_kx]
    rcases hkx_or with ⟨rfl, hbS₀⟩ | ⟨rfl, haS₀⟩
    · obtain ⟨c0, c1, c2, c3, c4⟩ := hbranch3 hab hbS₀
      rw [show (![![0, 2, 18, 0, 0], ![1, 1, 9, 9, 0], ![1, 1, 9, 1, 8], ![0, 2, 2, 8, 8],
          ![0, 0, 4, 2, 14]] : Matrix (Fin 5) (Fin 5) ℝ) 3 s =
        (![0, 2, 2, 8, 8] : Fin 5 → ℝ) s by simp]
      induction s using fin5_cases <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, vecHead_cons_val,
        vecTail_cons_val]
      · rw [pair_nbhd_card_congr (p := fun w => ∃ hw : a ≠ w, w ≠ b ∧ pairOf hw ∈ refinedCells5 S₀ a 0) (fun _ => Iff.rfl),
          pair_nbhd_card_congr (p := fun w => ∃ hw : b ≠ w, w ≠ a ∧ pairOf hw ∈ refinedCells5 S₀ a 0) (fun _ => Iff.rfl)]
        exact_mod_cast c0
      · rw [pair_nbhd_card_congr (p := fun w => ∃ hw : a ≠ w, w ≠ b ∧ pairOf hw ∈ refinedCells5 S₀ a 1) (fun _ => Iff.rfl),
          pair_nbhd_card_congr (p := fun w => ∃ hw : b ≠ w, w ≠ a ∧ pairOf hw ∈ refinedCells5 S₀ a 1) (fun _ => Iff.rfl)]
        exact_mod_cast c1
      · rw [pair_nbhd_card_congr (p := fun w => ∃ hw : a ≠ w, w ≠ b ∧ pairOf hw ∈ refinedCells5 S₀ a 2) (fun _ => Iff.rfl),
          pair_nbhd_card_congr (p := fun w => ∃ hw : b ≠ w, w ≠ a ∧ pairOf hw ∈ refinedCells5 S₀ a 2) (fun _ => Iff.rfl)]
        exact_mod_cast c2
      · rw [pair_nbhd_card_congr (p := fun w => ∃ hw : a ≠ w, w ≠ b ∧ pairOf hw ∈ refinedCells5 S₀ a 3) (fun _ => Iff.rfl),
          pair_nbhd_card_congr (p := fun w => ∃ hw : b ≠ w, w ≠ a ∧ pairOf hw ∈ refinedCells5 S₀ a 3) (fun _ => Iff.rfl)]
        exact_mod_cast c3
      · rw [pair_nbhd_card_congr (p := fun w => ∃ hw : a ≠ w, w ≠ b ∧ pairOf hw ∈ refinedCells5 S₀ a 4) (fun _ => Iff.rfl),
          pair_nbhd_card_congr (p := fun w => ∃ hw : b ≠ w, w ≠ a ∧ pairOf hw ∈ refinedCells5 S₀ a 4) (fun _ => Iff.rfl)]
        exact_mod_cast c4
    · obtain ⟨c0, c1, c2, c3, c4⟩ := hbranch3 hab.symm haS₀
      rw [show (![![0, 2, 18, 0, 0], ![1, 1, 9, 9, 0], ![1, 1, 9, 1, 8], ![0, 2, 2, 8, 8],
          ![0, 0, 4, 2, 14]] : Matrix (Fin 5) (Fin 5) ℝ) 3 s =
        (![0, 2, 2, 8, 8] : Fin 5 → ℝ) s by simp]
      induction s using fin5_cases <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, vecHead_cons_val,
        vecTail_cons_val]
      · rw [pair_nbhd_card_congr (p := fun w => ∃ hw : a ≠ w, w ≠ b ∧ pairOf hw ∈ refinedCells5 S₀ b 0) (fun _ => Iff.rfl),
          pair_nbhd_card_congr (p := fun w => ∃ hw : b ≠ w, w ≠ a ∧ pairOf hw ∈ refinedCells5 S₀ b 0) (fun _ => Iff.rfl),
          add_comm]
        exact_mod_cast c0
      · rw [pair_nbhd_card_congr (p := fun w => ∃ hw : a ≠ w, w ≠ b ∧ pairOf hw ∈ refinedCells5 S₀ b 1) (fun _ => Iff.rfl),
          pair_nbhd_card_congr (p := fun w => ∃ hw : b ≠ w, w ≠ a ∧ pairOf hw ∈ refinedCells5 S₀ b 1) (fun _ => Iff.rfl),
          add_comm]
        exact_mod_cast c1
      · rw [pair_nbhd_card_congr (p := fun w => ∃ hw : a ≠ w, w ≠ b ∧ pairOf hw ∈ refinedCells5 S₀ b 2) (fun _ => Iff.rfl),
          pair_nbhd_card_congr (p := fun w => ∃ hw : b ≠ w, w ≠ a ∧ pairOf hw ∈ refinedCells5 S₀ b 2) (fun _ => Iff.rfl),
          add_comm]
        exact_mod_cast c2
      · rw [pair_nbhd_card_congr (p := fun w => ∃ hw : a ≠ w, w ≠ b ∧ pairOf hw ∈ refinedCells5 S₀ b 3) (fun _ => Iff.rfl),
          pair_nbhd_card_congr (p := fun w => ∃ hw : b ≠ w, w ≠ a ∧ pairOf hw ∈ refinedCells5 S₀ b 3) (fun _ => Iff.rfl),
          add_comm]
        exact_mod_cast c3
      · rw [pair_nbhd_card_congr (p := fun w => ∃ hw : a ≠ w, w ≠ b ∧ pairOf hw ∈ refinedCells5 S₀ b 4) (fun _ => Iff.rfl),
          pair_nbhd_card_congr (p := fun w => ∃ hw : b ≠ w, w ≠ a ∧ pairOf hw ∈ refinedCells5 S₀ b 4) (fun _ => Iff.rfl),
          add_comm]
        exact_mod_cast c4
  · -- r = 4: |S ∩ S₀| = 0 and k ∉ S
    rcases (Finset.mem_filter.mp hS).2 with ⟨h0', hknS⟩
    have ha : a ∉ S₀.1 := by
      have := card_pairOf_inter_S0 hab S₀.1; rw [h0'] at this
      by_contra ha'; simp [ha'] at this; omega
    have hb : b ∉ S₀.1 := by
      have := card_pairOf_inter_S0 hab S₀.1; rw [h0'] at this
      by_contra hb'; simp [ha, hb'] at this
    have hak : a ≠ k := fun h => hknS (by simp [pairOf, h])
    have hbk : b ≠ k := fun h => hknS (by simp [pairOf, h])
    have ha_in : a ∈ (Finset.univ \ S₀.1).erase k :=
      Finset.mem_erase.mpr ⟨hak, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ha⟩⟩
    have hb_in : b ∈ ((Finset.univ \ S₀.1).erase k).erase a :=
      Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_erase.mpr
        ⟨hbk, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hb⟩⟩⟩
    have herase_kxy : ((((Finset.univ \ S₀.1).erase k).erase a).erase b).card = 7 := by
      rw [Finset.card_erase_of_mem hb_in, Finset.card_erase_of_mem ha_in, hcomp_nk_card]
    have hcount1 : ∀ (u v : Fin 12) (huv : u ≠ v) (hu : u ∉ S₀.1) (hv : v ∉ S₀.1)
        (huk : u ≠ k) (hvk : v ≠ k),
        (Finset.univ.filter fun w : Fin 12 =>
            ∃ hw : u ≠ w, w ≠ v ∧ pairOf hw ∈ refinedCells5 S₀ k 1) = ∅ ∧
        (Finset.univ.filter fun w : Fin 12 =>
            ∃ hw : u ≠ w, w ≠ v ∧ pairOf hw ∈ refinedCells5 S₀ k 2) = S₀.1 ∧
        (Finset.univ.filter fun w : Fin 12 =>
            ∃ hw : u ≠ w, w ≠ v ∧ pairOf hw ∈ refinedCells5 S₀ k 3) = {k} ∧
        (Finset.univ.filter fun w : Fin 12 =>
            ∃ hw : u ≠ w, w ≠ v ∧ pairOf hw ∈ refinedCells5 S₀ k 4) =
          (((Finset.univ \ S₀.1).erase k).erase u).erase v := by
      intro u v huv hu hv huk hvk
      refine ⟨?_, ?_, ?_, ?_⟩
      · ext w; simp only [refinedCells5, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨huw, _, hw1, hkw⟩
        rw [mem_pairOf_slot_iff huw] at hkw
        rcases hkw with rfl | rfl
        · exact huk rfl
        · rw [card_pairOf_inter_S0 huw S₀.1] at hw1
          simp [hu, hk] at hw1
      · ext w; simp only [refinedCells5, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨huw, _, hw1, _⟩
          rw [card_pairOf_inter_S0 huw S₀.1] at hw1
          by_contra h; simp [hu, h] at hw1
        · intro hwS₀
          have huw : u ≠ w := fun h => hu (h ▸ hwS₀)
          have hwv : w ≠ v := fun h => hv (h ▸ hwS₀)
          refine ⟨huw, hwv, by rw [card_pairOf_inter_S0 huw S₀.1]; simp [hu, hwS₀], ?_⟩
          rw [mem_pairOf_slot_iff huw]; rintro (rfl | rfl); exact huk rfl; exact hk hwS₀
      · ext w; simp only [refinedCells5, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨huw, _, _, hkw⟩
          rw [mem_pairOf_slot_iff huw] at hkw
          rcases hkw with rfl | rfl; exact False.elim (huk rfl); rfl
        · intro hw; rw [hw]
          exact ⟨huk, hvk.symm, by rw [card_pairOf_inter_S0 huk S₀.1]; simp [hu, hk], by simp [pairOf]⟩
      · ext w; simp only [refinedCells5, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, Finset.mem_sdiff]
        constructor
        · rintro ⟨huw, hwv, hw0, hkn⟩
          rw [card_pairOf_inter_S0 huw S₀.1] at hw0
          have hwS₀ : w ∉ S₀.1 := by by_contra h; simp [hu, h] at hw0
          have hwk : w ≠ k := fun h => hkn (h ▸ by simp [pairOf])
          exact ⟨hwv, huw.symm, hwk, hwS₀⟩
        · rintro ⟨hwv, hwu, hwk, hwS₀⟩
          refine ⟨hwu.symm, hwv, by rw [card_pairOf_inter_S0 hwu.symm S₀.1]; simp [hu, hwS₀], ?_⟩
          rw [mem_pairOf_slot_iff hwu.symm]; rintro (rfl | rfl); exact huk rfl; exact hwk rfl
    obtain ⟨ha1, ha2, ha3, ha4⟩ := hcount1 a b hab ha hb hak hbk
    obtain ⟨hb1, hb2, hb3, hb4⟩ := hcount1 b a hab.symm hb ha hbk hak
    have hb4' : (((Finset.univ \ S₀.1).erase k).erase b).erase a =
        (((Finset.univ \ S₀.1).erase k).erase a).erase b := by
      ext x
      simp only [Finset.mem_erase]
      tauto
    rw [show (![![0, 2, 18, 0, 0], ![1, 1, 9, 9, 0], ![1, 1, 9, 1, 8], ![0, 2, 2, 8, 8],
        ![0, 0, 4, 2, 14]] : Matrix (Fin 5) (Fin 5) ℝ) 4 s =
      (![0, 0, 4, 2, 14] : Fin 5 → ℝ) s by simp]
    induction s using fin5_cases <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, vecHead_cons_val,
      vecTail_cons_val]
    · rw [pair_nbhd_card_congr (p := fun w => ∃ hw : a ≠ w, w ≠ b ∧ pairOf hw ∈ refinedCells5 S₀ k 0) (fun _ => Iff.rfl),
        pair_nbhd_card_congr (p := fun w => ∃ hw : b ≠ w, w ≠ a ∧ pairOf hw ∈ refinedCells5 S₀ k 0) (fun _ => Iff.rfl)]
      have ha0 : (Finset.univ.filter fun w : Fin 12 =>
          ∃ hw : a ≠ w, w ≠ b ∧ pairOf hw ∈ refinedCells5 S₀ k 0) = ∅ := by
        ext w; simp only [refinedCells5, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨haw, _, hw2⟩; rw [card_pairOf_inter_S0 haw S₀.1] at hw2
        by_cases hw0 : w ∈ S₀.1 <;> simp [ha, hw0] at hw2
      have hb0 : (Finset.univ.filter fun w : Fin 12 =>
          ∃ hw : b ≠ w, w ≠ a ∧ pairOf hw ∈ refinedCells5 S₀ k 0) = ∅ := by
        ext w; simp only [refinedCells5, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨hbw, _, hw2⟩; rw [card_pairOf_inter_S0 hbw S₀.1] at hw2
        by_cases hw0 : w ∈ S₀.1 <;> simp [hb, hw0] at hw2
      rw [ha0, hb0, Finset.card_empty]
      norm_num
    · rw [pair_nbhd_card_congr (p := fun w => ∃ hw : a ≠ w, w ≠ b ∧ pairOf hw ∈ refinedCells5 S₀ k 1) (fun _ => Iff.rfl),
        pair_nbhd_card_congr (p := fun w => ∃ hw : b ≠ w, w ≠ a ∧ pairOf hw ∈ refinedCells5 S₀ k 1) (fun _ => Iff.rfl),
        ha1, hb1, Finset.card_empty]
      norm_num
    · rw [pair_nbhd_card_congr (p := fun w => ∃ hw : a ≠ w, w ≠ b ∧ pairOf hw ∈ refinedCells5 S₀ k 2) (fun _ => Iff.rfl),
        pair_nbhd_card_congr (p := fun w => ∃ hw : b ≠ w, w ≠ a ∧ pairOf hw ∈ refinedCells5 S₀ k 2) (fun _ => Iff.rfl),
        ha2, hb2, hS0card]
      norm_num
    · rw [pair_nbhd_card_congr (p := fun w => ∃ hw : a ≠ w, w ≠ b ∧ pairOf hw ∈ refinedCells5 S₀ k 3) (fun _ => Iff.rfl),
        pair_nbhd_card_congr (p := fun w => ∃ hw : b ≠ w, w ≠ a ∧ pairOf hw ∈ refinedCells5 S₀ k 3) (fun _ => Iff.rfl),
        ha3, hb3, Finset.card_singleton]
      norm_num
    · rw [pair_nbhd_card_congr (p := fun w => ∃ hw : a ≠ w, w ≠ b ∧ pairOf hw ∈ refinedCells5 S₀ k 4) (fun _ => Iff.rfl),
        pair_nbhd_card_congr (p := fun w => ∃ hw : b ≠ w, w ≠ a ∧ pairOf hw ∈ refinedCells5 S₀ k 4) (fun _ => Iff.rfl),
        ha4, hb4, hb4', herase_kxy]
      norm_num

/-- For ALL `S₀ : PairConfig 12 2` and ALL occupied slots `k ∈ S₀.1` (`132` cases),
`refinedProj4 S₀ k` is a rank-4 orthogonal projector commuting with `perturbedPairHam G δ k`
(hence zero compression defect). -/
theorem refinedProj4_comm_perturbed_occupied (S₀ : PairConfig 12 2) {k : Fin 12}
    (hk : k ∈ S₀.1) (G δ : ℝ) :
    let P4 := refinedProj4 S₀ k
    let H' := perturbedPairHam G δ k
    P4 * P4 = P4 ∧
      P4ᵀ = P4 ∧
      Matrix.trace P4 = 4 ∧
      P4 * H' = H' * P4 ∧
      compressionDefect P4 H' = 0 := by
  intro P4 H'
  have hP4 : P4 * P4 = P4 :=
    projOfPartition_idem (refinedCells4 S₀ k) (refinedCells4_disj S₀ k) (refinedCells4_nonempty S₀ hk)
  have hP4s : P4ᵀ = P4 := projOfPartition_symm (refinedCells4 S₀ k)
  have htr : Matrix.trace P4 = 4 := by
    dsimp only [P4]
    exact projOfPartition_trace (refinedCells4 S₀ k) (refinedCells4_nonempty S₀ hk)
  have hA : P4 * pairAdjacency 12 2 = pairAdjacency 12 2 * P4 :=
    projOfPartition_comm_of_equitable (refinedCells4 S₀ k) (refinedCells4_cover S₀ k)
      (refinedCells4_disj S₀ k) (refinedCells4_nonempty S₀ hk) (pairAdjacency 12 2)
      (pairAdjacency_symm 12 2)
      ![![0, 10, 10, 0], ![1, 9, 1, 9], ![1, 1, 9, 9], ![0, 2, 2, 16]]
      (refinedCells4_equitable S₀ hk)
  have hH : P4 * pairingHamiltonian 12 2 G = pairingHamiltonian 12 2 G * P4 := by
    unfold pairingHamiltonian
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, hA]
  have hN : P4 * slotNumberOp k = slotNumberOp k * P4 := by
    refine projOfPartition_comm_diag_of_const (refinedCells4 S₀ k)
      (fun S => if k ∈ S.1 then (1 : ℝ) else 0) ![1, 1, 0, 0] ?_
    intro r
    induction r using fin4_cases <;> intro S hS
    · have hS₀ : S = S₀ := (pairConfig_inter_eq_two_iff S S₀).mp (Finset.mem_filter.mp hS).2
      simp [hS₀, hk]
    · have hkS : k ∈ S.1 := (Finset.mem_filter.mp hS).2.2
      simp [hkS]
    · have hkS : k ∉ S.1 := (Finset.mem_filter.mp hS).2.2
      simp [hkS]
    · have h0' : (S.1 ∩ S₀.1).card = 0 := (Finset.mem_filter.mp hS).2
      have hkS : k ∉ S.1 := fun hkS => by
        have hpos : 0 < (S.1 ∩ S₀.1).card := Finset.card_pos.mpr ⟨k, Finset.mem_inter.mpr ⟨hkS, hk⟩⟩
        omega
      simp [hkS]
  have hcomm : P4 * H' = H' * P4 := by
    dsimp [H', perturbedPairHam]
    rw [Matrix.mul_add, Matrix.add_mul, hH, Matrix.mul_smul, Matrix.smul_mul, hN]
  have hdef : compressionDefect P4 H' = 0 :=
    (compressionDefect_eq_zero_iff_commute P4 H' hP4 hP4s (perturbedPairHam_symm G δ k)).mpr hcomm
  exact ⟨hP4, hP4s, htr, hcomm, hdef⟩

/-- For ALL `S₀ : PairConfig 12 2` and ALL empty slots `k ∉ S₀.1` (`660` cases),
`refinedProj5 S₀ k` is a rank-5 orthogonal projector commuting with `perturbedPairHam G δ k`
(hence zero compression defect). -/
theorem refinedProj5_comm_perturbed_empty (S₀ : PairConfig 12 2) {k : Fin 12}
    (hk : k ∉ S₀.1) (G δ : ℝ) :
    let P5 := refinedProj5 S₀ k
    let H' := perturbedPairHam G δ k
    P5 * P5 = P5 ∧
      P5ᵀ = P5 ∧
      Matrix.trace P5 = 5 ∧
      P5 * H' = H' * P5 ∧
      compressionDefect P5 H' = 0 := by
  intro P5 H'
  have hP5 : P5 * P5 = P5 :=
    projOfPartition_idem (refinedCells5 S₀ k) (refinedCells5_disj S₀ k) (refinedCells5_nonempty S₀ hk)
  have hP5s : P5ᵀ = P5 := projOfPartition_symm (refinedCells5 S₀ k)
  have htr : Matrix.trace P5 = 5 := by
    dsimp only [P5]
    exact projOfPartition_trace (refinedCells5 S₀ k) (refinedCells5_nonempty S₀ hk)
  have hA : P5 * pairAdjacency 12 2 = pairAdjacency 12 2 * P5 :=
    projOfPartition_comm_of_equitable (refinedCells5 S₀ k) (refinedCells5_cover S₀ k)
      (refinedCells5_disj S₀ k) (refinedCells5_nonempty S₀ hk) (pairAdjacency 12 2)
      (pairAdjacency_symm 12 2)
      ![![0, 2, 18, 0, 0], ![1, 1, 9, 9, 0], ![1, 1, 9, 1, 8], ![0, 2, 2, 8, 8], ![0, 0, 4, 2, 14]]
      (refinedCells5_equitable S₀ hk)
  have hH : P5 * pairingHamiltonian 12 2 G = pairingHamiltonian 12 2 G * P5 := by
    unfold pairingHamiltonian
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, hA]
  have hN : P5 * slotNumberOp k = slotNumberOp k * P5 := by
    refine projOfPartition_comm_diag_of_const (refinedCells5 S₀ k)
      (fun S => if k ∈ S.1 then (1 : ℝ) else 0) ![0, 1, 0, 1, 0] ?_
    intro r
    induction r using fin5_cases <;> intro S hS
    · have hS₀ : S = S₀ := (pairConfig_inter_eq_two_iff S S₀).mp (Finset.mem_filter.mp hS).2
      simp [hS₀, hk]
    · have hkS : k ∈ S.1 := (Finset.mem_filter.mp hS).2.2
      simp [hkS]
    · have hkS : k ∉ S.1 := (Finset.mem_filter.mp hS).2.2
      simp [hkS]
    · have hkS : k ∈ S.1 := (Finset.mem_filter.mp hS).2.2
      simp [hkS]
    · have hkS : k ∉ S.1 := (Finset.mem_filter.mp hS).2.2
      simp [hkS]
  have hcomm : P5 * H' = H' * P5 := by
    dsimp [H', perturbedPairHam]
    rw [Matrix.mul_add, Matrix.add_mul, hH, Matrix.mul_smul, Matrix.smul_mul, hN]
  have hdef : compressionDefect P5 H' = 0 :=
    (compressionDefect_eq_zero_iff_commute P5 H' hP5 hP5s (perturbedPairHam_symm G δ k)).mpr hcomm
  exact ⟨hP5, hP5s, htr, hcomm, hdef⟩

/-- Explicit non-commutativity witness: site occupation `N_0` does not commute with `H`. -/
theorem slotNumberOp_noncomm_pairingHamiltonian_zero_one :
    slotNumberOp 0 * pairingHamiltonian 12 2 1 ≠
      pairingHamiltonian 12 2 1 * slotNumberOp 0 := by
  intro h
  let S : PairConfig 12 2 := pairOf (by decide : (0 : Fin 12) ≠ 1)
  let T : PairConfig 12 2 := pairOf (by decide : (1 : Fin 12) ≠ 2)
  have hST := congrArg (fun M : Matrix (PairConfig 12 2) (PairConfig 12 2) ℝ => M S T) h
  have h0S : (0 : Fin 12) ∈ S.1 := by simp [S, pairOf]
  have h0T : (0 : Fin 12) ∉ T.1 := by simp [T, pairOf]
  have hne : S ≠ T := by
    intro heq
    exact h0T (heq ▸ h0S)
  have hadj : pairAdjacency 12 2 S T = 1 := by
    have hsdiff1 : S.1 \ T.1 = {0} := by
      ext x
      simp only [S, T, pairOf, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hnot⟩
        · rfl
        · exact False.elim (hnot (Or.inl rfl))
      · rintro rfl
        refine ⟨Or.inl rfl, ?_⟩
        intro h0
        rcases h0 with h0 | h0 <;> exact absurd h0 (by decide)
    have hsdiff2 : T.1 \ S.1 = {2} := by
      ext x
      simp only [S, T, pairOf, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hnot⟩
        · exact False.elim (hnot (Or.inr rfl))
        · rfl
      · rintro rfl
        refine ⟨Or.inr rfl, ?_⟩
        intro h2
        rcases h2 with h2 | h2 <;> exact absurd h2 (by decide)
    simp [pairAdjacency, hsdiff1, hsdiff2]
  have hLHS : (slotNumberOp 0 * pairingHamiltonian 12 2 1) S T = -1 := by
    simp [slotNumberOp, Matrix.diagonal_mul, pairingHamiltonian, h0S, hne, hadj]
  have hRHS : (pairingHamiltonian 12 2 1 * slotNumberOp 0) S T = 0 := by
    simp [slotNumberOp, Matrix.mul_diagonal, pairingHamiltonian, h0T]
  rw [hLHS, hRHS] at hST
  norm_num at hST

/-- Explicit `¬ Commute` non-commutativity witness for `slotNumberOp 0` and `pairingHamiltonian 12 2 1`. -/
theorem slotNumberOp_not_commute_pairingHamiltonian :
    ¬ Commute (slotNumberOp 0) (pairingHamiltonian 12 2 1) :=
  slotNumberOp_noncomm_pairingHamiltonian_zero_one

end SymmetryBreaking792

/-! ## 3. Bény–Kempf–Kribs / Knill–Laflamme Operator-Algebra QEC Bridge -/

section BKKAndKnillLaflamme

/-- Bény–Kempf–Kribs (BKK) protected-observable commutation condition:
`A` commutes with every compressed error product `P_C E_a† E_b P_C`. -/
def bkkAlgebraCondition {n : Type*} [Fintype n] [DecidableEq n]
    {R : Type*} [Ring R] [StarRing R]
    (code : QuantumCode n R) (errors : ErrorOperators n R) (A : Matrix n n R) : Prop :=
  ∀ a b : errors.carrier,
    A * (code.P_C * (errors.E a)ᴴ * errors.E b * code.P_C) =
      (code.P_C * (errors.E a)ᴴ * errors.E b * code.P_C) * A

/-- Over a commutative star ring, the Knill–Laflamme condition implies the BKK algebra
condition for every code-space operator `A` (`P_C A P_C = A`). -/
theorem knillLaflamme_implies_bkk_on_code {n : Type*} [Fintype n] [DecidableEq n]
    {R : Type*} [CommRing R] [StarRing R]
    (code : QuantumCode n R) (errors : ErrorOperators n R)
    (hkl : knillLaflammeCondition code errors)
    (A : Matrix n n R) (hA : IsCodeState code A) :
    bkkAlgebraCondition code errors A := by
  rcases hkl with ⟨α, hα⟩
  intro a b
  rw [hα a b]
  have hAP : A * code.P_C = A := by
    calc
      A * code.P_C = (code.P_C * A * code.P_C) * code.P_C := by rw [hA]
      _ = code.P_C * A * (code.P_C * code.P_C) := by simp only [Matrix.mul_assoc]
      _ = code.P_C * A * code.P_C := by rw [code.h_proj]
      _ = A := hA
  have hPA : code.P_C * A = A := by
    calc
      code.P_C * A = code.P_C * (code.P_C * A * code.P_C) := by rw [hA]
      _ = (code.P_C * code.P_C) * A * code.P_C := by simp only [Matrix.mul_assoc]
      _ = code.P_C * A * code.P_C := by rw [code.h_proj]
      _ = A := hA
  rw [Matrix.mul_smul, Matrix.smul_mul, hAP, hPA]

private lemma complex_matrix_proper {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (h : Mᴴ * M = 0) : M = 0 := by
  ext i j
  have hdiag : (Mᴴ * M) j j = 0 := by rw [h]; simp
  rw [Matrix.mul_apply] at hdiag
  have hre : ∑ k : n, Complex.normSq (M k j) = 0 := by
    have hpt : ∀ k : n, (Mᴴ j k * M k j).re = Complex.normSq (M k j) := by
      intro k
      simp only [Matrix.conjTranspose_apply]
      rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
      ring
    have hdiag_re := congrArg Complex.re hdiag
    simp only [Complex.re_sum, Complex.zero_re] at hdiag_re
    rw [← hdiag_re]
    exact Finset.sum_congr rfl fun k _ => (hpt k).symm
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => Complex.normSq_nonneg _)).mp
    hre i (Finset.mem_univ i)
  exact Complex.normSq_eq_zero.mp hterm

/-- BKK / Peirce defect cancellation bridge over `ℂ`:
for any orthogonal projector `Q` (`Q² = Q`, `Qᴴ = Q`), commutation with `X_a = P_C E_a† E_a P_C`
is equivalent to vanishing compression defect `Q X_a² Q - (Q X_a Q)² = 0`, and full BKK
commutation forces all off-diagonal Peirce leakage corners `(1 - Q) (P_C E_a† E_b P_C) Q`
and `Q (P_C E_a† E_b P_C) (1 - Q)` to vanish. -/
theorem bkk_comm_iff_defect_cancel {n : Type*} [Fintype n] [DecidableEq n]
    (code : QuantumCode n ℂ) (errors : ErrorOperators n ℂ)
    (Q : Matrix n n ℂ) (hQ : Q * Q = Q) (hQs : Qᴴ = Q) :
    (∀ a : errors.carrier,
      let Xa := code.P_C * (errors.E a)ᴴ * errors.E a * code.P_C
      Xaᴴ = Xa ∧
        (Q * Xa = Xa * Q ↔ Q * (Xa * Xa) * Q - (Q * Xa * Q) * (Q * Xa * Q) = 0)) ∧
    (bkkAlgebraCondition code errors Q →
      ∀ a b : errors.carrier,
        (1 - Q) * (code.P_C * (errors.E a)ᴴ * errors.E b * code.P_C) * Q = 0 ∧
          Q * (code.P_C * (errors.E a)ᴴ * errors.E b * code.P_C) * (1 - Q) = 0) := by
  refine ⟨?_, ?_⟩
  · intro a
    dsimp only
    let Xa := code.P_C * (errors.E a)ᴴ * errors.E a * code.P_C
    have hXas : Xaᴴ = Xa := by
      dsimp [Xa]
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        code.h_selfAdjoint, Matrix.mul_assoc]
    have hiff := compression_square_eq_iff_commute complex_matrix_proper Q Xa hQ hQs hXas
    refine ⟨hXas, ?_⟩
    rw [sub_eq_zero]
    exact hiff.symm
  · intro hbkk a b
    have hcomm := hbkk a b
    let Y := code.P_C * (errors.E a)ᴴ * errors.E b * code.P_C
    have h1 : (1 - Q) * Y * Q = 0 := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul, Matrix.mul_assoc Q Y Q, ← hcomm,
        ← Matrix.mul_assoc Q Q Y, hQ, hcomm, sub_self]
    have h2 : Q * Y * (1 - Q) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc Q Y Q, ← hcomm,
        ← Matrix.mul_assoc Q Q Y, hQ, sub_self]
    exact ⟨h1, h2⟩

end BKKAndKnillLaflamme

end InfoGeometry.Nuclear.PairContactFeshbachBridge

