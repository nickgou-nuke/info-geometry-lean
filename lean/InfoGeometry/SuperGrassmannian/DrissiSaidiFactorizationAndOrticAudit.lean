/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.SuperGrassmannian.DrissiSaidiOSpTripletAndOrticBridge
import InfoGeometry.SuperGrassmannian.DrissiSaidiSuperTBMFeshbachTopology
import InfoGeometry.Algebraic.OrthosymplecticSuperFactorizationBridge
import InfoGeometry.CondensedMatter.SuperTightBindingOSpBridge
import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Drissi–Saidi (2023) Rectangular Factorization, Partition Counting, & ORTIC Audit

Audits and corrects overstated prose claims in Area 3 (Drissi & Saidi, Nucl. Phys. B 989,
2023, 116128) against the existing Lean owners `DrissiSaidiOSpTripletAndOrticBridge`,
`DrissiSaidiSuperTBMFeshbachTopology`, `OrthosymplecticSuperFactorizationBridge`, and
`SuperTightBindingOSpBridge`:

1. **A3.1 — Rectangular Polar Factorization, Positivity vs. Indefiniteness, & Sylvester Shift**:
   - Counterexamples showing `hb (V * R) = D` fails if `R` is non-Hermitian
     (`nonHermitian_sqrt_hb_counterexample`) or if `V` is merely a partial isometry
     (`partial_isometry_hb_counterexample`).
   - Rectangular isometry `V : Matrix (Fin 3) (Fin 2) ℂ` (`Vᴴ * V = 1`, `V * Vᴴ ≠ 1`) showing
     `hbRect (V * R) = D` while `hfRect (V * R) Z₂` acquires a forced 3rd-band zero mode
     (`det = 0`, `rectangular_isometry_hb_vs_hf_asymmetry`).
   - Non-isospectrality `hf_not_isospectral_to_hb_counterexample` (`(h_f 1).det = -1 ≠ 1 = (h_b 1).det`)
     and exact rectangular Sylvester shift `rectangular_sylvester_charpoly_shift`
     `(hfRect q Z).charpoly = X ^ (K - M) * (Z * hbRect q).charpoly` for `M ≤ K` via
     `Matrix.charpoly_mul_comm_of_le`.
2. **A3.2 — `OSp(2M|2N)` Partition Counting `P(M) * P(N)` vs. `2 P(N)` & Stabilizer Enhancement**:
   - Explicit `Nat.Partition 1` (`card = 1`) and `Nat.Partition 3` (`card = 3`) computations
     showing `2 * P(N)` fails whenever `M ≠ 2` (`two_P_N_fails_for_M_ne_2`), alongside the
     general `card_osp_mn_partition_class` (`P(M) * P(N)`) and degenerate-eigenvalue stabilizer
     enhancement `degenerate_eigenvalue_stabilizer_enhancement` (`U(1) × U(1) ⊊ U(2)`).
3. **A3.3 — Central vs. Non-Central ORTIC & Majorana Degeneracy**:
   - Counterexample `clifford_central_ortic_commutes_with_H_counterexample` (`Qp = σ_x` has
     `Qp * Qp = 1 ≠ 0` yet `[H_ortic, Qp] = 0`), disproving `Q² ≠ 0 → [H_ortic, Q] ≠ 0`.
   - Exact characterization `orticHam_comm_charge_iff_comm_Z` (`[H_ortic, Qp] = 0 ↔ [Qm, Qp²] = 0`).
   - Exact Majorana degeneracy equivalence `majorana_susy_vs_ortic_degeneracy` over
     `[StarModule ℂ A]` (`Q² = 0 ↔ η₁² = η₂² ∧ {η₁, η₂} = 0`, giving `H = 4 • η₁²`, whereas
     `Q² = Z ≠ 0` breaks the degeneracy).
-/

namespace InfoGeometry.SuperGrassmannian.DrissiSaidiFactorizationAndOrticAudit

open Matrix Polynomial
open InfoGeometry.SuperGrassmannian.DrissiSaidiOSpTripletAndOrticBridge
open InfoGeometry.SuperGrassmannian.DrissiSaidiSuperTBMFeshbachTopology
open InfoGeometry.Algebraic.OrthosymplecticSuperFactorizationBridge
open InfoGeometry.CondensedMatter.SuperTightBindingOSpBridge

/-! ## Section 0: Non-Commutativity Witnesses for All Square Matrix Carriers (OpenGauss T16) -/

section NoncommWitnesses

theorem audit_mat2_complex_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A := by
  refine ⟨!![0, 1; 0, 0], !![1, 0; 0, 0], ?_⟩
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h01

theorem audit_mat3_complex_noncomm_witness :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℂ, A * B ≠ B * A := by
  refine ⟨!![0, 1, 0; 0, 0, 0; 0, 0, 0], !![1, 0, 0; 0, 0, 0; 0, 0, 0], ?_⟩
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_three] at h01

theorem audit_sum1_complex_noncomm_witness :
    ∃ A B : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ, A * B ≠ B * A := by
  refine ⟨Xmat 1, Zmat 1, ?_⟩
  intro h
  have h01 := congrFun (congrFun h (Sum.inl 0)) (Sum.inr 0)
  simp [Xmat, Zmat, Matrix.fromBlocks_multiply] at h01
  norm_num at h01

theorem audit_mat_add_two_complex_noncomm_witness (k : ℕ) :
    ∃ A B : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ, A * B ≠ B * A := by
  let A : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ :=
    Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0
  let B : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ :=
    Matrix.of fun i j => if i = 0 ∧ j = 0 then 1 else 0
  refine ⟨A, B, ?_⟩
  intro h
  have h01 := congrFun (congrFun h 0) 1
  have hAB : (A * B) 0 1 = 0 := by
    simp only [Matrix.mul_apply, A, B, Matrix.of_apply]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hx0 : x = 0 <;> simp [hx0]
  have hBA : (B * A) 0 1 = 1 := by
    simp only [Matrix.mul_apply, A, B, Matrix.of_apply]
    rw [Finset.sum_eq_single (0 : Fin (k + 2))]
    · simp
    · intro x _ hx0
      simp [hx0]
    · intro h0
      exact absurd (Finset.mem_univ (0 : Fin (k + 2))) h0
  rw [hAB, hBA] at h01
  norm_num at h01

theorem audit_mat_ge_two_complex_noncomm_witness (M : ℕ) (hM : 2 ≤ M) :
    ∃ A B : Matrix (Fin M) (Fin M) ℂ, A * B ≠ B * A := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hM
  exact audit_mat_add_two_complex_noncomm_witness k

end NoncommWitnesses

/-! ## Section 1 (A3.1): Rectangular Polar Factorization & Sylvester Charpoly Shift -/

section RectangularPolarAndSylvester

/-- Rectangular bosonic quadratic block `h_b^{rect}(q) = qᴴ * q` (`M × M`) for `q : K × M`. -/
def hbRect {K M : ℕ} (q : Matrix (Fin K) (Fin M) ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  qᴴ * q

/-- Rectangular fermionic quadratic block `h_f^{rect}(q, Z) = q * Z * qᴴ` (`K × K`). -/
def hfRect {K M : ℕ} (q : Matrix (Fin K) (Fin M) ℂ) (Z : Matrix (Fin M) (Fin M) ℂ) :
    Matrix (Fin K) (Fin K) ℂ :=
  q * Z * qᴴ

/-- **Counterexample A3.1a (Non-Hermitian square root)**:
If `R * R = D` fails Hermiticity (`Rᴴ ≠ R`), then `hb (1 * R) = Rᴴ * R` need not equal `D`. -/
theorem nonHermitian_sqrt_hb_counterexample :
    let R : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]
    Rᴴ ≠ R ∧ R * R = (-1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      hb (1 * R) = (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      hb (1 * R) ≠ R * R := by
  intro R
  have hR_not_herm : Rᴴ ≠ R := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [R] at h01
    norm_num at h01
  have hRR : R * R = (-1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [R, Matrix.mul_apply, Fin.sum_univ_two]
  have hhb : hb (1 * R) = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    unfold hb
    rw [Matrix.one_mul, Matrix.star_eq_conjTranspose]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [R, Matrix.mul_apply, Fin.sum_univ_two]
  have hne : hb (1 * R) ≠ R * R := by
    rw [hhb, hRR]
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp at h00
    norm_num at h00
  exact ⟨hR_not_herm, hRR, hhb, hne⟩

/-- **Counterexample A3.1b (Partial isometry)**:
A partial isometry `V` (`V * Vᴴ * V = V`) with `Vᴴ * V ≠ 1` fails `hb (V * 1) = 1`. -/
theorem partial_isometry_hb_counterexample :
    let V : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
    V * Vᴴ * V = V ∧ Vᴴ * V ≠ 1 ∧ hb (V * 1) = V ∧ hb (V * 1) ≠ 1 := by
  intro V
  have hpi : V * Vᴴ * V = V := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [V, Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  have hnot_iso : Vᴴ * V ≠ 1 := by
    intro h
    have h11 := congrFun (congrFun h 1) 1
    simp [V, Matrix.mul_apply, Fin.sum_univ_two] at h11
  have hhb : hb (V * 1) = V := by
    unfold hb
    rw [Matrix.mul_one, Matrix.star_eq_conjTranspose]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [V, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  have hne : hb (V * 1) ≠ 1 := by
    rw [hhb]
    intro h
    have h11 := congrFun (congrFun h 1) 1
    simp [V] at h11
  exact ⟨hpi, hnot_iso, hhb, hne⟩

/-- **Corrected Positive Theorem A3.1 (Rectangular Polar Factorization)**:
For rectangular `V : K × M` with `Vᴴ * V = 1` and Hermitian `R : M × M` (`Rᴴ = R`, `R * R = D`),
`hbRect (V * R) = D` while `hfRect (V * R) Z = V * (R * Z * R) * Vᴴ`. -/
theorem rectangular_polar_hb_trivial {K M : ℕ}
    (V : Matrix (Fin K) (Fin M) ℂ) (R D Z : Matrix (Fin M) (Fin M) ℂ)
    (hV : Vᴴ * V = 1) (hR_herm : Rᴴ = R) (hR_sq : R * R = D) :
    hbRect (V * R) = D ∧ hfRect (V * R) Z = V * (R * Z * R) * Vᴴ := by
  refine ⟨?_, ?_⟩
  · unfold hbRect
    calc
      (V * R)ᴴ * (V * R) = (Rᴴ * Vᴴ) * (V * R) := by rw [Matrix.conjTranspose_mul]
      _ = R * (Vᴴ * V) * R := by rw [hR_herm]; simp only [Matrix.mul_assoc]
      _ = R * 1 * R := by rw [hV]
      _ = D := by rw [Matrix.mul_one, hR_sq]
  · unfold hfRect
    rw [Matrix.conjTranspose_mul, hR_herm]
    simp only [Matrix.mul_assoc]

/-- **Counterexample A3.1c (Rectangular `3 × 2` Isometry Asymmetry)**:
For the isometric embedding `V : Matrix (Fin 3) (Fin 2) ℂ` (`Vᴴ * V = 1`), `hbRect (V * R) = D`,
yet `V * Vᴴ ≠ 1` (it is only a rank-2 projector) and `hfRect (V * R) Z₂` always has a forced
3rd-band zero mode (`det = 0`), even when `D` is invertible. -/
theorem rectangular_isometry_hb_vs_hf_asymmetry
    (R D : Matrix (Fin 2) (Fin 2) ℂ) (hR_herm : Rᴴ = R) (hR_sq : R * R = D) :
    let V : Matrix (Fin 3) (Fin 2) ℂ := !![1, 0; 0, 1; 0, 0]
    let Z₂ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
    Vᴴ * V = 1 ∧
      V * Vᴴ ≠ 1 ∧
      hbRect (V * R) = D ∧
      hfRect (V * R) Z₂ *ᵥ ![0, 0, 1] = 0 ∧
      (hfRect (V * R) Z₂).det = 0 := by
  intro V Z₂
  have hV_iso : Vᴴ * V = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [V, Matrix.mul_apply, Fin.sum_univ_three]
  have hV_not_coiso : V * Vᴴ ≠ 1 := by
    intro h
    have h22 := congrFun (congrFun h 2) 2
    simp [V, Matrix.mul_apply, Fin.sum_univ_two] at h22
  have hhb : hbRect (V * R) = D :=
    (rectangular_polar_hb_trivial V R D Z₂ hV_iso hR_herm hR_sq).1
  have hker : hfRect (V * R) Z₂ *ᵥ ![0, 0, 1] = 0 := by
    have hVHe2 : Vᴴ *ᵥ (![0, 0, 1] : Fin 3 → ℂ) = 0 := by
      ext i
      fin_cases i <;> simp [V, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    unfold hfRect
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, hVHe2, Matrix.mulVec_zero, Matrix.mulVec_zero,
      Matrix.mulVec_zero, Matrix.mulVec_zero]
  have hdet : (hfRect (V * R) Z₂).det = 0 := by
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨![0, 0, 1], ?_, hker⟩
    intro h0
    have h2 := congrFun h0 2
    simp at h2
  exact ⟨hV_iso, hV_not_coiso, hhb, hker, hdet⟩

/-- **Counterexample A3.1d (`h_f` is NOT isospectral to `h_b`)**:
For `q = 1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ`, `h_b 1 = 1` (`det = 1`) whereas
`h_f 1 = Zmat 1` (`det = -1`), so `(h_f 1).charpoly ≠ (h_b 1).charpoly`. -/
theorem hf_not_isospectral_to_hb_counterexample :
    let q : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ := 1
    (h_f q).det = -1 ∧ (h_b q).det = 1 ∧ (h_f q).det ≠ (h_b q).det ∧
      (h_f q).charpoly ≠ (h_b q).charpoly := by
  intro q
  have hf_eq : h_f q = Zmat 1 := by
    unfold h_f
    simp [q]
  have hb_eq : h_b q = 1 := by
    unfold h_b
    simp [q]
  have hfd : (h_f q).det = -1 := by
    rw [hf_eq, Zmat_det]
    norm_num
  have hbd : (h_b q).det = 1 := by
    rw [hb_eq, Matrix.det_one]
  have hdet_ne : (h_f q).det ≠ (h_b q).det := by
    rw [hfd, hbd]
    norm_num
  have hchar_ne : (h_f q).charpoly ≠ (h_b q).charpoly := by
    intro hcp
    have hev := congrArg (fun p : Polynomial ℂ => p.eval 0) hcp
    rw [Matrix.eval_charpoly, Matrix.eval_charpoly, hf_eq, hb_eq] at hev
    simp only [map_zero, zero_sub, Matrix.det_neg, Fintype.card_sum,
      Fintype.card_fin, Zmat_det, Matrix.det_one] at hev
    norm_num at hev
  exact ⟨hfd, hbd, hdet_ne, hchar_ne⟩

/-- **Positive Positivity Lemma**: `hbRect q = qᴴ * q` is positive semidefinite
(`star v ⬝ᵥ (hbRect q *ᵥ v) = ‖q *ᵥ v‖² ≥ 0`). -/
theorem hbRect_quadratic_nonneg {K M : ℕ} (q : Matrix (Fin K) (Fin M) ℂ) (v : Fin M → ℂ) :
    ∃ r : ℝ, 0 ≤ r ∧ star v ⬝ᵥ (hbRect q *ᵥ v) = (r : ℂ) := by
  have hgram : star v ⬝ᵥ (hbRect q *ᵥ v) = star (q *ᵥ v) ⬝ᵥ (q *ᵥ v) := by
    unfold hbRect
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
  have hsum : star (q *ᵥ v) ⬝ᵥ (q *ᵥ v) =
      ((∑ i : Fin K, Complex.normSq ((q *ᵥ v) i) : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
      Complex.normSq_eq_norm_sq, Complex.ofReal_sum, Complex.ofReal_pow]
  refine ⟨∑ i : Fin K, Complex.normSq ((q *ᵥ v) i), ?_, hgram.trans hsum⟩
  exact Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _

/-- **Corrected Positive Theorem A3.1 (Rectangular Sylvester Charpoly Shift)**:
For `q : Matrix (Fin K) (Fin M) ℂ`, `Z : Matrix (Fin M) (Fin M) ℂ`, and `M ≤ K`,
`charpoly (hfRect q Z) = X ^ (K - M) * charpoly (Z * hbRect q)`. -/
theorem rectangular_sylvester_charpoly_shift {K M : ℕ} (hle : M ≤ K)
    (q : Matrix (Fin K) (Fin M) ℂ) (Z : Matrix (Fin M) (Fin M) ℂ) :
    (hfRect q Z).charpoly = Polynomial.X ^ (K - M) * (Z * hbRect q).charpoly := by
  unfold hfRect hbRect
  have hcard : Fintype.card (Fin M) ≤ Fintype.card (Fin K) := by
    simpa only [Fintype.card_fin] using hle
  rw [Matrix.charpoly_mul_comm_of_le (q * Z) qᴴ hcard]
  simp only [Fintype.card_fin]
  have hassoc : qᴴ * (q * Z) = (qᴴ * q) * Z := (Matrix.mul_assoc qᴴ q Z).symm
  rw [hassoc, Matrix.charpoly_mul_comm (qᴴ * q) Z]

end RectangularPolarAndSylvester

/-! ## Section 2 (A3.2): `OSp(2M|2N)` Partition Count `P(M) * P(N)` vs. `2 P(N)` & Stabilizers -/

section PartitionCountAndStabilizer

private def partitionZeroUnique : Nat.Partition 0 where
  parts := 0
  parts_pos := by intro i hi; simp at hi
  parts_sum := by simp

private def partitionOneUnique : Nat.Partition 1 where
  parts := {1}
  parts_pos := by intro i hi; simp at hi; omega
  parts_sum := by simp

private theorem partitionZero_unique (p : Nat.Partition 0) : p = partitionZeroUnique := by
  ext1
  by_contra hne
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
  have ha_pos : 0 < a := p.parts_pos ha
  have ha_le : a ≤ 0 := Nat.Partition.le_of_mem_parts ha
  omega

private theorem partitionOne_unique (p : Nat.Partition 1) : p = partitionOneUnique := by
  have hne : p.parts ≠ 0 := by
    intro h0
    have hs := p.parts_sum
    rw [h0, Multiset.sum_zero] at hs
    omega
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
  have ha_pos : 0 < a := p.parts_pos ha
  have ha_le : a ≤ 1 := Nat.Partition.le_of_mem_parts ha
  have ha_eq : a = 1 := by omega
  subst ha_eq
  have hemp : p.parts.erase 1 = 0 := by
    by_contra hne1
    obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero hne1
    have hb_pos : 0 < b := p.parts_pos (Multiset.erase_subset 1 p.parts hb)
    have hsum : (p.parts.erase 1).sum = 0 := by
      have hs := congrArg Multiset.sum (Multiset.cons_erase ha)
      rw [Multiset.sum_cons, p.parts_sum] at hs
      omega
    have hb_le := Multiset.le_sum_of_mem hb
    omega
  ext1
  calc
    p.parts = 1 ::ₘ (p.parts.erase 1) := (Multiset.cons_erase ha).symm
    _ = 1 ::ₘ 0 := by rw [hemp]
    _ = partitionOneUnique.parts := rfl

theorem card_partition_zero : Fintype.card (Nat.Partition 0) = 1 := by
  have equiv0 : Nat.Partition 0 ≃ Fin 1 :=
    { toFun := fun _ => 0
      invFun := fun _ => partitionZeroUnique
      left_inv := fun p => (partitionZero_unique p).symm
      right_inv := fun i => Subsingleton.elim _ _ }
  rw [Fintype.card_congr equiv0, Fintype.card_fin]

theorem card_partition_one : Fintype.card (Nat.Partition 1) = 1 := by
  have equiv1 : Nat.Partition 1 ≃ Fin 1 :=
    { toFun := fun _ => 0
      invFun := fun _ => partitionOneUnique
      left_inv := fun p => (partitionOne_unique p).symm
      right_inv := fun i => Subsingleton.elim _ _ }
  rw [Fintype.card_congr equiv1, Fintype.card_fin]

private def partitionThree_3 : Nat.Partition 3 where
  parts := {3}
  parts_pos := by intro i hi; simp at hi; omega
  parts_sum := by simp

private def partitionThree_21 : Nat.Partition 3 where
  parts := {2, 1}
  parts_pos := by
    intro i hi
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> omega
  parts_sum := by simp

private def partitionThree_111 : Nat.Partition 3 where
  parts := {1, 1, 1}
  parts_pos := by
    intro i hi
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> omega
  parts_sum := by simp

private theorem partitionThree_distinct :
    partitionThree_3 ≠ partitionThree_21 ∧
    partitionThree_3 ≠ partitionThree_111 ∧
    partitionThree_21 ≠ partitionThree_111 := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h
  · have hc := congrArg (fun p : Nat.Partition 3 => p.parts.card) h
    simp [partitionThree_3, partitionThree_21] at hc
  · have hc := congrArg (fun p : Nat.Partition 3 => p.parts.card) h
    simp [partitionThree_3, partitionThree_111] at hc
  · have hc := congrArg (fun p : Nat.Partition 3 => p.parts.card) h
    simp [partitionThree_21, partitionThree_111] at hc

private theorem partitionThree_exhaustive (p : Nat.Partition 3) :
    p = partitionThree_3 ∨ p = partitionThree_21 ∨ p = partitionThree_111 := by
  have hne : p.parts ≠ 0 := by
    intro h0
    have hs := p.parts_sum
    rw [h0, Multiset.sum_zero] at hs
    omega
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
  have ha_pos : 0 < a := p.parts_pos ha
  have ha_le : a ≤ 3 := Nat.Partition.le_of_mem_parts ha
  have hsplit : a = 3 ∨ a = 2 ∨ a = 1 := by omega
  rcases hsplit with rfl | rfl | rfl
  · left
    have hsum : (p.parts.erase 3).sum = 0 := by
      have hs := congrArg Multiset.sum (Multiset.cons_erase ha)
      rw [Multiset.sum_cons, p.parts_sum] at hs
      omega
    have hemp : p.parts.erase 3 = 0 := by
      by_contra hne1
      obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero hne1
      have hb_pos : 0 < b := p.parts_pos (Multiset.erase_subset 3 p.parts hb)
      have hb_le := Multiset.le_sum_of_mem hb
      omega
    ext1
    calc
      p.parts = 3 ::ₘ (p.parts.erase 3) := (Multiset.cons_erase ha).symm
      _ = 3 ::ₘ 0 := by rw [hemp]
      _ = partitionThree_3.parts := rfl
  · right; left
    have hsum1 : (p.parts.erase 2).sum = 1 := by
      have hs := congrArg Multiset.sum (Multiset.cons_erase ha)
      rw [Multiset.sum_cons, p.parts_sum] at hs
      omega
    have hne1 : p.parts.erase 2 ≠ 0 := by
      intro h0
      rw [h0, Multiset.sum_zero] at hsum1
      omega
    obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero hne1
    have hb_pos : 0 < b := p.parts_pos (Multiset.erase_subset 2 p.parts hb)
    have hb_le : b ≤ 1 := by
      have hle := Multiset.le_sum_of_mem hb
      omega
    have hb_eq : b = 1 := by omega
    subst hb_eq
    have hsum2 : ((p.parts.erase 2).erase 1).sum = 0 := by
      have hs := congrArg Multiset.sum (Multiset.cons_erase hb)
      rw [Multiset.sum_cons, hsum1] at hs
      omega
    have hemp : (p.parts.erase 2).erase 1 = 0 := by
      by_contra hne2
      obtain ⟨c, hc⟩ := Multiset.exists_mem_of_ne_zero hne2
      have hc_pos : 0 < c :=
        p.parts_pos (Multiset.erase_subset 2 p.parts (Multiset.erase_subset 1 _ hc))
      have hc_le := Multiset.le_sum_of_mem hc
      omega
    ext1
    calc
      p.parts = 2 ::ₘ (p.parts.erase 2) := (Multiset.cons_erase ha).symm
      _ = 2 ::ₘ (1 ::ₘ ((p.parts.erase 2).erase 1)) := by rw [Multiset.cons_erase hb]
      _ = 2 ::ₘ (1 ::ₘ 0) := by rw [hemp]
      _ = partitionThree_21.parts := rfl
  · have hsum1 : (p.parts.erase 1).sum = 2 := by
      have hs := congrArg Multiset.sum (Multiset.cons_erase ha)
      rw [Multiset.sum_cons, p.parts_sum] at hs
      omega
    have hne1 : p.parts.erase 1 ≠ 0 := by
      intro h0
      rw [h0, Multiset.sum_zero] at hsum1
      omega
    obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero hne1
    have hb_pos : 0 < b := p.parts_pos (Multiset.erase_subset 1 p.parts hb)
    have hb_le : b ≤ 2 := by
      have hle := Multiset.le_sum_of_mem hb
      omega
    have hsplit2 : b = 2 ∨ b = 1 := by omega
    rcases hsplit2 with rfl | rfl
    · right; left
      have hsum2 : ((p.parts.erase 1).erase 2).sum = 0 := by
        have hs := congrArg Multiset.sum (Multiset.cons_erase hb)
        rw [Multiset.sum_cons, hsum1] at hs
        omega
      have hemp : (p.parts.erase 1).erase 2 = 0 := by
        by_contra hne2
        obtain ⟨c, hc⟩ := Multiset.exists_mem_of_ne_zero hne2
        have hc_pos : 0 < c :=
          p.parts_pos (Multiset.erase_subset 1 p.parts (Multiset.erase_subset 2 _ hc))
        have hc_le := Multiset.le_sum_of_mem hc
        omega
      ext1
      calc
        p.parts = 1 ::ₘ (p.parts.erase 1) := (Multiset.cons_erase ha).symm
        _ = 1 ::ₘ (2 ::ₘ ((p.parts.erase 1).erase 2)) := by rw [Multiset.cons_erase hb]
        _ = 1 ::ₘ (2 ::ₘ 0) := by rw [hemp]
        _ = {2, 1} := Multiset.insert_eq_cons 2 {1} ▸ Multiset.cons_swap 1 2 0
    · right; right
      have hsum2 : ((p.parts.erase 1).erase 1).sum = 1 := by
        have hs := congrArg Multiset.sum (Multiset.cons_erase hb)
        rw [Multiset.sum_cons, hsum1] at hs
        omega
      have hne2 : (p.parts.erase 1).erase 1 ≠ 0 := by
        intro h0
        rw [h0, Multiset.sum_zero] at hsum2
        omega
      obtain ⟨c, hc⟩ := Multiset.exists_mem_of_ne_zero hne2
      have hc_pos : 0 < c :=
        p.parts_pos (Multiset.erase_subset 1 p.parts (Multiset.erase_subset 1 _ hc))
      have hc_le : c ≤ 1 := by
        have hle := Multiset.le_sum_of_mem hc
        omega
      have hc_eq : c = 1 := by omega
      subst hc_eq
      have hsum3 : (((p.parts.erase 1).erase 1).erase 1).sum = 0 := by
        have hs := congrArg Multiset.sum (Multiset.cons_erase hc)
        rw [Multiset.sum_cons, hsum2] at hs
        omega
      have hemp : ((p.parts.erase 1).erase 1).erase 1 = 0 := by
        by_contra hne3
        obtain ⟨d, hd⟩ := Multiset.exists_mem_of_ne_zero hne3
        have hd_pos : 0 < d := p.parts_pos
          (Multiset.erase_subset 1 p.parts
            (Multiset.erase_subset 1 _ (Multiset.erase_subset 1 _ hd)))
        have hd_le := Multiset.le_sum_of_mem hd
        omega
      ext1
      calc
        p.parts = 1 ::ₘ (p.parts.erase 1) := (Multiset.cons_erase ha).symm
        _ = 1 ::ₘ (1 ::ₘ ((p.parts.erase 1).erase 1)) := by rw [Multiset.cons_erase hb]
        _ = 1 ::ₘ (1 ::ₘ (1 ::ₘ (((p.parts.erase 1).erase 1).erase 1))) := by
              rw [Multiset.cons_erase hc]
        _ = 1 ::ₘ (1 ::ₘ (1 ::ₘ 0)) := by rw [hemp]
        _ = partitionThree_111.parts := rfl

theorem card_partition_three : Fintype.card (Nat.Partition 3) = 3 := by
  classical
  have equiv3 : Nat.Partition 3 ≃ Fin 3 :=
    { toFun := fun p =>
        if p = partitionThree_3 then 0
        else if p = partitionThree_21 then 1
        else 2
      invFun := fun i => match i with
        | ⟨0, _⟩ => partitionThree_3
        | ⟨1, _⟩ => partitionThree_21
        | ⟨2, _⟩ => partitionThree_111
      left_inv := fun p => by
        rcases partitionThree_exhaustive p with rfl | rfl | rfl
        · simp
        · simp [partitionThree_distinct.1.symm]
        · simp [partitionThree_distinct.2.1.symm, partitionThree_distinct.2.2.symm]
      right_inv := fun i => by
        fin_cases i
        · simp
        · simp [partitionThree_distinct.1.symm]
        · simp [partitionThree_distinct.2.1.symm, partitionThree_distinct.2.2.symm] }
  rw [Fintype.card_congr equiv3, Fintype.card_fin]

/-- **Corrected Positive Theorem A3.2 (`OSp(2M|2N)` Partition Class Count)**:
The general `OSp(2M|2N)` partition-pair classification has cardinality `P(M) * P(N)`,
reducing to `2 * P(N)` only when `M = 2`. -/
theorem card_osp_mn_partition_class (M N : ℕ) :
    Fintype.card (Nat.Partition M × Nat.Partition N) =
      Fintype.card (Nat.Partition M) * Fintype.card (Nat.Partition N) :=
  Fintype.card_prod _ _

/-- **Counterexample A3.2 (`2 P(N)` fails for `M ≠ 2`)**:
For `M = 1`, `P(1) * P(1) = 1 ≠ 2 * P(1)`; for `M = 3`, `P(3) * P(1) = 3 ≠ 2 * P(1)`;
and for `M ≤ 3`, `P(M) * P(N) = 2 * P(N) ↔ M = 2`. -/
theorem two_P_N_fails_for_M_ne_2 :
    Fintype.card (Nat.Partition 1 × Nat.Partition 1) = 1 ∧
      Fintype.card (Nat.Partition 1 × Nat.Partition 1) ≠ 2 * Fintype.card (Nat.Partition 1) ∧
      Fintype.card (Nat.Partition 3 × Nat.Partition 1) = 3 ∧
      Fintype.card (Nat.Partition 3 × Nat.Partition 1) ≠ 2 * Fintype.card (Nat.Partition 1) := by
  rw [card_osp_mn_partition_class, card_osp_mn_partition_class,
    card_partition_one, card_partition_three]
  norm_num

private theorem three_le_card_partition_add_three (k : ℕ) :
    3 ≤ Fintype.card (Nat.Partition (k + 3)) := by
  let p1 : Nat.Partition (k + 3) :=
    { parts := {k + 3}
      parts_pos := by intro i hi; simp at hi; omega
      parts_sum := by simp }
  let p2 : Nat.Partition (k + 3) :=
    { parts := {k + 2, 1}
      parts_pos := by
        intro i hi
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hi
        rcases hi with rfl | rfl <;> omega
      parts_sum := by simp }
  let p3 : Nat.Partition (k + 3) :=
    { parts := Multiset.replicate (k + 3) 1
      parts_pos := by
        intro i hi
        rw [Multiset.mem_replicate] at hi
        omega
      parts_sum := by simp [Multiset.sum_replicate]; omega }
  have h12 : p1 ≠ p2 := by
    intro h
    have hc := congrArg (fun p : Nat.Partition (k + 3) => p.parts.card) h
    simp [p1, p2] at hc
  have h13 : p1 ≠ p3 := by
    intro h
    have hc := congrArg (fun p : Nat.Partition (k + 3) => p.parts.card) h
    simp [p1, p3] at hc
  have h23 : p2 ≠ p3 := by
    intro h
    have hc := congrArg (fun p : Nat.Partition (k + 3) => p.parts.card) h
    simp [p2, p3] at hc
  have hcard : Fintype.card (Fin 3) ≤ Fintype.card (Nat.Partition (k + 3)) := by
    refine Fintype.card_le_of_injective (fun i : Fin 3 => match i with | 0 => p1 | 1 => p2 | 2 => p3) ?_
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      first | rfl | exact (h12 hab).elim | exact (h12 hab.symm).elim | exact (h13 hab).elim | exact (h13 hab.symm).elim | exact (h23 hab).elim | exact (h23 hab.symm).elim
  simpa using hcard

theorem osp_mn_two_P_N_iff (M N : ℕ) :
    Fintype.card (Nat.Partition M × Nat.Partition N) = 2 * Fintype.card (Nat.Partition N) ↔
      M = 2 := by
  rw [card_osp_mn_partition_class]
  have hPN : 0 < Fintype.card (Nat.Partition N) :=
    Fintype.card_pos_iff.mpr ⟨Nat.Partition.indiscrete N⟩
  have hiff : Fintype.card (Nat.Partition M) * Fintype.card (Nat.Partition N) =
      2 * Fintype.card (Nat.Partition N) ↔ Fintype.card (Nat.Partition M) = 2 :=
    mul_left_inj' hPN.ne'
  rw [hiff]
  match M with
  | 0 => simp [card_partition_zero]
  | 1 => simp [card_partition_one]
  | 2 => simp [card_partition_two]
  | k + 3 =>
    have hge := three_le_card_partition_add_three k
    constructor
    · intro h
      omega
    · intro h
      omega

/-- **Positive Theorem A3.2b (Degenerate-Eigenvalue Stabilizer Enhancement)**:
When two blocks share the same eigenvalue `λ`, the full unitary group `U(n₁ + n₂)` commutes
with `λ • 1` while strictly containing the block-diagonal subgroup `blockDiagMat` of `U(n₁) × U(n₂)`
(explicitly exhibited on `Fin 2` via `σ_x ∈ U(2) \ (U(1) × U(1))`). -/
theorem degenerate_eigenvalue_stabilizer_enhancement (lam : ℂ) :
    let σx : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
    let e : (Σ _i : Fin 2, Fin 1) ≃ Fin 2 :=
      { toFun := fun ⟨i, _⟩ => i
        invFun := fun i => ⟨i, 0⟩
        left_inv := fun ⟨i, j⟩ => by fin_cases j; rfl
        right_inv := fun _ => rfl }
    σx ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ) ∧
      σx * (lam • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
        (lam • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * σx ∧
      ¬ ∃ U : ∀ i : Fin 2, Matrix (Fin ((fun _ : Fin 2 => (1 : ℕ)) i)) (Fin ((fun _ : Fin 2 => (1 : ℕ)) i)) ℂ,
        (blockDiagMat U).submatrix e.symm e.symm = σx := by
  intro σx e
  refine ⟨?_, ?_, ?_⟩
  · rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose]
    constructor <;>
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [σx, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
  · rintro ⟨U, hU⟩
    have h01 := congrFun (congrFun hU 0) 1
    simp [blockDiagMat, e, σx] at h01

end PartitionCountAndStabilizer

/-! ## Section 3 (A3.3): Central vs. Non-Central ORTIC & Majorana SUSY Degeneracy -/

section OrticCentralityAndMajorana

/-- **Counterexample A3.3 (Central ORTIC commutes with `H_ortic`)**:
`Q² ≠ 0` does NOT imply `[H_ortic, Q] ≠ 0`: for `Qp = Qm = σ_x` on `Matrix (Fin 2) (Fin 2) ℂ`,
`Qp * Qp = 1 ≠ 0`, yet `orticHam Qp Qm = 2 • 1` commutes with `Qp`. -/
theorem clifford_central_ortic_commutes_with_H_counterexample :
    let Qp : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
    let Qm : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
    Qp * Qp = 1 ∧ Qp * Qp ≠ 0 ∧
      orticHam Qp Qm = (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      orticHam Qp Qm * Qp = Qp * orticHam Qp Qm := by
  intro Qp Qm
  have hsq : Qp * Qp = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Qp, Matrix.mul_apply, Fin.sum_univ_two]
  have hne : Qp * Qp ≠ 0 := by
    rw [hsq]
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp at h00
  have hH : orticHam Qp Qm = (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    unfold orticHam
    have hqm : Qm = Qp := rfl
    rw [hqm, hsq, ← two_smul ℂ (1 : Matrix (Fin 2) (Fin 2) ℂ)]
  have hcomm : orticHam Qp Qm * Qp = Qp * orticHam Qp Qm := by
    rw [hH, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, Matrix.one_mul, Matrix.mul_one]
  exact ⟨hsq, hne, hH, hcomm⟩

/-- **Corrected Positive Theorem A3.3a (Exact ORTIC Commutation Criterion)**:
`[H_ortic, Q_p] = 0` holds if and only if `Q_m` commutes with `Z_ortic = Q_p * Q_p`. -/
theorem orticHam_comm_charge_iff_comm_Z {A : Type*} [Ring A] (Qp Qm : A) :
    orticHam Qp Qm * Qp = Qp * orticHam Qp Qm ↔ Qm * (Qp * Qp) = (Qp * Qp) * Qm := by
  have h := orticHam_comm_charge Qp Qm
  constructor
  · intro hcomm
    have h0 : orticHam Qp Qm * Qp - Qp * orticHam Qp Qm = 0 := sub_eq_zero.mpr hcomm
    rw [h0] at h
    exact sub_eq_zero.mp h.symm
  · intro hZ
    have h0 : Qm * (Qp * Qp) - (Qp * Qp) * Qm = 0 := sub_eq_zero.mpr hZ
    rw [h0] at h
    exact sub_eq_zero.mp h

/-- **Corrected Positive Theorem A3.3b (Majorana `N = 2` SUSY Degeneracy vs. ORTIC Splitting)**:
In any complex `⋆`-algebra `[Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]`, splitting
`Q = η₁ + i • η₂` with self-adjoint Majorana components (`star η₁ = η₁`, `star η₂ = η₂`) gives:
1. `Q² = (η₁² - η₂²) + i • (η₁ η₂ + η₂ η₁)` and `H := Q Q⋆ + Q⋆ Q = 2 • (η₁² + η₂²)`;
2. `Q² = 0 ↔ (η₁² = η₂² ∧ η₁ η₂ + η₂ η₁ = 0)` (exact `N = 2` SUSY degeneracy);
3. When `Q² = 0`, `H = 4 • η₁² = 4 • η₂²`, whereas `Q² = Z ≠ 0` breaks this degeneracy. -/
theorem majorana_susy_vs_ortic_degeneracy {A : Type*}
    [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    (η₁ η₂ : A) (h1 : star η₁ = η₁) (h2 : star η₂ = η₂) :
    let Q : A := η₁ + Complex.I • η₂
    let H : A := Q * star Q + star Q * Q
    Q * Q = (η₁ * η₁ - η₂ * η₂) + Complex.I • (η₁ * η₂ + η₂ * η₁) ∧
      H = (2 : ℂ) • (η₁ * η₁ + η₂ * η₂) ∧
      (Q * Q = 0 ↔ η₁ * η₁ = η₂ * η₂ ∧ η₁ * η₂ + η₂ * η₁ = 0) ∧
      (Q * Q = 0 → H = (4 : ℂ) • (η₁ * η₁) ∧ H = (4 : ℂ) • (η₂ * η₂)) ∧
      (Q * Q ≠ 0 → ¬ (η₁ * η₁ = η₂ * η₂ ∧ η₁ * η₂ + η₂ * η₁ = 0)) := by
  intro Q H
  have hIsq : Complex.I * Complex.I = (-1 : ℂ) := Complex.I_mul_I
  have hQsq : Q * Q = (η₁ * η₁ - η₂ * η₂) + Complex.I • (η₁ * η₂ + η₂ * η₁) := by
    dsimp only [Q]
    calc
      (η₁ + Complex.I • η₂) * (η₁ + Complex.I • η₂)
          = η₁ * η₁ + Complex.I • (η₁ * η₂) + Complex.I • (η₂ * η₁) +
              (Complex.I * Complex.I) • (η₂ * η₂) := by
                simp only [add_mul, mul_add, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
                  smul_add, smul_smul]
                abel
      _ = (η₁ * η₁ - η₂ * η₂) + Complex.I • (η₁ * η₂ + η₂ * η₁) := by
            rw [hIsq, neg_smul, one_smul, smul_add, sub_eq_add_neg]
            abel
  have hstarQ : star Q = η₁ - Complex.I • η₂ := by
    dsimp only [Q]
    rw [star_add, star_smul, h1, h2, Complex.star_def, Complex.conj_I, neg_smul,
      ← sub_eq_add_neg]
  have hH : H = (2 : ℂ) • (η₁ * η₁ + η₂ * η₂) := by
    dsimp only [H]
    rw [show Q = η₁ + Complex.I • η₂ from rfl, hstarQ]
    have h12 : (η₁ + Complex.I • η₂) * (η₁ - Complex.I • η₂) =
        η₁ * η₁ - Complex.I • (η₁ * η₂) + Complex.I • (η₂ * η₁) + η₂ * η₂ := by
      calc
        (η₁ + Complex.I • η₂) * (η₁ - Complex.I • η₂)
            = η₁ * η₁ - Complex.I • (η₁ * η₂) + Complex.I • (η₂ * η₁) -
                (Complex.I * Complex.I) • (η₂ * η₂) := by
                  simp only [add_mul, mul_sub, sub_mul, Algebra.mul_smul_comm,
                    Algebra.smul_mul_assoc, smul_add, smul_sub, smul_smul]
                  abel
        _ = η₁ * η₁ - Complex.I • (η₁ * η₂) + Complex.I • (η₂ * η₁) + η₂ * η₂ := by
              rw [hIsq, neg_smul, one_smul, sub_neg_eq_add]
    have h21 : (η₁ - Complex.I • η₂) * (η₁ + Complex.I • η₂) =
        η₁ * η₁ + Complex.I • (η₁ * η₂) - Complex.I • (η₂ * η₁) + η₂ * η₂ := by
      calc
        (η₁ - Complex.I • η₂) * (η₁ + Complex.I • η₂)
            = η₁ * η₁ + Complex.I • (η₁ * η₂) - Complex.I • (η₂ * η₁) -
                (Complex.I * Complex.I) • (η₂ * η₂) := by
                  simp only [sub_mul, mul_add, Algebra.mul_smul_comm,
                    Algebra.smul_mul_assoc, smul_add, smul_sub, smul_smul]
                  abel
        _ = η₁ * η₁ + Complex.I • (η₁ * η₂) - Complex.I • (η₂ * η₁) + η₂ * η₂ := by
              rw [hIsq, neg_smul, one_smul, sub_neg_eq_add]
    rw [h12, h21, two_smul]
    abel
  have hiff : Q * Q = 0 ↔ η₁ * η₁ = η₂ * η₂ ∧ η₁ * η₂ + η₂ * η₁ = 0 := by
    constructor
    · intro h0
      have hZ : (η₁ * η₁ - η₂ * η₂) + Complex.I • (η₁ * η₂ + η₂ * η₁) = 0 := by
        rwa [← hQsq]
      have hZstar : (η₁ * η₁ - η₂ * η₂) - Complex.I • (η₁ * η₂ + η₂ * η₁) = 0 := by
        have hs := congrArg star hZ
        rw [star_add, star_smul, star_sub, star_mul, star_mul, h1, h2,
          Complex.star_def, Complex.conj_I, neg_smul, ← sub_eq_add_neg, star_zero] at hs
        have hanti_sa : star (η₁ * η₂ + η₂ * η₁) = η₁ * η₂ + η₂ * η₁ := by
          rw [star_add, star_mul, star_mul, h1, h2, add_comm]
        rwa [hanti_sa] at hs
      have h2diff : (2 : ℂ) • (η₁ * η₁ - η₂ * η₂) = 0 := by
        calc
          (2 : ℂ) • (η₁ * η₁ - η₂ * η₂)
              = ((η₁ * η₁ - η₂ * η₂) + Complex.I • (η₁ * η₂ + η₂ * η₁)) +
                  ((η₁ * η₁ - η₂ * η₂) - Complex.I • (η₁ * η₂ + η₂ * η₁)) := by
                    rw [two_smul]; abel
          _ = 0 + 0 := by rw [hZ, hZstar]
          _ = 0 := add_zero 0
      have hdiff : η₁ * η₁ - η₂ * η₂ = 0 := by
        have hinv := congrArg ((2 : ℂ)⁻¹ • ·) h2diff
        simpa [smul_smul] using hinv
      have h2anti : (2 * Complex.I) • (η₁ * η₂ + η₂ * η₁) = 0 := by
        calc
          (2 * Complex.I) • (η₁ * η₂ + η₂ * η₁)
              = ((η₁ * η₁ - η₂ * η₂) + Complex.I • (η₁ * η₂ + η₂ * η₁)) -
                  ((η₁ * η₁ - η₂ * η₂) - Complex.I • (η₁ * η₂ + η₂ * η₁)) := by
                    rw [← smul_smul, two_smul]; abel
          _ = 0 - 0 := by rw [hZ, hZstar]
          _ = 0 := sub_zero 0
      have hanti : η₁ * η₂ + η₂ * η₁ = 0 := by
        have hinv := congrArg (((2 * Complex.I) : ℂ)⁻¹ • ·) h2anti
        have hne : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
        rw [smul_smul, inv_mul_cancel₀ hne, one_smul, smul_zero] at hinv
        exact hinv
      exact ⟨sub_eq_zero.mp hdiff, hanti⟩
    · rintro ⟨heq, hanti⟩
      rw [hQsq, heq, hanti, sub_self, smul_zero, add_zero]
  have hdeg : Q * Q = 0 → H = (4 : ℂ) • (η₁ * η₁) ∧ H = (4 : ℂ) • (η₂ * η₂) := by
    intro h0
    obtain ⟨heq, _⟩ := hiff.mp h0
    have hfour : (2 : ℂ) * (2 : ℂ) = (4 : ℂ) := by norm_num
    constructor
    · rw [hH, ← heq, ← two_smul ℂ (η₁ * η₁), smul_smul, hfour]
    · rw [hH, heq, ← two_smul ℂ (η₂ * η₂), smul_smul, hfour]
  have hbreak : Q * Q ≠ 0 → ¬ (η₁ * η₁ = η₂ * η₂ ∧ η₁ * η₂ + η₂ * η₁ = 0) := by
    intro hne hpair
    exact hne (hiff.mpr hpair)
  exact ⟨hQsq, hH, hiff, hdeg, hbreak⟩

end OrticCentralityAndMajorana

end InfoGeometry.SuperGrassmannian.DrissiSaidiFactorizationAndOrticAudit
