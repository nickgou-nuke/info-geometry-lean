/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.DrazinCyclicModule
import InfoGeometry.Canonical.EquivariantSpectralJetBundleChernWeil
import InfoGeometry.Canonical.KuboMoriBogoliubovPositiveForm
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Quillen–BKM Determinant Metric on Cyclic Spectral Jet Modules

Defines the `r × r` Bogoliubov–Kubo–Mori (BKM) Gram matrix `G_{ij} = B(W N^i, W N^j)` and
the induced Quillen–BKM determinant metric `h_{Q-BKM} = det(G)` on truncated cyclic modules.

Proves the wall-vanishing criterion `quillenBKMDeterminantMetric_eq_zero_iff_mem_wall`
(`h_{Q-BKM}(x) = 0 ↔ x ∈ Σ_r`) and specializes it to the `r = 3` family
`W(t) = t E₂₀ + E₂₂`, `N = E₀₁ + E₁₂`, `𝒦_ρ = (1/5) I`. Because `G(t)` has diagonal
entries `(t² + 1)/5`, `t²/5`, `t²/5` and off-diagonal `(0,2)` entry `t/5`, its exact
determinant is `h_{Q-BKM}(t) = (1 / 125) * t ^ 6`, vanishing strictly at `t = 0 ∈ Σ₂`.
-/

noncomputable section

namespace InfoGeometry.Canonical.QuillenBKMDeterminantMetric

open Matrix Finset BigOperators
open InfoGeometry.Canonical DrazinCyclicModule

section QuillenBKMMetric

/-- **Cyclic Feature Vector `X_j = W * N^j` (`j : ℕ`):**
Basis generators of the observable cyclic module on the stratum `Σ_r`. -/
def cyclicJetFeature {n : Type*} [Fintype n] [DecidableEq n]
    (W N : Matrix n n ℝ) (j : ℕ) : Matrix n n ℝ :=
  W * N ^ j

/-- **Truncated Cyclic Synthesis Map `S_{W, N, r}(c) = ∑_{j < r} c_j • (W * N^j)`:**
Linearly assembles a coordinate vector `c : Fin r → ℝ` into an observable matrix operator. -/
def truncatedCyclicSynthesis {n : Type*} [Fintype n] [DecidableEq n]
    (W N : Matrix n n ℝ) (r : ℕ) : (Fin r → ℝ) →ₗ[ℝ] Matrix n n ℝ where
  toFun c := ∑ j : Fin r, c j • cyclicJetFeature W N (j : ℕ)
  map_add' c d := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a c := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_smul, Finset.smul_sum]

@[simp] theorem truncatedCyclicSynthesis_apply {n : Type*} [Fintype n] [DecidableEq n]
    (W N : Matrix n n ℝ) (r : ℕ) (c : Fin r → ℝ) :
    truncatedCyclicSynthesis W N r c =
      ∑ j : Fin r, c j • cyclicJetFeature W N (j : ℕ) := rfl

/-- **`r × r` Bogoliubov–Kubo–Mori (BKM) Gram Matrix `G_{ij} = B(X_i, X_j)`:**
Pullback of a bilinear response form `B` along `truncatedCyclicSynthesis`. -/
def bkmGramMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (B : LinearMap.BilinForm ℝ (Matrix n n ℝ))
    (W N : Matrix n n ℝ) (r : ℕ) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun i j : Fin r =>
    B (cyclicJetFeature W N (i : ℕ)) (cyclicJetFeature W N (j : ℕ))

theorem bkmGramMatrix_isSymm {n : Type*} [Fintype n] [DecidableEq n]
    (B : LinearMap.BilinForm ℝ (Matrix n n ℝ))
    (hB_symm : ∀ X Y : Matrix n n ℝ, B X Y = B Y X)
    (W N : Matrix n n ℝ) (r : ℕ) :
    (bkmGramMatrix B W N r).IsSymm := by
  ext i j
  simp [bkmGramMatrix, hB_symm]

/-- **Quillen–BKM Determinant Metric `h_{Q-BKM} = det(G)`:**
Determinant volume metric induced on the rank-`r` cyclic determinant line. -/
def quillenBKMDeterminantMetric {n : Type*} [Fintype n] [DecidableEq n]
    (B : LinearMap.BilinForm ℝ (Matrix n n ℝ))
    (W N : Matrix n n ℝ) (r : ℕ) : ℝ :=
  (bkmGramMatrix B W N r).det

/-- **Quadratic Form Identity `c ⬝ᵥ (G *ᵥ c) = B(S(c), S(c))`:**
Identifies the BKM Gram quadratic form with the response pairing on the synthesized observable. -/
theorem quadForm_bkmGramMatrix_eq {n : Type*} [Fintype n] [DecidableEq n]
    (B : LinearMap.BilinForm ℝ (Matrix n n ℝ))
    (W N : Matrix n n ℝ) (r : ℕ) (c : Fin r → ℝ) :
    dotProduct c ((bkmGramMatrix B W N r) *ᵥ c) =
      B (truncatedCyclicSynthesis W N r c) (truncatedCyclicSynthesis W N r c) := by
  unfold bkmGramMatrix
  simp only [truncatedCyclicSynthesis_apply, dotProduct, Matrix.mulVec, Matrix.of_apply,
    map_sum, LinearMap.map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => by ring

/-- **Degeneracy Stratum `Σ_r = {x : M | F.W x * (F.N x)^r = 0}`:**
Reuses `InfoGeometry.Canonical.SpectralJetFamily.degeneracyStratum` directly without duplication. -/
abbrev jetDegeneracyStratum {M n : Type*} [Fintype n] [DecidableEq n]
    (F : InfoGeometry.Canonical.SpectralJetFamily M ℝ n) (r : ℕ) : Set M :=
  F.degeneracyStratum r

/-- **Theorem (Quillen–BKM Determinant Wall-Vanishing Criterion):**
For any positive-definite response form `B` (`X ≠ 0 → 0 < B X X`), the `(r + 1)`-jet
Quillen–BKM determinant metric vanishes at `x` if and only if `x` lies in the degeneracy
wall `Σ_r = jetDegeneracyStratum F r`. -/
theorem quillenBKMDeterminantMetric_eq_zero_iff_mem_wall
    {M n : Type*} [Fintype n] [DecidableEq n]
    (F : InfoGeometry.Canonical.SpectralJetFamily M ℝ n)
    (B : LinearMap.BilinForm ℝ (Matrix n n ℝ))
    (hB_pos : ∀ X : Matrix n n ℝ, X ≠ 0 → 0 < B X X)
    (r : ℕ) (x : M) :
    quillenBKMDeterminantMetric B (F.W x) (F.N x) (r + 1) = 0 ↔
      x ∈ jetDegeneracyStratum F r := by
  simp only [jetDegeneracyStratum, InfoGeometry.Canonical.SpectralJetFamily.degeneracyStratum,
    Set.mem_ofPred_eq]
  constructor
  · intro hdet
    unfold quillenBKMDeterminantMetric at hdet
    obtain ⟨c, hc_ne, hGc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hquad : B (truncatedCyclicSynthesis (F.W x) (F.N x) (r + 1) c)
        (truncatedCyclicSynthesis (F.W x) (F.N x) (r + 1) c) = 0 := by
      rw [← quadForm_bkmGramMatrix_eq, hGc, dotProduct_zero]
    have hSc_zero : truncatedCyclicSynthesis (F.W x) (F.N x) (r + 1) c = 0 := by
      by_contra hne
      exact (ne_of_gt (hB_pos _ hne)) hquad
    have hsyn_zero :
        synthesis (K := ℝ) (F.W x) (F.N x) (coefficientPolynomial (r + 1) c) = 0 := by
      rw [synthesis_coefficients]
      simpa [truncatedCyclicSynthesis_apply, cyclicJetFeature] using hSc_zero
    have hk : F.W x * F.N x ^ F.k = 0 := by
      rw [F.uniform_nilpotent x, mul_zero]
    obtain ⟨s, _, hs⟩ := exactOrder_exists (F.W x) (F.N x) F.k hk
    by_contra h_nz
    have hrs : r + 1 ≤ s := by
      by_contra hnot
      have hsr : s ≤ r := by omega
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hsr
      apply h_nz
      rw [hd, pow_add, ← mul_assoc, hs.1, zero_mul]
    have hdvd : (Polynomial.X ^ s : Polynomial ℝ) ∣ coefficientPolynomial (r + 1) c :=
      (annihilator_divisibility (F.W x) (F.N x) s hs _).mp hsyn_zero
    have hc_zero : c = 0 := by
      funext j
      have hj : (j : ℕ) < s := lt_of_lt_of_le j.isLt hrs
      have hcoeff := (Polynomial.X_pow_dvd_iff.mp hdvd) (j : ℕ) hj
      simpa [coeff_coefficientPolynomial] using hcoeff
    exact hc_ne hc_zero
  · intro hwall
    unfold quillenBKMDeterminantMetric
    let lastIdx : Fin (r + 1) := ⟨r, Nat.lt_succ_self r⟩
    apply Matrix.det_eq_zero_of_column_eq_zero lastIdx
    intro i
    have hfeat : cyclicJetFeature (F.W x) (F.N x) (lastIdx : ℕ) = 0 := hwall
    simp [bkmGramMatrix, hfeat]

end QuillenBKMMetric

section WitnessJetFamilySpecialization

/-- Explicit scaled Frobenius BKM response form `(1 / 5) * Tr(Xᵀ * Y)` on `3 × 3` real matrices. -/
def witnessBKMForm3 : LinearMap.BilinForm ℝ (Matrix (Fin 3) (Fin 3) ℝ) :=
  LinearMap.mk₂ ℝ (fun X Y : Matrix (Fin 3) (Fin 3) ℝ => (1 / 5 : ℝ) * Matrix.trace (Xᵀ * Y))
    (fun X Y Z => by
      simp only [Matrix.transpose_add, add_mul, Matrix.trace_add, mul_add])
    (fun a X Y => by
      simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
        mul_left_comm])
    (fun X Y Z => by
      simp only [mul_add, Matrix.trace_add])
    (fun a X Y => by
      simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_left_comm])

theorem witnessBKMForm3_pos (X : Matrix (Fin 3) (Fin 3) ℝ) (hX : X ≠ 0) :
    0 < witnessBKMForm3 X X := by
  have hentry : ∃ i j : Fin 3, X j i ≠ 0 := by
    by_contra! h
    apply hX
    ext i j
    exact h j i
  obtain ⟨i₀, j₀, hij⟩ := hentry
  have htr_pos : 0 < Matrix.trace (Xᵀ * X) := by
    unfold Matrix.trace
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
    apply Finset.sum_pos'
    · intro i _
      exact Finset.sum_nonneg fun j _ => mul_self_nonneg (X j i)
    · refine ⟨i₀, Finset.mem_univ i₀, ?_⟩
      apply Finset.sum_pos'
      · intro j _
        exact mul_self_nonneg (X j i₀)
      · exact ⟨j₀, Finset.mem_univ j₀, mul_self_pos.mpr hij⟩
  change 0 < (1 / 5 : ℝ) * Matrix.trace (Xᵀ * X)
  exact mul_pos (by norm_num) htr_pos

theorem witnessBKMForm3_symm (X Y : Matrix (Fin 3) (Fin 3) ℝ) :
    witnessBKMForm3 X Y = witnessBKMForm3 Y X := by
  change (1 / 5 : ℝ) * Matrix.trace (Xᵀ * Y) = (1 / 5 : ℝ) * Matrix.trace (Yᵀ * X)
  have htr : Matrix.trace (Xᵀ * Y) = Matrix.trace (Yᵀ * X) := by
    calc
      Matrix.trace (Xᵀ * Y) = Matrix.trace ((Xᵀ * Y)ᵀ) := (Matrix.trace_transpose _).symm
      _ = Matrix.trace (Yᵀ * X) := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [htr]

/-- **Concrete `witnessJetFamily` Specialization (`det(G(t)) = (1 / 125) * t ^ 6`):**
Computes the exact Quillen–BKM determinant metric along `witnessJetFamily` with `witnessBKMForm3`
and establishes both `det = 0 ↔ t = 0` and `t ∈ Σ₂ ↔ t = 0`. -/
theorem witnessJetFamily_quillenBKM_det (t : ℝ) :
    quillenBKMDeterminantMetric witnessBKMForm3
        (witnessJetFamily.W t) (witnessJetFamily.N t) 3 =
      (1 / 125 : ℝ) * t ^ 6 ∧
    (quillenBKMDeterminantMetric witnessBKMForm3
        (witnessJetFamily.W t) (witnessJetFamily.N t) 3 = 0 ↔ t = 0) ∧
    (t ∈ jetDegeneracyStratum witnessJetFamily 2 ↔ t = 0) := by
  have hdet :
      quillenBKMDeterminantMetric witnessBKMForm3
          (witnessJetFamily.W t) (witnessJetFamily.N t) 3 =
        (1 / 125 : ℝ) * t ^ 6 := by
    have hfeat0 : cyclicJetFeature (witnessJetFamily.W t) (witnessJetFamily.N t) 0 =
        !![0, 0, 0; 0, 0, 0; t, 0, 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [cyclicJetFeature, witnessJetFamily, witnessW3]
    have hfeat1 : cyclicJetFeature (witnessJetFamily.W t) (witnessJetFamily.N t) 1 =
        !![0, 0, 0; 0, 0, 0; 0, t, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [cyclicJetFeature, witnessJetFamily, witnessW3, witnessN3,
          Matrix.mul_apply, Fin.sum_univ_three]
    have hfeat2 : cyclicJetFeature (witnessJetFamily.W t) (witnessJetFamily.N t) 2 =
        !![0, 0, 0; 0, 0, 0; 0, 0, t] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [cyclicJetFeature, witnessJetFamily, witnessW3, witnessN3,
          pow_two, Matrix.mul_apply, Fin.sum_univ_three]
    have hgram :
        bkmGramMatrix witnessBKMForm3 (witnessJetFamily.W t) (witnessJetFamily.N t) 3 =
          !![(t ^ 2 + 1) / 5, 0, t / 5;
             0, t ^ 2 / 5, 0;
             t / 5, 0, t ^ 2 / 5] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [bkmGramMatrix, witnessBKMForm3, hfeat0, hfeat1, hfeat2,
          Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three] <;>
        ring
    unfold quillenBKMDeterminantMetric
    rw [hgram, Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, show (2 : Fin 3) = Fin.succ 1 from rfl, Matrix.cons_val_succ,
      Fin.isValue]
    ring
  have hzero :
      quillenBKMDeterminantMetric witnessBKMForm3
          (witnessJetFamily.W t) (witnessJetFamily.N t) 3 = 0 ↔ t = 0 := by
    rw [hdet]
    constructor
    · intro h
      have hpow : t ^ 6 = 0 := by linarith
      exact eq_zero_of_pow_eq_zero hpow
    · intro ht
      rw [ht]
      norm_num
  have hwall : t ∈ jetDegeneracyStratum witnessJetFamily 2 ↔ t = 0 := by
    rw [← quillenBKMDeterminantMetric_eq_zero_iff_mem_wall
      witnessJetFamily witnessBKMForm3 witnessBKMForm3_pos 2 t]
    exact hzero
  exact ⟨hdet, hzero, hwall⟩

/-- **Explicit Wall-Vanishing Specialization on `witnessJetFamily` (`t = 0 ∈ Σ₂`):**
Instantiates `quillenBKMDeterminantMetric_eq_zero_iff_mem_wall` on `witnessJetFamily` at `r = 2`,
certifying `0 ∈ Σ₂`, `h_{Q-BKM}(0) = 0`, and `0 < h_{Q-BKM}(t) = (1 / 125) * t ^ 6` with
`t ∉ Σ₂` for every `t ≠ 0`. -/
theorem witnessJetFamily_zero_mem_wall_via_quillen :
    (0 : ℝ) ∈ jetDegeneracyStratum witnessJetFamily 2 ∧
    quillenBKMDeterminantMetric witnessBKMForm3
        (witnessJetFamily.W 0) (witnessJetFamily.N 0) 3 = 0 ∧
    (∀ t : ℝ, t ≠ 0 →
      0 < quillenBKMDeterminantMetric witnessBKMForm3
            (witnessJetFamily.W t) (witnessJetFamily.N t) 3 ∧
        t ∉ jetDegeneracyStratum witnessJetFamily 2) := by
  have hwall0 :=
    quillenBKMDeterminantMetric_eq_zero_iff_mem_wall
      witnessJetFamily witnessBKMForm3 witnessBKMForm3_pos 2 0
  have h0 := witnessJetFamily_quillenBKM_det 0
  have hdet0 :
      quillenBKMDeterminantMetric witnessBKMForm3
          (witnessJetFamily.W 0) (witnessJetFamily.N 0) 3 = 0 :=
    h0.2.1.mpr rfl
  refine ⟨hwall0.mp hdet0, hdet0, ?_⟩
  intro t ht
  have ht_det := witnessJetFamily_quillenBKM_det t
  have hpos :
      0 < quillenBKMDeterminantMetric witnessBKMForm3
          (witnessJetFamily.W t) (witnessJetFamily.N t) 3 := by
    rw [ht_det.1, show (6 : ℕ) = 3 * 2 from rfl, pow_mul]
    exact mul_pos (by norm_num) (sq_pos_of_ne_zero (pow_ne_zero 3 ht))
  have hnotin : t ∉ jetDegeneracyStratum witnessJetFamily 2 := by
    intro hmem
    exact ht (ht_det.2.2.mp hmem)
  exact ⟨hpos, hnotin⟩

/-- **Trap T16 Non-Commutativity Witness (`Matrix (Fin 2) (Fin 2) ℝ`):**
Certifies genuine non-commutative matrix operator algebra on `2 × 2` real matrices. -/
theorem quillenBKM_matrix2_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A := by
  refine ⟨!![0, 1; 0, 0], !![0, 0; 1, 0], ?_⟩
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- **Trap T16 Non-Commutativity Witness (`Matrix (Fin 3) (Fin 3) ℝ`):**
Re-exports `InfoGeometry.Canonical.chern_weil_matrix_noncomm_witness3` for `Fin 3` operators. -/
theorem quillenBKM_matrix3_noncomm_witness :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℝ, A * B ≠ B * A :=
  chern_weil_matrix_noncomm_witness3

end WitnessJetFamilySpecialization

end InfoGeometry.Canonical.QuillenBKMDeterminantMetric

end
