/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.LoxodromicHorizonThreeProjectorFlow
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic

/-!
# Three-sector overlap factorization and longitudinal boost cancellation

This owner builds on the real `4 × 4` resolution `P₁ + P₀ + P₂ = I₄` of
`LoxodromicHorizonThreeProjectorFlow` (coordinates `(t, x, y, z)`).

* `sectorScale w = w₀ P₁ + w₁ P₀ + w₂ P₂` is the commutative algebra of
  two-sided "diagonal" sector scalings.  It is multiplicative, symmetric, and
  is diagonalised by the explicit light-cone basis change `lightconeBasis`
  (`P₁, P₂` are *not* diagonal in `(t, x, y, z)`; they become
  `diag(1,0,0,0)`, `diag(0,0,0,1)` only after this conjugation).
* `det (sectorScale w) = w₀ w₁² w₂`, hence the two-sided scaling rule
  `det (D S D') = det D · det S · det D'`.
* The matrix exponential of the Rindler generator is the sector scaling
  `exp (ζ K₃) = e^ζ P₁ + P₀ + e^{-ζ} P₂`, and coincides with the existing
  `loxodromicFlow 1 ζ 0`.
* Every overlap/Gram kernel `S` factors into nine sector blocks
  `Pᵢ S Pⱼ`; a boost acts on block `(i, j)` by `exp ((gᵢ + gⱼ) ζ)` where
  `g = (1, 0, -1)` is the light-front grade.
* Boost cancellation: for any fixed `ζ ≠ 0`,
  `B(ζ) S B(ζ) = S ↔` all blocks of non-zero total grade vanish.
  The Minkowski metric `η` is grade-neutral (so the cancellation recovers
  `Bᵀ η B = η`), while the Euclidean Gram kernel `I₄` is not:
  `B(ζ) I₄ B(ζ) = B(2ζ)`.

No Gaussian overlap integral, spinor representation, or many-body FMD state is
defined here; the statements are exact finite real matrix identities.
-/

set_option autoImplicit false

noncomputable section

open Matrix
open InfoGeometry.Canonical.LoxodromicHorizonThreeProjectorFlow

namespace InfoGeometry.Canonical.RelativisticFMDThreeSectorOverlap

/-- The three horizon projectors in light-front grade order `(P₁, P₀, P₂)`. -/
def sectorProj : Fin 3 → Matrix (Fin 4) (Fin 4) ℝ := ![P1, P0, P2]

/-- Light-front (boost) grade of each sector: `P₁ ↦ +1`, `P₀ ↦ 0`, `P₂ ↦ -1`. -/
def sectorGrade : Fin 3 → ℤ := ![1, 0, -1]

theorem sectorProj_mul (i j : Fin 3) :
    sectorProj i * sectorProj j = if i = j then sectorProj i else 0 := by
  have hI := projectors_idempotent
  have hO := projectors_orthogonal
  fin_cases i <;> fin_cases j <;>
    simp [sectorProj, hI.1, hI.2.1, hI.2.2, hO.1, hO.2.1, hO.2.2.1, hO.2.2.2.1,
      hO.2.2.2.2.1, hO.2.2.2.2.2]

theorem sum_sectorProj : ∑ i, sectorProj i = 1 := by
  rw [Fin.sum_univ_three]
  simpa [sectorProj] using projectors_sum_one

theorem sectorProj_transpose (i : Fin 3) : (sectorProj i)ᵀ = sectorProj i := by
  fin_cases i <;>
    · ext a b
      fin_cases a <;> fin_cases b <;> simp [sectorProj, P1, P0, P2]

/-- Two-sided sector scaling `w₀ P₁ + w₁ P₀ + w₂ P₂`. -/
def sectorScale (w : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ∑ i, w i • sectorProj i

theorem sectorScale_mul (w w' : Fin 3 → ℝ) :
    sectorScale w * sectorScale w' = sectorScale (fun i => w i * w' i) := by
  rw [sectorScale, sectorScale, Finset.sum_mul]
  simp [Finset.mul_sum, sectorProj_mul, smul_ite, sectorScale, smul_smul, mul_comm]

theorem sectorScale_one : sectorScale (fun _ => 1) = 1 := by
  simp [sectorScale, sum_sectorProj]

theorem sectorScale_transpose (w : Fin 3 → ℝ) : (sectorScale w)ᵀ = sectorScale w := by
  simp [sectorScale, Matrix.transpose_sum, Matrix.transpose_smul, sectorProj_transpose]

/-! ## Light-cone diagonalisation and determinants -/

/-- Columns: `t + z` null ray, `x`, `y`, `t - z` null ray. -/
def lightconeBasis : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 1; 0, 1, 0, 0; 0, 0, 1, 0; 1, 0, 0, -1]

/-- Explicit inverse of `lightconeBasis`. -/
def lightconeBasisInv : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1 / 2, 0, 0, 1 / 2; 0, 1, 0, 0; 0, 0, 1, 0; 1 / 2, 0, 0, -1 / 2]

theorem lightconeBasis_mul_inv : lightconeBasis * lightconeBasisInv = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [lightconeBasis, lightconeBasisInv, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

theorem lightconeBasisInv_mul : lightconeBasisInv * lightconeBasis = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [lightconeBasis, lightconeBasisInv, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

theorem lightconeBasis_inv_eq : lightconeBasis⁻¹ = lightconeBasisInv :=
  Matrix.inv_eq_right_inv lightconeBasis_mul_inv

theorem lightconeBasis_isUnit : IsUnit lightconeBasis :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_right_inverse lightconeBasis_mul_inv)

/-- Diagonal light-cone weights `(w₀, w₁, w₁, w₂)` (the screen weight has multiplicity 2). -/
def lightconeWeights (w : Fin 3 → ℝ) : Fin 4 → ℝ := ![w 0, w 1, w 1, w 2]

theorem sectorScale_lightcone (w : Fin 3 → ℝ) :
    sectorScale w = lightconeBasis * diagonal (lightconeWeights w) * lightconeBasisInv := by
  ext a b
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_diagonal]
  fin_cases a <;> fin_cases b <;>
    simp [sectorScale, Fin.sum_univ_three, sectorProj, P1, P0, P2, lightconeBasis,
      lightconeBasisInv, lightconeWeights, Fin.sum_univ_four] <;> norm_num

private lemma det_lightcone_pair : lightconeBasis.det * lightconeBasisInv.det = 1 := by
  rw [← Matrix.det_mul, lightconeBasis_mul_inv, Matrix.det_one]

theorem det_sectorScale (w : Fin 3 → ℝ) :
    (sectorScale w).det = w 0 * w 1 ^ 2 * w 2 := by
  rw [sectorScale_lightcone, Matrix.det_mul, Matrix.det_mul, mul_right_comm,
    det_lightcone_pair, one_mul, Matrix.det_diagonal, Fin.prod_univ_four]
  simp [lightconeWeights, sq, mul_assoc]

/-- Two-sided sector-scaling determinant rule `det (D S D') = det D · det S · det D'`. -/
theorem det_two_sided_sectorScale (w w' : Fin 3 → ℝ) (S : Matrix (Fin 4) (Fin 4) ℝ) :
    (sectorScale w * S * sectorScale w').det =
      (w 0 * w 1 ^ 2 * w 2) * S.det * (w' 0 * w' 1 ^ 2 * w' 2) := by
  rw [Matrix.det_mul, Matrix.det_mul, det_sectorScale, det_sectorScale]

/-! ## The longitudinal boost as a sector scaling -/

/-- Boost weights `exp (gᵢ ζ)`. -/
def boostWeights (ζ : ℝ) : Fin 3 → ℝ := fun i => Real.exp ((sectorGrade i : ℝ) * ζ)

/-- Longitudinal Rindler boost `B(ζ) = e^ζ P₁ + P₀ + e^{-ζ} P₂`. -/
def boost (ζ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := sectorScale (boostWeights ζ)

theorem boost_eq_loxodromicFlow (ζ : ℝ) : boost ζ = loxodromicFlow 1 ζ 0 := by
  simp only [boost, sectorScale, Fin.sum_univ_three, boostWeights, sectorGrade, sectorProj,
    loxodromicFlow]
  simp
  abel

theorem det_boost (ζ : ℝ) : (boost ζ).det = 1 := by
  rw [boost_eq_loxodromicFlow]
  exact loxodromicFlow_det 1 ζ 0

theorem boost_transpose (ζ : ℝ) : (boost ζ)ᵀ = boost ζ :=
  sectorScale_transpose _

private lemma boostWeights_mul (ζ ζ' : ℝ) (i : Fin 3) :
    boostWeights ζ i * boostWeights ζ' i = boostWeights (ζ + ζ') i := by
  simp only [boostWeights, ← Real.exp_add, mul_add]

theorem boost_mul (ζ ζ' : ℝ) : boost ζ * boost ζ' = boost (ζ + ζ') := by
  simp only [boost, sectorScale_mul, boostWeights_mul]

private lemma Kz_lightcone (ζ : ℝ) :
    ζ • K3 = lightconeBasis * diagonal ![ζ, 0, 0, -ζ] * lightconeBasisInv := by
  ext a b
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_diagonal]
  fin_cases a <;> fin_cases b <;>
    (simp [K3, lightconeBasis, lightconeBasisInv, Fin.sum_univ_four]; try ring)

/-- The matrix exponential of the Rindler generator is the three-sector boost scaling. -/
theorem exp_smul_K3 (ζ : ℝ) : NormedSpace.exp (ζ • K3) = boost ζ := by
  rw [Kz_lightcone, ← lightconeBasis_inv_eq,
    Matrix.exp_conj _ _ lightconeBasis_isUnit, Matrix.exp_diagonal, Pi.exp_def,
    lightconeBasis_inv_eq, boost, sectorScale_lightcone]
  have hdiag : (fun i => NormedSpace.exp (![ζ, 0, 0, -ζ] i)) = lightconeWeights (boostWeights ζ) := by
    funext i
    fin_cases i <;>
      simp [lightconeWeights, boostWeights, sectorGrade, ← Real.exp_eq_exp_ℝ]
  rw [hdiag]

/-! ## Three-sector overlap factorization -/

/-- Two-sided sector scaling of an arbitrary kernel splits into the nine blocks `Pᵢ S Pⱼ`. -/
theorem sector_two_sided_expansion (w w' : Fin 3 → ℝ) (S : Matrix (Fin 4) (Fin 4) ℝ) :
    sectorScale w * S * sectorScale w' =
      ∑ i, ∑ j, (w i * w' j) • (sectorProj i * S * sectorProj j) := by
  rw [sectorScale, sectorScale, Finset.sum_mul, Finset.sum_mul]
  simp only [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm (w' j) (w i)]

/-- Block decomposition `S = ∑ᵢⱼ Pᵢ S Pⱼ`. -/
theorem sector_block_decomposition (S : Matrix (Fin 4) (Fin 4) ℝ) :
    S = ∑ i, ∑ j, sectorProj i * S * sectorProj j := by
  have h := sector_two_sided_expansion (fun _ => 1) (fun _ => 1) S
  simpa [sectorScale_one] using h

/-- Sector compression extracts a single block coefficient. -/
theorem sectorProj_block_extract (c : Fin 3 → Fin 3 → ℝ) (S : Matrix (Fin 4) (Fin 4) ℝ)
    (a b : Fin 3) :
    sectorProj a * (∑ i, ∑ j, c i j • (sectorProj i * S * sectorProj j)) * sectorProj b =
      c a b • (sectorProj a * S * sectorProj b) := by
  have key : ∀ i j, sectorProj a * (sectorProj i * S * sectorProj j) * sectorProj b =
      if a = i then (if j = b then sectorProj a * S * sectorProj b else 0) else 0 := by
    intro i j
    have hassoc : sectorProj a * (sectorProj i * S * sectorProj j) * sectorProj b =
        sectorProj a * sectorProj i * S * (sectorProj j * sectorProj b) := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, sectorProj_mul, sectorProj_mul]
    by_cases hai : a = i <;> by_cases hjb : j = b
    · subst hai; subst hjb; simp
    · simp [hai, hjb]
    · simp [hai]
    · simp [hai]
  simp only [Finset.mul_sum, Finset.sum_mul]
  have key' : ∀ i j, sectorProj a * (c i j • (sectorProj i * S * sectorProj j)) * sectorProj b =
      if a = i then (if j = b then c a b • (sectorProj a * S * sectorProj b) else 0) else 0 := by
    intro i j
    rw [mul_smul_comm, smul_mul_assoc, key]
    by_cases hai : a = i <;> by_cases hjb : j = b
    · subst hai; subst hjb; simp
    · simp [hai, hjb]
    · simp [hai]
    · simp [hai]
  simp_rw [key']
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq']

private lemma boostWeights_pair (ζ : ℝ) (i j : Fin 3) :
    boostWeights ζ i * boostWeights ζ j =
      Real.exp (((sectorGrade i + sectorGrade j : ℤ) : ℝ) * ζ) := by
  simp only [boostWeights, ← Real.exp_add, Int.cast_add, add_mul]

/-- A boost acts on the `(i, j)` sector block by `exp ((gᵢ + gⱼ) ζ)`. -/
theorem boost_overlap_expansion (ζ : ℝ) (S : Matrix (Fin 4) (Fin 4) ℝ) :
    boost ζ * S * boost ζ =
      ∑ i, ∑ j, Real.exp (((sectorGrade i + sectorGrade j : ℤ) : ℝ) * ζ) •
        (sectorProj i * S * sectorProj j) := by
  rw [boost, sector_two_sided_expansion]
  simp only [boostWeights_pair]

/-- Grade-neutral kernels: all blocks of non-zero total light-front grade vanish. -/
def BoostNeutral (S : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  ∀ i j, sectorGrade i + sectorGrade j ≠ 0 → sectorProj i * S * sectorProj j = 0

/-- Boost cancellation: a grade-neutral kernel is invariant under every boost. -/
theorem boost_invariant_of_neutral {S : Matrix (Fin 4) (Fin 4) ℝ} (h : BoostNeutral S)
    (ζ : ℝ) : boost ζ * S * boost ζ = S := by
  rw [boost_overlap_expansion]
  conv_rhs => rw [sector_block_decomposition S]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : sectorGrade i + sectorGrade j = 0
  · rw [hij]
    simp
  · rw [h i j hij, smul_zero]

private lemma exp_ne_one_of_grade (g : ℤ) (ζ : ℝ) (hg : g ≠ 0) (hζ : ζ ≠ 0) :
    Real.exp ((g : ℝ) * ζ) - 1 ≠ 0 := by
  rw [sub_ne_zero, Ne, Real.exp_eq_one_iff]
  exact mul_ne_zero (Int.cast_ne_zero.mpr hg) hζ

/-- Converse: invariance under a single non-zero rapidity forces grade neutrality. -/
theorem neutral_of_boost_invariant {S : Matrix (Fin 4) (Fin 4) ℝ} {ζ : ℝ} (hζ : ζ ≠ 0)
    (h : boost ζ * S * boost ζ = S) : BoostNeutral S := by
  intro i j hij
  have hc := congrArg (fun M => sectorProj i * M * sectorProj j) h
  rw [boost_overlap_expansion, sectorProj_block_extract] at hc
  have hz : (Real.exp (((sectorGrade i + sectorGrade j : ℤ) : ℝ) * ζ) - 1) •
      (sectorProj i * S * sectorProj j) = 0 := by
    rw [sub_smul, one_smul, hc, sub_self]
  exact (smul_eq_zero.mp hz).resolve_left (exp_ne_one_of_grade _ ζ hij hζ)

theorem boost_invariant_iff {S : Matrix (Fin 4) (Fin 4) ℝ} {ζ : ℝ} (hζ : ζ ≠ 0) :
    boost ζ * S * boost ζ = S ↔ BoostNeutral S :=
  ⟨neutral_of_boost_invariant hζ, fun h => boost_invariant_of_neutral h ζ⟩

/-! ## Minkowski versus Euclidean overlap kernels -/

/-- The Minkowski metric is grade-neutral: only the `P₁ η P₂`, `P₂ η P₁`, `P₀ η P₀`
blocks survive. -/
theorem eta4_boostNeutral : BoostNeutral eta4 := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [sectorGrade] at hij ⊢ <;>
    · ext a b
      fin_cases a <;> fin_cases b <;>
        simp [sectorProj, P1, P0, P2, eta4, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

/-- Boost cancellation recovers Minkowski invariance `Bᵀ η B = η`. -/
theorem boost_preserves_eta (ζ : ℝ) : (boost ζ)ᵀ * eta4 * boost ζ = eta4 := by
  rw [boost_transpose]
  exact boost_invariant_of_neutral eta4_boostNeutral ζ

/-- The Euclidean Gram kernel is not grade-neutral (`P₁ I P₁ = P₁ ≠ 0`). -/
theorem one_not_boostNeutral : ¬ BoostNeutral (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  intro h
  have h00 := h 0 0 (by simp [sectorGrade])
  have hP := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 0 0) h00
  simp [sectorProj, P1, Matrix.mul_apply, Fin.sum_univ_four] at hP

/-- Boosting a Euclidean (unit) Gram kernel doubles the rapidity:
`B(ζ) I B(ζ) = B(2ζ)`, with light-cone spectrum `(e^{2ζ}, 1, 1, e^{-2ζ})`. -/
theorem boost_euclidean_gram (ζ : ℝ) :
    boost ζ * 1 * boost ζ = boost (2 * ζ) ∧
      boost (2 * ζ) = lightconeBasis *
        diagonal ![Real.exp (2 * ζ), 1, 1, Real.exp (-(2 * ζ))] * lightconeBasisInv := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.mul_one, boost_mul, two_mul]
  · rw [boost, sectorScale_lightcone]
    have hdiag : lightconeWeights (boostWeights (2 * ζ)) =
        ![Real.exp (2 * ζ), 1, 1, Real.exp (-(2 * ζ))] := by
      funext i
      fin_cases i <;> simp [lightconeWeights, boostWeights, sectorGrade]
    rw [hdiag]

/-- Two-sided unscaling cancels a 4×4 boost on any kernel `S`. -/
theorem boost_unscale_cancel (ζ : ℝ) (S : Matrix (Fin 4) (Fin 4) ℝ) :
    boost (-ζ) * (boost ζ * S * boost ζ) * boost (-ζ) = S := by
  calc
    boost (-ζ) * (boost ζ * S * boost ζ) * boost (-ζ)
        = (boost (-ζ) * boost ζ) * S * (boost ζ * boost (-ζ)) := by
          simp only [Matrix.mul_assoc]
    _ = boost 0 * S * boost 0 := by rw [boost_mul, boost_mul, neg_add_cancel, add_neg_cancel]
    _ = S := by
      have hb0 : boostWeights 0 = fun _ => 1 := by
        funext i
        simp [boostWeights]
      have h0 : boost 0 = 1 := by
        rw [boost, hb0, sectorScale_one]
      rw [h0, Matrix.one_mul, Matrix.mul_one]

/-- Noncommutativity witness on this carrier: the null-sector projector `P₁` does not
commute with the transverse boost `K₁`, so `K₁` mixes sectors. -/
theorem P1_K1_noncommutative : P1 * K1 ≠ K1 * P1 := by
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 0 1) h
  simp [P1, K1, Matrix.mul_apply, Fin.sum_univ_four] at h01

section DiagonalOverlapScaling

variable {ι R : Type*} [Fintype ι] [DecidableEq ι]

/-- Determinant scaling under arbitrary two-sided diagonal equilibration `D_L S D_R`. -/
theorem det_two_sided_diagonal_scaling [CommRing R]
    (dL dR : ι → R) (S : Matrix ι ι R) :
    (diagonal dL * S * diagonal dR).det =
      (∏ i, dL i) * S.det * (∏ j, dR j) := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]

/-- Exact boost-cancellation identity for any single-sector `A × A` overlap block
`S^(±) = D_± S^(0) D_±` with exponential rapidity weights `exp (c · ζ i)`. -/
theorem diagonal_exp_boost_cancel (c : ℝ) (ζ : ι → ℝ) (S₀ : Matrix ι ι ℝ) :
    diagonal (fun i => Real.exp (-(c * ζ i))) *
        (diagonal (fun i => Real.exp (c * ζ i)) * S₀ *
          diagonal (fun j => Real.exp (c * ζ j))) *
        diagonal (fun j => Real.exp (-(c * ζ j))) = S₀ := by
  ext i j
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
  have hi : Real.exp (-(c * ζ i)) * Real.exp (c * ζ i) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hj : Real.exp (c * ζ j) * Real.exp (-(c * ζ j)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc
    Real.exp (-(c * ζ i)) * (Real.exp (c * ζ i) * S₀ i j * Real.exp (c * ζ j)) *
        Real.exp (-(c * ζ j))
        = (Real.exp (-(c * ζ i)) * Real.exp (c * ζ i)) * S₀ i j *
            (Real.exp (c * ζ j) * Real.exp (-(c * ζ j))) := by ring
    _ = S₀ i j := by rw [hi, hj, one_mul, mul_one]

end DiagonalOverlapScaling

end InfoGeometry.Canonical.RelativisticFMDThreeSectorOverlap
