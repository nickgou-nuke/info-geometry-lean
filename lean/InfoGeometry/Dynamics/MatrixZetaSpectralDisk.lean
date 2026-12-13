import Mathlib.Tactic
import InfoGeometry.Dynamics.DynamicalZetaFunction
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Spectral-Disk Matrix Zeta Identity and Counterexample to Trace-Bound Premise

Audits and repairs `DynamicalZetaFunction.matrix_zeta_identity_prop`:

1. `trace_radius_counterexample`: exhibits `M = !![(2 : ℂ), 0; 0, -2]` and
   `z = 1 / 2` satisfying `‖z‖ < 1 / max 1 ‖M.trace‖` while `det (1 - z • M) = 0 ≠ exp _`.
2. `det_one_sub_smul_fin2`: `det (1 - z • M) = 1 - z * tr M + z^2 * det M`.
3. `trace_pow_eq_sum_roots`: `tr (M ^ k) = λ₁ ^ k + λ₂ ^ k` via 2×2 Cayley--Hamilton.
4. `det_one_sub_smul_eq_exp_neg_tsum_trace`: proved replacement under the genuine
   spectral-disk condition `‖z * λ₁‖ < 1` and `‖z * λ₂‖ < 1`.
-/

noncomputable section

namespace InfoGeometry.Dynamics.MatrixZetaSpectralDisk

open InfoGeometry.Dynamics.DynamicalZetaFunction

section Counterexample

private def counterM : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(2 : ℂ), 0; 0, -2]

/-- The repository's original trace-only radius `‖z‖ < 1 / max 1 ‖tr L‖`
is insufficient for `det (I - z L) = exp (-∑ z^k / k * tr (L^k))`:
traceless `!![2, 0; 0, -2]` at `z = 1/2` satisfies the radius bound yet has `det = 0`. -/
theorem trace_radius_counterexample :
    ¬ matrix_zeta_identity_prop counterM := by
  intro hprop
  have htrace : counterM.trace = 0 := by
    simp [counterM, Matrix.trace, Fin.sum_univ_two]
  have hz_bound : ‖(1 / 2 : ℂ)‖ < 1 / max 1 ‖counterM.trace‖ := by
    rw [htrace, norm_zero, max_eq_left (by norm_num : (0 : ℝ) ≤ 1), div_one]
    norm_num
  have heq := hprop (1 / 2 : ℂ) hz_bound
  have hdet : ((1 : Matrix (Fin 2) (Fin 2) ℂ) - (1 / 2 : ℂ) • counterM).det = 0 := by
    rw [Matrix.det_fin_two]
    norm_num [counterM]
  rw [hdet] at heq
  exact Complex.exp_ne_zero _ heq.symm

end Counterexample

section SpectralDiskDetZeta

/-- General finite-dimensional reversed characteristic polynomial evaluation:
`M.charpoly.reverse.eval z = det (1 - z • M)` over any `CommRing`. -/
theorem eval_reverse_charpoly {n : Type*} [Fintype n] [DecidableEq n]
    {R : Type*} [CommRing R] (M : Matrix n n R) (z : R) :
    M.charpoly.reverse.eval z = (1 - z • M).det := by
  rw [M.reverse_charpoly, Matrix.charpolyRev, ← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply,
    Matrix.smul_apply, smul_eq_mul, Polynomial.coe_evalRingHom, map_sub]
  split_ifs <;> (simp; ring)

/-- Exact reversed-characteristic-polynomial determinant for any 2×2 matrix over a `CommRing`. -/
theorem det_one_sub_smul_fin2 {R : Type*} [CommRing R]
    (M : Matrix (Fin 2) (Fin 2) R) (z : R) :
    (1 - z • M).det = 1 - z * M.trace + z ^ 2 * M.det := by
  rw [Matrix.det_fin_two, Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.trace, Fin.sum_univ_two, Fin.isValue]
  norm_num
  ring

/-- Direct 2×2 Cayley--Hamilton identity `M^2 = tr(M) • M - det(M) • 1`. -/
theorem cayley_hamilton_fin2 {R : Type*} [CommRing R]
    (M : Matrix (Fin 2) (Fin 2) R) :
    M ^ 2 = M.trace • M - M.det • (1 : Matrix (Fin 2) (Fin 2) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace, Matrix.det_fin_two] <;>
    ring

/-- Power-trace identity `tr (M ^ k) = l₁ ^ k + l₂ ^ k` for characteristic roots `l₁, l₂`
(including repeated / defective Jordan cases). -/
theorem trace_pow_eq_sum_roots (M : Matrix (Fin 2) (Fin 2) ℂ)
    {l₁ l₂ : ℂ} (hsum : l₁ + l₂ = M.trace) (hprod : l₁ * l₂ = M.det) :
    ∀ k : ℕ, (M ^ k).trace = l₁ ^ k + l₂ ^ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simp [Matrix.trace]; norm_num
    | 1 => simpa using hsum.symm
    | m + 2 =>
      have hpow : M ^ (m + 2) = M ^ 2 * M ^ m := by rw [← pow_add, add_comm 2 m]
      rw [hpow, cayley_hamilton_fin2 M, sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul,
        ← pow_succ', Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul]
      rw [ih (m + 1) (by omega), ih m (by omega), ← hsum, ← hprod]
      simp only [smul_eq_mul]
      ring

/-- Spectral-disk matrix zeta determinant identity for arbitrary complex 2×2 matrices:
whenever `‖z * l₁‖ < 1` and `‖z * l₂‖ < 1`,
`det (1 - z • M) = exp (- ∑' k, (z ^ (k + 1) / (k + 1)) * tr (M ^ (k + 1)))`. -/
theorem det_one_sub_smul_eq_exp_neg_tsum_trace (M : Matrix (Fin 2) (Fin 2) ℂ)
    {l₁ l₂ z : ℂ} (hsum : l₁ + l₂ = M.trace) (hprod : l₁ * l₂ = M.det)
    (h₁ : ‖z * l₁‖ < 1) (h₂ : ‖z * l₂‖ < 1) :
    (1 - z • M).det =
      Complex.exp
        (- ∑' k : ℕ, (z ^ (k + 1) / (k + 1 : ℂ)) * (M ^ (k + 1)).trace) := by
  have hs₁ := Complex.hasSum_taylorSeries_neg_log' h₁
  have hs₂ := Complex.hasSum_taylorSeries_neg_log' h₂
  have hadd : HasSum
      (fun k : ℕ =>
        (z ^ (k + 1) / (k + 1 : ℂ)) * (M ^ (k + 1)).trace)
      (-Complex.log (1 - z * l₁) + -Complex.log (1 - z * l₂)) := by
    refine (hs₁.add hs₂).congr_fun fun k => ?_
    rw [trace_pow_eq_sum_roots M hsum hprod (k + 1)]
    rw [mul_pow, mul_pow]
    ring
  rw [hadd.tsum_eq, neg_add, neg_neg, neg_neg, Complex.exp_add]
  have hne₁ : 1 - z * l₁ ≠ 0 := by
    intro h0
    have heq : z * l₁ = 1 := (sub_eq_zero.mp h0).symm
    rw [heq, norm_one] at h₁
    exact lt_irrefl _ h₁
  have hne₂ : 1 - z * l₂ ≠ 0 := by
    intro h0
    have heq : z * l₂ = 1 := (sub_eq_zero.mp h0).symm
    rw [heq, norm_one] at h₂
    exact lt_irrefl _ h₂
  rw [Complex.exp_log hne₁, Complex.exp_log hne₂, det_one_sub_smul_fin2, ← hsum, ← hprod]
  ring

end SpectralDiskDetZeta

end InfoGeometry.Dynamics.MatrixZetaSpectralDisk
