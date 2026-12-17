/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.OperatorAlgebra.PeirceSpine.Basic
import InfoGeometry.Thermodynamics.FiniteEntropyLeaves
import Mathlib.Algebra.Group.Semiconj.Units
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Matrix

/-!
# Spectral invariants and the distinction between orbits and levels

For Hermitian matrices the characteristic polynomial classifies unitary
orbits. Entropy alone fails even on positive semidefinite trace-one states.
On the full real matrix algebra every continuous similarity invariant takes
its value at zero on the entire upper Peirce corner of any idempotent.
-/

noncomputable section

namespace InfoGeometry.Geometry.SpectralOrbit

open Matrix
open InfoGeometry.OperatorAlgebra.PeirceSpine
open InfoGeometry.Thermodynamics.FiniteEntropyLeaves

section Spectrum

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
local notation "Mat" => Matrix n n 𝕜

theorem charpoly_conjugate (U V A : Mat) (hVU : V * U = 1) :
    (conjugate U V A).charpoly = A.charpoly := by
  rw [conjugate, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hVU, Matrix.one_mul]

theorem trace_conjugate_pow (U V A : Mat) (hUV : U * V = 1) (hVU : V * U = 1) (k : ℕ) :
    ((conjugate U V A) ^ k).trace = (A ^ k).trace := by
  have hp : (conjugate U V A) ^ k = conjugate U V (A ^ k) :=
    (⟨U, V, hUV, hVU⟩ : Matˣ).conj_pow A k
  rw [hp]
  exact trace_conjugate U V _ hVU

/-- The spectral theorem constructs the conjugating unitary, even with
repeated eigenvalues. For real matrices this is orthogonal conjugacy. -/
theorem charpoly_eq_iff_unitary {A B : Mat} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    A.charpoly = B.charpoly ↔
      ∃ U : unitary Mat, B = conjugate (U : Mat) (star (U : Mat)) A := by
  constructor
  · intro h
    have he := (hA.eigenvalues_eq_eigenvalues_iff hB).mpr h
    refine ⟨hB.eigenvectorUnitary * star hA.eigenvectorUnitary, ?_⟩
    change B = Unitary.conjStarAlgAut 𝕜 Mat
      (hB.eigenvectorUnitary * star hA.eigenvectorUnitary) A
    rw [Unitary.conjStarAlgAut_mul_apply, hA.conjStarAlgAut_star_eigenvectorUnitary, he]
    exact hB.spectral_theorem
  · rintro ⟨U, rfl⟩
    exact (charpoly_conjugate _ _ _ (Unitary.coe_star_mul_self U)).symm

/-- The spectral entropy formula, interpreted as von Neumann entropy only
on density matrices. Roots are counted with multiplicity, including zeros. -/
def spectralEntropy (A : Mat) : ℝ :=
  (A.charpoly.roots.map (Real.negMulLog ∘ RCLike.re)).sum

theorem spectralEntropy_eq_sum {A : Mat} (hA : A.IsHermitian) :
    spectralEntropy A = ∑ i, Real.negMulLog (hA.eigenvalues i) := by
  rw [spectralEntropy, hA.roots_charpoly_eq_eigenvalues]
  simp

theorem conjugate_maps_entropy_leaf (U V : Mat) (hVU : V * U = 1) (c : ℝ) :
    Set.MapsTo (conjugate U V) (entropyLeaf spectralEntropy c) (entropyLeaf spectralEntropy c) := by
  apply entropy_preserving_maps_leaf
  intro A
  rw [spectralEntropy, spectralEntropy, charpoly_conjugate U V A hVU]

theorem spectralEntropy_diagonal (p : n → ℝ) :
    spectralEntropy (diagonal p) = ∑ i, Real.negMulLog (p i) := by
  rw [spectralEntropy, Matrix.charpoly_diagonal, Polynomial.roots_prod]
  · simp
  · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]

end Spectrum

/-- The two spectra have entropy log 4 and purities 1/4 and 5/16.
Thus even on density matrices a single entropy level contains distinct orbits. -/
theorem equal_entropy_distinct_purities :
    ∃ A B : Matrix (Fin 5) (Fin 5) ℝ,
      A.PosSemidef ∧ B.PosSemidef ∧ A.trace = 1 ∧ B.trace = 1 ∧
      spectralEntropy A = spectralEntropy B ∧
      (A ^ 2).trace ≠ (B ^ 2).trace ∧
      ¬ ∃ U V, U * V = 1 ∧ V * U = 1 ∧ B = conjugate U V A := by
  let p : Fin 5 → ℝ := ![1/4, 1/4, 1/4, 1/4, 0]
  let q : Fin 5 → ℝ := ![1/2, 1/8, 1/8, 1/8, 1/8]
  have hd : ((diagonal p) ^ 2).trace ≠ ((diagonal q) ^ 2).trace := by
    norm_num [pow_two, p, q, Fin.sum_univ_succ]
  refine ⟨diagonal p, diagonal q, ?_, ?_, ?_, ?_, ?_, hd, ?_⟩
  · apply Matrix.PosSemidef.diagonal
    intro i
    fin_cases i <;> norm_num [p]
  · apply Matrix.PosSemidef.diagonal
    intro i
    fin_cases i <;> norm_num [q]
  · norm_num [p, Fin.sum_univ_succ]
  · norm_num [q, Fin.sum_univ_succ]
  · have h4 : Real.log (1 / 4) = 2 * Real.log (1 / 2) := by
      rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.log_pow]
      norm_num
    have h8 : Real.log (1 / 8) = 3 * Real.log (1 / 2) := by
      rw [show (1 / 8 : ℝ) = (1 / 2 : ℝ) ^ 3 by norm_num, Real.log_pow]
      norm_num
    rw [spectralEntropy_diagonal, spectralEntropy_diagonal]
    norm_num [p, q, Fin.sum_univ_succ, Real.negMulLog_def, h4, h8]
    ring
  · rintro ⟨U, V, hUV, hVU, he⟩
    apply hd
    rw [he, trace_conjugate_pow U V _ hUV hVU]

section Peirce

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "M" => Matrix n n ℝ

/-- The two blocks are scaled independently of a choice of basis. -/
def stretch (P : M) (t : ℝ) : M := t • P + (1 - P)

theorem stretch_inverse {P : M} (hP : P * P = P) {s t : ℝ} (hst : s * t = 1) :
    stretch P s * stretch P t = 1 := by
  have hpq : P * (1 - P) = 0 := by rw [mul_sub, mul_one, hP, sub_self]
  have hqp : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hP, sub_self]
  have hqq : (1 - P) * (1 - P) = 1 - P := by rw [sub_mul, one_mul, hpq, sub_zero]
  simp only [stretch, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, hP, hpq, hqp,
    hqq, smul_smul, show t * s = 1 by rw [mul_comm, hst], smul_zero, one_smul, add_zero, zero_add]
  abel

theorem stretch_conePlus {P : M} (hP : P * P = P) (A : M) (s t : ℝ) :
    conjugate (stretch P s) (stretch P t) (conePlus P A) = s • conePlus P A := by
  simp only [conjugate, stretch, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul,
    sub_mul, mul_sub, one_mul, mul_one, P_mul_conePlus hP, conePlus_mul_P hP,
    sub_self, sub_zero, smul_zero, zero_add, add_zero]

/-- Every nonzero rescaling is a similarity. Continuity fills in t = 0. -/
theorem continuous_invariant_conePlus {P : M} (hP : P * P = P) (A : M)
    (f : M → ℝ) (hf : Continuous f)
    (hi : ∀ U V : M, U * V = 1 → V * U = 1 → ∀ B, f (conjugate U V B) = f B) :
    f (conePlus P A) = f 0 := by
  have he : Set.EqOn (fun t : ℝ => f (t • conePlus P A))
      (fun _ => f (conePlus P A)) ({0}ᶜ : Set ℝ) := by
    intro t ht
    change t ≠ 0 at ht
    have hu := hi (stretch P t) (stretch P t⁻¹) (stretch_inverse hP (mul_inv_cancel₀ ht))
      (stretch_inverse hP (inv_mul_cancel₀ ht)) (conePlus P A)
    rw [stretch_conePlus hP] at hu
    exact hu
  have hc : Continuous (fun t : ℝ => f (t • conePlus P A)) :=
    hf.comp (continuous_id.smul continuous_const)
  simpa using (he.closure hc continuous_const (dense_compl_singleton (0 : ℝ) 0)).symm

end Peirce

local notation "M₂" => Matrix (Fin 2) (Fin 2) ℝ

/-- A generator of the strictly upper triangular corner. -/
def N : M₂ := !![0, 1; 0, 0]

theorem N_ne_zero : N ≠ 0 := by
  intro h
  have := congrArg (fun A : M₂ => A 0 1) h
  norm_num [N] at this

theorem N_sq : N ^ 2 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [N, pow_two, Matrix.mul_apply, Fin.sum_univ_two]

theorem N_trace_pow (k : ℕ) : (N ^ (k + 1)).trace = 0 := by
  cases k with
  | zero => norm_num [N, Matrix.trace, Fin.sum_univ_two]
  | succ k =>
    change (N ^ (k + 2)).trace = 0
    rw [pow_add, N_sq, mul_zero, trace_zero]

theorem N_charpoly : N.charpoly = (0 : M₂).charpoly := by
  rw [Matrix.charpoly_fin_two, Matrix.charpoly_fin_two]
  norm_num [N, Matrix.trace, Matrix.det_fin_two, Fin.sum_univ_two]

theorem N_not_similar_zero (U V : M₂) (hVU : V * U = 1) : conjugate U V N ≠ 0 := by
  intro he
  have h := congrArg (fun A : M₂ => V * A * U) he
  change V * (U * N * V) * U = V * 0 * U at h
  rw [← mul_assoc V (U * N) V, ← mul_assoc V U N, hVU, one_mul,
    mul_assoc N V U, hVU, mul_one, mul_zero, zero_mul] at h
  exact N_ne_zero h

theorem continuous_invariant_N (f : M₂ → ℝ) (hf : Continuous f)
    (hi : ∀ U V : M₂, U * V = 1 → V * U = 1 → ∀ B, f (conjugate U V B) = f B) :
    f N = f 0 := by
  let P : M₂ := !![1, 0; 0, 0]
  have hP : P * P = P := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [P, Matrix.mul_apply, Fin.sum_univ_two]
  have he : conePlus P N = N := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [P, N, conePlus, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]
  simpa only [he] using continuous_invariant_conePlus hP N f hf hi

end InfoGeometry.Geometry.SpectralOrbit
