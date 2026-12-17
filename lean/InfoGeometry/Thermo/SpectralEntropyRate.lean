/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Geometry.SpectralOrbit
import InfoGeometry.Thermo.EntropyTransversality
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Spectral entropy in a moving real eigenbasis

A differentiable diagonalization is supplied. The derivative of the frame
contributes a commutator. The eigenvalue derivative accounts for the entire
entropy rate. Repeated eigenvalues are allowed. The logarithmic derivative
is used only at a positive spectrum.
-/

noncomputable section

namespace InfoGeometry.Thermo.SpectralEntropyRate

open Matrix
open scoped Matrix.Norms.Operator
open InfoGeometry.Physics InfoGeometry.Geometry.SpectralOrbit
open InfoGeometry.Thermodynamics.FiniteEntropyLeaves
open InfoGeometry.Thermo.EntropyTransversality

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℝ

theorem conjugate_mul {U V : Mat} (h : V * U = 1) (D E : Mat) :
    conjugate U V D * conjugate U V E = conjugate U V (D * E) := by
  simp only [conjugate, mul_assoc]
  rw [← mul_assoc V U, h, one_mul]

/-- The trace representative of the entropy differential in the moving frame. -/
def weight (U V : Mat) (p : n → ℝ) : Mat :=
  conjugate U V (diagonal (fun i => -Real.log (p i) - 1))

theorem weight_commutes {U V : Mat} (h : V * U = 1) (p : n → ℝ) :
    Commute (weight U V p) (conjugate U V (diagonal p)) := by
  unfold weight Commute SemiconjBy
  rw [conjugate_mul h, conjugate_mul h, (Matrix.commute_diagonal _ p).eq]

/-- Differentiate the frame without assuming that it commutes with its derivative. -/
theorem moving_frame {U V : ℝ → Mat} {U' V' : Mat} {t : ℝ}
    (hu : HasDerivAt U U' t) (hv : HasDerivAt V V' t)
    (huv : ∀ s, U s * V s = 1) (hvu : ∀ s, V s * U s = 1)
    {D : ℝ → Mat} {D' : Mat} (hd : HasDerivAt D D' t) :
    HasDerivAt (fun s => conjugate (U s) (V s) (D s))
      (commutatorActionNative (U' * V t) (conjugate (U t) (V t) (D t)) +
        conjugate (U t) (V t) D') t := by
  have hi := hv.mul hu
  rw [show V * U = fun _ => (1 : Mat) from funext hvu] at hi
  have hz := hi.unique (hasDerivAt_const t (1 : Mat))
  have hinv : V' = -(V t * U' * V t) := by
    have he := congrArg (fun X : Mat => X * V t) (eq_neg_of_add_eq_zero_left hz)
    simpa only [mul_assoc, huv, mul_one, neg_mul] using he
  have h := (hu.mul hd).mul hv
  change HasDerivAt (fun s => conjugate (U s) (V s) (D s))
    ((U' * D t + U t * D') * V t + U t * D t * V') t at h
  rw [hinv, add_mul, mul_neg, add_right_comm, ← sub_eq_add_neg] at h
  change HasDerivAt _ ((U' * V t) * (U t * D t * V t) -
      (U t * D t * V t) * (U' * V t) + U t * D' * V t) t
  simp only [mul_assoc] at h ⊢
  rw [← mul_assoc (V t) (U t), hvu, one_mul]
  exact h

/-- A chain rule for a given matrix path, with the full velocity in the trace. -/
theorem hasDerivAt_entropy {U V : ℝ → Mat} {U' V' A' : Mat} {t : ℝ}
    (hu : HasDerivAt U U' t) (hv : HasDerivAt V V' t)
    (huv : ∀ s, U s * V s = 1) (hvu : ∀ s, V s * U s = 1)
    {p : ℝ → n → ℝ} {v : n → ℝ} (hp : HasDerivAt p v t) (hpos : ∀ i, 0 < p t i)
    (ha : HasDerivAt (fun s => conjugate (U s) (V s) (diagonal (p s))) A' t) :
    HasDerivAt (fun s => spectralEntropy (conjugate (U s) (V s) (diagonal (p s))))
      (traceCovector (weight (U t) (V t) (p t)) A') t := by
  have hd : HasDerivAt (fun s => diagonal (p s)) (diagonal v) t :=
    (diagonalLinearMap n ℝ ℝ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hp
  rw [ha.unique (moving_frame hu hv huv hvu hd), map_add,
    (annihilates_commutators_iff _ _).mpr (weight_commutes (hvu t) (p t)), zero_add]
  have hs (s : ℝ) : spectralEntropy (conjugate (U s) (V s) (diagonal (p s))) =
      ∑ i, Real.negMulLog (p s i) := by
    rw [← spectralEntropy_diagonal, spectralEntropy, spectralEntropy,
      charpoly_conjugate _ _ _ (hvu s)]
  simp_rw [hs]
  change HasDerivAt _ (Matrix.trace (weight (U t) (V t) (p t) *
    conjugate (U t) (V t) (diagonal v))) t
  rw [weight, conjugate_mul (hvu t), trace_conjugate _ _ _ (hvu t),
    Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  apply HasDerivAt.fun_sum
  intro i _
  simpa only [Function.comp_def] using
    (Real.hasDerivAt_negMulLog (hpos i).ne').comp t (h := fun s => p s i) (hasDerivAt_pi.mp hp i)

/-- When the actual velocity follows the metriplectic equation, the
entropy derivative is positive precisely outside the commutator tangent. -/
theorem entropy_deriv_pos_iff {U V : ℝ → Mat} {U' V' : Mat} {t : ℝ}
    (hu : HasDerivAt U U' t) (hv : HasDerivAt V V' t)
    (huv : ∀ s, U s * V s = 1) (hvu : ∀ s, V s * U s = 1)
    {p : ℝ → n → ℝ} {v : n → ℝ} (hp : HasDerivAt p v t) (hpos : ∀ i, 0 < p t i)
    (H : Mat) (M : Module.Dual ℝ Mat →ₗ[ℝ] Mat)
    (hsym : ∀ α β : Module.Dual ℝ Mat, α (M β) = β (M α))
    (hM : ∀ α : Module.Dual ℝ Mat, 0 ≤ α (M α)) :
    let A := fun s => conjugate (U s) (V s) (diagonal (p s))
    let G := weight (U t) (V t) (p t)
    HasDerivAt A (velocity (A t) H G M) t →
    (0 < deriv (fun s => spectralEntropy (A s)) t ↔
      ¬ ∃ K, deriv A t = commutatorActionNative K (A t)) := by
  intro A G ha
  have he : deriv (fun s => spectralEntropy (A s)) t =
      traceCovector G (velocity (A t) H G M) :=
    (hasDerivAt_entropy hu hv huv hvu hp hpos ha).deriv
  have hd : deriv A t = velocity (A t) H G M := ha.deriv
  rw [he]
  refine (production_pos_iff_transverse (A t) H G M hsym hM
    (weight_commutes (hvu t) (p t))).trans ?_
  exact not_congr (exists_congr fun _ =>
    ⟨fun h => hd.trans h, fun h => hd.symm.trans h⟩)

end InfoGeometry.Thermo.SpectralEntropyRate
