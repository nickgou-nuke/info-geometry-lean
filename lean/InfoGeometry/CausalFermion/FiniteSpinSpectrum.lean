/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.CausalFermion.FiniteSpinSpace
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Rank

set_option autoImplicit false

/-!
# Algebraic spectrum on finite CFS range carriers

This module takes characteristic roots of the actual finite-dimensional
endomorphism on a local-correlation range. Roots are counted with algebraic
multiplicity. The range dimension is bounded by the evaluation carrier, so a
zero-padded list of any larger target length can be constructed. This remains
a finite complex-matrix statement; it does not identify this range-compressed
closed chain with the full `S`-carrier chain from `FiniteComplexKernel`.
-/

noncomputable section

namespace InfoGeometry.CausalFermion

open Polynomial

/-- Characteristic roots of a finite-dimensional complex-linear endomorphism,
with algebraic multiplicity. -/
def linearMapAlgebraicSpectrum {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (T : V →ₗ[ℂ] V) : Multiset ℂ :=
  T.charpoly.roots

/-- The characteristic-root multiset has one root per dimension, counting
algebraic multiplicity. -/
theorem linearMapAlgebraicSpectrum_card {V : Type*} [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] (T : V →ₗ[ℂ] V) :
    (linearMapAlgebraicSpectrum T).card = Module.finrank ℂ V := by
  have hs : T.charpoly.Splits := IsAlgClosed.splits _
  have hc : T.charpoly.roots.card = T.charpoly.natDegree :=
    Polynomial.splits_iff_card_roots.mp hs
  rw [LinearMap.charpoly_natDegree] at hc
  exact hc

/-- For a matrix endomorphism, the generic linear-map spectrum is exactly the
existing matrix spectrum; `Matrix.charpoly_mulVecLin` supplies the carrier
identification without changing root multiplicities. -/
theorem linearMapAlgebraicSpectrum_mulVecLin {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℂ) :
    linearMapAlgebraicSpectrum A.mulVecLin = algebraicSpectrum A := by
  simp [linearMapAlgebraicSpectrum, algebraicSpectrum]

/-- Characteristic roots padded by zeros to a chosen finite length. -/
def linearMapAlgebraicSpectrumPadded {V : Type*} [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] (N : ℕ) (T : V →ₗ[ℂ] V) :
    Multiset ℂ :=
  linearMapAlgebraicSpectrum T +
    Multiset.replicate (N - Module.finrank ℂ V) (0 : ℂ)

/-- If the target length bounds the carrier dimension, zero padding has exactly
that length. -/
theorem linearMapAlgebraicSpectrumPadded_card {V : Type*} [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] (N : ℕ) (T : V →ₗ[ℂ] V)
    (hN : Module.finrank ℂ V ≤ N) :
    (linearMapAlgebraicSpectrumPadded N T).card = N := by
  simp only [linearMapAlgebraicSpectrumPadded, Multiset.card_add,
    linearMapAlgebraicSpectrum_card, Multiset.card_replicate]
  exact (Nat.add_comm _ _).trans (Nat.sub_add_cancel hN)

/-- The finite evaluation spin space has dimension at most the number of
evaluation rows. The factorization through `S` is `(-(Eᴴ η)) E`. -/
theorem finiteEvaluationSpinSpace_finrank_le_card
    {S H : Type*} [Fintype S] [DecidableEq S]
    [Fintype H] [DecidableEq H]
    (η : Matrix S S ℂ) (E : Matrix S H ℂ) :
    Module.finrank ℂ (finiteEvaluationSpinSpace η E) ≤ Fintype.card S := by
  let L : Matrix H S ℂ := -(Matrix.conjTranspose E * η)
  have hfactor : complexLocalCorrelation η E = L * E := by
    simp [L, complexLocalCorrelation, Matrix.mul_assoc]
  have hrank : (complexLocalCorrelation η E).rank =
      Module.finrank ℂ (finiteEvaluationSpinSpace η E) := by
    exact (complexLocalCorrelation η E).rank_eq_finrank_range_toLin
      (EuclideanSpace.basisFun H ℂ).toBasis
      (EuclideanSpace.basisFun H ℂ).toBasis
  rw [← hrank, hfactor]
  exact (Matrix.rank_mul_le_left L E).trans (Matrix.rank_le_card_width L)

/-- Algebraic spectrum of the intrinsic closed chain acting on the actual
range of the `E` local-correlation operator. -/
def finiteEvaluationClosedChainSpectrum {S H : Type*}
    [Fintype S] [DecidableEq S] [Fintype H] [DecidableEq H]
    (η : Matrix S S ℂ) (E F : Matrix S H ℂ) : Multiset ℂ :=
  linearMapAlgebraicSpectrum
    (finiteEvaluationClosedChain η E F).toLinearMap

/-- The intrinsic closed-chain root multiset has cardinality equal to the
actual local-correlation range dimension. -/
theorem finiteEvaluationClosedChainSpectrum_card {S H : Type*}
    [Fintype S] [DecidableEq S] [Fintype H] [DecidableEq H]
    (η : Matrix S S ℂ) (E F : Matrix S H ℂ) :
    (finiteEvaluationClosedChainSpectrum η E F).card =
      Module.finrank ℂ (finiteEvaluationSpinSpace η E) := by
  exact linearMapAlgebraicSpectrum_card _

/-- The intrinsic closed-chain roots with zeros appended to length `N`.
The caller supplies the target length; the required rank bound is a theorem
hypothesis of the cardinality result below. -/
def finiteEvaluationClosedChainPaddedSpectrum {S H : Type*} (N : ℕ)
    [Fintype S] [DecidableEq S] [Fintype H] [DecidableEq H]
    (η : Matrix S S ℂ) (E F : Matrix S H ℂ) : Multiset ℂ :=
  linearMapAlgebraicSpectrumPadded N
    (finiteEvaluationClosedChain η E F).toLinearMap

/-- Under the actual finite evaluation rank bound, the intrinsic spectrum can
be padded to any target length at least `card S`. -/
theorem finiteEvaluationClosedChainPaddedSpectrum_card {S H : Type*}
    (N : ℕ) [Fintype S] [DecidableEq S] [Fintype H] [DecidableEq H]
    (η : Matrix S S ℂ) (E F : Matrix S H ℂ)
    (hS : Fintype.card S ≤ N) :
    (finiteEvaluationClosedChainPaddedSpectrum N η E F).card = N := by
  apply linearMapAlgebraicSpectrumPadded_card
  calc
    Module.finrank ℂ (finiteEvaluationSpinSpace η E) ≤ Fintype.card S :=
      finiteEvaluationSpinSpace_finrank_le_card η E
    _ ≤ N := hS

/-- For the usual finite spin index `Fin (2*n)`, the intrinsic closed-chain
roots can be extended by zeros to the standard length `2*n`. -/
theorem finiteEvaluationClosedChainPaddedSpectrum_card_two_mul
    {n : ℕ} {H : Type*} [Fintype H] [DecidableEq H]
    (η : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ)
    (E F : Matrix (Fin (2 * n)) H ℂ) :
    (finiteEvaluationClosedChainPaddedSpectrum (2 * n) η E F).card = 2 * n := by
  exact finiteEvaluationClosedChainPaddedSpectrum_card (N := 2 * n) η E F
    (by simp)

end InfoGeometry.CausalFermion
