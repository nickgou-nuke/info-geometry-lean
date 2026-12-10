/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Tactic.Ring
import InfoGeometry.Algebra.FiniteSpinAlgebra
set_option autoImplicit false

/-!
# Finite Weyl Coordinates for Chiral Spinors and Soldering

This module formalizes the finite source/sink algebra and an explicit Weyl-coordinate
matrix realization of the Minkowski anticommutator on `Fin 2 ⊕ Fin 2`. The intake's
Clifford-algebra factorization and wider Dirac/Fierz/soldering claims are separate
proof targets and are not established here. This module does not construct a real
spinor structure or prove a classification of Majorana-Weyl modules.

The matrix calculation proves `{γ^μ, γ^ν} = 2 η^{μν} I`. That identity alone does
not construct the universal Clifford-algebra homomorphism or imply the stated
bilinear identities. Related existing owners should be reused for those targets.
-/

namespace ChiralSpinSoldering

open Matrix
local notation "sigmaPlus" => InfoGeometry.Algebra.FiniteSpin.J_plus
local notation "sigmaMinus" => InfoGeometry.Algebra.FiniteSpin.J_minus

/-- ## Part 1: Sources/Sinks (`σ±`), Number Projectors (`N±`), & Cartan `𝔰𝔩₂` Charges -/

def numPlus    : Matrix (Fin 2) (Fin 2) ℂ := sigmaPlus * sigmaMinus
def numMinus   : Matrix (Fin 2) (Fin 2) ℂ := sigmaMinus * sigmaPlus
def cartanH    : Matrix (Fin 2) (Fin 2) ℂ := numPlus - numMinus

theorem sources_sinks_CAR_and_sl2 :
    sigmaPlus * sigmaPlus = 0 ∧
    sigmaMinus * sigmaMinus = 0 ∧
    sigmaPlus * sigmaMinus + sigmaMinus * sigmaPlus = 1 ∧
    numPlus * numPlus = numPlus ∧
    numMinus * numMinus = numMinus ∧
    numPlus * numMinus = 0 ∧
    numPlus + numMinus = 1 ∧
    cartanH * sigmaPlus - sigmaPlus * cartanH = (2 : ℂ) • sigmaPlus ∧
    cartanH * sigmaMinus - sigmaMinus * cartanH = (-2 : ℂ) • sigmaMinus ∧
    sigmaPlus * sigmaMinus - sigmaMinus * sigmaPlus = cartanH ∧
    sigmaMinus = sigmaPlusᴴ ∧ sigmaPlus * sigmaMinus ≠ sigmaMinus * sigmaPlus := by
  have hcore :
      sigmaPlus * sigmaPlus = 0 ∧
      sigmaMinus * sigmaMinus = 0 ∧
      sigmaPlus * sigmaMinus + sigmaMinus * sigmaPlus = 1 ∧
      numPlus * numPlus = numPlus ∧
      numMinus * numMinus = numMinus ∧
      numPlus * numMinus = 0 ∧
      numPlus + numMinus = 1 ∧
      cartanH * sigmaPlus - sigmaPlus * cartanH = (2 : ℂ) • sigmaPlus ∧
      cartanH * sigmaMinus - sigmaMinus * cartanH = (-2 : ℂ) • sigmaMinus ∧
      sigmaPlus * sigmaMinus - sigmaMinus * sigmaPlus = cartanH := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (ext i j; fin_cases i <;> fin_cases j <;>
        simp [numPlus, numMinus, cartanH, InfoGeometry.Algebra.FiniteSpin.J_plus,
          InfoGeometry.Algebra.FiniteSpin.J_minus, Matrix.mul_apply, Fin.sum_univ_two] <;> ring)
  rcases hcore with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  have hstar : sigmaMinus = sigmaPlusᴴ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [InfoGeometry.Algebra.FiniteSpin.J_plus,
        InfoGeometry.Algebra.FiniteSpin.J_minus, Matrix.conjTranspose_apply]
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hstar,
    InfoGeometry.Algebra.FiniteSpin.j_plus_j_minus_ne⟩

/-! ## Part 2: Soldering Matrices (`σ^μ, σ̄^μ`), Weyl `γ^μ`, and Metric `η^{μν}` -/

def pauli : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => !![1, 0; 0, 1]
  | 1 => !![0, 1; 1, 0]
  | 2 => !![0, -Complex.I; Complex.I, 0]
  | 3 => !![1, 0; 0, -1]

def pauliBar : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => !![1, 0; 0, 1]
  | 1 => !![0, -1; -1, 0]
  | 2 => !![0, Complex.I; -Complex.I, 0]
  | 3 => !![-1, 0; 0, 1]

def minkEta (μ ν : Fin 4) : ℂ :=
  if μ = ν then (if μ = 0 then 1 else -1) else 0

lemma pauli_herm (μ : Fin 4) : (pauli μ)ᴴ = pauli μ := by
  fin_cases μ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauli, Matrix.conjTranspose_apply]

lemma pauliBar_herm (μ : Fin 4) : (pauliBar μ)ᴴ = pauliBar μ := by
  fin_cases μ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauliBar, Matrix.conjTranspose_apply]

theorem pauli_soldering_anticomm (μ ν : Fin 4) :
    pauli μ * pauliBar ν + pauli ν * pauliBar μ = (2 * minkEta μ ν) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
    pauliBar μ * pauli ν + pauliBar ν * pauli μ = (2 * minkEta μ ν) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  constructor <;>
  (fin_cases μ <;> fin_cases ν <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauli, pauliBar, minkEta, Complex.I_mul_I] <;>
    try norm_num)

/-- Weyl chiral gamma matrices `γ^μ = [[0, σ^μ], [σ̄^μ, 0]]` on `Fin 2 ⊕ Fin 2`. -/
def gamma (μ : Fin 4) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  Matrix.fromBlocks 0 (pauli μ) (pauliBar μ) 0

/-- **Emergent Minkowski Metric from Anticommutators:** `{γ^μ, γ^ν} = 2 η^{μν} I₄`. -/
theorem gamma_minkowski_anticomm (μ ν : Fin 4) :
    gamma μ * gamma ν + gamma ν * gamma μ =
      (2 * minkEta μ ν) • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) := by
  unfold gamma
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  rcases pauli_soldering_anticomm μ ν with ⟨h1, h2⟩
  rw [h1, h2, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, smul_zero]

end ChiralSpinSoldering
