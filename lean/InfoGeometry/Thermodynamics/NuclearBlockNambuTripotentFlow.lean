/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Thermo.RealPhaseSouriauMetriplectic
import InfoGeometry.Canonical.Drazin
import InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare
import InfoGeometry.OperatorAlgebra.TwinWavesLoxodromicBridge
import InfoGeometry.OperatorAlgebra.RealPhaseObservableBracket
import InfoGeometry.Thermodynamics.SouriauNuclearThermodynamicsKernel
import Mathlib.Data.Matrix.Block
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Finite Block-to-Nambu-to-Tripotent Metriplectic Flow

This module proves finite matrix-algebra statements connecting nuclear parity blocks, a
doubled-real Nambu carrier, a `TripotentFrame` grading, and algebraic Souriau--metriplectic
forms. It does not construct a super-Grassmannian as a smooth homogeneous space or identify
the modular surprisal with its intrinsic metric, KKS form, or geodesic flow. The algebraic
inner-conjugacy orbit of a `TripotentFrame` and its stabilizer quotient are developed
separately in `SuperGrassmannian.TripotentFrameHomogeneousOrbit`.

1. **Parity-Block Direct Sum (`blockDirectSum`)**: embeds `β`-indexed nuclear parity blocks
   `(b : β) → Matrix (ι b) (ι b) ℝ` into `Matrix (Σ b, ι b) (Σ b, ι b) ℝ` via
   `Matrix.blockDiagonal'`, preserving blockwise commutators and adjoints.
2. **Nambu Pairing Embedding (`nambuEmbed`)**: embeds single-particle `(h_re, h_im)` and
   antisymmetric pairing `(Δ_re, Δ_im)` into the Nambu particle-hole carrier `m ⊕ m`
   over doubled-real matrices (`TwinWavesLoxodromicBridge.doubledReal`), proving exact
   particle-hole/Krein symmetry `Σ conj(H) Σ = -H`, self-adjointness inside
   `observables J_phase`, and Lie-bracket homomorphism on the single-particle sector.
3. **5-Graded Tripotent `grade0` Embedding (`tripotentEmbed`)**: embeds the Nambu carrier
   into the middle `P₀` block of `TripotentFrame` on `Fin 2 ⊕ NambuIdx ⊕ Fin 2` inside
   doubled-real `Matrix (Fin 2 × TripIdx) (Fin 2 × TripIdx) ℝ` equipped with internal
   anti-involution `J_phase = doubledRealMat 0 1` (`star J_phase = -J_phase`, `J_phase² = -1`,
   distinct from the 5-grading tripotent `F.J = F.Pp - F.Pm` satisfying `F.J³ = F.J`).
   Proves `F.grade0 (tripotentEmbed X) = tripotentEmbed X`, bracket homomorphism, and
   `F.gradeP2 (tripotentEmbed X) = 0` (`H ∈ grade0` strictly distinct from `P₀ ∈ gradeP2`).
4. **Finite Metriplectic Flow (`nuclear_block_nambu_tripotent_metriplectic_flow`)**:
   composes the representation map with `RealPhaseSouriauMetriplectic` and
   `InfoGeometry.Canonical.Drazin.IsDrazinInverse` (`P_core = A * A_D`) for the flow driven
   by the modular Hamiltonian `K(β)` and modular surprisal `-ln R` inside `im(P_core)`:
   - Reversible KKS symplectic skewness, Jacobi identity, and entropy Casimir conservation,
   - Dissipative Onsager symmetry and positive semidefiniteness,
   - Tangent admissibility inside `observables J_phase`,
   - Exact `im(P_core)` confinement with zero leakage into `Q_rad = 1 - P_core`,
   - An expectation derivative, conditional on the supplied `HasDerivAt` hypothesis for the
     density curve.

The file does not prove existence of the density curve, smooth homogeneous-space structure,
nondegeneracy of an orbit 2-form, a Berezinian-Hessian/para-Kähler identification, a group
Maurer--Cartan equation for `R dR`, or convergence of the dissipative evolution to equilibrium.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Thermodynamics.NuclearBlockNambuTripotentFlow

open scoped BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator
open InfoGeometry.OperatorAlgebra.TwinWavesLoxodromicBridge
open InfoGeometry.OperatorAlgebra.RealPhaseObservableBracket
open InfoGeometry.OperatorAlgebra.RealPhaseInnerDerivation
open InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare
open InfoGeometry.Canonical.Drazin
open InfoGeometry.Thermo.RealMatrixGibbs

-- ============================================================================
-- Section 1: Doubled-Real Matrix Carrier & Internal Phase J_phase
-- ============================================================================

section DoubledRealCarrier

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Flatten `TwinWavesLoxodromicBridge.doubledReal A B` into `Matrix (Fin 2 × m) (Fin 2 × m) ℝ`
so it inhabits the `RealPhaseSouriauMetriplectic` matrix carrier directly. -/
def doubledRealMat (A B : Matrix m m ℝ) :
    Matrix (Fin 2 × m) (Fin 2 × m) ℝ :=
  Matrix.of fun p q => doubledReal A B p.1 q.1 p.2 q.2

@[simp] theorem doubledRealMat_apply (A B : Matrix m m ℝ) (i j : Fin 2) (x y : m) :
    doubledRealMat A B (i, x) (j, y) = doubledReal A B i j x y := rfl

/-- Canonical internal anti-involution `J_phase = doubledRealMat 0 1` on the doubled-real
matrix carrier (distinct from the 5-grading tripotent `F.J = F.Pp - F.Pm`). -/
def J_phase : Matrix (Fin 2 × m) (Fin 2 × m) ℝ :=
  doubledRealMat 0 1

theorem doubledRealMat_zero :
    doubledRealMat (0 : Matrix m m ℝ) 0 = 0 := by
  ext ⟨i, x⟩ ⟨j, y⟩
  fin_cases i <;> fin_cases j <;> simp [doubledRealMat, doubledReal]

theorem doubledRealMat_one :
    doubledRealMat (1 : Matrix m m ℝ) 0 = 1 := by
  ext ⟨i, x⟩ ⟨j, y⟩
  fin_cases i <;> fin_cases j <;>
    simp [doubledRealMat, doubledReal, Matrix.one_apply, Prod.ext_iff]

theorem doubledRealMat_add (A₁ B₁ A₂ B₂ : Matrix m m ℝ) :
    doubledRealMat (A₁ + A₂) (B₁ + B₂) = doubledRealMat A₁ B₁ + doubledRealMat A₂ B₂ := by
  ext ⟨i, x⟩ ⟨j, y⟩
  fin_cases i <;> fin_cases j <;> simp [doubledRealMat, doubledReal]; ring

theorem doubledRealMat_sub (A₁ B₁ A₂ B₂ : Matrix m m ℝ) :
    doubledRealMat (A₁ - A₂) (B₁ - B₂) = doubledRealMat A₁ B₁ - doubledRealMat A₂ B₂ := by
  ext ⟨i, x⟩ ⟨j, y⟩
  fin_cases i <;> fin_cases j <;> simp [doubledRealMat, doubledReal]; ring

theorem doubledRealMat_neg (A B : Matrix m m ℝ) :
    doubledRealMat (-A) (-B) = -doubledRealMat A B := by
  ext ⟨i, x⟩ ⟨j, y⟩
  fin_cases i <;> fin_cases j <;> simp [doubledRealMat, doubledReal]

theorem doubledRealMat_smul (r : ℝ) (A B : Matrix m m ℝ) :
    doubledRealMat (r • A) (r • B) = r • doubledRealMat A B := by
  ext ⟨i, x⟩ ⟨j, y⟩
  fin_cases i <;> fin_cases j <;> simp [doubledRealMat, doubledReal]

theorem doubledRealMat_mul (A₁ B₁ A₂ B₂ : Matrix m m ℝ) :
    doubledRealMat A₁ B₁ * doubledRealMat A₂ B₂ =
      doubledRealMat (A₁ * A₂ - B₁ * B₂) (A₁ * B₂ + B₁ * A₂) := by
  ext ⟨i, x⟩ ⟨j, y⟩
  simp only [doubledRealMat_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  have hm := congrFun (congrFun (congrFun (congrFun (doubledReal_mul A₁ B₁ A₂ B₂) i) j) x) y
  simpa [Matrix.mul_apply, Fin.sum_univ_two] using hm

theorem doubledRealMat_star (A B : Matrix m m ℝ) :
    star (doubledRealMat A B) = doubledRealMat (star A) (-star B) := by
  ext ⟨i, x⟩ ⟨j, y⟩
  fin_cases i <;> fin_cases j <;>
    simp [doubledRealMat, doubledReal, Matrix.star_apply]

theorem J_phase_star :
    star (J_phase : Matrix (Fin 2 × m) (Fin 2 × m) ℝ) = -J_phase := by
  unfold J_phase
  rw [doubledRealMat_star, star_zero, star_one, ← doubledRealMat_neg, neg_zero]

theorem J_phase_sq :
    (J_phase : Matrix (Fin 2 × m) (Fin 2 × m) ℝ) * J_phase = -1 := by
  unfold J_phase
  rw [doubledRealMat_mul]
  simp only [zero_mul, one_mul, zero_sub, mul_zero, add_zero]
  rw [← doubledRealMat_one, ← doubledRealMat_neg, neg_zero]

theorem doubledRealMat_comm_J_phase (A B : Matrix m m ℝ) :
    Commute (J_phase : Matrix (Fin 2 × m) (Fin 2 × m) ℝ) (doubledRealMat A B) := by
  unfold Commute SemiconjBy J_phase
  rw [doubledRealMat_mul, doubledRealMat_mul]
  simp

theorem doubledRealMat_isSelfAdjoint_iff (A B : Matrix m m ℝ) :
    IsSelfAdjoint (doubledRealMat A B) ↔ star A = A ∧ star B = -B := by
  change star (doubledRealMat A B) = doubledRealMat A B ↔ star A = A ∧ star B = -B
  rw [doubledRealMat_star]
  constructor
  · intro h
    constructor
    · ext x y
      have h00 := congrFun (congrFun h (0, x)) (0, y)
      simpa [doubledRealMat, doubledReal] using h00
    · ext x y
      have h10 := congrFun (congrFun h (1, x)) (0, y)
      have h10' : (-star B) x y = B x y := by
        simpa [doubledRealMat, doubledReal] using h10
      exact neg_eq_iff_eq_neg.mp h10'
  · rintro ⟨hA, hB⟩
    rw [hA, hB, neg_neg]

theorem doubledRealMat_mem_observables (A B : Matrix m m ℝ)
    (hA : star A = A) (hB : star B = -B) :
    doubledRealMat A B ∈ observables (J_phase : Matrix (Fin 2 × m) (Fin 2 × m) ℝ) :=
  (mem_observables_iff _ _).mpr
    ⟨(doubledRealMat_isSelfAdjoint_iff A B).mpr ⟨hA, hB⟩, doubledRealMat_comm_J_phase A B⟩

/-- Explicit phase Lie bracket on doubled-real operators `Φ(A, B)`:
`-J_phase * [Φ(A₁, B₁), Φ(A₂, B₂)] = Φ([A₁, B₂] + [B₁, A₂], -[A₁, A₂] + [B₁, B₂])`. -/
theorem doubledRealMat_phaseBracket (A₁ B₁ A₂ B₂ : Matrix m m ℝ) :
    phaseBracket (J_phase : Matrix (Fin 2 × m) (Fin 2 × m) ℝ)
        (doubledRealMat A₁ B₁) (doubledRealMat A₂ B₂) =
      doubledRealMat
        ((A₁ * B₂ - B₂ * A₁) + (B₁ * A₂ - A₂ * B₁))
        (-(A₁ * A₂ - A₂ * A₁) + (B₁ * B₂ - B₂ * B₁)) := by
  unfold phaseBracket J_phase
  rw [doubledRealMat_mul, doubledRealMat_mul, ← doubledRealMat_sub, doubledRealMat_mul,
    ← doubledRealMat_neg]
  congr 1 <;> noncomm_ring

end DoubledRealCarrier

-- ============================================================================
-- Section 2: Parity-Block Direct Sum & Nambu Pairing Embedding
-- ============================================================================

/-- Carrier index type for a `β`-indexed family of parity blocks. -/
abbrev BlockIdx (β : Type*) (ι : β → Type*) := Σ b : β, ι b

section BlockAndNambu

/-- Explicit direct-sum embedding of parity-block operators into `Matrix (BlockIdx β ι) (BlockIdx β ι) ℝ`. -/
def blockDirectSum {β : Type*} [DecidableEq β] {ι : β → Type*}
    (M : ∀ b : β, Matrix (ι b) (ι b) ℝ) :
    Matrix (BlockIdx β ι) (BlockIdx β ι) ℝ :=
  Matrix.blockDiagonal' M

/-- Doubled-real parity-block direct sum `Φ(⊕_b re_b, ⊕_b im_b)`. -/
def blockDirectSumDoubled {β : Type*} [Fintype β] [DecidableEq β]
    {ι : β → Type*} [∀ b, Fintype (ι b)] [∀ b, DecidableEq (ι b)]
    (re im : ∀ b : β, Matrix (ι b) (ι b) ℝ) :
    Matrix (Fin 2 × BlockIdx β ι) (Fin 2 × BlockIdx β ι) ℝ :=
  doubledRealMat (blockDirectSum re) (blockDirectSum im)

theorem blockDirectSum_add {β : Type*} [DecidableEq β] {ι : β → Type*}
    (M N : ∀ b : β, Matrix (ι b) (ι b) ℝ) :
    blockDirectSum (fun b => M b + N b) = blockDirectSum M + blockDirectSum N :=
  Matrix.blockDiagonal'_add M N

theorem blockDirectSum_sub {β : Type*} [DecidableEq β] {ι : β → Type*}
    (M N : ∀ b : β, Matrix (ι b) (ι b) ℝ) :
    blockDirectSum (fun b => M b - N b) = blockDirectSum M - blockDirectSum N :=
  Matrix.blockDiagonal'_sub M N

theorem blockDirectSum_mul {β : Type*} [Fintype β] [DecidableEq β]
    {ι : β → Type*} [∀ b, Fintype (ι b)]
    (M N : ∀ b : β, Matrix (ι b) (ι b) ℝ) :
    blockDirectSum (fun b => M b * N b) = blockDirectSum M * blockDirectSum N :=
  Matrix.blockDiagonal'_mul M N

theorem blockDirectSum_star {β : Type*} [DecidableEq β] {ι : β → Type*}
    (M : ∀ b : β, Matrix (ι b) (ι b) ℝ) :
    star (blockDirectSum M) = blockDirectSum (fun b => star (M b)) := by
  unfold blockDirectSum
  change (Matrix.blockDiagonal' M)ᵀ = Matrix.blockDiagonal' fun b => (M b)ᵀ
  exact Matrix.blockDiagonal'_transpose M

theorem blockDirectSumDoubled_mem_observables
    {β : Type*} [Fintype β] [DecidableEq β]
    {ι : β → Type*} [∀ b, Fintype (ι b)] [∀ b, DecidableEq (ι b)]
    (re im : ∀ b : β, Matrix (ι b) (ι b) ℝ)
    (hre : ∀ b, star (re b) = re b) (him : ∀ b, star (im b) = -im b) :
    blockDirectSumDoubled re im ∈
      observables (J_phase : Matrix (Fin 2 × BlockIdx β ι) (Fin 2 × BlockIdx β ι) ℝ) := by
  apply doubledRealMat_mem_observables
  · rw [blockDirectSum_star]
    exact congrArg blockDirectSum (funext hre)
  · rw [blockDirectSum_star]
    change Matrix.blockDiagonal' (fun b => star (im b)) = -Matrix.blockDiagonal' im
    rw [← Matrix.blockDiagonal'_neg]
    exact congrArg Matrix.blockDiagonal' (funext him)

/-- Parity-block direct sum commutes with the twisted phase Lie bracket block-by-block. -/
theorem blockDirectSumDoubled_phaseBracket
    {β : Type*} [Fintype β] [DecidableEq β]
    {ι : β → Type*} [∀ b, Fintype (ι b)] [∀ b, DecidableEq (ι b)]
    (re₁ im₁ re₂ im₂ : ∀ b : β, Matrix (ι b) (ι b) ℝ) :
    phaseBracket (J_phase : Matrix (Fin 2 × BlockIdx β ι) (Fin 2 × BlockIdx β ι) ℝ)
        (blockDirectSumDoubled re₁ im₁) (blockDirectSumDoubled re₂ im₂) =
      blockDirectSumDoubled
        (fun b => (re₁ b * im₂ b - im₂ b * re₁ b) + (im₁ b * re₂ b - re₂ b * im₁ b))
        (fun b => -(re₁ b * re₂ b - re₂ b * re₁ b) + (im₁ b * im₂ b - im₂ b * im₁ b)) := by
  unfold blockDirectSumDoubled blockDirectSum
  rw [doubledRealMat_phaseBracket]
  congr 1
  · simp only [← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_sub,
      ← Matrix.blockDiagonal'_add]; rfl
  · simp only [← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_sub,
      ← Matrix.blockDiagonal'_neg, ← Matrix.blockDiagonal'_add]; rfl

end BlockAndNambu

/-- Doubled particle-hole Nambu carrier index type `m ⊕ m`. -/
abbrev NambuIdx (m : Type*) := m ⊕ m

section NambuPairing

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Real block of the Nambu–Gorkov Bogoliubov Hamiltonian `[[h_re, Δ_re], [-Δ_re, -h_re]]`. -/
def nambuRe (h_re Δ_re : Matrix m m ℝ) :
    Matrix (NambuIdx m) (NambuIdx m) ℝ :=
  Matrix.fromBlocks h_re Δ_re (-Δ_re) (-h_re)

/-- Imaginary block of the Nambu–Gorkov Bogoliubov Hamiltonian `[[h_im, Δ_im], [Δ_im, h_im]]`. -/
def nambuIm (h_im Δ_im : Matrix m m ℝ) :
    Matrix (NambuIdx m) (NambuIdx m) ℝ :=
  Matrix.fromBlocks h_im Δ_im Δ_im h_im

/-- Explicit Nambu pairing embedding into doubled-real matrices on `m ⊕ m`. -/
def nambuEmbed (h_re h_im Δ_re Δ_im : Matrix m m ℝ) :
    Matrix (Fin 2 × NambuIdx m) (Fin 2 × NambuIdx m) ℝ :=
  doubledRealMat (nambuRe h_re Δ_re) (nambuIm h_im Δ_im)

/-- Single-particle Nambu embedding `(h_re, h_im) ↦ nambuEmbed h_re h_im 0 0`. -/
def nambuEmbedSP (h_re h_im : Matrix m m ℝ) :
    Matrix (Fin 2 × NambuIdx m) (Fin 2 × NambuIdx m) ℝ :=
  nambuEmbed h_re h_im 0 0

/-- Particle-hole swap involution `Σ = [[0, 1], [1, 0]]` on `NambuIdx m`. -/
def nambuSigma : Matrix (NambuIdx m) (NambuIdx m) ℝ :=
  Matrix.fromBlocks 0 1 1 0

theorem nambuSigma_sq :
    (nambuSigma : Matrix (NambuIdx m) (NambuIdx m) ℝ) * nambuSigma = 1 := by
  unfold nambuSigma
  rw [Matrix.fromBlocks_multiply]
  simp [Matrix.fromBlocks_one]

/-- **Exact Particle-Hole / Krein Conjugation Symmetry:**
`Σ * conj(H_Nambu) * Σ = -H_Nambu` in the doubled-real carrier (`conj Φ(R, I) = Φ(R, -I)`). -/
theorem nambuEmbed_particle_hole_symmetry (h_re h_im Δ_re Δ_im : Matrix m m ℝ) :
    doubledRealMat (nambuSigma : Matrix (NambuIdx m) (NambuIdx m) ℝ) 0 *
      doubledRealMat (nambuRe h_re Δ_re) (-nambuIm h_im Δ_im) *
      doubledRealMat (nambuSigma : Matrix (NambuIdx m) (NambuIdx m) ℝ) 0 =
      -nambuEmbed h_re h_im Δ_re Δ_im := by
  have hRe : (nambuSigma : Matrix (NambuIdx m) (NambuIdx m) ℝ) *
      nambuRe h_re Δ_re * nambuSigma = -nambuRe h_re Δ_re := by
    ext (x | x) (y | y) <;>
      simp [nambuSigma, nambuRe, Matrix.fromBlocks_multiply]
  have hIm : (nambuSigma : Matrix (NambuIdx m) (NambuIdx m) ℝ) *
      (-nambuIm h_im Δ_im) * nambuSigma = -nambuIm h_im Δ_im := by
    ext (x | x) (y | y) <;>
      simp [nambuSigma, nambuIm, Matrix.fromBlocks_multiply]
  rw [doubledRealMat_mul, doubledRealMat_mul]
  simp only [zero_mul, mul_zero, sub_zero, add_zero, zero_add]
  rw [hRe, hIm, doubledRealMat_neg]
  rfl

/-- For symmetric `(h_re, h_im)` (`star h_re = h_re`, `star h_im = -h_im`) and
antisymmetric pairing `(Δ_re, Δ_im)` (`star Δ_re = -Δ_re`, `star Δ_im = -Δ_im`),
`nambuEmbed` lands inside `observables J_phase`. -/
theorem nambuEmbed_mem_observables (h_re h_im Δ_re Δ_im : Matrix m m ℝ)
    (hh_re : star h_re = h_re) (hh_im : star h_im = -h_im)
    (hΔ_re : star Δ_re = -Δ_re) (hΔ_im : star Δ_im = -Δ_im) :
    nambuEmbed h_re h_im Δ_re Δ_im ∈
      observables (J_phase : Matrix (Fin 2 × NambuIdx m) (Fin 2 × NambuIdx m) ℝ) := by
  apply doubledRealMat_mem_observables
  · change (nambuRe h_re Δ_re)ᵀ = nambuRe h_re Δ_re
    unfold nambuRe
    rw [Matrix.fromBlocks_transpose]
    change Matrix.fromBlocks (star h_re) (star (-Δ_re)) (star Δ_re) (star (-h_re)) =
      Matrix.fromBlocks h_re Δ_re (-Δ_re) (-h_re)
    rw [hh_re, star_neg, hΔ_re, neg_neg, star_neg, hh_re]
  · change (nambuIm h_im Δ_im)ᵀ = -nambuIm h_im Δ_im
    unfold nambuIm
    rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg]
    change Matrix.fromBlocks (star h_im) (star Δ_im) (star Δ_im) (star h_im) =
      Matrix.fromBlocks (-h_im) (-Δ_im) (-Δ_im) (-h_im)
    rw [hh_im, hΔ_im]

/-- **Full Nambu–Gorkov Lie-Bracket Closure (`phaseBracket`):**
`nambuEmbed` is closed under the twisted phase Lie bracket for arbitrary single-particle
`(h_re, h_im)` and pairing `(Δ_re, Δ_im)` generators. -/
theorem nambuEmbed_phaseBracket (h_re₁ h_im₁ Δ_re₁ Δ_im₁ h_re₂ h_im₂ Δ_re₂ Δ_im₂ : Matrix m m ℝ) :
    phaseBracket (J_phase : Matrix (Fin 2 × NambuIdx m) (Fin 2 × NambuIdx m) ℝ)
        (nambuEmbed h_re₁ h_im₁ Δ_re₁ Δ_im₁) (nambuEmbed h_re₂ h_im₂ Δ_re₂ Δ_im₂) =
      nambuEmbed
        ((h_re₁ * h_im₂ - h_im₂ * h_re₁) + (h_im₁ * h_re₂ - h_re₂ * h_im₁) +
          (Δ_re₁ * Δ_im₂ + Δ_im₂ * Δ_re₁) - (Δ_re₂ * Δ_im₁ + Δ_im₁ * Δ_re₂))
        (-(h_re₁ * h_re₂ - h_re₂ * h_re₁) + (Δ_re₁ * Δ_re₂ - Δ_re₂ * Δ_re₁) +
          (h_im₁ * h_im₂ - h_im₂ * h_im₁) + (Δ_im₁ * Δ_im₂ - Δ_im₂ * Δ_im₁))
        ((h_re₁ * Δ_im₂ + Δ_im₂ * h_re₁) + (Δ_re₁ * h_im₂ - h_im₂ * Δ_re₁) -
          (h_re₂ * Δ_im₁ + Δ_im₁ * h_re₂) - (Δ_re₂ * h_im₁ - h_im₁ * Δ_re₂))
        (-((h_re₁ * Δ_re₂ - Δ_re₁ * h_re₂) - (h_re₂ * Δ_re₁ - Δ_re₂ * h_re₁)) +
          ((h_im₁ * Δ_im₂ + Δ_im₁ * h_im₂) - (h_im₂ * Δ_im₁ + Δ_im₂ * h_im₁))) := by
  unfold nambuEmbed
  rw [doubledRealMat_phaseBracket]
  have hRePart :
      (nambuRe h_re₁ Δ_re₁ * nambuIm h_im₂ Δ_im₂ - nambuIm h_im₂ Δ_im₂ * nambuRe h_re₁ Δ_re₁) +
        (nambuIm h_im₁ Δ_im₁ * nambuRe h_re₂ Δ_re₂ - nambuRe h_re₂ Δ_re₂ * nambuIm h_im₁ Δ_im₁) =
      nambuRe
        ((h_re₁ * h_im₂ - h_im₂ * h_re₁) + (h_im₁ * h_re₂ - h_re₂ * h_im₁) +
          (Δ_re₁ * Δ_im₂ + Δ_im₂ * Δ_re₁) - (Δ_re₂ * Δ_im₁ + Δ_im₁ * Δ_re₂))
        ((h_re₁ * Δ_im₂ + Δ_im₂ * h_re₁) + (Δ_re₁ * h_im₂ - h_im₂ * Δ_re₁) -
          (h_re₂ * Δ_im₁ + Δ_im₁ * h_re₂) - (Δ_re₂ * h_im₁ - h_im₁ * Δ_re₂)) := by
    ext (x | x) (y | y) <;>
      simp [nambuRe, nambuIm, Matrix.fromBlocks_multiply] <;> ring
  have hImPart :
      -(nambuRe h_re₁ Δ_re₁ * nambuRe h_re₂ Δ_re₂ - nambuRe h_re₂ Δ_re₂ * nambuRe h_re₁ Δ_re₁) +
        (nambuIm h_im₁ Δ_im₁ * nambuIm h_im₂ Δ_im₂ - nambuIm h_im₂ Δ_im₂ * nambuIm h_im₁ Δ_im₁) =
      nambuIm
        (-(h_re₁ * h_re₂ - h_re₂ * h_re₁) + (Δ_re₁ * Δ_re₂ - Δ_re₂ * Δ_re₁) +
          (h_im₁ * h_im₂ - h_im₂ * h_im₁) + (Δ_im₁ * Δ_im₂ - Δ_im₂ * Δ_im₁))
        (-((h_re₁ * Δ_re₂ - Δ_re₁ * h_re₂) - (h_re₂ * Δ_re₁ - Δ_re₂ * h_re₁)) +
          ((h_im₁ * Δ_im₂ + Δ_im₁ * h_im₂) - (h_im₂ * Δ_im₁ + Δ_im₂ * h_im₁))) := by
    ext (x | x) (y | y) <;>
      simp [nambuRe, nambuIm, Matrix.fromBlocks_multiply] <;> ring
  rw [hRePart, hImPart]

/-- **Single-Particle Nambu Lie-Bracket Compatibility:**
`nambuEmbedSP` is an exact homomorphism of the `phaseBracket` Lie bracket. -/
theorem nambuEmbedSP_phaseBracket (h_re₁ h_im₁ h_re₂ h_im₂ : Matrix m m ℝ) :
    phaseBracket (J_phase : Matrix (Fin 2 × NambuIdx m) (Fin 2 × NambuIdx m) ℝ)
        (nambuEmbedSP h_re₁ h_im₁) (nambuEmbedSP h_re₂ h_im₂) =
      nambuEmbedSP
        ((h_re₁ * h_im₂ - h_im₂ * h_re₁) + (h_im₁ * h_re₂ - h_re₂ * h_im₁))
        (-(h_re₁ * h_re₂ - h_re₂ * h_re₁) + (h_im₁ * h_im₂ - h_im₂ * h_im₁)) := by
  simpa [nambuEmbedSP] using nambuEmbed_phaseBracket h_re₁ h_im₁ 0 0 h_re₂ h_im₂ 0 0

end NambuPairing

-- ============================================================================
-- Section 3: 5-Graded Tripotent Frame & grade0 Embedding
-- ============================================================================

/-- 5-graded split `(2, n_carrier, 2)` index type `Fin 2 ⊕ m ⊕ Fin 2`. -/
abbrev TripIdx (m : Type*) := Fin 2 ⊕ (m ⊕ Fin 2)

section TripotentEmbedding

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Orthogonal projector `Pp` onto the `+1` sheet (`Fin 2`). -/
def tripPpReal : Matrix (TripIdx m) (TripIdx m) ℝ :=
  Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0
    (0 : Matrix (m ⊕ Fin 2) (m ⊕ Fin 2) ℝ)

/-- Orthogonal projector `Pm` onto the `-1` sheet (`Fin 2`). -/
def tripPmReal : Matrix (TripIdx m) (TripIdx m) ℝ :=
  Matrix.fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 0
    (Matrix.fromBlocks (0 : Matrix m m ℝ) 0 0 (1 : Matrix (Fin 2) (Fin 2) ℝ))

/-- Canonical 5-grading `TripotentFrame` inside the doubled-real carrier on `TripIdx m`. -/
def tripFrame (m : Type*) [Fintype m] [DecidableEq m] :
    TripotentFrame (Matrix (Fin 2 × TripIdx m) (Fin 2 × TripIdx m) ℝ) where
  Pp := doubledRealMat tripPpReal 0
  Pm := doubledRealMat tripPmReal 0
  hpp := by
    rw [doubledRealMat_mul]
    simp only [mul_zero, zero_mul, sub_zero, add_zero]
    congr 1
    unfold tripPpReal
    rw [Matrix.fromBlocks_multiply]
    simp
  hmm := by
    rw [doubledRealMat_mul]
    simp only [mul_zero, zero_mul, sub_zero, add_zero]
    congr 1
    unfold tripPmReal
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp
  hpm := by
    rw [doubledRealMat_mul]
    simp only [mul_zero, zero_mul, sub_zero, add_zero]
    rw [show (tripPpReal : Matrix (TripIdx m) (TripIdx m) ℝ) * tripPmReal = 0 by
      unfold tripPpReal tripPmReal
      rw [Matrix.fromBlocks_multiply]
      simp, doubledRealMat_zero]
  hmp := by
    rw [doubledRealMat_mul]
    simp only [mul_zero, zero_mul, sub_zero, add_zero]
    rw [show (tripPmReal : Matrix (TripIdx m) (TripIdx m) ℝ) * tripPpReal = 0 by
      unfold tripPpReal tripPmReal
      rw [Matrix.fromBlocks_multiply]
      simp, doubledRealMat_zero]

theorem J_phase_comm_tripFrame_Pp :
    Commute (J_phase : Matrix (Fin 2 × TripIdx m) (Fin 2 × TripIdx m) ℝ) (tripFrame m).Pp :=
  doubledRealMat_comm_J_phase tripPpReal 0

theorem J_phase_comm_tripFrame_Pm :
    Commute (J_phase : Matrix (Fin 2 × TripIdx m) (Fin 2 × TripIdx m) ℝ) (tripFrame m).Pm :=
  doubledRealMat_comm_J_phase tripPmReal 0

theorem J_phase_comm_tripFrame_P0 :
    Commute (J_phase : Matrix (Fin 2 × TripIdx m) (Fin 2 × TripIdx m) ℝ) (tripFrame m).P0 :=
  ((Commute.one_right _).sub_right J_phase_comm_tripFrame_Pp).sub_right
    J_phase_comm_tripFrame_Pm

theorem J_phase_comm_tripFrame_J :
    Commute (J_phase : Matrix (Fin 2 × TripIdx m) (Fin 2 × TripIdx m) ℝ) (tripFrame m).J :=
  J_phase_comm_tripFrame_Pp.sub_right J_phase_comm_tripFrame_Pm

/-- The internal phase anti-involution `J_phase` (`J_phase² = -1`) is strictly distinct from
the 5-grading tripotent `(tripFrame m).J = F.Pp - F.Pm` (`F.J³ = F.J`). -/
theorem J_phase_ne_tripFrame_J :
    (J_phase : Matrix (Fin 2 × TripIdx m) (Fin 2 × TripIdx m) ℝ) ≠ (tripFrame m).J := by
  intro h
  have hsq : (J_phase : Matrix (Fin 2 × TripIdx m) (Fin 2 × TripIdx m) ℝ) * J_phase =
      (tripFrame m).J * (tripFrame m).J := by rw [h]
  rw [J_phase_sq] at hsq
  have h00 := congrFun (congrFun hsq (0, Sum.inl 0)) (0, Sum.inl 0)
  have hFJ_sq : (tripFrame m).J * (tripFrame m).J =
      doubledRealMat (tripPpReal + tripPmReal) 0 := by
    unfold TripotentFrame.J tripFrame
    simp only [sub_mul, mul_sub]
    rw [doubledRealMat_mul, doubledRealMat_mul, doubledRealMat_mul, doubledRealMat_mul]
    have hpp : (tripPpReal : Matrix (TripIdx m) (TripIdx m) ℝ) * tripPpReal = tripPpReal := by
      unfold tripPpReal; rw [Matrix.fromBlocks_multiply]; simp
    have hmm : (tripPmReal : Matrix (TripIdx m) (TripIdx m) ℝ) * tripPmReal = tripPmReal := by
      unfold tripPmReal; rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]; simp
    have hpm : (tripPpReal : Matrix (TripIdx m) (TripIdx m) ℝ) * tripPmReal = 0 := by
      unfold tripPpReal tripPmReal; rw [Matrix.fromBlocks_multiply]; simp
    have hmp : (tripPmReal : Matrix (TripIdx m) (TripIdx m) ℝ) * tripPpReal = 0 := by
      unfold tripPpReal tripPmReal; rw [Matrix.fromBlocks_multiply]; simp
    simp only [mul_zero, zero_mul, sub_zero, add_zero, hpp, hmm, hpm, hmp, doubledRealMat_zero,
      sub_zero, zero_sub, sub_neg_eq_add, ← doubledRealMat_add]
  rw [hFJ_sq] at h00
  simp [doubledRealMat, doubledReal, tripPpReal, tripPmReal] at h00
  norm_num at h00

/-- Explicit embedding of an operator `X` on `Fin 2 × m` into the middle `grade0` sector
`m` inside `Fin 2 × TripIdx m`. -/
def tripotentEmbed (X : Matrix (Fin 2 × m) (Fin 2 × m) ℝ) :
    Matrix (Fin 2 × TripIdx m) (Fin 2 × TripIdx m) ℝ :=
  Matrix.of fun p q =>
    match p.2, q.2 with
    | .inr (.inl x), .inr (.inl y) => X (p.1, x) (q.1, y)
    | _, _ => 0

omit [Fintype m] [DecidableEq m] in
@[simp] theorem tripotentEmbed_apply_mid (X : Matrix (Fin 2 × m) (Fin 2 × m) ℝ)
    (i j : Fin 2) (x y : m) :
    tripotentEmbed X (i, .inr (.inl x)) (j, .inr (.inl y)) = X (i, x) (j, y) := rfl

omit [Fintype m] [DecidableEq m] in
theorem tripotentEmbed_add (X Y : Matrix (Fin 2 × m) (Fin 2 × m) ℝ) :
    tripotentEmbed (X + Y) = tripotentEmbed X + tripotentEmbed Y := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rcases a with a | (a | a) <;> rcases b with b | (b | b) <;> simp [tripotentEmbed]

omit [Fintype m] [DecidableEq m] in
theorem tripotentEmbed_sub (X Y : Matrix (Fin 2 × m) (Fin 2 × m) ℝ) :
    tripotentEmbed (X - Y) = tripotentEmbed X - tripotentEmbed Y := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rcases a with a | (a | a) <;> rcases b with b | (b | b) <;> simp [tripotentEmbed]

omit [Fintype m] [DecidableEq m] in
theorem tripotentEmbed_neg (X : Matrix (Fin 2 × m) (Fin 2 × m) ℝ) :
    tripotentEmbed (-X) = -tripotentEmbed X := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rcases a with a | (a | a) <;> rcases b with b | (b | b) <;> simp [tripotentEmbed]

omit [Fintype m] [DecidableEq m] in
theorem tripotentEmbed_smul (r : ℝ) (X : Matrix (Fin 2 × m) (Fin 2 × m) ℝ) :
    tripotentEmbed (r • X) = r • tripotentEmbed X := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rcases a with a | (a | a) <;> rcases b with b | (b | b) <;> simp [tripotentEmbed]

omit [Fintype m] [DecidableEq m] in
theorem tripotentEmbed_star (X : Matrix (Fin 2 × m) (Fin 2 × m) ℝ) :
    star (tripotentEmbed X) = tripotentEmbed (star X) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rcases a with a | (a | a) <;> rcases b with b | (b | b) <;>
    simp [tripotentEmbed, Matrix.star_apply]

omit [DecidableEq m] in
theorem tripotentEmbed_mul (X Y : Matrix (Fin 2 × m) (Fin 2 × m) ℝ) :
    tripotentEmbed (X * Y) = tripotentEmbed X * tripotentEmbed Y := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rcases a with a | (a | a) <;> rcases b with b | (b | b) <;>
    simp [tripotentEmbed, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_sum_type,
      Fin.sum_univ_two]

theorem tripotentEmbed_comm_J_phase (X : Matrix (Fin 2 × m) (Fin 2 × m) ℝ)
    (hJX : Commute (J_phase : Matrix (Fin 2 × m) (Fin 2 × m) ℝ) X) :
    Commute (J_phase : Matrix (Fin 2 × TripIdx m) (Fin 2 × TripIdx m) ℝ) (tripotentEmbed X) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type]
  rcases a with a | (a | a) <;> rcases b with b | (b | b) <;> fin_cases i <;> fin_cases j
  all_goals
    simp [tripotentEmbed, J_phase, doubledRealMat, doubledReal, Fintype.sum_sum_type]
  · have h := congrFun (congrFun hJX.eq (0, a)) (0, b)
    simpa [J_phase, doubledRealMat, doubledReal, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Matrix.one_apply] using h
  · have h := congrFun (congrFun hJX.eq (0, a)) (1, b)
    simpa [J_phase, doubledRealMat, doubledReal, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Matrix.one_apply] using h
  · have h := congrFun (congrFun hJX.eq (1, a)) (0, b)
    simpa [J_phase, doubledRealMat, doubledReal, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Matrix.one_apply] using h
  · have h := congrFun (congrFun hJX.eq (1, a)) (1, b)
    simpa [J_phase, doubledRealMat, doubledReal, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Matrix.one_apply] using h

theorem tripotentEmbed_mem_observables (X : Matrix (Fin 2 × m) (Fin 2 × m) ℝ)
    (hX : X ∈ observables (J_phase : Matrix (Fin 2 × m) (Fin 2 × m) ℝ)) :
    tripotentEmbed X ∈ observables (J_phase : Matrix (Fin 2 × TripIdx m) (Fin 2 × TripIdx m) ℝ) := by
  have hmem := (mem_observables_iff _ _).mp hX
  exact (mem_observables_iff _ _).mpr
    ⟨by rw [tripotentEmbed_star, hmem.1], tripotentEmbed_comm_J_phase X hmem.2⟩

private lemma J_phase_mul_tripotentEmbed (Z : Matrix (Fin 2 × m) (Fin 2 × m) ℝ) :
    (J_phase : Matrix (Fin 2 × TripIdx m) (Fin 2 × TripIdx m) ℝ) * tripotentEmbed Z =
      tripotentEmbed ((J_phase : Matrix (Fin 2 × m) (Fin 2 × m) ℝ) * Z) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rcases a with a | (a | a) <;> rcases b with b | (b | b) <;> fin_cases i <;> fin_cases j <;>
    simp [tripotentEmbed, J_phase, doubledRealMat, doubledReal, Matrix.mul_apply,
      Fintype.sum_prod_type, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.one_apply]

/-- `tripotentEmbed` is an exact homomorphism of the `phaseBracket` Lie bracket. -/
theorem tripotentEmbed_phaseBracket (X Y : Matrix (Fin 2 × m) (Fin 2 × m) ℝ) :
    phaseBracket (J_phase : Matrix (Fin 2 × TripIdx m) (Fin 2 × TripIdx m) ℝ)
        (tripotentEmbed X) (tripotentEmbed Y) =
      tripotentEmbed (phaseBracket (J_phase : Matrix (Fin 2 × m) (Fin 2 × m) ℝ) X Y) := by
  unfold phaseBracket
  rw [← tripotentEmbed_mul, ← tripotentEmbed_mul, ← tripotentEmbed_sub,
    J_phase_mul_tripotentEmbed, tripotentEmbed_neg]

private lemma tripFrame_Pp_mul_tripotentEmbed (X : Matrix (Fin 2 × m) (Fin 2 × m) ℝ) :
    (tripFrame m).Pp * tripotentEmbed X = 0 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rcases a with a | (a | a) <;> rcases b with b | (b | b) <;> fin_cases i <;> fin_cases j <;>
    simp [tripFrame, doubledRealMat, doubledReal, tripPpReal, tripotentEmbed,
      Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_sum_type]

private lemma tripFrame_Pm_mul_tripotentEmbed (X : Matrix (Fin 2 × m) (Fin 2 × m) ℝ) :
    (tripFrame m).Pm * tripotentEmbed X = 0 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rcases a with a | (a | a) <;> rcases b with b | (b | b) <;> fin_cases i <;> fin_cases j <;>
    simp [tripFrame, doubledRealMat, doubledReal, tripPmReal, tripotentEmbed,
      Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_sum_type]

private lemma tripotentEmbed_mul_tripFrame_Pp (X : Matrix (Fin 2 × m) (Fin 2 × m) ℝ) :
    tripotentEmbed X * (tripFrame m).Pp = 0 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rcases a with a | (a | a) <;> rcases b with b | (b | b) <;> fin_cases i <;> fin_cases j <;>
    simp [tripFrame, doubledRealMat, doubledReal, tripPpReal, tripotentEmbed,
      Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_sum_type]

private lemma tripotentEmbed_mul_tripFrame_Pm (X : Matrix (Fin 2 × m) (Fin 2 × m) ℝ) :
    tripotentEmbed X * (tripFrame m).Pm = 0 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rcases a with a | (a | a) <;> rcases b with b | (b | b) <;> fin_cases i <;> fin_cases j <;>
    simp [tripFrame, doubledRealMat, doubledReal, tripPmReal, tripotentEmbed,
      Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_sum_type]

/-- Every embedded operator lies identically in the 5-graded `grade0` subspace. -/
theorem tripFrame_grade0_tripotentEmbed (X : Matrix (Fin 2 × m) (Fin 2 × m) ℝ) :
    (tripFrame m).grade0 (tripotentEmbed X) = tripotentEmbed X := by
  unfold TripotentFrame.grade0 TripotentFrame.P0
  rw [tripFrame_Pp_mul_tripotentEmbed, tripFrame_Pm_mul_tripotentEmbed, zero_mul, zero_mul,
    zero_add, add_zero]
  simp only [sub_mul, one_mul, mul_sub, mul_one, tripFrame_Pp_mul_tripotentEmbed,
    tripFrame_Pm_mul_tripotentEmbed, tripotentEmbed_mul_tripFrame_Pp,
    tripotentEmbed_mul_tripFrame_Pm, sub_zero]

/-- Every embedded operator has identically zero projection onto `gradeP2`
(`H ∈ grade0` is strictly distinct from `P₀ ∈ gradeP2`). -/
theorem tripFrame_gradeP2_tripotentEmbed (X : Matrix (Fin 2 × m) (Fin 2 × m) ℝ) :
    (tripFrame m).gradeP2 (tripotentEmbed X) = 0 := by
  unfold TripotentFrame.gradeP2
  rw [tripFrame_Pp_mul_tripotentEmbed, zero_mul]

/-- Explicit nonzero witness in `gradeP2` (`P₀ ∈ gradeP2`). -/
def gradeP2Witness (m : Type*) [Fintype m] [DecidableEq m] :
    Matrix (Fin 2 × TripIdx m) (Fin 2 × TripIdx m) ℝ :=
  doubledRealMat
    (Matrix.of fun p q =>
      match p, q with
      | .inl i, .inr (.inr j) => if i = j then 1 else 0
      | _, _ => 0)
    0

theorem gradeP2Witness_mem_gradeP2 :
    (tripFrame m).gradeP2 (gradeP2Witness m) = gradeP2Witness m := by
  unfold TripotentFrame.gradeP2 tripFrame gradeP2Witness
  rw [doubledRealMat_mul, doubledRealMat_mul]
  simp only [mul_zero, zero_mul, sub_zero, add_zero]
  congr 1
  ext (a | (a | a)) (b | (b | b))
  · simp [tripPpReal, tripPmReal, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  · simp [tripPpReal, tripPmReal, Matrix.mul_apply, Fintype.sum_sum_type]
  · fin_cases a <;> fin_cases b <;>
      simp [tripPpReal, tripPmReal, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  all_goals
    simp [tripPpReal, tripPmReal, Matrix.mul_apply, Fintype.sum_sum_type]

theorem gradeP2Witness_ne_zero :
    (gradeP2Witness m : Matrix (Fin 2 × TripIdx m) (Fin 2 × TripIdx m) ℝ) ≠ 0 := by
  intro h
  have h00 := congrFun (congrFun h (0, .inl 0)) (0, .inr (.inr 0))
  simp [gradeP2Witness, doubledRealMat, doubledReal] at h00

theorem tripotentEmbed_ne_gradeP2Witness (X : Matrix (Fin 2 × m) (Fin 2 × m) ℝ) :
    tripotentEmbed X ≠ gradeP2Witness m := by
  intro h
  have hg := congrArg (tripFrame m).gradeP2 h
  rw [tripFrame_gradeP2_tripotentEmbed, gradeP2Witness_mem_gradeP2] at hg
  exact gradeP2Witness_ne_zero hg.symm

end TripotentEmbedding

-- ============================================================================
-- Section 4: Drazin Core Projection & End-to-End Dynamical Flow Theorem
-- ============================================================================

section NuclearMetriplecticFlow

/-- Core subspace projection `P_core * X * P_core` onto `im(P_core)` from a Drazin projector
`P_core = A * A_D`. -/
def drazinCoreProject {n : Type*} [Fintype n] [DecidableEq n]
    (P_core X : Matrix n n ℝ) : Matrix n n ℝ :=
  P_core * X * P_core

private theorem drazinCoreProject_corner_of_commute
    {A : Type*} [Ring A] (p q P_core X : A)
    (hp : P_core * p = p * P_core) (hq : P_core * q = q * P_core) :
    p * (P_core * X * P_core) * q = P_core * (p * X * q) * P_core := by
  calc
    p * (P_core * X * P_core) * q = (p * P_core) * X * (P_core * q) := by noncomm_ring
    _ = (P_core * p) * X * (q * P_core) := by rw [← hp, hq]
    _ = P_core * (p * X * q) * P_core := by noncomm_ring

/-- Compression by an operator commuting with the outer Peirce projectors preserves every
component of the actual five-grading on `tripFrame m`.  Commutation with `P0` follows from
`P0 = 1 - Pp - Pm`; no commutation with the operator being compressed is assumed. -/
theorem tripFrame_coreProject_preserves_five_grades
    {m : Type*} [Fintype m] [DecidableEq m]
    (P_core X : Matrix (Fin 2 × TripIdx m) (Fin 2 × TripIdx m) ℝ)
    (hPp : P_core * (tripFrame m).Pp = (tripFrame m).Pp * P_core)
    (hPm : P_core * (tripFrame m).Pm = (tripFrame m).Pm * P_core) :
    (tripFrame m).gradeP2 (drazinCoreProject P_core X) =
        drazinCoreProject P_core ((tripFrame m).gradeP2 X) ∧
    (tripFrame m).gradeP1 (drazinCoreProject P_core X) =
        drazinCoreProject P_core ((tripFrame m).gradeP1 X) ∧
    (tripFrame m).grade0 (drazinCoreProject P_core X) =
        drazinCoreProject P_core ((tripFrame m).grade0 X) ∧
    (tripFrame m).gradeM1 (drazinCoreProject P_core X) =
        drazinCoreProject P_core ((tripFrame m).gradeM1 X) ∧
    (tripFrame m).gradeM2 (drazinCoreProject P_core X) =
        drazinCoreProject P_core ((tripFrame m).gradeM2 X) := by
  have hP0 : P_core * (tripFrame m).P0 = (tripFrame m).P0 * P_core := by
    unfold TripotentFrame.P0
    calc
      P_core * (1 - (tripFrame m).Pp - (tripFrame m).Pm) =
          P_core - P_core * (tripFrame m).Pp - P_core * (tripFrame m).Pm := by noncomm_ring
      _ = P_core - (tripFrame m).Pp * P_core - (tripFrame m).Pm * P_core := by
            rw [hPp, hPm]
      _ = (1 - (tripFrame m).Pp - (tripFrame m).Pm) * P_core := by noncomm_ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change (tripFrame m).Pp * (P_core * X * P_core) * (tripFrame m).Pm =
      P_core * ((tripFrame m).Pp * X * (tripFrame m).Pm) * P_core
    exact drazinCoreProject_corner_of_commute _ _ _ _ hPp hPm
  · change (tripFrame m).Pp * (P_core * X * P_core) * (tripFrame m).P0 +
        (tripFrame m).P0 * (P_core * X * P_core) * (tripFrame m).Pm =
      P_core * ((tripFrame m).Pp * X * (tripFrame m).P0 +
        (tripFrame m).P0 * X * (tripFrame m).Pm) * P_core
    calc
      _ = P_core * ((tripFrame m).Pp * X * (tripFrame m).P0) * P_core +
          P_core * ((tripFrame m).P0 * X * (tripFrame m).Pm) * P_core := by
            rw [drazinCoreProject_corner_of_commute _ _ _ _ hPp hP0,
              drazinCoreProject_corner_of_commute _ _ _ _ hP0 hPm]
      _ = _ := by noncomm_ring
  · change (tripFrame m).Pp * (P_core * X * P_core) * (tripFrame m).Pp +
        (tripFrame m).P0 * (P_core * X * P_core) * (tripFrame m).P0 +
        (tripFrame m).Pm * (P_core * X * P_core) * (tripFrame m).Pm =
      P_core * ((tripFrame m).Pp * X * (tripFrame m).Pp +
        (tripFrame m).P0 * X * (tripFrame m).P0 +
        (tripFrame m).Pm * X * (tripFrame m).Pm) * P_core
    calc
      _ = P_core * ((tripFrame m).Pp * X * (tripFrame m).Pp) * P_core +
          P_core * ((tripFrame m).P0 * X * (tripFrame m).P0) * P_core +
          P_core * ((tripFrame m).Pm * X * (tripFrame m).Pm) * P_core := by
            rw [drazinCoreProject_corner_of_commute _ _ _ _ hPp hPp,
              drazinCoreProject_corner_of_commute _ _ _ _ hP0 hP0,
              drazinCoreProject_corner_of_commute _ _ _ _ hPm hPm]
      _ = _ := by noncomm_ring
  · change (tripFrame m).P0 * (P_core * X * P_core) * (tripFrame m).Pp +
        (tripFrame m).Pm * (P_core * X * P_core) * (tripFrame m).P0 =
      P_core * ((tripFrame m).P0 * X * (tripFrame m).Pp +
        (tripFrame m).Pm * X * (tripFrame m).P0) * P_core
    calc
      _ = P_core * ((tripFrame m).P0 * X * (tripFrame m).Pp) * P_core +
          P_core * ((tripFrame m).Pm * X * (tripFrame m).P0) * P_core := by
            rw [drazinCoreProject_corner_of_commute _ _ _ _ hP0 hPp,
              drazinCoreProject_corner_of_commute _ _ _ _ hPm hP0]
      _ = _ := by noncomm_ring
  · change (tripFrame m).Pm * (P_core * X * P_core) * (tripFrame m).Pp =
      P_core * ((tripFrame m).Pm * X * (tripFrame m).Pp) * P_core
    exact drazinCoreProject_corner_of_commute _ _ _ _ hPm hPp

/-- If both a stability operator and its Drazin inverse commute with the two outer Peirce
projectors, its canonical Drazin core is an idempotent and its sandwich compression preserves
all five grades.  The commutation hypotheses are explicit: they are not consequences of the
Drazin equations alone. -/
theorem tripFrame_drazinCoreProject_preserves_five_grades
    {m : Type*} [Fintype m] [DecidableEq m]
    {A A_D : Matrix (Fin 2 × TripIdx m) (Fin 2 × TripIdx m) ℝ} {k : ℕ}
    (hD : IsDrazinInverse A A_D k)
    (hA_Pp : A * (tripFrame m).Pp = (tripFrame m).Pp * A)
    (hAD_Pp : A_D * (tripFrame m).Pp = (tripFrame m).Pp * A_D)
    (hA_Pm : A * (tripFrame m).Pm = (tripFrame m).Pm * A)
    (hAD_Pm : A_D * (tripFrame m).Pm = (tripFrame m).Pm * A_D)
    (X : Matrix (Fin 2 × TripIdx m) (Fin 2 × TripIdx m) ℝ) :
    let P_core := IsDrazinInverse.projection A A_D
    P_core * P_core = P_core ∧
    (tripFrame m).gradeP2 (drazinCoreProject P_core X) =
        drazinCoreProject P_core ((tripFrame m).gradeP2 X) ∧
    (tripFrame m).gradeP1 (drazinCoreProject P_core X) =
        drazinCoreProject P_core ((tripFrame m).gradeP1 X) ∧
    (tripFrame m).grade0 (drazinCoreProject P_core X) =
        drazinCoreProject P_core ((tripFrame m).grade0 X) ∧
    (tripFrame m).gradeM1 (drazinCoreProject P_core X) =
        drazinCoreProject P_core ((tripFrame m).gradeM1 X) ∧
    (tripFrame m).gradeM2 (drazinCoreProject P_core X) =
        drazinCoreProject P_core ((tripFrame m).gradeM2 X) := by
  intro P_core
  have hCore_Pp : P_core * (tripFrame m).Pp = (tripFrame m).Pp * P_core := by
    change (A * A_D) * (tripFrame m).Pp = (tripFrame m).Pp * (A * A_D)
    calc
      (A * A_D) * (tripFrame m).Pp = A * (A_D * (tripFrame m).Pp) := by noncomm_ring
      _ = A * ((tripFrame m).Pp * A_D) := by rw [hAD_Pp]
      _ = (A * (tripFrame m).Pp) * A_D := by noncomm_ring
      _ = ((tripFrame m).Pp * A) * A_D := by rw [hA_Pp]
      _ = (tripFrame m).Pp * (A * A_D) := by noncomm_ring
  have hCore_Pm : P_core * (tripFrame m).Pm = (tripFrame m).Pm * P_core := by
    change (A * A_D) * (tripFrame m).Pm = (tripFrame m).Pm * (A * A_D)
    calc
      (A * A_D) * (tripFrame m).Pm = A * (A_D * (tripFrame m).Pm) := by noncomm_ring
      _ = A * ((tripFrame m).Pm * A_D) := by rw [hAD_Pm]
      _ = (A * (tripFrame m).Pm) * A_D := by noncomm_ring
      _ = ((tripFrame m).Pm * A) * A_D := by rw [hA_Pm]
      _ = (tripFrame m).Pm * (A * A_D) := by noncomm_ring
  refine ⟨IsDrazinInverse.projection_is_idempotent hD, ?_⟩
  exact tripFrame_coreProject_preserves_five_grades P_core X hCore_Pp hCore_Pm

/-- The genuine Nambu operator embedding is central-grade after any Drazin-core compression
that respects the two outer Peirce sectors.  Its grade-`+2` and grade-`-2` components remain zero. -/
theorem tripFrame_drazinCoreProject_tripotentEmbed_separation
    {m : Type*} [Fintype m] [DecidableEq m]
    (P_core : Matrix (Fin 2 × TripIdx m) (Fin 2 × TripIdx m) ℝ)
    (hPp : P_core * (tripFrame m).Pp = (tripFrame m).Pp * P_core)
    (hPm : P_core * (tripFrame m).Pm = (tripFrame m).Pm * P_core)
    (X : Matrix (Fin 2 × m) (Fin 2 × m) ℝ) :
    (tripFrame m).grade0 (drazinCoreProject P_core (tripotentEmbed X)) =
        drazinCoreProject P_core (tripotentEmbed X) ∧
    (tripFrame m).gradeP2 (drazinCoreProject P_core (tripotentEmbed X)) = 0 ∧
    (tripFrame m).gradeM2 (drazinCoreProject P_core (tripotentEmbed X)) = 0 := by
  have hgrades := tripFrame_coreProject_preserves_five_grades P_core (tripotentEmbed X) hPp hPm
  refine ⟨?_, ?_, ?_⟩
  · calc
      (tripFrame m).grade0 (drazinCoreProject P_core (tripotentEmbed X)) =
          drazinCoreProject P_core ((tripFrame m).grade0 (tripotentEmbed X)) := hgrades.2.2.1
      _ = drazinCoreProject P_core (tripotentEmbed X) := by
        rw [tripFrame_grade0_tripotentEmbed]
  · calc
      (tripFrame m).gradeP2 (drazinCoreProject P_core (tripotentEmbed X)) =
          drazinCoreProject P_core ((tripFrame m).gradeP2 (tripotentEmbed X)) := hgrades.1
      _ = 0 := by rw [tripFrame_gradeP2_tripotentEmbed]; simp [drazinCoreProject]
  · have hM2 : (tripFrame m).gradeM2 (tripotentEmbed X) = 0 := by
      unfold TripotentFrame.gradeM2
      rw [mul_assoc, tripotentEmbed_mul_tripFrame_Pp, mul_zero]
    calc
      (tripFrame m).gradeM2 (drazinCoreProject P_core (tripotentEmbed X)) =
          drazinCoreProject P_core ((tripFrame m).gradeM2 (tripotentEmbed X)) := hgrades.2.2.2.2
      _ = 0 := by rw [hM2]; simp [drazinCoreProject]

theorem drazinCoreProject_mem_observables {n : Type*} [Fintype n] [DecidableEq n]
    (P_core J X : Matrix n n ℝ)
    (hP_sa : IsSelfAdjoint P_core) (hJP : Commute J P_core)
    (hX : X ∈ observables J) :
    drazinCoreProject P_core X ∈ observables J := by
  have hXm := (mem_observables_iff J X).mp hX
  refine (mem_observables_iff J _).mpr ⟨?_, ?_⟩
  · unfold drazinCoreProject
    change star (P_core * X * P_core) = P_core * X * P_core
    simp only [star_mul, hP_sa.star_eq, hXm.1, mul_assoc]
  · unfold drazinCoreProject
    exact (hJP.mul_right hXm.2).mul_right hJP

theorem drazinCoreProject_zero_leakage {n : Type*} [Fintype n] [DecidableEq n]
    {A A_D : Matrix n n ℝ} {k : ℕ} (hDrazin : IsDrazinInverse A A_D k)
    (X : Matrix n n ℝ) :
    let P_core := IsDrazinInverse.projection A A_D
    let Q_rad := IsDrazinInverse.complementaryProjection A A_D
    Q_rad * drazinCoreProject P_core X = 0 ∧
    drazinCoreProject P_core X * Q_rad = 0 ∧
    P_core * drazinCoreProject P_core X * P_core = drazinCoreProject P_core X := by
  intro P_core Q_rad
  have hQP : Q_rad * P_core = 0 := IsDrazinInverse.complementaryProjection_mul_projection hDrazin
  have hPQ : P_core * Q_rad = 0 := IsDrazinInverse.projection_mul_complementaryProjection hDrazin
  have hPP : P_core * P_core = P_core := IsDrazinInverse.projection_is_idempotent hDrazin
  refine ⟨?_, ?_, ?_⟩
  · unfold drazinCoreProject
    calc Q_rad * (P_core * X * P_core) = (Q_rad * P_core) * (X * P_core) := by noncomm_ring
      _ = 0 := by rw [hQP, zero_mul]
  · unfold drazinCoreProject
    calc (P_core * X * P_core) * Q_rad = (P_core * X) * (P_core * Q_rad) := by noncomm_ring
      _ = 0 := by rw [hPQ, mul_zero]
  · unfold drazinCoreProject
    calc P_core * (P_core * X * P_core) * P_core
        = (P_core * P_core) * X * (P_core * P_core) := by noncomm_ring
      _ = P_core * X * P_core := by rw [hPP]

-- Explicit DecidableEq instances for nested Sigma/Sum carriers:
set_option synthInstance.maxSize 512 in
/-- Finite end-to-end nuclear metriplectic identities on the specified doubled-real matrix
carrier. The expectation-derivative conclusion is conditional on `hR`, which supplies the
derivative of the Gibbs density curve. This theorem does not construct a homogeneous
super-Grassmannian manifold or prove convergence to equilibrium. -/
theorem nuclear_block_nambu_tripotent_metriplectic_flow
    {β : Type*} [Fintype β] [DecidableEq β]
    {ι : β → Type*} [∀ b, Fintype (ι b)] [∀ b, DecidableEq (ι b)]
    {α : Type*} [Fintype α]
    (h_re h_im : ∀ b : β, Matrix (ι b) (ι b) ℝ)
    (hh_re : ∀ b, star (h_re b) = h_re b)
    (hh_im : ∀ b, star (h_im b) = -h_im b)
    (Δ_re Δ_im : Matrix (BlockIdx β ι) (BlockIdx β ι) ℝ)
    (hΔ_re : star Δ_re = -Δ_re) (hΔ_im : star Δ_im = -Δ_im)
    (A A_D : Matrix (Fin 2 × TripIdx (NambuIdx (BlockIdx β ι)))
      (Fin 2 × TripIdx (NambuIdx (BlockIdx β ι))) ℝ)
    {k : ℕ} (hDrazin : IsDrazinInverse A A_D k)
    (hP_sa : IsSelfAdjoint (IsDrazinInverse.projection A A_D))
    (hJP : Commute (J_phase : Matrix (Fin 2 × TripIdx (NambuIdx (BlockIdx β ι)))
      (Fin 2 × TripIdx (NambuIdx (BlockIdx β ι))) ℝ) (IsDrazinInverse.projection A A_D))
    (L_raw : α → Matrix (Fin 2 × TripIdx (NambuIdx (BlockIdx β ι)))
      (Fin 2 × TripIdx (NambuIdx (BlockIdx β ι))) ℝ)
    (hL_sa : ∀ i, IsSelfAdjoint (L_raw i))
    (hJL : ∀ i, Commute (J_phase : Matrix (Fin 2 × TripIdx (NambuIdx (BlockIdx β ι)))
      (Fin 2 × TripIdx (NambuIdx (BlockIdx β ι))) ℝ) (L_raw i))
    (K : ℝ → Matrix (Fin 2 × TripIdx (NambuIdx (BlockIdx β ι)))
      (Fin 2 × TripIdx (NambuIdx (BlockIdx β ι))) ℝ)
    (t : ℝ)
    (hK_sa : ∀ s, IsSelfAdjoint (K s))
    (hJK : ∀ s, Commute (J_phase : Matrix (Fin 2 × TripIdx (NambuIdx (BlockIdx β ι)))
      (Fin 2 × TripIdx (NambuIdx (BlockIdx β ι))) ℝ) (K s))
    (hPK : Commute (IsDrazinInverse.projection A A_D) (K t))
    (hR : HasDerivAt (fun s => density (K s))
      (gibbsMetriplecticField (K t)
        (generator (J_phase : Matrix (Fin 2 × TripIdx (NambuIdx (BlockIdx β ι)))
          (Fin 2 × TripIdx (NambuIdx (BlockIdx β ι))) ℝ)
          (drazinCoreProject (IsDrazinInverse.projection A A_D)
            (tripotentEmbed (nambuEmbed (blockDirectSum h_re) (blockDirectSum h_im) Δ_re Δ_im))))
        (fun i => drazinCoreProject (IsDrazinInverse.projection A A_D) (L_raw i))) t) :
    let F := tripFrame (NambuIdx (BlockIdx β ι))
    let J : Matrix (Fin 2 × TripIdx (NambuIdx (BlockIdx β ι)))
      (Fin 2 × TripIdx (NambuIdx (BlockIdx β ι))) ℝ := J_phase
    let P_core := IsDrazinInverse.projection A A_D
    let Q_rad := IsDrazinInverse.complementaryProjection A A_D
    let H_rep := tripotentEmbed (nambuEmbed (blockDirectSum h_re) (blockDirectSum h_im) Δ_re Δ_im)
    let H_core : observables J :=
      ⟨drazinCoreProject P_core H_rep,
        drazinCoreProject_mem_observables P_core J H_rep hP_sa hJP
          (tripotentEmbed_mem_observables _
            (nambuEmbed_mem_observables _ _ Δ_re Δ_im
              (by rw [blockDirectSum_star]; exact congrArg blockDirectSum (funext hh_re))
              (by rw [blockDirectSum_star]; change Matrix.blockDiagonal' (fun b => star (h_im b)) =
                    -Matrix.blockDiagonal' h_im
                  rw [← Matrix.blockDiagonal'_neg]
                  exact congrArg Matrix.blockDiagonal' (funext hh_im))
              hΔ_re hΔ_im))⟩
    let L_core : α → Matrix (Fin 2 × TripIdx (NambuIdx (BlockIdx β ι)))
      (Fin 2 × TripIdx (NambuIdx (BlockIdx β ι))) ℝ :=
      fun i => drazinCoreProject P_core (L_raw i)
    let field := gibbsMetriplecticField (K t) (generator J (H_core : Matrix _ _ ℝ)) L_core
    -- 1. H_rep lies strictly in grade0 (distinct from gradeP2):
    (F.grade0 H_rep = H_rep ∧ F.gradeP2 H_rep = 0) ∧
    -- 2. KKS skewness & Lie-algebraic Jacobi:
    (∀ X Y : observables J,
      gibbsSouriauForm (K t) J J_phase_star X Y =
        -gibbsSouriauForm (K t) J J_phase_star Y X) ∧
    (∀ X Y Z : observables J,
      gibbsSouriauForm (K t) J J_phase_star X (observableBracket J J_phase_star Y Z) +
        gibbsSouriauForm (K t) J J_phase_star Y (observableBracket J J_phase_star Z X) +
        gibbsSouriauForm (K t) J J_phase_star Z (observableBracket J J_phase_star X Y) = 0) ∧
    -- 3. Onsager symmetry & non-negativity:
    (∀ X Y : observables J,
      gibbsOnsagerForm (K t) J L_core X Y = gibbsOnsagerForm (K t) J L_core Y X) ∧
    (∀ X : observables J, 0 ≤ gibbsOnsagerForm (K t) J L_core X X) ∧
    -- 4. Reversible Casimir conservation of modular surprisal:
    gibbsSouriauForm (K t) J J_phase_star
      (surprisalObservable (K t) J (hK_sa t) (hJK t)) H_core = 0 ∧
    -- 5. Tangent admissibility inside observables J:
    (IsSelfAdjoint field ∧ Matrix.trace field = 0 ∧ Commute J field) ∧
    -- 6. Zero leakage into Q_rad = 1 - P_core (exact im(P_core) invariance):
    (Q_rad * field = 0 ∧ field * Q_rad = 0 ∧ P_core * field * P_core = field) ∧
    -- 7. Exact expectation derivative along the nuclear flow:
    (∀ X : observables J,
      HasDerivAt (fun s => InfoGeometry.Thermo.RealMatrixGibbs.expectation (K s) (X : Matrix _ _ ℝ))
        (gibbsSouriauForm (K t) J J_phase_star X H_core +
          gibbsOnsagerForm (K t) J L_core X
            (surprisalObservable (K t) J (hK_sa t) (hJK t))) t) := by
  intro F J P_core Q_rad H_rep H_core L_core field
  have hL_core_sa : ∀ i, IsSelfAdjoint (L_core i) := fun i => by
    change star (P_core * L_raw i * P_core) = P_core * L_raw i * P_core
    rw [star_mul, star_mul, hP_sa.star_eq, (hL_sa i).star_eq, mul_assoc]
  have hJL_core : ∀ i, Commute J (L_core i) := fun i =>
    (hJP.mul_right (hJL i)).mul_right hJP
  have hQ_leak : Q_rad * field = 0 ∧ field * Q_rad = 0 ∧ P_core * field * P_core = field := by
    have hρP : Commute P_core (density (K t)) :=
      ((density_commutes_iff (K t) P_core (hK_sa t)).mpr hPK.symm).symm
    have hρQ : Commute Q_rad (density (K t)) := (Commute.one_left _).sub_left hρP
    have hH_leak := drazinCoreProject_zero_leakage hDrazin H_rep
    have hL_leak : ∀ i, Q_rad * L_core i = 0 ∧ L_core i * Q_rad = 0 := fun i =>
      ⟨(drazinCoreProject_zero_leakage hDrazin (L_raw i)).1,
       (drazinCoreProject_zero_leakage hDrazin (L_raw i)).2.1⟩
    have hJQ : Commute J Q_rad := (Commute.one_right J).sub_right hJP
    have hG_left : Q_rad * generator J (H_core : Matrix _ _ ℝ) = 0 := by
      change Q_rad * -(J * (H_core : Matrix _ _ ℝ)) = 0
      rw [mul_neg, ← mul_assoc, ← hJQ.eq, mul_assoc, hH_leak.1, mul_zero, neg_zero]
    have hG_right : generator J (H_core : Matrix _ _ ℝ) * Q_rad = 0 := by
      change -(J * (H_core : Matrix _ _ ℝ)) * Q_rad = 0
      rw [neg_mul, mul_assoc, hH_leak.2.1, mul_zero, neg_zero]
    have hrev_left : Q_rad * matrixCommutatorCLM (generator J (H_core : Matrix _ _ ℝ))
        (density (K t)) = 0 := by
      simp only [matrixCommutatorCLM_apply, mul_sub]
      rw [← mul_assoc, hG_left, zero_mul, zero_sub, ← mul_assoc, hρQ.eq, mul_assoc, hG_left,
        mul_zero, neg_zero]
    have hrev_right : matrixCommutatorCLM (generator J (H_core : Matrix _ _ ℝ))
        (density (K t)) * Q_rad = 0 := by
      simp only [matrixCommutatorCLM_apply, sub_mul]
      rw [mul_assoc, ← hρQ.eq, ← mul_assoc, hG_right, zero_mul, zero_sub, mul_assoc, hG_right,
        mul_zero, neg_zero]
    have hons_left : Q_rad * gibbsOnsager (K t) L_core
        (InfoGeometry.Thermo.RealMatrixGibbs.surprisal (K t)) = 0 := by
      rw [gibbsOnsager_surprisal_heat (K t) L_core (hK_sa t), mul_neg, Finset.mul_sum]
      rw [Finset.sum_eq_zero, neg_zero]
      intro i _
      have hcomm_left : Q_rad * (L_core i * density (K t) - density (K t) * L_core i) = 0 := by
        rw [mul_sub, ← mul_assoc, (hL_leak i).1, zero_mul, zero_sub, ← mul_assoc, hρQ.eq,
          mul_assoc, (hL_leak i).1, mul_zero, neg_zero]
      simp only [matrixCommutatorCLM_apply, (hL_core_sa i).star_eq]
      calc Q_rad * (L_core i * (L_core i * density (K t) - density (K t) * L_core i) -
              (L_core i * density (K t) - density (K t) * L_core i) * L_core i)
          = (Q_rad * L_core i) * (L_core i * density (K t) - density (K t) * L_core i) -
              (Q_rad * (L_core i * density (K t) - density (K t) * L_core i)) * L_core i := by
                noncomm_ring
        _ = 0 := by rw [(hL_leak i).1, hcomm_left, zero_mul, zero_mul, sub_zero]
    have hons_right : gibbsOnsager (K t) L_core
        (InfoGeometry.Thermo.RealMatrixGibbs.surprisal (K t)) * Q_rad = 0 := by
      rw [gibbsOnsager_surprisal_heat (K t) L_core (hK_sa t), neg_mul, Finset.sum_mul]
      rw [Finset.sum_eq_zero, neg_zero]
      intro i _
      have hcomm_right : (L_core i * density (K t) - density (K t) * L_core i) * Q_rad = 0 := by
        rw [sub_mul, mul_assoc, ← hρQ.eq, ← mul_assoc, (hL_leak i).2, zero_mul, zero_sub,
          mul_assoc, (hL_leak i).2, mul_zero, neg_zero]
      simp only [matrixCommutatorCLM_apply, (hL_core_sa i).star_eq]
      calc (L_core i * (L_core i * density (K t) - density (K t) * L_core i) -
              (L_core i * density (K t) - density (K t) * L_core i) * L_core i) * Q_rad
          = L_core i * ((L_core i * density (K t) - density (K t) * L_core i) * Q_rad) -
              (L_core i * density (K t) - density (K t) * L_core i) * (L_core i * Q_rad) := by
                noncomm_ring
        _ = 0 := by rw [hcomm_right, (hL_leak i).2, mul_zero, mul_zero, sub_zero]
    have hQF : Q_rad * field = 0 := by
      change Q_rad * (matrixCommutatorCLM _ _ + gibbsOnsager _ _ _) = 0
      rw [mul_add, hrev_left, hons_left, add_zero]
    have hFQ : field * Q_rad = 0 := by
      change (matrixCommutatorCLM _ _ + gibbsOnsager _ _ _) * Q_rad = 0
      rw [add_mul, hrev_right, hons_right, add_zero]
    have hPFP : P_core * field * P_core = field := by
      have hP_eq : P_core = 1 - Q_rad := by
        dsimp [Q_rad, IsDrazinInverse.complementaryProjection]; noncomm_ring
      calc P_core * field * P_core
          = (1 - Q_rad) * field * (1 - Q_rad) := by rw [hP_eq]
        _ = field - Q_rad * field - field * Q_rad + Q_rad * field * Q_rad := by noncomm_ring
        _ = field := by rw [hQF, hFQ, zero_mul, sub_zero, sub_zero, add_zero]
    exact ⟨hQF, hFQ, hPFP⟩
  refine ⟨⟨tripFrame_grade0_tripotentEmbed _, tripFrame_gradeP2_tripotentEmbed _⟩,
    fun X Y => gibbsSouriauForm_skew (K t) J J_phase_star X Y,
    fun X Y Z => gibbsSouriauForm_jacobi (K t) J J_phase_star X Y Z,
    fun X Y => gibbsOnsagerForm_symm (K t) J L_core (hK_sa t) X Y,
    fun X => gibbsOnsagerForm_nonneg (K t) J L_core (hK_sa t) X,
    gibbsSouriauForm_surprisal (K t) J J_phase_star (hK_sa t) (hJK t) H_core,
    gibbsSouriauMetriplectic_tangent (K t) J J_phase_star L_core H_core (hK_sa t) (hJK t)
      hL_core_sa hJL_core,
    hQ_leak,
    fun X => hasDerivAt_expectation_souriauMetriplectic K J J_phase_star L_core H_core X t
      (hK_sa t) (hJK t) hR⟩

set_option synthInstance.maxSize 512 in
/-- Constructive instantiation of `MetriplecticStructure (observables J_phase) ℝ` when the
core-projected Onsager frame commutes with the core-projected nuclear Hamiltonian `H_core`. -/
def nuclear_block_nambu_tripotent_metriplecticStructure
    {β : Type*} [Fintype β] [DecidableEq β]
    {ι : β → Type*} [∀ b, Fintype (ι b)] [∀ b, DecidableEq (ι b)]
    {α : Type*} [Fintype α]
    (h_re h_im : ∀ b : β, Matrix (ι b) (ι b) ℝ)
    (hh_re : ∀ b, star (h_re b) = h_re b)
    (hh_im : ∀ b, star (h_im b) = -h_im b)
    (Δ_re Δ_im : Matrix (BlockIdx β ι) (BlockIdx β ι) ℝ)
    (hΔ_re : star Δ_re = -Δ_re) (hΔ_im : star Δ_im = -Δ_im)
    (A A_D : Matrix (Fin 2 × TripIdx (NambuIdx (BlockIdx β ι)))
      (Fin 2 × TripIdx (NambuIdx (BlockIdx β ι))) ℝ)
    (hP_sa : IsSelfAdjoint (IsDrazinInverse.projection A A_D))
    (hJP : Commute (J_phase : Matrix (Fin 2 × TripIdx (NambuIdx (BlockIdx β ι)))
      (Fin 2 × TripIdx (NambuIdx (BlockIdx β ι))) ℝ) (IsDrazinInverse.projection A A_D))
    (L_raw : α → Matrix (Fin 2 × TripIdx (NambuIdx (BlockIdx β ι)))
      (Fin 2 × TripIdx (NambuIdx (BlockIdx β ι))) ℝ)
    (K : Matrix (Fin 2 × TripIdx (NambuIdx (BlockIdx β ι)))
      (Fin 2 × TripIdx (NambuIdx (BlockIdx β ι))) ℝ)
    (hK : IsSelfAdjoint K)
    (hJK : Commute (J_phase : Matrix (Fin 2 × TripIdx (NambuIdx (BlockIdx β ι)))
      (Fin 2 × TripIdx (NambuIdx (BlockIdx β ι))) ℝ) K)
    (hLH : ∀ i, Commute
      (drazinCoreProject (IsDrazinInverse.projection A A_D) (L_raw i))
      (drazinCoreProject (IsDrazinInverse.projection A A_D)
        (tripotentEmbed (nambuEmbed (blockDirectSum h_re) (blockDirectSum h_im) Δ_re Δ_im)))) :
    InfoGeometry.Geometry.MetriplecticStructure
      (observables (J_phase : Matrix (Fin 2 × TripIdx (NambuIdx (BlockIdx β ι)))
        (Fin 2 × TripIdx (NambuIdx (BlockIdx β ι))) ℝ)) ℝ :=
  let P_core := IsDrazinInverse.projection A A_D
  let H_core : observables J_phase :=
    ⟨drazinCoreProject P_core
      (tripotentEmbed (nambuEmbed (blockDirectSum h_re) (blockDirectSum h_im) Δ_re Δ_im)),
      drazinCoreProject_mem_observables P_core J_phase _ hP_sa hJP
        (tripotentEmbed_mem_observables _
          (nambuEmbed_mem_observables _ _ Δ_re Δ_im
            (by rw [blockDirectSum_star]; exact congrArg blockDirectSum (funext hh_re))
            (by rw [blockDirectSum_star]; change Matrix.blockDiagonal' (fun b => star (h_im b)) =
                  -Matrix.blockDiagonal' h_im
                rw [← Matrix.blockDiagonal'_neg]
                exact congrArg Matrix.blockDiagonal' (funext hh_im))
            hΔ_re hΔ_im))⟩
  gibbsSouriauMetriplectic K J_phase J_phase_star
    (fun i => drazinCoreProject P_core (L_raw i)) H_core hK hJK hLH

/-- Spectral Souriau–Legendre identity, entropy non-negativity, and BKM Fisher metric
positive semidefiniteness from `SouriauNuclearThermodynamicsKernel`, pairing with the
noncommutative `RealPhaseSouriauMetriplectic` flow on the Erlangen carrier. -/
theorem nuclear_souriau_kernel_thermodynamic_bounds {m d : ℕ} [NeZero d]
    (k : Fin d → ℝ) (W : Fin d → Fin d → ℝ) (hW : ∀ i j, 0 ≤ W i j)
    (O : Fin m → Fin d → Fin d → ℝ) (v : Fin m → ℝ) :
    Real.log (SouriauNuclearThermodynamicsKernel.souriauZ k) +
        ∑ i : Fin d, SouriauNuclearThermodynamicsKernel.souriauProb k i * k i =
      -∑ i : Fin d, SouriauNuclearThermodynamicsKernel.souriauProb k i *
        Real.log (SouriauNuclearThermodynamicsKernel.souriauProb k i) ∧
    0 ≤ -∑ i : Fin d, SouriauNuclearThermodynamicsKernel.souriauProb k i *
      Real.log (SouriauNuclearThermodynamicsKernel.souriauProb k i) ∧
    0 ≤ ∑ a : Fin m, ∑ c : Fin m,
      v a * SouriauNuclearThermodynamicsKernel.bkmMetric W O a c * v c :=
  ⟨SouriauNuclearThermodynamicsKernel.souriau_legendre_entropy_identity k,
   SouriauNuclearThermodynamicsKernel.souriau_entropy_nonneg k,
   SouriauNuclearThermodynamicsKernel.bkmMetric_psd W O hW v⟩

end NuclearMetriplecticFlow

end InfoGeometry.Thermodynamics.NuclearBlockNambuTripotentFlow
