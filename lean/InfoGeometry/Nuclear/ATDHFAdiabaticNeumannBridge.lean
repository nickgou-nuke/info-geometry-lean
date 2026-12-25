/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Algebraic.ThoulessValatinStaticSoftMode
import InfoGeometry.Algebraic.GoldstoneThoulessValatinDrazin
import InfoGeometry.OperatorAlgebra.PeirceSpine.NuclearThoulessDensity
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity

/-!
# ATDHF Adiabatic Density Expansion, Time-Reversal Selection, and Cranking–Neumann Bridge

Formalizes the remaining algebraic/audit structure from `ThoulessValatinAudit`
(reusing `ThoulessValatinStaticSoftMode` and `GoldstoneThoulessValatinDrazin`
without duplicating existing theorems) together with the ATDHF–cranking
formalism of Li–Nikšić–Ring–Vretenar–Yao–Meng (`arXiv:1209.6075v1`):

1. **Noncommutative Neumann / Newton–Schulz & Kernel Obstructions:**
   `finiteNeumannInverse`, `finiteNeumannInverse_residual`,
   `finiteNeumannInverse_exact_of_nilpotent_residual`,
   `newtonSchulz_fixed_of_outer_inverse`, `projectedNewtonSchulz_residual`,
   `no_left_inverse_of_nonzero_kernel`, `no_right_inverse_of_nonzero_kernel`,
   and `squareZero_commuting_outer_inverse_eq_zero`.
2. **Soft-Mode Endpoint & Symplectic Rotor Contrast:**
   `softCore_symmetric`, `softCore_posSemidef`, `softResponse_solves`,
   `softResponse_value`, `no_response_at_zero`, `positive_responses_unbounded`,
   `candidate_value_at_zero`, `staticSource_eq_symplectic_pairing`, and the
   canonical 2×2 rotor (`rotorStiffness`, `rotorGenerator`, Moore–Penrose
   certificate vs. `D = 0` Drazin radical retention).
3. **ATDHF Density Expansion (`1209.6075v1` Eqs. 1–14):**
   First- and second-order adiabatic density corrections `ρ₁`, `ρ₂` for an
   idempotent Hermitian `ρ₀` and Hermitian generator `χ`, proving `ρ₁` is
   Hermitian and purely `ph`/`hp` (`ρ₀ * ρ₁ * ρ₀ = 0`, `σ₀ * ρ₁ * σ₀ = 0`),
   and `ρ₂` is purely `hh`/`pp` (`ρ₀ * ρ₂ * σ₀ = 0`, `σ₀ * ρ₂ * ρ₀ = 0`)
   when `χ` is off-diagonal.
4. **Time-Reversal Parity Selection (`1209.6075v1` Eq. 14):**
   For any conjugate-linear ring involution `T_rev` preserving `Trace` up to
   conjugation and fixing `ρ₀`, `χ`, proves `T_rev ρ₁ = -ρ₁`, `T_rev ρ₂ = ρ₂`,
   and `Matrix.trace (Q * ρ₁) = 0` for every Hermitian time-even observable `Q`.
5. **Cranking–Neumann Induction (`1209.6075v1` Eqs. 37–48):**
   Proves by induction that the `k`-step iterative cranking response
   `crankingIter M₀ V jx Ω k` equals the finite Neumann partial sum
   `Ω • M₀ *ᵥ (∑ m ∈ Finset.range (k + 1), (-V * M₀) ^ m *ᵥ jx)` and
   coincides with `finiteNeumannInverse (1 + V * M₀) 1 (k + 1)`.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Nuclear.ATDHFAdiabaticNeumannBridge

open Matrix
open InfoGeometry.Canonical.Drazin
open InfoGeometry.Algebraic.GoldstoneThoulessValatinDrazin
open InfoGeometry.Algebraic.ThoulessValatinStaticSoftMode

/-! ## 1. Noncommutative Neumann, Newton–Schulz, and Kernel Obstructions -/

section RingIdentities

variable {R : Type*} [Ring R]

/-- One step of Newton–Schulz iteration `X (2 - A X)`. -/
def newtonSchulz (A X : R) : R := X * (2 - A * X)

/-- Every outer inverse `X A X = X` is a fixed point of Newton–Schulz iteration. -/
theorem newtonSchulz_fixed_of_outer_inverse (A X : R) (hX : X * A * X = X) :
    newtonSchulz A X = X := by
  calc
    newtonSchulz A X = X + X - X * A * X := by
      unfold newtonSchulz
      noncomm_ring
    _ = X := by rw [hX]; noncomm_ring

/-- Finite geometric polynomial `∑_{j=0}^{n-1} r^j` in a noncommutative ring. -/
def geometricPolynomial (r : R) : ℕ → R
  | 0 => 0
  | n + 1 => geometricPolynomial r n + r ^ n

theorem geometricPolynomial_left (r : R) (n : ℕ) :
    (1 - r) * geometricPolynomial r n = 1 - r ^ n := by
  induction n with
  | zero => simp [geometricPolynomial]
  | succ n ih =>
      rw [geometricPolynomial, mul_add, ih, pow_succ']
      noncomm_ring

theorem geometricPolynomial_eq_sum {S : Type*} [Ring S] (r : S) (n : ℕ) :
    geometricPolynomial r n = ∑ m ∈ Finset.range n, r ^ m := by
  induction n with
  | zero => simp [geometricPolynomial]
  | succ n ih =>
      rw [geometricPolynomial, Finset.sum_range_succ, ih]

/-- Finite `n`-term Neumann inverse approximation `X ∑_{j=0}^{n-1} (1 - A X)^j`. -/
def finiteNeumannInverse (A X : R) (n : ℕ) : R :=
  X * geometricPolynomial (1 - A * X) n

/-- Exact finite Neumann residual identity `1 - A G_n = (1 - A X)^n`. -/
theorem finiteNeumannInverse_residual (A X : R) (n : ℕ) :
    1 - A * finiteNeumannInverse A X n = (1 - A * X) ^ n := by
  have h := geometricPolynomial_left (1 - A * X) n
  rw [show 1 - (1 - A * X) = A * X by noncomm_ring] at h
  unfold finiteNeumannInverse
  rw [← mul_assoc, h]
  noncomm_ring

/-- If the initial residual `(1 - A X)^n` vanishes, the finite Neumann sum is an
exact right inverse of `A`. -/
theorem finiteNeumannInverse_exact_of_nilpotent_residual (A X : R) (n : ℕ)
    (hn : (1 - A * X) ^ n = 0) :
    A * finiteNeumannInverse A X n = 1 := by
  have h := finiteNeumannInverse_residual A X n
  rw [hn] at h
  exact (sub_eq_zero.mp h).symm

/-- Projected Newton–Schulz step onto an idempotent subspace projector `P`. -/
def projectedNewtonSchulz (A X P : R) : R := X * (2 * P - A * X)

/-- Projected Newton–Schulz squares the residual `P - A X` when `P` is
idempotent and supports `A X` on both sides. -/
theorem projectedNewtonSchulz_residual (A X P : R)
    (hP : P * P = P) (hleft : P * (A * X) = A * X)
    (hright : (A * X) * P = A * X) :
    P - A * projectedNewtonSchulz A X P = (P - A * X) ^ 2 := by
  calc
    P - A * projectedNewtonSchulz A X P =
        P - (A * X) * P - (A * X) * P + (A * X) * (A * X) := by
      unfold projectedNewtonSchulz
      noncomm_ring
    _ = P - A * X - A * X + (A * X) * (A * X) := by simp only [hright]
    _ = P * P - P * (A * X) - (A * X) * P + (A * X) * (A * X) := by
      rw [hP, hleft, hright]
    _ = (P - A * X) ^ 2 := by rw [pow_two]; noncomm_ring

/-- A commuting outer inverse of a square-zero element must vanish. -/
theorem squareZero_commuting_outer_inverse_eq_zero (A D : R)
    (hA : A ^ 2 = 0) (hcomm : A * D = D * A) (hD : D * A * D = D) :
    D = 0 := by
  have hAA : A * A = 0 := by simpa [pow_two] using hA
  have hADA : A * D * A = 0 := by
    calc
      A * D * A = (D * A) * A := by rw [hcomm]
      _ = D * (A * A) := by noncomm_ring
      _ = 0 := by rw [hAA]; simp
  calc
    D = D * A * D := hD.symm
    _ = D * A * (D * A * D) := by simp only [hD]
    _ = D * (A * D * A) * D := by noncomm_ring
    _ = 0 := by rw [hADA]; simp

/-- Any canonical Drazin inverse of a square-zero ring element is zero. -/
theorem squareZero_isDrazinInverse_eq_zero (A D : R) (k : ℕ)
    (hA : A ^ 2 = 0) (hD : IsDrazinInverse A D k) : D = 0 :=
  squareZero_commuting_outer_inverse_eq_zero A D hA hD.comm hD.idempotent

end RingIdentities

section LinearResponses

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A nonzero kernel vector obstructs every left inverse. -/
theorem no_left_inverse_of_nonzero_kernel (A X : Module.End K V) (v : V)
    (hv : A v = 0) (hv0 : v ≠ 0) : X * A ≠ 1 := by
  intro h
  have hfix : (1 - X * A) v = v := by
    change v - X (A v) = v
    rw [hv, map_zero, sub_zero]
  rw [h, sub_self] at hfix
  exact hv0 (by simpa using hfix.symm)

/-- In finite dimension, a nonzero kernel vector also obstructs every right inverse. -/
theorem no_right_inverse_of_nonzero_kernel [FiniteDimensional K V]
    (A X : Module.End K V) (v : V) (hv : A v = 0) (hv0 : v ≠ 0) :
    A * X ≠ 1 := by
  intro h
  have hsurj : Function.Surjective A := by
    intro b
    refine ⟨X b, ?_⟩
    have hb := congrArg (fun F : Module.End K V => F b) h
    simpa using hb
  have hinj : Function.Injective A := LinearMap.injective_iff_surjective.mpr hsurj
  apply hv0
  apply hinj
  simpa using hv

end LinearResponses

/-! ## 2. Soft-Mode Endpoint Obstruction & Canonical 2×2 Symplectic Rotor -/

section SoftModeResponse

abbrev Matrix2 := Matrix (Fin 2) (Fin 2) ℝ

def nonzeroCore (ε : ℝ) : Matrix2 := !![ε, 0; 0, 1]

def nonzeroCoreInverse (ε : ℝ) : Matrix2 := !![ε⁻¹, 0; 0, 1]

def positionSource : Fin 2 → ℝ := ![1, 0]

def momentumSource : Fin 2 → ℝ := ![0, 1]

theorem nonzeroCore_inverse_certificate (ε : ℝ) (hε : ε ≠ 0) :
    nonzeroCore ε * nonzeroCoreInverse ε = 1 ∧
    nonzeroCoreInverse ε * nonzeroCore ε = 1 := by
  constructor <;> ext i j <;>
    fin_cases i <;> fin_cases j <;>
    simp [nonzeroCore, nonzeroCoreInverse, Matrix.mul_apply, Fin.sum_univ_two, hε]

theorem softCore_symmetric (ε : ℝ) : (nonzeroCore ε).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [nonzeroCore, Matrix.transpose_apply]

theorem softCore_posSemidef (ε : ℝ) (hε : 0 ≤ ε) :
    (nonzeroCore ε).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · exact Matrix.isHermitian_iff_isSymm.mpr (softCore_symmetric ε)
  · intro x
    have h0 := mul_nonneg hε (sq_nonneg (x 0))
    have h1 := sq_nonneg (x 1)
    simpa [nonzeroCore, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      pow_two, mul_comm, mul_left_comm, mul_assoc] using add_nonneg h0 h1

theorem softResponse_solves (ε : ℝ) (hε : ε ≠ 0) :
    nonzeroCore ε *ᵥ (nonzeroCoreInverse ε *ᵥ positionSource) = positionSource := by
  rw [Matrix.mulVec_mulVec, (nonzeroCore_inverse_certificate ε hε).1]
  simp

theorem softResponse_value (ε : ℝ) :
    responseValue positionSource (nonzeroCoreInverse ε *ᵥ positionSource) = ε⁻¹ := by
  simp [responseValue, positionSource, nonzeroCoreInverse,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem no_response_at_zero (x : Fin 2 → ℝ) :
    nonzeroCore 0 *ᵥ x ≠ positionSource := by
  intro h
  have h0 := congrArg (fun v : Fin 2 → ℝ => v 0) h
  norm_num [nonzeroCore, positionSource, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two] at h0

theorem positive_responses_unbounded (M : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ M < responseValue positionSource
      (nonzeroCoreInverse ε *ᵥ positionSource) := by
  refine ⟨(|M| + 1)⁻¹, inv_pos.mpr (by positivity), ?_⟩
  rw [softResponse_value, inv_inv]
  have hlt : M < |M| + 1 := by linarith [le_abs_self M]
  exact hlt

theorem candidate_value_at_zero :
    responseValue positionSource (nonzeroCoreInverse 0 *ᵥ positionSource) = 0 := by
  simp [softResponse_value]

end SoftModeResponse

section GeneralStaticJordanSymplectic

variable {n : Type*} [Fintype n]

/-- For any skew-symmetric `J : Matrix n n ℝ` (`Jᵀ = -J`), the static source
pairing `(-(J *ᵥ v)) ⬝ᵥ z` equals the symplectic pairing `v ⬝ᵥ (J *ᵥ z)`. -/
theorem staticSource_eq_symplectic_pairing (J : Matrix n n ℝ) (v z : n → ℝ)
    (hJt : J.transpose = -J) :
    dotProduct (-(J *ᵥ v)) z = dotProduct v (J *ᵥ z) := by
  have htrans := Matrix.dotProduct_transpose_mulVec J v z
  rw [hJt, Matrix.neg_mulVec, dotProduct_neg] at htrans
  rw [neg_dotProduct, dotProduct_comm (J *ᵥ v) z, ← htrans, neg_neg]

/-- Combined static-to-Jordan symplectic chain in arbitrary finite dimension:
reuses `static_solution_to_drazin_chain` from `ThoulessValatinStaticSoftMode` and
verifies both the Jordan-pair relations and the exact symplectic pairing. -/
theorem static_jordan_symplectic_chain [DecidableEq n]
    (D : SymplecticIndex2Drazin ℝ (n → ℝ))
    (J H : Matrix n n ℝ) (v z : n → ℝ)
    (hv : v ≠ 0) (hJ : J * J = -1) (hJt : J.transpose = -J)
    (hHv : H *ᵥ v = 0) (hHz : H *ᵥ z = -(J *ᵥ v))
    (hM : D.M = Matrix.mulVecLin (J * H))
    (hω : ∀ x y, D.ω x y = dotProduct x (J *ᵥ y)) :
    D.M v = 0 ∧ D.M z = v ∧ D.M z ≠ 0 ∧
      D.Qrad v = v ∧ D.Qrad z = z ∧ D.Nrad z = v ∧
      dotProduct (-(J *ᵥ v)) z = D.ω v z := by
  obtain ⟨hMv, hMz, hMz_ne, hQv, _, hQz, _, hNz, hpair⟩ :=
    static_solution_to_drazin_chain D J H v z hv hJ hJt hHv hHz hM hω
  exact ⟨hMv, hMz, hMz_ne, hQv, hQz, hNz, hpair⟩

end GeneralStaticJordanSymplectic

section CanonicalRotor

def canonicalJ : Matrix2 := !![0, 1; -1, 0]

def rotorStiffness (I : ℝ) : Matrix2 := !![0, 0; 0, I⁻¹]

def rotorStiffnessPlus (I : ℝ) : Matrix2 := !![0, 0; 0, I]

def rotorGenerator (I : ℝ) : Matrix2 := canonicalJ * rotorStiffness I

theorem canonicalJ_square : canonicalJ * canonicalJ = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [canonicalJ, Matrix.mul_apply, Fin.sum_univ_two]

theorem canonicalJ_transpose : canonicalJ.transpose = -canonicalJ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [canonicalJ, Matrix.transpose_apply]

theorem rotorStiffness_symmetric (I : ℝ) :
    (rotorStiffness I).transpose = rotorStiffness I := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotorStiffness, Matrix.transpose_apply]

theorem rotorGenerator_matrix (I : ℝ) :
    rotorGenerator I = !![0, I⁻¹; 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotorGenerator, canonicalJ, rotorStiffness, Matrix.mul_apply, Fin.sum_univ_two]

theorem rotorGenerator_square_zero (I : ℝ) : (rotorGenerator I) ^ 2 = 0 := by
  rw [pow_two, rotorGenerator_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem rotorGenerator_ne_zero (I : ℝ) (hI : 0 < I) : rotorGenerator I ≠ 0 := by
  intro h
  have h01 := congrArg (fun A : Matrix2 => A 0 1) h
  rw [rotorGenerator_matrix] at h01
  simp [ne_of_gt hI] at h01

theorem rotorGenerator_drazin_zero (I : ℝ) :
    IsDrazinInverse (rotorGenerator I) 0 2 := by
  refine IsDrazinInverse.mk (by simp) (by simp) ?_
  simp only [mul_zero]
  exact (rotorGenerator_square_zero I).symm

/-- Any canonical Drazin inverse of `rotorGenerator I` vanishes, even though
`rotorGenerator I` retains `I⁻¹` off-diagonally. -/
theorem rotorGenerator_any_drazin_eq_zero (I : ℝ) (D : Matrix2) (k : ℕ)
    (hD : IsDrazinInverse (rotorGenerator I) D k) : D = 0 :=
  squareZero_isDrazinInverse_eq_zero (rotorGenerator I) D k (rotorGenerator_square_zero I) hD

/-- All four real Moore–Penrose equations for `rotorStiffness I` with `rotorStiffnessPlus I`. -/
theorem rotorStiffness_mp_certificate (I : ℝ) (hI : 0 < I) :
    rotorStiffness I * rotorStiffnessPlus I * rotorStiffness I = rotorStiffness I ∧
    rotorStiffnessPlus I * rotorStiffness I * rotorStiffnessPlus I = rotorStiffnessPlus I ∧
    (rotorStiffness I * rotorStiffnessPlus I).transpose =
      rotorStiffness I * rotorStiffnessPlus I ∧
    (rotorStiffnessPlus I * rotorStiffness I).transpose =
      rotorStiffnessPlus I * rotorStiffness I := by
  have hI0 : I ≠ 0 := ne_of_gt hI
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotorStiffness, rotorStiffnessPlus, Matrix.mul_apply,
        Matrix.transpose_apply, Fin.sum_univ_two, hI0]

theorem rotor_staticResponse_solves (I : ℝ) (hI : 0 < I) :
    rotorStiffness I *ᵥ (rotorStiffnessPlus I *ᵥ momentumSource) = momentumSource := by
  have hI0 : I ≠ 0 := ne_of_gt hI
  ext i
  fin_cases i <;>
    simp [rotorStiffness, rotorStiffnessPlus, momentumSource,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, hI0]

theorem rotor_staticResponse_moment (I : ℝ) :
    responseValue momentumSource (rotorStiffnessPlus I *ᵥ momentumSource) = I := by
  simp [responseValue, rotorStiffnessPlus, momentumSource,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem radical_entry_retains_inertia (I : ℝ) : ((rotorGenerator I) 0 1)⁻¹ = I := by
  rw [rotorGenerator_matrix]
  simp

private def canonicalSymplecticForm : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] ℝ where
  toFun x :=
    { toFun := fun y => dotProduct x (canonicalJ *ᵥ y)
      map_add' := fun y z => by simp [Matrix.mulVec_add, dotProduct_add]
      map_smul' := fun c y => by simp [Matrix.mulVec_smul, dotProduct_smul] }
  map_add' x y := by
    ext z
    simp [add_dotProduct]
  map_smul' c x := by
    ext z
    simp [smul_dotProduct]

/-- Genuine `SymplecticIndex2Drazin` witness for the canonical 2×2 rotor:
`D = 0` (`MD = 0`), while `Nrad` carries the full Jordan chain and retains `I`. -/
def rotorGeneratorSymplecticDrazin (I : ℝ) : SymplecticIndex2Drazin ℝ (Fin 2 → ℝ) where
  M := Matrix.mulVecLin (rotorGenerator I)
  MD := 0
  drazin := by
    have hsq : Matrix.mulVecLin (rotorGenerator I) ^ 2 = 0 := by
      refine LinearMap.ext fun v => ?_
      have hmat : rotorGenerator I * rotorGenerator I = 0 := by
        simpa [pow_two] using rotorGenerator_square_zero I
      simp [pow_two, hmat]
    refine IsDrazinInverse.mk (by simp) (by simp) ?_
    simp [hsq]
  ω := canonicalSymplecticForm
  ω_alt := fun x => by
    change dotProduct x (canonicalJ *ᵥ x) = 0
    simp [canonicalJ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hcomm : x 0 * x 1 - x 1 * x 0 = 0 := by ring
    exact hcomm
  ω_nondegenerate := fun x hx => by
    have h0 : dotProduct x (canonicalJ *ᵥ ![0, 1]) = 0 := hx ![0, 1]
    have h1 : dotProduct x (canonicalJ *ᵥ ![1, 0]) = 0 := hx ![1, 0]
    simp [canonicalJ, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
    ext i
    fin_cases i
    · exact h0
    · exact h1
  ham := fun x y => by
    change dotProduct (rotorGenerator I *ᵥ x) (canonicalJ *ᵥ y) +
      dotProduct x (canonicalJ *ᵥ (rotorGenerator I *ᵥ y)) = 0
    rw [rotorGenerator_matrix]
    simp [canonicalJ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [mul_assoc (I⁻¹), mul_left_comm (I⁻¹), add_neg_cancel]

/-- On `rotorGeneratorSymplecticDrazin`, the Drazin core vanishes (`MD = 0`),
while the radical Jordan chain `Nrad (I • momentumSource) = positionSource` and
the symplectic pairing recover the inertia `I`. -/
theorem rotorGeneratorSymplecticDrazin_retains_inertia (I : ℝ) (hI : 0 < I) :
    (rotorGeneratorSymplecticDrazin I).MD = 0 ∧
    (rotorGeneratorSymplecticDrazin I).Qrad positionSource = positionSource ∧
    (rotorGeneratorSymplecticDrazin I).Qrad (I • momentumSource) = I • momentumSource ∧
    (rotorGeneratorSymplecticDrazin I).Nrad (I • momentumSource) = positionSource ∧
    (rotorGeneratorSymplecticDrazin I).ω positionSource (I • momentumSource) = I := by
  have hI0 : I ≠ 0 := ne_of_gt hI
  have hpos_ne : positionSource ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : Fin 2 → ℝ => v 0) h
    norm_num [positionSource] at h0
  have hHv : rotorStiffness I *ᵥ positionSource = 0 := by
    ext i
    fin_cases i <;>
      simp [rotorStiffness, positionSource, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hHz : rotorStiffness I *ᵥ (I • momentumSource) = -(canonicalJ *ᵥ positionSource) := by
    ext i
    fin_cases i <;>
      simp [rotorStiffness, canonicalJ, positionSource, momentumSource,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two, hI0]
  obtain ⟨_, _, _, hQv, hQz, hNz, hpair⟩ :=
    static_jordan_symplectic_chain (rotorGeneratorSymplecticDrazin I) canonicalJ
      (rotorStiffness I) positionSource (I • momentumSource) hpos_ne
      canonicalJ_square canonicalJ_transpose hHv hHz rfl (fun _ _ => rfl)
  refine ⟨rfl, hQv, hQz, hNz, ?_⟩
  rw [← hpair]
  simp [canonicalJ, positionSource, momentumSource, dotProduct, Fin.sum_univ_two]

end CanonicalRotor

/-! ## 3. ATDHF Adiabatic Density Expansion (`1209.6075v1` Eqs. 1–14) -/

section ATDHFDensityExpansion

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Particle-space projector `σ₀ = 1 - ρ₀` complementary to hole projector `ρ₀`. -/
def particleProjector (ρ₀ : Matrix n n ℂ) : Matrix n n ℂ := 1 - ρ₀

/-- First-order adiabatic density correction `ρ₁ = i [χ, ρ₀]` (`1209.6075v1` Eq. 3). -/
def atdhfRho1 (ρ₀ χ : Matrix n n ℂ) : Matrix n n ℂ :=
  Complex.I • (χ * ρ₀ - ρ₀ * χ)

/-- Second-order adiabatic density correction `ρ₂ = -1/2 [χ, [χ, ρ₀]]` (`1209.6075v1` Eq. 4). -/
def atdhfRho2 (ρ₀ χ : Matrix n n ℂ) : Matrix n n ℂ :=
  -(1 / 2 : ℂ) • (χ * (χ * ρ₀ - ρ₀ * χ) - (χ * ρ₀ - ρ₀ * χ) * χ)

lemma particleProjector_mul_hole {ρ₀ : Matrix n n ℂ} (hρ₀ : ρ₀ * ρ₀ = ρ₀) :
    particleProjector ρ₀ * ρ₀ = 0 := by
  unfold particleProjector
  rw [sub_mul, one_mul, hρ₀, sub_self]

lemma hole_mul_particleProjector {ρ₀ : Matrix n n ℂ} (hρ₀ : ρ₀ * ρ₀ = ρ₀) :
    ρ₀ * particleProjector ρ₀ = 0 := by
  unfold particleProjector
  rw [mul_sub, mul_one, hρ₀, sub_self]

omit [Fintype n] in
lemma hole_add_particleProjector (ρ₀ : Matrix n n ℂ) :
    ρ₀ + particleProjector ρ₀ = 1 := by
  unfold particleProjector
  abel

/-- `ρ₁` has vanishing hole-hole (`ρ₀ * ρ₁ * ρ₀ = 0`) block (`1209.6075v1` §II). -/
theorem atdhfRho1_hole_hole {ρ₀ χ : Matrix n n ℂ} (hρ₀ : ρ₀ * ρ₀ = ρ₀) :
    ρ₀ * atdhfRho1 ρ₀ χ * ρ₀ = 0 := by
  unfold atdhfRho1
  calc
    ρ₀ * (Complex.I • (χ * ρ₀ - ρ₀ * χ)) * ρ₀ =
        Complex.I • (ρ₀ * (χ * ρ₀ - ρ₀ * χ) * ρ₀) := by
      rw [mul_smul_comm, smul_mul_assoc]
    _ = Complex.I • (ρ₀ * χ * (ρ₀ * ρ₀) - (ρ₀ * ρ₀) * χ * ρ₀) := by
      congr 1
      noncomm_ring
    _ = Complex.I • (ρ₀ * χ * ρ₀ - ρ₀ * χ * ρ₀) := by rw [hρ₀]
    _ = 0 := by simp

/-- `ρ₁` has vanishing particle-particle (`σ₀ * ρ₁ * σ₀ = 0`) block (`1209.6075v1` §II). -/
theorem atdhfRho1_particle_particle {ρ₀ χ : Matrix n n ℂ} (hρ₀ : ρ₀ * ρ₀ = ρ₀) :
    particleProjector ρ₀ * atdhfRho1 ρ₀ χ * particleProjector ρ₀ = 0 := by
  have h1 : ρ₀ * particleProjector ρ₀ = 0 := hole_mul_particleProjector hρ₀
  have h2 : particleProjector ρ₀ * ρ₀ = 0 := particleProjector_mul_hole hρ₀
  unfold atdhfRho1
  calc
    particleProjector ρ₀ * (Complex.I • (χ * ρ₀ - ρ₀ * χ)) * particleProjector ρ₀ =
        Complex.I • (particleProjector ρ₀ * (χ * ρ₀ - ρ₀ * χ) * particleProjector ρ₀) := by
      rw [mul_smul_comm, smul_mul_assoc]
    _ = Complex.I •
          (particleProjector ρ₀ * χ * (ρ₀ * particleProjector ρ₀) -
            (particleProjector ρ₀ * ρ₀) * χ * particleProjector ρ₀) := by
      congr 1
      noncomm_ring
    _ = Complex.I • (0 - 0) := by rw [h1, h2]; simp
    _ = 0 := by simp

omit [DecidableEq n] in
/-- If `ρ₀` and `χ` are Hermitian, then `ρ₁ = i [χ, ρ₀]` is Hermitian. -/
theorem atdhfRho1_isHermitian {ρ₀ χ : Matrix n n ℂ}
    (hρ₀ : ρ₀.IsHermitian) (hχ : χ.IsHermitian) :
    (atdhfRho1 ρ₀ χ).IsHermitian := by
  change (atdhfRho1 ρ₀ χ)ᴴ = atdhfRho1 ρ₀ χ
  unfold atdhfRho1
  rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul,
    hρ₀.eq, hχ.eq]
  have hstarI : star Complex.I = -Complex.I := by simp
  rw [hstarI, neg_smul, ← smul_neg, neg_sub]

/-- If `ρ₀` and `χ` are Hermitian, then `ρ₂ = -1/2 [χ, [χ, ρ₀]]` is also Hermitian. -/
theorem atdhfRho2_isHermitian {ρ₀ χ : Matrix n n ℂ}
    (hρ₀ : ρ₀.IsHermitian) (hχ : χ.IsHermitian) :
    (atdhfRho2 ρ₀ χ).IsHermitian := by
  change (atdhfRho2 ρ₀ χ)ᴴ = atdhfRho2 ρ₀ χ
  unfold atdhfRho2
  rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hρ₀.eq, hχ.eq]
  have hstarHalf : star (-(1 / 2 : ℂ)) = -(1 / 2 : ℂ) := by norm_num
  rw [hstarHalf]
  congr 1
  noncomm_ring

/-- When the adiabatic generator `χ` is purely off-diagonal (`ρ₀ χ ρ₀ = 0` and
`σ₀ χ σ₀ = 0`), the second-order correction `ρ₂` has vanishing `ph` and `hp`
blocks (`ρ₀ * ρ₂ * σ₀ = 0` and `σ₀ * ρ₂ * ρ₀ = 0`, `1209.6075v1` §II). -/
theorem atdhfRho2_offDiag_vanish {ρ₀ χ : Matrix n n ℂ}
    (hρ₀ : ρ₀ * ρ₀ = ρ₀)
    (hχ_hh : ρ₀ * χ * ρ₀ = 0)
    (hχ_pp : particleProjector ρ₀ * χ * particleProjector ρ₀ = 0) :
    ρ₀ * atdhfRho2 ρ₀ χ * particleProjector ρ₀ = 0 ∧
    particleProjector ρ₀ * atdhfRho2 ρ₀ χ * ρ₀ = 0 := by
  set σ₀ := particleProjector ρ₀
  have hρσ : ρ₀ * σ₀ = 0 := hole_mul_particleProjector hρ₀
  have hσρ : σ₀ * ρ₀ = 0 := particleProjector_mul_hole hρ₀
  have hsum : ρ₀ + σ₀ = 1 := hole_add_particleProjector ρ₀
  have hχ_split : χ * χ = χ * (ρ₀ + σ₀) * χ := by rw [hsum, mul_one]
  have hρ_χχ_σ : ρ₀ * (χ * χ) * σ₀ = 0 := by
    calc
      ρ₀ * (χ * χ) * σ₀ = ρ₀ * (χ * (ρ₀ + σ₀) * χ) * σ₀ := by rw [← hχ_split]
      _ = (ρ₀ * χ * ρ₀) * (χ * σ₀) + (ρ₀ * χ) * (σ₀ * χ * σ₀) := by noncomm_ring
      _ = 0 := by rw [hχ_hh, hχ_pp]; simp
  have hσ_χχ_ρ : σ₀ * (χ * χ) * ρ₀ = 0 := by
    calc
      σ₀ * (χ * χ) * ρ₀ = σ₀ * (χ * (ρ₀ + σ₀) * χ) * ρ₀ := by rw [← hχ_split]
      _ = (σ₀ * χ * ρ₀) * (χ * ρ₀) + (σ₀ * χ * σ₀) * (χ * ρ₀) := by noncomm_ring
      _ = (σ₀ * χ) * (ρ₀ * χ * ρ₀) + (σ₀ * χ * σ₀) * (χ * ρ₀) := by noncomm_ring
      _ = 0 := by rw [hχ_hh, hχ_pp]; simp
  constructor
  · unfold atdhfRho2
    calc
      ρ₀ * (-(1 / 2 : ℂ) • (χ * (χ * ρ₀ - ρ₀ * χ) - (χ * ρ₀ - ρ₀ * χ) * χ)) * σ₀ =
          -(1 / 2 : ℂ) •
            (ρ₀ * (χ * χ) * (ρ₀ * σ₀) -
              2 * ((ρ₀ * χ * ρ₀) * (χ * σ₀)) +
              (ρ₀ * ρ₀) * (χ * χ) * σ₀) := by
        rw [mul_smul_comm, smul_mul_assoc]
        congr 1
        noncomm_ring
      _ = 0 := by rw [hρσ, hχ_hh, hρ₀, hρ_χχ_σ]; simp
  · unfold atdhfRho2
    calc
      σ₀ * (-(1 / 2 : ℂ) • (χ * (χ * ρ₀ - ρ₀ * χ) - (χ * ρ₀ - ρ₀ * χ) * χ)) * ρ₀ =
          -(1 / 2 : ℂ) •
            (σ₀ * (χ * χ) * (ρ₀ * ρ₀) -
              2 * ((σ₀ * χ) * (ρ₀ * χ * ρ₀)) +
              (σ₀ * ρ₀) * (χ * χ) * ρ₀) := by
        rw [mul_smul_comm, smul_mul_assoc]
        congr 1
        noncomm_ring
      _ = 0 := by rw [hρ₀, hσ_χχ_ρ, hχ_hh, hσρ]; simp

end ATDHFDensityExpansion

/-! ## 4. Time-Reversal Parity Selection (`1209.6075v1` Eq. 14) -/

section TimeReversalSelection

/-- Anti-linear ring involution modeling quantum time reversal on `Matrix n n ℂ`,
including Kramers conjugation `T_rev(X) = U X* U⁻¹` as well as entrywise conjugation. -/
structure TimeReversalInvolution (n : Type*) [Fintype n] [DecidableEq n]
    extends RingHom (Matrix n n ℂ) (Matrix n n ℂ) where
  map_smul' : ∀ (c : ℂ) (X : Matrix n n ℂ), toFun (c • X) = star c • toFun X
  map_invol' : ∀ X : Matrix n n ℂ, toFun (toFun X) = X
  trace_map' : ∀ X : Matrix n n ℂ, Matrix.trace (toFun X) = star (Matrix.trace X)

namespace TimeReversalInvolution

variable {n : Type*} [Fintype n] [DecidableEq n]

instance : CoeFun (TimeReversalInvolution n) (fun _ => Matrix n n ℂ → Matrix n n ℂ) :=
  ⟨fun T => T.toFun⟩

@[simp]
theorem map_smul (T : TimeReversalInvolution n) (c : ℂ) (X : Matrix n n ℂ) :
    T (c • X) = star c • T X :=
  T.map_smul' c X

@[simp]
theorem map_mul (T : TimeReversalInvolution n) (X Y : Matrix n n ℂ) :
    T (X * Y) = T X * T Y :=
  T.map_mul' X Y

@[simp]
theorem map_sub (T : TimeReversalInvolution n) (X Y : Matrix n n ℂ) :
    T (X - Y) = T X - T Y :=
  T.toRingHom.map_sub X Y

@[simp]
theorem map_neg (T : TimeReversalInvolution n) (X : Matrix n n ℂ) :
    T (-X) = -T X :=
  T.toRingHom.map_neg X

theorem trace_map (T : TimeReversalInvolution n) (X : Matrix n n ℂ) :
    Matrix.trace (T X) = star (Matrix.trace X) :=
  T.trace_map' X

/-- Constructive model witness for `TimeReversalInvolution`: entrywise complex
conjugation on `Matrix n n ℂ`. -/
def entrywiseConj (n : Type*) [Fintype n] [DecidableEq n] : TimeReversalInvolution n where
  toFun A := A.map star
  map_one' := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  map_mul' A B := by
    ext i j
    simp [Matrix.mul_apply, map_sum]
  map_zero' := by
    ext i j
    simp
  map_add' A B := by
    ext i j
    simp
  map_smul' c A := by
    ext i j
    simp
  map_invol' A := by
    ext i j
    simp
  trace_map' A := by
    simp [Matrix.trace, Matrix.diag]

/-- Concrete 2×2 model witness for `TimeReversalInvolution`. -/
def entrywiseConjTwo : TimeReversalInvolution (Fin 2) :=
  entrywiseConj (Fin 2)

end TimeReversalInvolution

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Under a time-reversal involution fixing `ρ₀` and `χ`, `ρ₁ = i [χ, ρ₀]` is
time-odd: `T_rev ρ₁ = -ρ₁`. -/
theorem timeReversal_atdhfRho1 (T_rev : TimeReversalInvolution n)
    {ρ₀ χ : Matrix n n ℂ} (hρ₀ : T_rev ρ₀ = ρ₀) (hχ : T_rev χ = χ) :
    T_rev (atdhfRho1 ρ₀ χ) = -atdhfRho1 ρ₀ χ := by
  unfold atdhfRho1
  rw [T_rev.map_smul, T_rev.map_sub, T_rev.map_mul, T_rev.map_mul, hρ₀, hχ]
  have hstarI : star Complex.I = -Complex.I := by simp
  rw [hstarI, neg_smul]

/-- Under a time-reversal involution fixing `ρ₀` and `χ`, `ρ₂ = -1/2 [χ, [χ, ρ₀]]`
is time-even: `T_rev ρ₂ = ρ₂`. -/
theorem timeReversal_atdhfRho2 (T_rev : TimeReversalInvolution n)
    {ρ₀ χ : Matrix n n ℂ} (hρ₀ : T_rev ρ₀ = ρ₀) (hχ : T_rev χ = χ) :
    T_rev (atdhfRho2 ρ₀ χ) = atdhfRho2 ρ₀ χ := by
  unfold atdhfRho2
  rw [T_rev.map_smul, T_rev.map_sub, T_rev.map_mul, T_rev.map_mul,
    T_rev.map_sub, T_rev.map_mul, T_rev.map_mul, hρ₀, hχ]
  have hstarHalf : star (-(1 / 2 : ℂ)) = -(1 / 2 : ℂ) := by norm_num
  rw [hstarHalf]

omit [DecidableEq n] in
/-- Hermiticity of `Q`, `ρ₀`, `χ` makes `Tr(Q ρ₁)` real (`star z = z`). -/
theorem star_trace_hermitian_mul_atdhfRho1 {Q ρ₀ χ : Matrix n n ℂ}
    (hQ : Q.IsHermitian) (hρ₀ : ρ₀.IsHermitian) (hχ : χ.IsHermitian) :
    star (Matrix.trace (Q * atdhfRho1 ρ₀ χ)) = Matrix.trace (Q * atdhfRho1 ρ₀ χ) := by
  have hρ₁ : (atdhfRho1 ρ₀ χ).IsHermitian := atdhfRho1_isHermitian hρ₀ hχ
  calc
    star (Matrix.trace (Q * atdhfRho1 ρ₀ χ)) =
        Matrix.trace ((Q * atdhfRho1 ρ₀ χ)ᴴ) := (Matrix.trace_conjTranspose _).symm
    _ = Matrix.trace ((atdhfRho1 ρ₀ χ)ᴴ * Qᴴ) := by rw [conjTranspose_mul]
    _ = Matrix.trace (atdhfRho1 ρ₀ χ * Q) := by rw [hρ₁.eq, hQ.eq]
    _ = Matrix.trace (Q * atdhfRho1 ρ₀ χ) := Matrix.trace_mul_comm _ _

/-- Time-reversal invariance of `Q`, `ρ₀`, `χ` flips the trace (`star z = -z`). -/
theorem star_trace_timeEven_mul_atdhfRho1 (T_rev : TimeReversalInvolution n)
    {Q ρ₀ χ : Matrix n n ℂ}
    (hQT : T_rev Q = Q) (hρ₀T : T_rev ρ₀ = ρ₀) (hχT : T_rev χ = χ) :
    star (Matrix.trace (Q * atdhfRho1 ρ₀ χ)) = -Matrix.trace (Q * atdhfRho1 ρ₀ χ) := by
  calc
    star (Matrix.trace (Q * atdhfRho1 ρ₀ χ)) =
        Matrix.trace (T_rev (Q * atdhfRho1 ρ₀ χ)) := (T_rev.trace_map _).symm
    _ = Matrix.trace (T_rev Q * T_rev (atdhfRho1 ρ₀ χ)) := by rw [T_rev.map_mul]
    _ = Matrix.trace (Q * (-atdhfRho1 ρ₀ χ)) := by
      rw [hQT, timeReversal_atdhfRho1 T_rev hρ₀T hχT]
    _ = Matrix.trace (-(Q * atdhfRho1 ρ₀ χ)) := by rw [mul_neg]
    _ = -Matrix.trace (Q * atdhfRho1 ρ₀ χ) := Matrix.trace_neg _

/-- Time-reversal selection rule (`1209.6075v1` Eq. 14): every Hermitian,
time-even single-particle observable `Q` has zero trace against `ρ₁`. -/
theorem trace_hermitian_timeEven_mul_atdhfRho1_eq_zero (T_rev : TimeReversalInvolution n)
    {Q ρ₀ χ : Matrix n n ℂ}
    (hQ : Q.IsHermitian) (hρ₀ : ρ₀.IsHermitian) (hχ : χ.IsHermitian)
    (hQT : T_rev Q = Q) (hρ₀T : T_rev ρ₀ = ρ₀) (hχT : T_rev χ = χ) :
    Matrix.trace (Q * atdhfRho1 ρ₀ χ) = 0 := by
  have hreal := star_trace_hermitian_mul_atdhfRho1 hQ hρ₀ hχ
  have himag := star_trace_timeEven_mul_atdhfRho1 T_rev hQT hρ₀T hχT
  have hneg : Matrix.trace (Q * atdhfRho1 ρ₀ χ) = -Matrix.trace (Q * atdhfRho1 ρ₀ χ) :=
    hreal.symm.trans himag
  have hadd : Matrix.trace (Q * atdhfRho1 ρ₀ χ) + Matrix.trace (Q * atdhfRho1 ρ₀ χ) = 0 :=
    eq_neg_iff_add_eq_zero.mp hneg
  have htwo : (2 : ℂ) * Matrix.trace (Q * atdhfRho1 ρ₀ χ) = 0 := by
    rw [two_mul, hadd]
  exact (mul_eq_zero.mp htwo).resolve_left (by norm_num)

end TimeReversalSelection

/-! ## 5. Cranking–Neumann Induction (`1209.6075v1` Eqs. 37–48) -/

section CrankingNeumann

variable {n : Type*} [Fintype n] [DecidableEq n] {𝕜 : Type*} [CommRing 𝕜]

/-- Iterative self-consistent cranking update (`1209.6075v1` Eqs. 40–46):
step `0` solves `[h₀, δρ₀] = Ω [jx, ρ₀]`, and step `k + 1` replaces the
external cranking field `Ω jx` by `Ω jx - V δρ_k`. -/
def crankingIter (M₀ V : Matrix n n 𝕜) (jx : n → 𝕜) (Ω : 𝕜) : ℕ → (n → 𝕜)
  | 0 => Ω • M₀ *ᵥ jx
  | k + 1 => M₀ *ᵥ (Ω • jx - V *ᵥ crankingIter M₀ V jx Ω k)

/-- Exact equivalence between the `k`-step iterative cranking density response
and the `k`-th order finite Neumann series (`1209.6075v1` Eqs. 37–48). -/
theorem crankingIter_eq_neumannSum (M₀ V : Matrix n n 𝕜) (jx : n → 𝕜) (Ω : 𝕜) (k : ℕ) :
    crankingIter M₀ V jx Ω k =
      Ω • M₀ *ᵥ (∑ m ∈ Finset.range (k + 1), (-V * M₀) ^ m *ᵥ jx) := by
  induction k with
  | zero =>
      simp [crankingIter]
  | succ k ih =>
      rw [crankingIter, ih]
      have hscale :
          V *ᵥ (Ω • M₀ *ᵥ (∑ m ∈ Finset.range (k + 1), (-V * M₀) ^ m *ᵥ jx)) =
            Ω • (V *ᵥ (M₀ *ᵥ (∑ m ∈ Finset.range (k + 1), (-V * M₀) ^ m *ᵥ jx))) := by
        rw [Matrix.mulVec_smul]
      rw [hscale, ← smul_sub, Matrix.mulVec_smul]
      congr 2
      have hneg :
          -(V *ᵥ (M₀ *ᵥ (∑ m ∈ Finset.range (k + 1), (-V * M₀) ^ m *ᵥ jx))) =
            ∑ m ∈ Finset.range (k + 1), (-V * M₀) ^ (m + 1) *ᵥ jx := by
        rw [Matrix.mulVec_mulVec, ← Matrix.neg_mulVec, Matrix.mulVec_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Matrix.neg_mulVec, Matrix.mulVec_mulVec, ← Matrix.neg_mulVec]
        congr 1
        rw [neg_mul, pow_succ']
        noncomm_ring
      rw [sub_eq_add_neg, hneg]
      conv_rhs => rw [Finset.sum_range_succ', pow_zero, Matrix.one_mulVec, add_comm]

/-- Connects the `k`-step cranking iteration directly to the ring-level
`finiteNeumannInverse` applied to `1 + V * M₀` with initial seed `1`. -/
theorem crankingIter_eq_finiteNeumannInverse (M₀ V : Matrix n n 𝕜) (jx : n → 𝕜) (Ω : 𝕜) (k : ℕ) :
    crankingIter M₀ V jx Ω k =
      Ω • M₀ *ᵥ (finiteNeumannInverse (1 + V * M₀) 1 (k + 1) *ᵥ jx) := by
  rw [crankingIter_eq_neumannSum, finiteNeumannInverse, one_mul,
    show (1 : Matrix n n 𝕜) - (1 + V * M₀) * 1 = -V * M₀ by noncomm_ring,
    geometricPolynomial_eq_sum]
  congr 2
  rw [Matrix.sum_mulVec]

end CrankingNeumann

end InfoGeometry.Nuclear.ATDHFAdiabaticNeumannBridge
